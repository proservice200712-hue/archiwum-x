// ==================== ROZPOZNAWANIE LITERY APARATEM ====================
// Zdjęcie luźnej litery → kształt (maska) → porównanie z kształtami wyciętymi ze zdjęć
// i print screenów wszystkich eksponatów. Wszystko liczy się w przeglądarce.
// Korzysta z globalnych z index.html: records, catalogNames, catalogMeta, showDetail, openCatalog,
// recordTitleOf, statusDef, escAttr, showToast.
(function () {
  'use strict';

  const N = 32;               // siatka opisu kształtu N×N
  const FIT = 30;             // dłuższy bok kształtu w siatce
  const VER = 'k4';           // zmiana algorytmu = nowy indeks (k4: na print screenach tylko obszar objęty wymiarami, bez opisów)
  const REF_W = 800;          // szerokość zdjęć wzorcowych
  const Q_W = 600;            // dłuższy bok zdjęcia litery

  const L = {
    photo: null,              // canvas ze zdjęciem litery (po przeskalowaniu)
    mask: null,               // maska wybranego kształtu (Uint8Array w×h)
    tap: null,                // punkt stuknięcia (gdy użytkownik sam wskazuje literę)
    sens: 1,                  // czułość wycinania
    any: false,               // litera może leżeć dowolnie (obrót 360°)
    mirror: false,            // zdjęcie od tyłu
    height: '',               // wysokość litery w cm (opcjonalnie)
    must: '',                 // znak, który musi być w nazwie firmy
    index: new Map(),         // url → lista kształtów
    indexing: false,
    run: 0,
    results: [],
    guess: []
  };

  // ---------- pomocnicze: obraz ----------
  const mkCanvas = (w, h) => { const c = document.createElement('canvas'); c.width = w; c.height = h; return c; };
  const ctx2d = c => c.getContext('2d', { willReadFrequently: true });
  const sleep = ms => new Promise(r => setTimeout(r, ms));

  function loadImg(url) {
    return new Promise((res, rej) => {
      const im = new Image();
      if (!/^(data|blob):/.test(url)) im.crossOrigin = 'anonymous';
      im.onload = () => res(im);
      im.onerror = () => rej(new Error('nie wczytano zdjęcia'));
      im.src = url;
    });
  }

  function scaled(im, max) {
    const w0 = im.naturalWidth || im.width, h0 = im.naturalHeight || im.height;
    const k = Math.min(1, max / Math.max(w0, h0));
    const c = mkCanvas(Math.max(1, Math.round(w0 * k)), Math.max(1, Math.round(h0 * k)));
    const g = ctx2d(c);
    g.fillStyle = '#fff';                       // przezroczyste PNG na białym
    g.fillRect(0, 0, c.width, c.height);
    g.drawImage(im, 0, 0, c.width, c.height);
    return c;
  }

  // ---------- pomocnicze: maski ----------
  function morph(m, w, h, dil) {
    const o = new Uint8Array(w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      let v = dil ? 0 : 1;
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
        const xx = x + dx, yy = y + dy;
        const p = (xx < 0 || yy < 0 || xx >= w || yy >= h) ? 0 : m[yy * w + xx];
        if (dil) { if (p) v = 1; } else if (!p) v = 0;
      }
      o[y * w + x] = v;
    }
    return o;
  }

  // spójne obszary; same(i, j) mówi, czy piksele należą do jednego obszaru
  function components(w, h, on, same) {
    const lab = new Int32Array(w * h), list = [], st = new Int32Array(w * h);
    for (let s = 0; s < w * h; s++) {
      if (lab[s] || !on(s)) continue;
      const id = list.length + 1;
      const c = { id, area: 0, x0: w, y0: h, x1: 0, y1: 0, sx: 0, sy: 0 };
      let top = 0; st[top++] = s; lab[s] = id;
      while (top) {
        const i = st[--top], x = i % w, y = (i / w) | 0;
        c.area++; c.sx += x; c.sy += y;
        if (x < c.x0) c.x0 = x; if (x > c.x1) c.x1 = x;
        if (y < c.y0) c.y0 = y; if (y > c.y1) c.y1 = y;
        if (x > 0 && !lab[i - 1] && on(i - 1) && same(i, i - 1)) { lab[i - 1] = id; st[top++] = i - 1; }
        if (x < w - 1 && !lab[i + 1] && on(i + 1) && same(i, i + 1)) { lab[i + 1] = id; st[top++] = i + 1; }
        if (y > 0 && !lab[i - w] && on(i - w) && same(i, i - w)) { lab[i - w] = id; st[top++] = i - w; }
        if (y < h - 1 && !lab[i + w] && on(i + w) && same(i, i + w)) { lab[i + w] = id; st[top++] = i + w; }
      }
      list.push(c);
    }
    return { lab, list };
  }

  // zasklepia dziurki-śmieci (mniejsze niż frac pola kształtu)
  function fillSpecks(m, w, h, area, frac) {
    const { lab, list } = components(w, h, i => !m[i], () => true);
    const small = list.map(c => c.area < area * frac && c.x0 > 0 && c.y0 > 0 && c.x1 < w - 1 && c.y1 < h - 1);
    for (let i = 0; i < w * h; i++) if (lab[i] && small[lab[i] - 1]) m[i] = 1;
    return m;
  }

  // wycina obszar komponentu do własnej małej maski
  function cut(lab, w, c, pad) {
    const bw = c.x1 - c.x0 + 1, bh = c.y1 - c.y0 + 1, W = bw + 2 * pad, H = bh + 2 * pad;
    const m = new Uint8Array(W * H);
    for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++)
      if (lab[(c.y0 + y) * w + c.x0 + x] === c.id) m[(y + pad) * W + x + pad] = 1;
    return { m, w: W, h: H };
  }

  // ---------- opis kształtu ----------
  function describe(m, w, h) {
    let x0 = w, y0 = h, x1 = -1, y1 = -1, area = 0;
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (m[y * w + x]) {
      area++;
      if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
    }
    if (x1 < 0) return null;
    const bw = x1 - x0 + 1, bh = y1 - y0 + 1;
    // sumy częściowe → uśrednione pokrycie każdej komórki siatki
    const S = new Float64Array((bw + 1) * (bh + 1));
    for (let y = 0; y < bh; y++) {
      let row = 0;
      for (let x = 0; x < bw; x++) {
        row += m[(y0 + y) * w + x0 + x];
        S[(y + 1) * (bw + 1) + x + 1] = S[y * (bw + 1) + x + 1] + row;
      }
    }
    const at = (x, y) => {                       // suma dla ułamkowych współrzędnych
      x = Math.max(0, Math.min(bw, x)); y = Math.max(0, Math.min(bh, y));
      const xi = Math.min(bw - 1, x | 0), yi = Math.min(bh - 1, y | 0), fx = x - xi, fy = y - yi, W = bw + 1;
      const a = S[yi * W + xi], b = S[yi * W + xi + 1], c = S[(yi + 1) * W + xi], d = S[(yi + 1) * W + xi + 1];
      return a * (1 - fx) * (1 - fy) + b * fx * (1 - fy) + c * (1 - fx) * fy + d * fx * fy;
    };
    const k = FIT / Math.max(bw, bh), tw = bw * k, th = bh * k, ox = (N - tw) / 2, oy = (N - th) / 2;
    const g = new Float32Array(N * N);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
      const ax = (i - ox) / k, bx = (i + 1 - ox) / k, ay = (j - oy) / k, by = (j + 1 - oy) / k;
      if (bx <= 0 || by <= 0 || ax >= bw || ay >= bh) continue;
      g[j * N + i] = Math.max(0, Math.min(1, (at(bx, by) - at(ax, by) - at(bx, ay) + at(ax, ay)) * k * k));
    }
    // otwory (np. w A, O, B) — liczone na siatce
    const bin = new Uint8Array(N * N);
    for (let i = 0; i < N * N; i++) bin[i] = g[i] >= 0.5 ? 1 : 0;
    const holes = components(N, N, i => !bin[i], () => true).list
      .filter(c => c.area >= 3 && c.x0 > 0 && c.y0 > 0 && c.x1 < N - 1 && c.y1 < N - 1).length;
    // lekkie rozmycie = tolerancja na grubość kreski i krawędzie
    const b = new Uint8Array(N * N);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
      let s = 0, n = 0;
      for (let dj = -1; dj <= 1; dj++) for (let di = -1; di <= 1; di++) {
        const ii = i + di, jj = j + dj, wg = (di && dj) ? 1 : (di || dj) ? 2 : 4;
        n += wg;
        if (ii >= 0 && jj >= 0 && ii < N && jj < N) s += g[jj * N + ii] * wg;
      }
      b[j * N + i] = Math.round(s / n * 255);
    }
    let sum = 0; for (let i = 0; i < N * N; i++) sum += b[i];
    return { g: b, sum, a: bw / bh, h: Math.min(holes, 4), fill: area / (bw * bh) };
  }

  function similarity(q, r) {
    const asim = 1 - Math.abs(Math.log(q.a / r.a)) / 0.7;
    if (asim <= 0) return 0;
    const ceil = Math.min(q.sum, r.sum) / Math.max(q.sum, r.sum);
    if (ceil < 0.45) return 0;
    const A = q.g, B = r.g;
    let mn = 0, mx = 0;
    for (let i = 0; i < N * N; i++) { const a = A[i], b = B[i]; if (a < b) { mn += a; mx += b; } else { mn += b; mx += a; } }
    const iou = mx ? mn / mx : 0;
    const d = Math.abs(q.h - r.h), hsim = d === 0 ? 1 : d === 1 ? 0.45 : 0;
    return 0.72 * iou + 0.16 * asim + 0.12 * hsim;
  }

  // ---------- kształty ze zdjęcia wzorcowego ----------
  function dominantBorder(d, w, h) {
    const bins = new Map();
    const add = (x, y) => {
      const i = (y * w + x) * 4, k = (d[i] >> 4) * 256 + (d[i + 1] >> 4) * 16 + (d[i + 2] >> 4);
      let b = bins.get(k); if (!b) bins.set(k, b = [0, 0, 0, 0]);
      b[0]++; b[1] += d[i]; b[2] += d[i + 1]; b[3] += d[i + 2];
    };
    for (let x = 0; x < w; x += 2) { add(x, 1); add(x, h - 2); }
    for (let y = 0; y < h; y += 2) { add(1, y); add(w - 2, y); }
    let best = null; bins.forEach(b => { if (!best || b[0] > best[0]) best = b; });
    return [best[1] / best[0], best[2] / best[0], best[3] / best[0]];
  }

  // Linie wymiarowe na print screenie: długie, cienkie (do 3 px) kreski poziome i pionowe; przerwa na liczbę wymiaru (np. „590”) jest łączona.
  // Zwraca obszar elementu: zakres x najdłuższej poziomej i zakres y najdłuższej pionowej (null, gdy wymiarów nie ma).
  function dimBox(d, w, h) {
    const bg = dominantBorder(d, w, h), ink = new Uint8Array(w * h);
    for (let i = 0; i < w * h; i++) { const j = i * 4; ink[i] = Math.max(Math.abs(d[j] - bg[0]), Math.abs(d[j + 1] - bg[1]), Math.abs(d[j + 2] - bg[2])) > 40 ? 1 : 0; }
    const lines = (horiz) => {
      const L = horiz ? w : h, M = horiz ? h : w, segs = [], at = (a, b) => horiz ? ink[b * w + a] : ink[a * w + b];
      for (let b = 3; b < M - 3; b++) {
        let s = -1, gap = 0;
        for (let a = 0; a <= L; a++) {
          const on = a < L && at(a, b) && !(at(a, b - 3) && at(a, b + 3));       // cienka kreska: 3 px dalej w poprzek już tło
          if (on) { if (s < 0) s = a; gap = 0; }
          else if (s >= 0 && ++gap > 2) { const e = a - gap; if (e - s >= Math.max(10, L * 0.035)) segs.push({ b, s, e }); s = -1; gap = 0; }
        }
      }
      // ta sama linia: sąsiednie wiersze i odcinki przedzielone liczbą wymiaru
      segs.sort((p, q) => p.b - q.b || p.s - q.s);
      const out = [];
      for (const g of segs) {
        // dwie połówki podobnej długości z liczbą pośrodku (np. 4800) — przerwa może być szersza
        const gapOk = x => { const lx = x.e - x.s, lg = g.e - g.s, sim = Math.min(lx, lg) / Math.max(lx, lg) >= 0.5, gp = Math.max(L * 0.15, (sim ? 1.5 : 0.6) * lx); return g.s <= x.e + gp && g.e >= x.s - gp; };
        const o = out.find(x => Math.abs(x.b - g.b) <= 3 && gapOk(x));
        if (o) { o.s = Math.min(o.s, g.s); o.e = Math.max(o.e, g.e); o.b = g.b; } else out.push({ ...g });
      }
      return out.filter(x => x.e - x.s >= L * 0.15).sort((p, q) => (q.e - q.s) - (p.e - p.s));
    };
    const H = lines(true).slice(0, 6), V = lines(false).slice(0, 6);
    if (!H.length && !V.length) return null;
    // para wymiarów: pionowy stoi z boku elementu (przy początku albo końcu poziomego), poziomy nad albo pod nim — kreska w środku rysunku to nie wymiar
    let hb = H[0] || null, vb = null, best = -1;
    // linia pomocnicza wymiaru (prostopadła kreska na końcu drugiego wymiaru, dochodząca do niego) to nie wymiar
    const ext = (l, m) => (Math.abs(l.b - m.s) <= 6 || Math.abs(l.b - m.e) <= 6) && l.s <= m.b + 4 && l.e >= m.b - 4;
    for (const a2 of H) for (const v of V) {
      if (ext(v, a2) || ext(a2, v)) continue;
      const hw = a2.e - a2.s, vh = v.e - v.s;
      // wymiar pionowy leży z boku poziomego (nie w środku — tam są kreski liter), poziomy pod albo nad pionowym
      const vSide = v.b <= a2.s + hw * 0.03 || v.b >= a2.e - hw * 0.03, hSide = a2.b <= v.s + vh * 0.05 || a2.b >= v.e - vh * 0.05;
      if (vSide && hSide && hw + vh > best) { best = hw + vh; hb = a2; vb = v; }
    }
    if (!H.length && V.length) vb = V[0];
    // zapas na groty strzałek (gruba część linii nie jest liczona jako kreska)
    const mx = Math.max(w * 0.02, hb ? (hb.e - hb.s) * 0.06 : 0), my = Math.max(h * 0.02, vb ? (vb.e - vb.s) * 0.06 : 0);
    return { x0: hb ? hb.s - mx : 0, x1: hb ? hb.e + mx : w, y0: vb ? vb.s - my : 0, y1: vb ? vb.e + my : h, hasV: !!vb, hasH: !!hb };
  }

  function extractShapes(canvas, screen) {
    const w = canvas.width, h = canvas.height, d = ctx2d(canvas).getImageData(0, 0, w, h).data;
    const diff = (i, j) => { i *= 4; j *= 4; return Math.max(Math.abs(d[i] - d[j]), Math.abs(d[i + 1] - d[j + 1]), Math.abs(d[i + 2] - d[j + 2])); };
    const found = [];
    const take = (lab, list) => {
      for (const c of list) {
        const bw = c.x1 - c.x0 + 1, bh = c.y1 - c.y0 + 1;
        if (Math.max(bw, bh) < 22 || Math.min(bw, bh) < 7) continue;     // drobny druk opisów
        if (bw > w * 0.92 || bh > h * 0.92) continue;                     // tło
        const edges = (c.x0 <= 1) + (c.y0 <= 1) + (c.x1 >= w - 2) + (c.y1 >= h - 2);
        if (edges >= 2) continue;
        const fill = c.area / (bw * bh);
        if (fill < 0.14 || c.area < 90) continue;                         // ramki i linie wymiarowe
        found.push({ lab, c, bw, bh });
      }
    };
    // 1) płaskie pola ograniczone krawędziami — łapie też litery narysowane samym konturem
    const edge = new Uint8Array(w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      const i = y * w + x;
      if ((x < w - 1 && diff(i, i + 1) > 30) || (y < h - 1 && diff(i, i + w) > 30)) edge[i] = 1;
    }
    const A = components(w, h, i => !edge[i], (i, j) => diff(i, j) <= 18);
    take(A.lab, A.list);
    // 2) wszystko, co różni się od tła zdjęcia — łapie litery z fakturą i cieniami
    const bg = dominantBorder(d, w, h);
    const ink = new Uint8Array(w * h);
    for (let i = 0; i < w * h; i++) {
      const j = i * 4;
      ink[i] = Math.max(Math.abs(d[j] - bg[0]), Math.abs(d[j + 1] - bg[1]), Math.abs(d[j + 2] - bg[2])) > 55 ? 1 : 0;
    }
    const B = components(w, h, i => ink[i], () => true);
    take(B.lab, B.list);

    // print screen z wymiarami: liczy się tylko element objęty wymiarami — opisy materiałów, liczby wymiarów i znaczniki obok odpadają
    const box = screen ? dimBox(d, w, h) : null;
    if (box) {
      const inside = f => { const cx = (f.c.x0 + f.c.x1) / 2, cy = (f.c.y0 + f.c.y1) / 2; return cx >= box.x0 && cx <= box.x1 && cy >= box.y0 && cy <= box.y1; };
      for (let i = found.length - 1; i >= 0; i--) if (!inside(found[i])) found.splice(i, 1);
      // w obszarze: drobny druk (litery opisów wpadające w obszar wymiarów) — dużo niższy niż wymiarowany element
      const bh = box.hasV ? box.y1 - box.y0 : Math.max(1, ...found.map(f => f.bh));
      for (let i = found.length - 1; i >= 0; i--) if (Math.max(found[i].bw, found[i].bh) < bh * 0.12) found.splice(i, 1);
    }
    found.sort((p, q) => q.c.area - p.c.area);
    const out = [];
    for (const f of found) {
      if (out.length >= 90) break;
      const box = [f.c.x0 / w, f.c.y0 / h, f.bw / w, f.bh / h];
      const part = cut(f.lab, w, f.c, 1);
      fillSpecks(part.m, part.w, part.h, f.c.area, 0.012);
      const ds = describe(part.m, part.w, part.h);
      if (!ds) continue;
      // ten sam kształt złapany obiema metodami
      if (out.some(o => Math.abs(o.box[0] - box[0]) < 0.008 && Math.abs(o.box[1] - box[1]) < 0.012 &&
          Math.abs(o.box[2] - box[2]) < 0.012 && Math.abs(o.box[3] - box[3]) < 0.02 && similarity(o, ds) > 0.9)) continue;
      ds.box = box; ds.px = Math.max(f.bw, f.bh);
      out.push(ds);
    }
    return out;
  }

  // ---------- litera ze zdjęcia z aparatu ----------
  function otsu(vals) {
    const hist = new Float64Array(256); for (const v of vals) hist[v]++;
    let total = vals.length, sum = 0; for (let i = 0; i < 256; i++) sum += i * hist[i];
    let wb = 0, sb = 0, best = 0, th = 40;
    for (let t = 0; t < 256; t++) {
      wb += hist[t]; if (!wb) continue;
      const wf = total - wb; if (!wf) break;
      sb += t * hist[t];
      const mb = sb / wb, mf = (sum - sb) / wf, v = wb * wf * (mb - mf) * (mb - mf);
      if (v > best) { best = v; th = t; }
    }
    return th;
  }

  function borderColors(d, w, h) {
    const px = [], r = Math.max(2, Math.round(Math.min(w, h) * 0.04));
    for (let y = 0; y < h; y += 2) for (let x = 0; x < w; x += 2)
      if (x < r || y < r || x >= w - r || y >= h - r) { const i = (y * w + x) * 4; px.push([d[i], d[i + 1], d[i + 2]]); }
    let cen = [px[0], px[(px.length / 3) | 0], px[(2 * px.length / 3) | 0]].map(p => p.slice());
    for (let it = 0; it < 8; it++) {
      const acc = cen.map(() => [0, 0, 0, 0]);
      for (const p of px) {
        let bi = 0, bd = 1e9;
        cen.forEach((c, i) => { const q = (p[0] - c[0]) ** 2 + (p[1] - c[1]) ** 2 + (p[2] - c[2]) ** 2; if (q < bd) { bd = q; bi = i; } });
        const a = acc[bi]; a[0] += p[0]; a[1] += p[1]; a[2] += p[2]; a[3]++;
      }
      cen = acc.map((a, i) => a[3] ? [a[0] / a[3], a[1] / a[3], a[2] / a[3]] : cen[i]);
    }
    return cen;
  }

  // zwraca maskę litery: sama (z tła) albo od punktu, w który stuknięto
  function segment(canvas, tap, sens) {
    const w = canvas.width, h = canvas.height, d = ctx2d(canvas).getImageData(0, 0, w, h).data;
    let m = new Uint8Array(w * h);
    if (tap) {
      let sr = 0, sg = 0, sb = 0, n = 0;
      for (let dy = -3; dy <= 3; dy++) for (let dx = -3; dx <= 3; dx++) {
        const x = Math.max(0, Math.min(w - 1, tap[0] + dx)), y = Math.max(0, Math.min(h - 1, tap[1] + dy)), i = (y * w + x) * 4;
        sr += d[i]; sg += d[i + 1]; sb += d[i + 2]; n++;
      }
      sr /= n; sg /= n; sb /= n;
      const tol = 62 * sens, step = 26 * sens;
      const st = [tap[1] * w + tap[0]]; m[st[0]] = 1;
      while (st.length) {
        const i = st.pop(), x = i % w, y = (i / w) | 0;
        for (const j of [x > 0 ? i - 1 : -1, x < w - 1 ? i + 1 : -1, y > 0 ? i - w : -1, y < h - 1 ? i + w : -1]) {
          if (j < 0 || m[j]) continue;
          const a = i * 4, b = j * 4;
          const local = Math.max(Math.abs(d[a] - d[b]), Math.abs(d[a + 1] - d[b + 1]), Math.abs(d[a + 2] - d[b + 2]));
          const seed = Math.hypot(d[b] - sr, d[b + 1] - sg, d[b + 2] - sb);
          if (local <= step && seed <= tol * 1.7 || seed <= tol) { m[j] = 1; st.push(j); }
        }
      }
    } else {
      const cen = borderColors(d, w, h);
      const dist = new Uint8Array(w * h);
      for (let i = 0; i < w * h; i++) {
        const j = i * 4; let bd = 1e9;
        for (const c of cen) { const q = (d[j] - c[0]) ** 2 + (d[j + 1] - c[1]) ** 2 + (d[j + 2] - c[2]) ** 2; if (q < bd) bd = q; }
        dist[i] = Math.min(255, Math.sqrt(bd) | 0);
      }
      const th = Math.max(16, Math.min(140, Math.max(24, otsu(dist)) / sens));
      for (let i = 0; i < w * h; i++) m[i] = dist[i] > th ? 1 : 0;
    }
    m = morph(morph(m, w, h, true), w, h, false);
    m = morph(morph(m, w, h, false), w, h, true);
    const { lab, list } = components(w, h, i => m[i], () => true);
    let best = null, bs = 0;
    for (const c of list) {
      if (c.area < w * h * 0.004) continue;
      let score = c.area;
      if (tap) { if (lab[tap[1] * w + tap[0]] === c.id) score = 1e12; }
      else {
        const off = Math.hypot(c.sx / c.area / w - 0.5, c.sy / c.area / h - 0.5);
        score *= Math.max(0.05, 1 - 1.6 * off);
        const edges = (c.x0 <= 1) + (c.y0 <= 1) + (c.x1 >= w - 2) + (c.y1 >= h - 2);
        if (edges >= 2) score *= 0.15;
      }
      if (score > bs) { bs = score; best = c; }
    }
    if (!best) return null;
    const out = new Uint8Array(w * h);
    for (let i = 0; i < w * h; i++) if (lab[i] === best.id) out[i] = 1;
    return fillSpecks(out, w, h, best.area, 0.012);
  }

  // warianty zdjętej litery: lekkie przekrzywienie (albo pełny obrót) i ewentualnie lustro
  function variants(mask, w, h, any, mirror) {
    const src = mkCanvas(w, h), g = ctx2d(src), im = g.createImageData(w, h);
    let x0 = w, y0 = h, x1 = 0, y1 = 0;
    for (let i = 0; i < w * h; i++) if (mask[i]) {
      im.data[i * 4 + 3] = 255;
      const x = i % w, y = (i / w) | 0;
      if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
    }
    g.putImageData(im, 0, 0);
    const bw = x1 - x0 + 1, bh = y1 - y0 + 1, k = Math.min(1, 160 / Math.max(bw, bh));
    const S = Math.ceil(Math.hypot(bw * k, bh * k)) + 4, c = mkCanvas(S, S), cg = ctx2d(c);
    const angles = [];
    if (any) for (let a = -180; a < 180; a += 10) angles.push(a);
    else for (let a = -20; a <= 20; a += 4) angles.push(a);
    const out = [];
    for (const flip of mirror ? [-1, 1] : [1]) for (const a of angles) {
      cg.setTransform(1, 0, 0, 1, 0, 0); cg.clearRect(0, 0, S, S);
      cg.translate(S / 2, S / 2); cg.rotate(a * Math.PI / 180); cg.scale(flip * k, k);
      cg.drawImage(src, x0, y0, bw, bh, -bw / 2, -bh / 2, bw, bh);
      const px = cg.getImageData(0, 0, S, S).data, m = new Uint8Array(S * S);
      for (let i = 0; i < S * S; i++) m[i] = px[i * 4 + 3] > 127 ? 1 : 0;
      const ds = describe(m, S, S);
      if (!ds) continue;
      ds.ang = a; ds.weight = 1 - (any ? 0.035 : 0.05) * Math.abs(a) / 180 - (flip < 0 && !mirror ? 0.02 : 0);
      out.push(ds);
    }
    return out;
  }

  // ---------- „to wygląda na literę…” ----------
  let GLYPHS = null;
  function glyphs() {
    if (GLYPHS) return GLYPHS;
    GLYPHS = [];
    const fonts = ['900 100px "Arial Black", Arial', 'bold 100px Arial', 'bold 100px Verdana', 'bold 100px "Times New Roman"',
      'bold 100px "Trebuchet MS"', '100px Impact', 'bold 100px "Century Gothic", Futura', '100px Arial'];
    const c = mkCanvas(180, 180), g = ctx2d(c);
    for (const ch of 'ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abdefghkmnqrty&') for (const f of fonts) {
      g.clearRect(0, 0, 180, 180); g.font = f; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillStyle = '#000';
      g.fillText(ch, 90, 95);
      const px = g.getImageData(0, 0, 180, 180).data, m = new Uint8Array(180 * 180);
      for (let i = 0; i < m.length; i++) m[i] = px[i * 4 + 3] > 127 ? 1 : 0;
      const ds = describe(m, 180, 180);
      if (ds) { ds.ch = ch; GLYPHS.push(ds); }
    }
    return GLYPHS;
  }

  function guessChar(vars) {
    const best = new Map();
    for (const gl of glyphs()) {
      let s = 0;
      for (const v of vars) { const x = similarity(v, gl) * v.weight; if (x > s) s = x; }
      const key = gl.ch.toUpperCase();
      if (s > (best.get(key) || 0)) best.set(key, s);
    }
    const list = [...best].sort((a, b) => b[1] - a[1]);
    if (!list.length) return [];
    return list.filter((e, i) => i < 4 && e[1] > 0.68 && e[1] > list[0][1] - 0.07).map(e => ({ ch: e[0], s: e[1] }));
  }

  // ---------- indeks kształtów (pamiętany w przeglądarce) ----------
  let idb = null;
  function openDb() {
    if (idb) return idb;
    idb = new Promise(res => {
      try {
        const rq = indexedDB.open('ax_ksztalty', 1);
        rq.onupgradeneeded = () => rq.result.createObjectStore('s');
        rq.onsuccess = () => res(rq.result);
        rq.onerror = () => res(null);
      } catch (e) { res(null); }
    });
    return idb;
  }
  async function dbGet(key) {
    const db = await openDb(); if (!db) return null;
    return new Promise(res => { const rq = db.transaction('s').objectStore('s').get(key); rq.onsuccess = () => res(rq.result || null); rq.onerror = () => res(null); });
  }
  async function dbPut(key, val) {
    const db = await openDb(); if (!db) return;
    try { db.transaction('s', 'readwrite').objectStore('s').put(val, key); } catch (e) {}
  }

  const smallUrl = (u, w) => /res\.cloudinary\.com\/.+\/image\/upload\//.test(u) ? u.replace('/image/upload/', `/image/upload/w_${w},h_${w},c_limit,q_auto/`) : u;

  // wszystko, w czym można szukać: zdjęcia eksponatów i obrazki katalogów
  function sources() {
    const list = [];
    for (const r of records) {
      if (r.photoScreen) list.push({ url: r.photoScreen, rec: r, screen: true });
      if (r.photoCamera) list.push({ url: r.photoCamera, rec: r });
    }
    for (const name of catalogNames) {
      const url = catalogMeta[name] && catalogMeta[name].image;
      if (url) list.push({ url, cat: name, screen: true });
    }
    return list;
  }

  async function buildIndex(progress) {
    const src = sources(), isScreen = new Set(src.filter(s => s.screen).map(s => s.url));
    const urls = [...new Set(src.map(s => s.url))].filter(u => !L.index.has(u));
    let done = 0, failed = 0;
    const total = urls.length;
    const worker = async () => {
      while (urls.length) {
        const u = urls.shift();
        const key = VER + '|' + u;
        let shapes = u.startsWith('data:') ? null : await dbGet(key);
        if (!shapes) {
          try {
            shapes = extractShapes(scaled(await loadImg(smallUrl(u, REF_W)), REF_W), isScreen.has(u));
            if (!u.startsWith('data:')) dbPut(key, shapes);
          } catch (e) { failed++; }
          await sleep(0);
        }
        if (shapes) L.index.set(u, shapes);
        progress(++done, total);
      }
    };
    await Promise.all([worker(), worker(), worker(), worker()]);
    return failed;
  }

  function heightCm(r) {
    const v = parseFloat(String(r.height || '').replace(',', '.'));
    if (!v) return null;
    return r.dimUnit === 'mm' ? v / 10 : v;
  }
  const plain = s => String(s || '').toUpperCase().normalize('NFD').replace(/[̀-ͯ]/g, '').replace(/Ł/g, 'L');

  function match(vars) {
    const best = new Map();                      // eksponat/katalog → najlepsze trafienie
    const hCm = parseFloat(String(L.height).replace(',', '.')) || 0;
    const scores = new Map();                    // url → najlepszy kształt na zdjęciu
    const inCat = name => records.filter(r => r.catalog === name);
    const tooLow = r => { const rh = heightCm(r); return !!rh && rh * 1.08 < hCm; };        // litera wyższa niż całe logo
    const first = L.guess[0] && L.guess[0].s > 0.86 ? plain(L.guess[0].ch) : '';
    for (const s of sources()) {
      const members = s.rec ? [s.rec] : inCat(s.cat);
      if (hCm && members.length && members.every(tooLow)) continue;
      const firmName = plain(s.rec ? s.rec.company : (members[0] ? members[0].company : s.cat));
      if (L.must && !firmName.includes(plain(L.must))) continue;
      // lekka premia, gdy wyraźnie rozpoznany znak występuje w nazwie firmy
      const bonus = first && firmName.includes(first) ? 0.012 : 0;
      let hit = scores.get(s.url);
      if (hit === undefined) {
        hit = null;
        for (const sh of L.index.get(s.url) || []) {
          const size = 0.93 + 0.07 * Math.min(1, sh.px / 90);
          for (const v of vars) {
            const sc = similarity(v, sh) * v.weight * size;
            if (!hit || sc > hit.score) hit = { score: sc, box: sh.box };
          }
        }
        scores.set(s.url, hit);
      }
      if (!hit || hit.score < 0.55) continue;
      const key = s.rec ? 'r:' + s.rec.id : 'c:' + s.cat;
      const cur = best.get(key), score = Math.min(0.99, hit.score + bonus);
      if (!cur || score > cur.score) best.set(key, { score, box: hit.box, url: s.url, rec: s.rec, cat: s.cat, firm: firmName });
    }
    // jedna karta na firmę (egzemplarze tego samego logo nie zapychają listy), reszta trafień pod kartą
    const byFirm = new Map();
    for (const m of [...best.values()].sort((a, b) => b.score - a.score)) {
      const firm = m.firm;
      const g = byFirm.get(firm);
      if (!g) byFirm.set(firm, Object.assign(m, { more: [] }));
      else if (m.rec && m.score > g.score - 0.08 && g.more.length < 12) g.more.push(m);
    }
    return [...byFirm.values()].slice(0, 8);
  }

  // ---------- okno ----------
  const CSS = `
  #letterModal .modal{max-width:560px;padding:18px}
  #letterModal .lt-head{display:flex;align-items:center;gap:10px;position:sticky;top:-18px;background:var(--white);padding:6px 0;z-index:5}
  #letterModal .lt-head h2{flex:1;margin:0}
  #letterModal .lt-row{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-top:10px}
  #letterModal .lt-row label{font-size:.8rem;display:flex;align-items:center;gap:6px;cursor:pointer}
  #letterModal input[type=checkbox]{width:auto;margin:0}
  #letterModal input[type=range]{margin:0;padding:0;border:0;flex:1;min-width:120px}
  #letterModal .lt-num{width:84px;margin:0;padding:5px 8px}
  #lt-photo{display:block;max-width:100%;max-height:42vh;margin:10px auto 0;touch-action:manipulation;cursor:crosshair;background:#111}
  #lt-state{font-size:.82rem;color:var(--gray);margin-top:10px;text-align:center}
  #lt-load{position:relative;height:26px;margin-top:10px;background:#e6f4ea;border:1.5px solid #16a34a;overflow:hidden}
  #lt-load i{position:absolute;left:0;top:0;bottom:0;width:0;background:linear-gradient(90deg,#16a34a,#22c55e);transition:width .25s ease}
  #lt-load i::after{content:'';position:absolute;inset:0;background:repeating-linear-gradient(45deg,rgba(255,255,255,.18) 0 10px,transparent 10px 20px);animation:ltStripes 1s linear infinite}
  #lt-load span{position:relative;display:block;text-align:center;font-size:.78rem;font-weight:800;line-height:23px;color:#14532d;text-shadow:0 0 3px rgba(255,255,255,.9);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding:0 6px}
  @keyframes ltStripes{from{background-position:0 0}to{background-position:28px 0}}
  .lt-chip{border:1.5px solid var(--lightgray);background:#fff;padding:3px 12px;font-weight:800;font-size:.95rem;cursor:pointer}
  .lt-chip.on{background:#16a34a;border-color:#16a34a;color:#fff}
  .lt-card{display:flex;gap:10px;align-items:center;border:1.5px solid var(--lightgray);padding:8px;margin-top:8px;cursor:pointer;text-align:left;background:#fff;width:100%;font-family:var(--font)}
  .lt-card:hover{border-color:#16a34a;box-shadow:0 0 12px rgba(22,163,74,.35)}
  .lt-card canvas{width:150px;height:100px;flex:0 0 150px;background:#1a202c}
  .lt-card b{display:block;font-size:.9rem;color:#1a202c}
  .lt-card span{display:block;font-size:.76rem;color:var(--gray);margin-top:2px}
  .lt-more{font-size:.74rem;color:var(--gray);display:flex;flex-wrap:wrap;gap:5px;align-items:center;margin-top:4px}
  .lt-more button{border:1px solid var(--lightgray);background:#fff;font-size:.74rem;font-weight:700;padding:1px 8px;cursor:pointer}
  .lt-bar{height:5px;background:#edf2f7;margin-top:6px}
  .lt-bar i{display:block;height:100%;background:#16a34a}
  @media (max-width:480px){.lt-card canvas{width:116px;height:80px;flex-basis:116px}}`;

  const HTML = `
  <div class="modal">
    <div class="lt-head"><h2>🔤 Rozpoznaj literę</h2><button class="btn btn-danger btn-sm" id="lt-close">← Wróć</button></div>
    <p style="margin-bottom:6px">Połóż literę na gładkim tle w innym kolorze (podłoga, karton) i zrób zdjęcie prosto z góry.</p>
    <div class="lt-row">
      <button class="btn btn-primary" style="flex:2;justify-content:center" id="lt-cam">📷 Zrób zdjęcie</button>
      <button class="btn btn-gray" style="flex:1;justify-content:center" id="lt-gal">🖼️ Z galerii</button>
    </div>
    <input type="file" id="lt-file-cam" accept="image/*" capture="environment" style="display:none">
    <input type="file" id="lt-file-gal" accept="image/*" style="display:none">
    <div id="lt-work" style="display:none">
      <canvas id="lt-photo"></canvas>
      <div style="font-size:.76rem;color:var(--gray);text-align:center;margin-top:4px">Zielone = rozpoznany kształt. Źle zaznaczone? <b>Stuknij w literę.</b></div>
      <div class="lt-row"><label style="cursor:default">Czułość</label><input type="range" id="lt-sens" min="0.4" max="2" step="0.05" value="1"><button class="btn btn-gray btn-sm" id="lt-auto">Auto</button></div>
      <div class="lt-row">
        <label><input type="checkbox" id="lt-any"> leży dowolnie (obrót)</label>
        <label><input type="checkbox" id="lt-mirror"> zdjęcie od tyłu</label>
        <label style="cursor:default">wys. litery <input type="number" class="lt-num" id="lt-h" min="0" step="1" placeholder="cm"></label>
      </div>
      <div class="lt-row" id="lt-guess"></div>
    </div>
    <div id="lt-load" style="display:none"><i></i><span></span></div>
    <div id="lt-state"></div>
    <div id="lt-results"></div>
  </div>`;

  const $ = id => document.getElementById(id);

  function ensureModal() {
    if ($('letterModal')) return;
    const st = document.createElement('style'); st.textContent = CSS; document.head.appendChild(st);
    const m = document.createElement('div');
    m.className = 'modal-overlay'; m.id = 'letterModal'; m.style.display = 'none'; m.innerHTML = HTML;
    document.body.appendChild(m);
    $('lt-close').onclick = closeLetter;
    $('lt-cam').onclick = () => $('lt-file-cam').click();
    $('lt-gal').onclick = () => $('lt-file-gal').click();
    ['lt-file-cam', 'lt-file-gal'].forEach(id => $(id).onchange = e => { const f = e.target.files[0]; e.target.value = ''; if (f) useFile(f); });
    $('lt-sens').oninput = e => { L.sens = parseFloat(e.target.value); later(recut, 250); };
    $('lt-auto').onclick = () => { L.tap = null; L.sens = 1; $('lt-sens').value = 1; recut(); };
    $('lt-any').onchange = e => { L.any = e.target.checked; search(); };
    $('lt-mirror').onchange = e => { L.mirror = e.target.checked; search(); };
    $('lt-h').oninput = e => { L.height = e.target.value; later(search, 500); };
    $('lt-photo').onclick = e => {
      const c = e.currentTarget, b = c.getBoundingClientRect(), k = Math.min(b.width / c.width, b.height / c.height);
      const x = Math.round((e.clientX - b.left - (b.width - c.width * k) / 2) / k), y = Math.round((e.clientY - b.top - (b.height - c.height * k) / 2) / k);
      if (x < 0 || y < 0 || x >= c.width || y >= c.height) return;
      L.tap = [x, y]; recut();
    };
    document.addEventListener('paste', e => {
      if (m.style.display === 'none') return;
      const it = [...(e.clipboardData ? e.clipboardData.items : [])].find(i => i.type.startsWith('image/'));
      if (it) { e.preventDefault(); useFile(it.getAsFile()); }
    });
  }

  let timer = null;
  const later = (fn, ms) => { clearTimeout(timer); timer = setTimeout(fn, ms); };

  function openLetter() {
    ensureModal();
    $('letterModal').style.display = 'flex';
    // baza kształtów przygotowuje się w tle, zanim padnie zdjęcie
    prepare();
  }
  function closeLetter() { $('letterModal').style.display = 'none'; L.run++; }

  let preparing = null;
  function prepare() {
    if (preparing) return preparing;
    L.indexing = true;
    const t0 = Date.now();
    preparing = buildIndex((n, all) => {
      const box = $('lt-load'); if (!box || all <= 3) return;
      const left = all - n, sec = n >= 4 ? Math.round((Date.now() - t0) / n * left / 1000) : 0;
      box.style.display = left > 0 ? 'block' : 'none';
      if (left > 0 && !L.photo && $('lt-state')) $('lt-state').textContent = '';      // bez starego „Gotowe” pod paskiem
      box.querySelector('i').style.width = (n / all * 100).toFixed(1) + '%';
      box.querySelector('span').textContent = left > 0
        ? `Wczytuję bibliotekę kształtów · zostało ${left} z ${all} zdjęć${sec > 0 ? ` · ok. ${sec < 60 ? sec + ' s' : Math.ceil(sec / 60) + ' min'}` : ''}`
        : 'Biblioteka kształtów gotowa';
    }).then(failed => {
      L.indexing = false; preparing = null;
      if ($('lt-load')) $('lt-load').style.display = 'none';
      if (!L.photo && $('lt-state')) $('lt-state').textContent = records.length
        ? `Gotowe — ${L.index.size} zdjęć do porównania.` + (failed ? ` (${failed} nie wczytano)` : '')
        : 'Brak eksponatów do porównania.';
    });
    return preparing;
  }

  async function useFile(file) {
    const url = URL.createObjectURL(file);
    try {
      L.photo = scaled(await loadImg(url), Q_W);
      L.tap = null; L.sens = 1; L.must = ''; $('lt-sens').value = 1;
      $('lt-work').style.display = 'block';
      $('lt-results').innerHTML = '';
      recut();
      $('letterModal').querySelector('.modal').scrollTop = 0;
    } catch (e) { showToast('Nie udało się otworzyć zdjęcia', 'error'); }
    finally { URL.revokeObjectURL(url); }
  }

  function drawPhoto() {
    const c = $('lt-photo'), p = L.photo, w = p.width, h = p.height;
    c.width = w; c.height = h;
    const g = c.getContext('2d');
    g.drawImage(p, 0, 0);
    if (!L.mask) return;
    g.fillStyle = 'rgba(0,0,0,.45)'; g.fillRect(0, 0, w, h);
    const o = mkCanvas(w, h), og = ctx2d(o), im = og.createImageData(w, h), m = L.mask;
    for (let i = 0; i < w * h; i++) if (m[i]) {
      const x = i % w, y = (i / w) | 0;
      const rim = x < 2 || y < 2 || x >= w - 2 || y >= h - 2 || !m[i - 2] || !m[i + 2] || !m[i - 2 * w] || !m[i + 2 * w];
      im.data.set(rim ? [46, 255, 120, 255] : [46, 230, 107, 120], i * 4);
    }
    og.putImageData(im, 0, 0);
    g.shadowColor = '#2ee66b'; g.shadowBlur = 16;
    g.drawImage(o, 0, 0);
  }

  function recut() {
    if (!L.photo) return;
    L.mask = segment(L.photo, L.tap, L.sens);
    L.must = '';
    drawPhoto();
    search();
  }

  async function search() {
    if (!L.photo) return;
    const run = ++L.run;
    if (!L.mask) {
      $('lt-state').textContent = 'Nie widzę litery — stuknij w nią na zdjęciu albo zmień czułość.';
      $('lt-results').innerHTML = ''; $('lt-guess').innerHTML = '';
      return;
    }
    $('lt-state').textContent = 'Porównuję kształty…';
    await prepare();
    await sleep(30);
    if (run !== L.run) return;
    const vars = variants(L.mask, L.photo.width, L.photo.height, L.any, L.mirror);
    L.guess = guessChar(vars);
    L.results = match(vars);
    drawGuess();
    drawResults(run);
  }

  function drawGuess() {
    const el = $('lt-guess');
    if (!L.guess.length && !L.must) { el.innerHTML = ''; return; }
    const chips = L.guess.map(g => g.ch);
    if (L.must && !chips.includes(L.must)) chips.push(L.must);
    el.innerHTML = '<span style="font-size:.8rem;color:var(--gray)">Wygląda na:</span>' +
      chips.map(ch => `<button class="lt-chip${L.must === ch ? ' on' : ''}" data-ch="${escAttr(ch)}">${escAttr(ch)}</button>`).join('') +
      `<span style="font-size:.72rem;color:var(--gray)">${L.must ? 'tylko firmy z „' + escAttr(L.must) + '” w nazwie' : 'stuknij znak, by zawęzić do firm z nim w nazwie'}</span>`;
    el.querySelectorAll('.lt-chip').forEach(b => b.onclick = () => { L.must = L.must === b.dataset.ch ? '' : b.dataset.ch; search(); });
  }

  const label = s => s >= 0.84 ? 'bardzo podobny' : s >= 0.76 ? 'podobny' : 'możliwy';

  function drawResults(run) {
    const box = $('lt-results');
    box.innerHTML = '';
    $('lt-state').textContent = L.results.length
      ? 'Ta litera może należeć do:'
      : 'Nic podobnego nie znalazłem. Popraw zaznaczenie albo włącz „leży dowolnie”.';
    L.results.forEach((m, i) => {
      const b = document.createElement('button');
      b.className = 'lt-card'; b.type = 'button';
      const title = m.rec ? recordTitleOf(m.rec) : m.cat;
      const st = m.rec && statusDef(m.rec.status);
      const sub = m.rec ? [st ? st.icon + ' ' + st.label : '', m.rec.width && m.rec.height ? `${m.rec.width} × ${m.rec.height} ${m.rec.dimUnit || 'cm'}` : '', m.rec.catalog || ''].filter(Boolean).join(' · ') : 'katalog';
      const pct = Math.round(m.score * 100);
      b.innerHTML = `<canvas width="300" height="200"></canvas><div style="flex:1;min-width:0"><b>${i + 1}. ${escAttr(String(title))}</b><span>${escAttr(sub)}</span><span>${label(m.score)} — ${pct}%</span><div class="lt-bar"><i style="width:${pct}%"></i></div></div>`;
      b.onclick = () => {
        closeLetter();
        if (m.rec) showDetail(m.rec.id); else openCatalog(m.cat);
      };
      box.appendChild(b);
      if (m.more.length) {
        const row = document.createElement('div');
        row.className = 'lt-more';
        row.innerHTML = 'też pasują:';
        m.more.forEach(x => {
          const c = document.createElement('button');
          c.type = 'button'; c.textContent = '#' + (x.rec.number || '?'); c.title = recordTitleOf(x.rec) + ' — ' + Math.round(x.score * 100) + '%';
          c.onclick = () => { closeLetter(); showDetail(x.rec.id); };
          row.appendChild(c);
        });
        box.appendChild(row);
      }
      loadImg(smallUrl(m.url, REF_W)).then(im => {
        if (run !== L.run) return;
        const c = b.querySelector('canvas'), g = c.getContext('2d');
        const k = Math.min(c.width / im.width, c.height / im.height), w = im.width * k, h = im.height * k, x = (c.width - w) / 2, y = (c.height - h) / 2;
        g.fillStyle = '#fff'; g.fillRect(x, y, w, h); g.drawImage(im, x, y, w, h);
        g.strokeStyle = '#00e05a'; g.lineWidth = 4; g.shadowColor = '#00e05a'; g.shadowBlur = 10;
        g.strokeRect(x + m.box[0] * w - 3, y + m.box[1] * h - 3, m.box[2] * w + 6, m.box[3] * h + 6);
      }).catch(() => {});
    });
  }

  window.openLetterScan = openLetter;
  window.AXLetters = { L, extractShapes, segment, describe, similarity, variants, guessChar, match, buildIndex, useFile, scaled, loadImg, smallUrl };
})();
