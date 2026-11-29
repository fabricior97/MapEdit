/* Valk Map Editor - editor de mapas por pixel do Valkémon.
 * - desenha o mapa pixel a pixel (lápis, borracha, balde, conta-gotas)
 * - importa um PNG, recorta um pedaço e carimba no mapa
 * - define colisão (bloqueado/livre), mato (zonas com lista de Valkémon), entradas (portas) e ponto inicial
 * - aumenta/diminui o mapa
 * - exporta map_<nome>.js + <nome>.png + <nome>.json para a pasta Download/ValkMapEditor
 * Tudo roda offline dentro do WebView.
 */
(function () {
  'use strict';

  var DPR = Math.min(window.devicePixelRatio || 1, 2);
  var AUTO = 'valk_mapeditor_autosave';
  function $(id) { return document.getElementById(id); }
  function clamp(v, a, b) { return v < a ? a : v > b ? b : v; }
  function esc(s) { return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]; }); }
  function clone(o) { return JSON.parse(JSON.stringify(o)); }
  function slug(s) {
    s = String(s || '');
    if (s.normalize) s = s.normalize('NFD').replace(/[\u0300-\u036f]/g, '');
    s = s.toLowerCase().replace(/[^a-z0-9_]+/g, '_').replace(/^_+|_+$/g, '');
    return s || 'mapa';
  }
  function hexRgb(h) { var n = parseInt(h.slice(1), 16); return [(n >> 16) & 255, (n >> 8) & 255, n & 255]; }
  function rgbHex(r, g, b) { return '#' + ((1 << 24) | (r << 16) | (g << 8) | b).toString(16).slice(1); }
  function mkCanvas(w, h) { var c = document.createElement('canvas'); c.width = w; c.height = h; return c; }
  function copyCanvas(src) { var c = mkCanvas(src.width, src.height); c.getContext('2d').drawImage(src, 0, 0); return c; }
  var toastTimer = 0;
  function toast(msg, ms) {
    var t = $('toast'); t.textContent = msg; t.classList.remove('hidden');
    clearTimeout(toastTimer); toastTimer = setTimeout(function () { t.classList.add('hidden'); }, ms || 2200);
  }

  /* ================= estado ================= */
  var M = null;                         /* mapa atual */
  var tool = 'pencil', color = '#c98b4a', recent = ['#3b8f2c', '#c98b4a', '#8d8d99', '#2f86e8', '#e8d9a0', '#2a6b22'];
  var brush = 1, tol = 0, zoneSel = 0;
  var O = { gridT: true, gridP: false, blk: true, gr: true, warp: true };
  var stamp = { clip: null, c: null, scale: 1, smooth: true, snap: true, replace: false };
  var ghost = null;
  var ZCOL = ['#2ecc71', '#f1c40f', '#e67e22', '#9b59b6', '#1abc9c', '#e84393', '#00b8d9', '#d35400'];
  var undoS = [], redoS = [];

  function newMap(name, mw, mh, T, bg) {
    var W = mw * T, H = mh * T;
    if (mw < 1 || mh < 1 || W > 8192 || H > 8192 || W * H > 16000000) { toast('Mapa grande demais para o celular (máx. 8192 px de lado).', 3500); return false; }
    var art = mkCanvas(W, H), g = art.getContext('2d');
    g.fillStyle = bg; g.fillRect(0, 0, W, H);
    M = { name: name, mw: mw, mh: mh, T: T, bg: bg, art: art, g: g, snap: copyCanvas(art),
      blk: new Uint8Array(mw * mh), gr: new Uint8Array(mw * mh), zones: [], warps: [], spawn: null };
    resetAfterLoad(); return true;
  }
  function resetAfterLoad() {
    undoS = []; redoS = []; strokeBox = null; cellCh = []; ghost = null; zoneSel = 0;
    updBtns(); renderTools(); renderSide(); fitView(VM, M.art.width, M.art.height); redraw();
  }

  /* ================= historico (desfazer / refazer) ================= */
  var strokeBox = null, cellCh = [];
  function pushH(e) { undoS.push(e); if (undoS.length > 60) undoS.shift(); redoS.length = 0; updBtns(); scheduleSave(); }
  function undo() { var e = undoS.pop(); if (!e) return; e.undo(); redoS.push(e); updBtns(); redraw(); renderSide(); scheduleSave(); }
  function redo() { var e = redoS.pop(); if (!e) return; e.redo(); undoS.push(e); updBtns(); redraw(); renderSide(); scheduleSave(); }
  function updBtns() { $('bUndo').disabled = !undoS.length; $('bRedo').disabled = !redoS.length; }

  function dirty(x, y, w, h) {
    if (!strokeBox) strokeBox = { x0: x, y0: y, x1: x + w, y1: y + h };
    else { strokeBox.x0 = Math.min(strokeBox.x0, x); strokeBox.y0 = Math.min(strokeBox.y0, y); strokeBox.x1 = Math.max(strokeBox.x1, x + w); strokeBox.y1 = Math.max(strokeBox.y1, y + h); }
  }
  function applyRegion(img, x, y) { M.g.putImageData(img, x, y); M.snap.getContext('2d').putImageData(img, x, y); }
  function commitArt() {
    if (!strokeBox || !M) { strokeBox = null; return; }
    var b = strokeBox; strokeBox = null;
    var x0 = Math.max(0, b.x0), y0 = Math.max(0, b.y0), x1 = Math.min(M.art.width, b.x1), y1 = Math.min(M.art.height, b.y1), w = x1 - x0, h = y1 - y0;
    if (w <= 0 || h <= 0) return;
    var sg = M.snap.getContext('2d'), oldI = sg.getImageData(x0, y0, w, h), newI = M.g.getImageData(x0, y0, w, h);
    sg.putImageData(newI, x0, y0);
    pushH({ undo: function () { applyRegion(oldI, x0, y0); }, redo: function () { applyRegion(newI, x0, y0); } });
  }
  function setCell(name, i, v) { var a = M[name]; if (a[i] === v) return; cellCh.push([name, i, a[i], v]); a[i] = v; }
  function commitCells() {
    if (!cellCh.length) return;
    var ch = cellCh; cellCh = [];
    pushH({
      undo: function () { for (var k = ch.length - 1; k >= 0; k--) M[ch[k][0]][ch[k][1]] = ch[k][2]; },
      redo: function () { for (var k = 0; k < ch.length; k++) M[ch[k][0]][ch[k][1]] = ch[k][3]; }
    });
  }
  function getState() {
    return { mw: M.mw, mh: M.mh, art: copyCanvas(M.art), blk: M.blk.slice(), gr: M.gr.slice(), warps: clone(M.warps), spawn: M.spawn ? clone(M.spawn) : null };
  }
  function setState(s) {
    M.mw = s.mw; M.mh = s.mh; M.art = copyCanvas(s.art); M.g = M.art.getContext('2d'); M.snap = copyCanvas(s.art);
    M.blk = s.blk.slice(); M.gr = s.gr.slice(); M.warps = clone(s.warps); M.spawn = s.spawn ? clone(s.spawn) : null;
  }
  function changeWarps(fn) {
    var old = clone(M.warps); fn(M.warps); var nw = clone(M.warps);
    pushH({ undo: function () { M.warps = clone(old); }, redo: function () { M.warps = clone(nw); } });
  }

  /* ================= pixels ================= */
  function useColor() {
    var i = recent.indexOf(color); if (i >= 0) recent.splice(i, 1);
    recent.unshift(color); if (recent.length > 12) recent.pop();
  }
  function setColor(c, render) { color = c; var ci = $('colIn'); if (ci && ci.value !== c) ci.value = c; if (render) renderSide(); }
  function bres(x0, y0, x1, y1, fn) {
    var dx = Math.abs(x1 - x0), dy = Math.abs(y1 - y0), sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1, err = dx - dy, n = 0;
    while (n++ < 100000) {
      fn(x0, y0); if (x0 === x1 && y0 === y1) break;
      var e2 = 2 * err; if (e2 > -dy) { err -= dy; x0 += sx; } if (e2 < dx) { err += dx; y0 += sy; }
    }
  }
  function plot(px, py) {
    var b = brush, x0 = px - Math.floor(b / 2), y0 = py - Math.floor(b / 2);
    if (tool === 'eraser') M.g.clearRect(x0, y0, b, b); else { M.g.fillStyle = color; M.g.fillRect(x0, y0, b, b); }
    dirty(x0, y0, b, b);
  }
  function doFill(px, py) {
    var W = M.art.width, H = M.art.height; if (px < 0 || py < 0 || px >= W || py >= H) return;
    var img = M.g.getImageData(0, 0, W, H), d = img.data, rgb = hexRgb(color), i0 = (py * W + px) * 4;
    var tr = d[i0], tg = d[i0 + 1], tb = d[i0 + 2], ta = d[i0 + 3], t = tol;
    if (t === 0 && ta === 255 && tr === rgb[0] && tg === rgb[1] && tb === rgb[2]) return;
    var vis = new Uint8Array(W * H), stack = [py * W + px], minx = px, maxx = px, miny = py, maxy = py;
    vis[stack[0]] = 1;
    function ok(i) { return Math.abs(d[i] - tr) <= t && Math.abs(d[i + 1] - tg) <= t && Math.abs(d[i + 2] - tb) <= t && Math.abs(d[i + 3] - ta) <= t; }
    while (stack.length) {
      var i = stack.pop(), x = i % W, y = (i / W) | 0, k = i * 4;
      d[k] = rgb[0]; d[k + 1] = rgb[1]; d[k + 2] = rgb[2]; d[k + 3] = 255;
      if (x < minx) minx = x; if (x > maxx) maxx = x; if (y < miny) miny = y; if (y > maxy) maxy = y;
      if (x > 0 && !vis[i - 1] && ok(k - 4)) { vis[i - 1] = 1; stack.push(i - 1); }
      if (x < W - 1 && !vis[i + 1] && ok(k + 4)) { vis[i + 1] = 1; stack.push(i + 1); }
      if (y > 0 && !vis[i - W] && ok(k - W * 4)) { vis[i - W] = 1; stack.push(i - W); }
      if (y < H - 1 && !vis[i + W] && ok(k + W * 4)) { vis[i + W] = 1; stack.push(i + W); }
    }
    M.g.putImageData(img, 0, 0); dirty(minx, miny, maxx - minx + 1, maxy - miny + 1);
  }
  function pickColor(px, py) {
    if (px < 0 || py < 0 || px >= M.art.width || py >= M.art.height) return;
    var p = M.g.getImageData(px, py, 1, 1).data;
    if (p[3] === 0) { toast('Esse pixel é transparente.'); return; }
    setColor(rgbHex(p[0], p[1], p[2]), true);
  }

  /* ---- carimbo ---- */
  function buildStamp() {
    if (!stamp.clip) { stamp.c = null; return; }
    var s = stamp.scale, w = Math.max(1, Math.round(stamp.clip.width * s)), h = Math.max(1, Math.round(stamp.clip.height * s));
    var c = mkCanvas(w, h), g = c.getContext('2d');
    g.imageSmoothingEnabled = !!(stamp.smooth && s < 1); try { g.imageSmoothingQuality = 'high'; } catch (_) {}
    g.drawImage(stamp.clip, 0, 0, w, h); stamp.c = c;
  }
  function stampPos(p) {
    var w = stamp.c.width, h = stamp.c.height, T = M.T;
    if (stamp.snap) return { x: Math.round((p.x - w / 2) / T) * T, y: Math.round((p.y - h / 2) / T) * T };
    return { x: Math.round(p.x - w / 2), y: Math.round(p.y - h / 2) };
  }
  function placeStamp() {
    if (!ghost || !stamp.c) { ghost = null; return; }
    var w = stamp.c.width, h = stamp.c.height;
    if (stamp.replace) M.g.clearRect(ghost.x, ghost.y, w, h);
    M.g.drawImage(stamp.c, ghost.x, ghost.y); dirty(ghost.x, ghost.y, w, h); commitArt(); ghost = null;
  }

  /* ---- tiles (colisao / mato / inicio) ---- */
  function tileAt(p) {
    var tx = Math.floor(p.x / M.T), ty = Math.floor(p.y / M.T);
    return (tx < 0 || ty < 0 || tx >= M.mw || ty >= M.mh) ? null : { x: tx, y: ty };
  }
  function paintTile(t) {
    var i = t.y * M.mw + t.x;
    if (tool === 'block') setCell('blk', i, 1); else if (tool === 'free') setCell('blk', i, 0); else if (tool === 'grass') setCell('gr', i, zoneSel);
  }
  function setSpawn(t) {
    var old = M.spawn ? clone(M.spawn) : null, nw = { x: t.x, y: t.y };
    M.spawn = nw; pushH({ undo: function () { M.spawn = old ? clone(old) : null; }, redo: function () { M.spawn = clone(nw); } });
  }

  /* ================= vista (zoom / mover) ================= */
  function makeView(cv) { return { cv: cv, ctx: cv.getContext('2d'), s: 1, ox: 0, oy: 0, w: 0, h: 0 }; }
  function sizeView(v) {
    var r = v.cv.getBoundingClientRect(); v.w = r.width; v.h = r.height;
    var W = Math.max(1, Math.round(r.width * DPR)), H = Math.max(1, Math.round(r.height * DPR));
    if (v.cv.width !== W || v.cv.height !== H) { v.cv.width = W; v.cv.height = H; }
  }
  function fitView(v, iw, ih) {
    sizeView(v); var s = Math.min(v.w / iw, v.h / ih) * 0.95; if (!(s > 0)) s = 1;
    v.s = s; v.ox = (v.w - iw * s) / 2; v.oy = (v.h - ih * s) / 2;
  }
  function zoomAt(v, cx, cy, k) { var ns = clamp(v.s * k, 0.03, 80); k = ns / v.s; v.ox = cx - (cx - v.ox) * k; v.oy = cy - (cy - v.oy) * k; v.s = ns; }
  function toImg(v, cx, cy) { return { x: (cx - v.ox) / v.s, y: (cy - v.oy) / v.s }; }

  /* gestos: 1 dedo = ferramenta (ou mover), 2 dedos = zoom + mover */
  function gestures(v, h) {
    var cv = v.cv, ptrs = {}, n = 0, active = null, last = null, pd = 0, pc = null;
    function pos(e) { var r = cv.getBoundingClientRect(); return { cx: e.clientX - r.left, cy: e.clientY - r.top }; }
    function keys() { return Object.keys(ptrs); }
    function dist(a, b) { return Math.sqrt((a.cx - b.cx) * (a.cx - b.cx) + (a.cy - b.cy) * (a.cy - b.cy)) || 1; }
    function mid(a, b) { return { cx: (a.cx + b.cx) / 2, cy: (a.cy + b.cy) / 2 }; }
    cv.addEventListener('pointerdown', function (e) {
      e.preventDefault(); try { cv.setPointerCapture(e.pointerId); } catch (_) {}
      var p = pos(e); ptrs[e.pointerId] = p; n = keys().length;
      if (n === 1) {
        if (h.pan && h.pan()) { active = 'pan'; last = p; }
        else { active = 'tool'; h.down(toImg(v, p.cx, p.cy), p); }
      } else if (n === 2) {
        if (active === 'tool' && h.cancel) h.cancel();
        active = null; var k = keys(); pd = dist(ptrs[k[0]], ptrs[k[1]]); pc = mid(ptrs[k[0]], ptrs[k[1]]);
      }
    });
    cv.addEventListener('pointermove', function (e) {
      if (!ptrs[e.pointerId]) return;
      var p = pos(e); ptrs[e.pointerId] = p;
      if (n >= 2) {
        var k = keys(), a = ptrs[k[0]], b = ptrs[k[1]], nd = dist(a, b), nc = mid(a, b);
        zoomAt(v, nc.cx, nc.cy, nd / pd); v.ox += nc.cx - pc.cx; v.oy += nc.cy - pc.cy; pd = nd; pc = nc; h.view();
      } else if (active === 'pan') {
        v.ox += p.cx - last.cx; v.oy += p.cy - last.cy; last = p; h.view();
      } else if (active === 'tool') h.move(toImg(v, p.cx, p.cy), p);
    });
    function end(e) {
      var p = ptrs[e.pointerId]; if (!p) return;
      delete ptrs[e.pointerId]; n = keys().length;
      if (n === 0) { if (active === 'tool') h.up(toImg(v, p.cx, p.cy), p); active = null; }
    }
    cv.addEventListener('pointerup', end); cv.addEventListener('pointercancel', end);
    cv.addEventListener('wheel', function (e) {
      e.preventDefault(); var r = cv.getBoundingClientRect();
      zoomAt(v, e.clientX - r.left, e.clientY - r.top, e.deltaY < 0 ? 1.15 : 1 / 1.15); h.view();
    }, { passive: false });
  }

  /* ================= desenho do mapa ================= */
  var VM = makeView($('cv')), raf = 0, lastP = null;
  var checker = (function () {
    var c = mkCanvas(16, 16), g = c.getContext('2d'); g.fillStyle = '#232838'; g.fillRect(0, 0, 16, 16);
    g.fillStyle = '#2b3145'; g.fillRect(0, 0, 8, 8); g.fillRect(8, 8, 8, 8); return c;
  })();
  function redraw() { if (!raf) raf = requestAnimationFrame(drawMain); }
  function drawMain() {
    raf = 0; var v = VM; sizeView(v); var c = v.ctx;
    c.setTransform(1, 0, 0, 1, 0, 0); c.fillStyle = '#0b0d14'; c.fillRect(0, 0, v.cv.width, v.cv.height);
    if (!M) return;
    c.setTransform(DPR, 0, 0, DPR, 0, 0); c.save(); c.translate(v.ox, v.oy); c.scale(v.s, v.s);
    var W = M.art.width, H = M.art.height, T = M.T, s = v.s, x, y, i;
    c.fillStyle = c.createPattern(checker, 'repeat'); c.fillRect(0, 0, W, H);
    c.imageSmoothingEnabled = false; c.drawImage(M.art, 0, 0);
    var x0 = Math.max(0, Math.floor(-v.ox / s / T)), y0 = Math.max(0, Math.floor(-v.oy / s / T));
    var x1 = Math.min(M.mw, Math.ceil((v.w - v.ox) / s / T)), y1 = Math.min(M.mh, Math.ceil((v.h - v.oy) / s / T));
    if (O.gr) {
      var zc = {}; M.zones.forEach(function (z) { zc[z.id] = z.color; });
      for (y = y0; y < y1; y++) for (x = x0; x < x1; x++) {
        var gi = M.gr[y * M.mw + x]; if (!gi) continue;
        c.globalAlpha = 0.42; c.fillStyle = zc[gi] || '#2ecc71'; c.fillRect(x * T, y * T, T, T);
      }
      c.globalAlpha = 1;
    }
    if (O.blk) {
      c.fillStyle = 'rgba(255,60,60,.4)';
      for (y = y0; y < y1; y++) for (x = x0; x < x1; x++) if (M.blk[y * M.mw + x]) c.fillRect(x * T, y * T, T, T);
    }
    if (O.gridP && s >= 8) {
      var px0 = Math.max(0, Math.floor(-v.ox / s)), py0 = Math.max(0, Math.floor(-v.oy / s)), px1 = Math.min(W, Math.ceil((v.w - v.ox) / s)), py1 = Math.min(H, Math.ceil((v.h - v.oy) / s));
      c.beginPath(); for (x = px0; x <= px1; x++) { c.moveTo(x, py0); c.lineTo(x, py1); } for (y = py0; y <= py1; y++) { c.moveTo(px0, y); c.lineTo(px1, y); }
      c.lineWidth = 1 / s; c.strokeStyle = 'rgba(255,255,255,.14)'; c.stroke();
    }
    if (O.gridT && s * T >= 5) {
      c.beginPath(); for (x = x0; x <= x1; x++) { c.moveTo(x * T, y0 * T); c.lineTo(x * T, y1 * T); } for (y = y0; y <= y1; y++) { c.moveTo(x0 * T, y * T); c.lineTo(x1 * T, y * T); }
      c.lineWidth = 1 / s; c.strokeStyle = 'rgba(255,255,255,.3)'; c.stroke();
    }
    c.lineWidth = 2 / s; c.strokeStyle = '#4aa3ff'; c.strokeRect(0, 0, W, H);
    c.font = 'bold ' + Math.max(5, T * 0.55) + 'px sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle';
    if (O.warp) M.warps.forEach(function (w, k) {
      c.fillStyle = 'rgba(60,150,255,.6)'; c.fillRect(w.x * T, w.y * T, T, T);
      c.lineWidth = 1.5 / s; c.strokeStyle = '#bfe0ff'; c.strokeRect(w.x * T + 0.5 / s, w.y * T + 0.5 / s, T - 1 / s, T - 1 / s);
      c.fillStyle = '#fff'; c.fillText(String(k + 1), w.x * T + T / 2, w.y * T + T / 2);
    });
    if (M.spawn) {
      c.fillStyle = 'rgba(40,220,110,.75)'; c.beginPath(); c.arc(M.spawn.x * T + T / 2, M.spawn.y * T + T / 2, T * 0.42, 0, 6.2832); c.fill();
      c.fillStyle = '#04210f'; c.fillText('I', M.spawn.x * T + T / 2, M.spawn.y * T + T / 2);
    }
    if (tool === 'stamp' && ghost && stamp.c) {
      c.globalAlpha = 0.75; c.drawImage(stamp.c, ghost.x, ghost.y); c.globalAlpha = 1;
      c.lineWidth = 1.5 / s; c.strokeStyle = '#ffd34a'; c.strokeRect(ghost.x, ghost.y, stamp.c.width, stamp.c.height);
    }
    c.restore();
    var info = M.name + '  |  ' + M.mw + ' x ' + M.mh + ' tiles (' + M.T + ' px)  |  ' + M.art.width + ' x ' + M.art.height + ' px  |  zoom ' + Math.round(v.s * 100) + '%';
    if (lastP) info += '  |  px ' + Math.floor(lastP.x) + ',' + Math.floor(lastP.y) + '  tile ' + Math.floor(lastP.x / M.T) + ',' + Math.floor(lastP.y / M.T);
    $('status').textContent = info;
  }

  /* ---- toque no mapa ---- */
  var drag = { last: null, start: null, moved: 0 };
  function dragMoved(s) { if (drag.start) drag.moved = Math.max(drag.moved, Math.abs(s.cx - drag.start.cx) + Math.abs(s.cy - drag.start.cy)); }
  var HMain = {
    pan: function () { return tool === 'hand' || !M; },
    view: redraw,
    down: function (p, s) {
      drag.start = s; drag.moved = 0; lastP = p; if (!M) return;
      var px = Math.floor(p.x), py = Math.floor(p.y), t;
      switch (tool) {
        case 'pencil': case 'eraser': if (tool === 'pencil') useColor(); drag.last = { x: px, y: py }; plot(px, py); break;
        case 'fill': useColor(); doFill(px, py); commitArt(); break;
        case 'pick': pickColor(px, py); break;
        case 'stamp': if (stamp.c) ghost = stampPos(p); else toast('Use "Importar PNG" para cortar um pedaço primeiro.'); break;
        case 'block': case 'free': case 'grass': t = tileAt(p); if (t) { paintTile(t); drag.last = t; } else drag.last = null; break;
        case 'spawn': t = tileAt(p); if (t) setSpawn(t); break;
      }
      redraw();
    },
    move: function (p, s) {
      lastP = p; if (!M) return; dragMoved(s);
      var px = Math.floor(p.x), py = Math.floor(p.y), t;
      switch (tool) {
        case 'pencil': case 'eraser': if (drag.last) bres(drag.last.x, drag.last.y, px, py, plot); drag.last = { x: px, y: py }; break;
        case 'pick': pickColor(px, py); break;
        case 'stamp': if (stamp.c) ghost = stampPos(p); break;
        case 'block': case 'free': case 'grass':
          t = tileAt(p); if (t) { if (drag.last) bres(drag.last.x, drag.last.y, t.x, t.y, function (x, y) { if (x >= 0 && y >= 0 && x < M.mw && y < M.mh) paintTile({ x: x, y: y }); }); else paintTile(t); drag.last = t; }
          break;
      }
      redraw();
    },
    up: function (p, s) {
      if (!M) return; dragMoved(s);
      switch (tool) {
        case 'pencil': case 'eraser': commitArt(); break;
        case 'stamp': placeStamp(); break;
        case 'block': case 'free': case 'grass': commitCells(); break;
        case 'warp': if (drag.moved < 10) { var t = tileAt(p); if (t) warpModal(t); } break;
      }
      redraw();
    },
    cancel: function () { commitArt(); commitCells(); ghost = null; redraw(); }
  };
  gestures(VM, HMain);

  /* ================= ferramentas e painel lateral ================= */
  var TOOLS = [
    ['pencil', '✏️', 'Lápis'], ['eraser', '🧽', 'Borracha'], ['fill', '🪣', 'Balde'], ['pick', '💧', 'Pegar cor'], ['stamp', '🖼️', 'Carimbo'], ['hand', '✋', 'Mover'],
    null,
    ['block', '⛔', 'Bloquear'], ['free', '✅', 'Liberar'], ['grass', '🌿', 'Mato'], ['warp', '🚪', 'Entrada'], ['spawn', '📍', 'Início']
  ];
  function renderTools() {
    var h = '';
    TOOLS.forEach(function (t) {
      if (!t) { h += '<div class="hr"></div>'; return; }
      h += '<button class="btn' + (tool === t[0] ? ' on' : '') + '" data-tool="' + t[0] + '"><b>' + t[1] + '</b>' + t[2] + '</button>';
    });
    $('tools').innerHTML = h;
  }
  function setTool(t) {
    tool = t; ghost = null;
    if (t === 'block' || t === 'free') O.blk = true;
    if (t === 'grass') O.gr = true;
    if (t === 'warp' || t === 'spawn') O.warp = true;
    renderTools(); renderSide(); redraw();
  }
  function palHTML() { return '<div class="pal">' + recent.map(function (c) { return '<i data-act="pal" data-c="' + c + '" style="background:' + c + '"></i>'; }).join('') + '</div>'; }
  function renderSide() {
    var h = '';
    if (tool === 'pencil' || tool === 'eraser' || tool === 'fill' || tool === 'pick') {
      h += '<div class="sec"><span class="lbl">Cor</span><input type="color" id="colIn" value="' + color + '">' + palHTML() + '</div>';
      if (tool === 'pencil' || tool === 'eraser') h += '<span class="lbl">Tamanho do pincel: <b id="brV">' + brush + '</b> px</span><input type="range" id="brIn" min="1" max="12" value="' + brush + '">';
      if (tool === 'fill') h += '<span class="lbl">Tolerância: <b id="tolV">' + tol + '</b></span><input type="range" id="tolIn" min="0" max="80" value="' + tol + '"><div class="hint">Balde pinta a área da mesma cor. Use tolerância para imagens com degradê.</div>';
      if (tool === 'pick') h += '<div class="hint">Toque (ou arraste) sobre o mapa para pegar a cor do pixel.</div>';
    } else if (tool === 'stamp') {
      h += '<div class="hint">' + (stamp.clip ? 'Recorte: ' + stamp.clip.width + ' x ' + stamp.clip.height + ' px. Encoste o dedo no mapa, arraste até o lugar e solte para colar.' : 'Nenhum recorte ainda.') + '</div>';
      h += '<button class="btn" style="width:100%" data-act="crop">Importar PNG / cortar</button>';
      h += '<span class="lbl">Escala do recorte</span><input type="number" id="scIn" step="0.05" min="0.02" max="16" value="' + stamp.scale + '">';
      h += '<div class="row"><button class="btn" data-act="sc" data-v="0.125">1/8</button><button class="btn" data-act="sc" data-v="0.25">1/4</button><button class="btn" data-act="sc" data-v="0.5">1/2</button></div>';
      h += '<div class="row"><button class="btn" data-act="sc" data-v="1">x1</button><button class="btn" data-act="sc" data-v="2">x2</button><button class="btn" data-act="sc" data-v="4">x4</button></div>';
      h += '<div class="chk"><input type="checkbox" id="stSnap"' + (stamp.snap ? ' checked' : '') + '><span>Encaixar na grade do tile</span></div>';
      h += '<div class="chk"><input type="checkbox" id="stRepl"' + (stamp.replace ? ' checked' : '') + '><span>Apagar o que está embaixo</span></div>';
      h += '<div class="chk"><input type="checkbox" id="stSm"' + (stamp.smooth ? ' checked' : '') + '><span>Suavizar ao diminuir</span></div>';
    } else if (tool === 'block') {
      h += '<div class="hint">Pinte de <b style="color:#ff7d7d">vermelho</b> onde o jogador NÃO pode andar (paredes, árvores, água). Arraste para pintar vários tiles.</div>';
    } else if (tool === 'free') {
      h += '<div class="hint">Apaga o bloqueio: o tile volta a ser andável.</div>';
    } else if (tool === 'grass') {
      h += '<div class="hint">Escolha uma zona de mato e pinte os tiles. Cada zona tem sua lista de Valkémon.</div>';
      h += '<div class="item' + (zoneSel === 0 ? ' on' : '') + '" data-act="zsel" data-id="0"><span class="dot" style="background:#555"></span><span class="nm">Sem mato (apagar)</span></div>';
      M && M.zones.forEach(function (z) {
        h += '<div class="item' + (zoneSel === z.id ? ' on' : '') + '" data-act="zsel" data-id="' + z.id + '"><span class="dot" style="background:' + esc(z.color) + '"></span><span class="nm">' + esc(z.name) + ' (' + z.encounters.length + ')</span><button class="btn ed" data-act="zedit" data-id="' + z.id + '">Editar</button></div>';
      });
      h += '<button class="btn ok" style="width:100%" data-act="zadd">+ Nova zona de mato</button>';
    } else if (tool === 'warp') {
      h += '<div class="hint">Toque num tile para criar uma <b style="color:#8fc6ff">entrada</b> (porta, escada, saída do mapa). Toque numa entrada existente para editar ou apagar.</div>';
      M && M.warps.forEach(function (w, i) {
        h += '<div class="item" data-act="wedit" data-i="' + i + '"><span class="dot" style="background:#4aa3ff"></span><span class="nm">' + (i + 1) + ': (' + w.x + ',' + w.y + ') &rarr; ' + esc(w.to) + '</span></div>';
      });
    } else if (tool === 'spawn') {
      h += '<div class="hint">Toque num tile para marcar onde o jogador aparece neste mapa.</div>';
      if (M && M.spawn) h += '<div class="hint">Atual: tile ' + M.spawn.x + ', ' + M.spawn.y + '</div>';
    } else if (tool === 'hand') {
      h += '<div class="hint">Arraste com 1 dedo para mover o mapa. Em qualquer ferramenta, 2 dedos fazem zoom e movem.</div>';
    }
    h += '<div class="sec" style="margin-top:12px;border-top:1px solid var(--bd);padding-top:6px"><span class="lbl">Mostrar</span>' +
      chk('oGT', 'Grade dos tiles', O.gridT) + chk('oGP', 'Grade dos pixels (zoom alto)', O.gridP) + chk('oBl', 'Bloqueios', O.blk) + chk('oGr', 'Mato', O.gr) + chk('oWp', 'Entradas e início', O.warp) + '</div>';
    $('side').innerHTML = h;
  }
  function chk(id, label, on) { return '<div class="chk"><input type="checkbox" id="' + id + '"' + (on ? ' checked' : '') + '><span>' + label + '</span></div>'; }

  $('tools').addEventListener('click', function (e) { var b = e.target.closest('[data-tool]'); if (b) setTool(b.getAttribute('data-tool')); });
  $('side').addEventListener('click', function (e) {
    var t = e.target.closest('[data-act]'); if (!t || !M) return;
    var a = t.getAttribute('data-act');
    if (a === 'pal') setColor(t.getAttribute('data-c'), true);
    else if (a === 'crop') openCrop();
    else if (a === 'sc') { stamp.scale = +t.getAttribute('data-v'); buildStamp(); renderSide(); }
    else if (a === 'zsel') { zoneSel = +t.getAttribute('data-id'); renderSide(); }
    else if (a === 'zedit') zoneModal(+t.getAttribute('data-id'));
    else if (a === 'zadd') zoneModal(0);
    else if (a === 'wedit') { var w = M.warps[+t.getAttribute('data-i')]; if (w) warpModal({ x: w.x, y: w.y }); }
  });
  $('side').addEventListener('input', function (e) {
    var id = e.target.id;
    if (id === 'colIn') color = e.target.value;
    else if (id === 'brIn') { brush = +e.target.value; $('brV').textContent = brush; }
    else if (id === 'tolIn') { tol = +e.target.value; $('tolV').textContent = tol; }
  });
  $('side').addEventListener('change', function (e) {
    var id = e.target.id, on = e.target.checked;
    if (id === 'scIn') { var v = parseFloat(e.target.value); if (v > 0) { stamp.scale = clamp(v, 0.02, 16); buildStamp(); } renderSide(); }
    else if (id === 'stSnap') stamp.snap = on;
    else if (id === 'stRepl') stamp.replace = on;
    else if (id === 'stSm') { stamp.smooth = on; buildStamp(); }
    else if (id === 'oGT') O.gridT = on;
    else if (id === 'oGP') O.gridP = on;
    else if (id === 'oBl') O.blk = on;
    else if (id === 'oGr') O.gr = on;
    else if (id === 'oWp') O.warp = on;
    redraw();
  });
  document.querySelector('#zoom').addEventListener('click', function (e) {
    var b = e.target.closest('[data-zoom]'); if (!b || !M) return; var z = b.getAttribute('data-zoom');
    if (z === 'fit') fitView(VM, M.art.width, M.art.height); else zoomAt(VM, VM.w / 2, VM.h / 2, z === 'in' ? 1.3 : 1 / 1.3);
    redraw();
  });

  /* ================= janelas (modais) ================= */
  var modalOpen = false;
  function showModal(title, body, btns) {
    $('mTitle').textContent = title; $('mBody').innerHTML = body;
    var bx = $('mBtns'); bx.innerHTML = '';
    btns.forEach(function (x) {
      var e = document.createElement('button'); e.className = 'btn ' + (x.cls || ''); e.textContent = x.t;
      e.onclick = function () { var r = x.fn ? x.fn() : undefined; if (r !== false && x.close !== false) closeModal(); };
      bx.appendChild(e);
    });
    $('modal').classList.remove('hidden'); modalOpen = true;
  }
  function closeModal() { $('modal').classList.add('hidden'); modalOpen = false; }
  function askConfirm(title, msg, okText, fn) {
    showModal(title, '<p>' + msg + '</p>', [{ t: 'Cancelar' }, { t: okText, cls: 'no', fn: function () { closeModal(); fn(); return false; } }]);
  }

  function modalNovo() {
    var has = false; try { has = !!localStorage.getItem(AUTO); } catch (_) {}
    var btns = [];
    if (has) btns.push({ t: 'Continuar último projeto', fn: function () { loadAuto(); } });
    if (M) btns.push({ t: 'Cancelar' });
    btns.push({
      t: 'Criar mapa', cls: 'ok', fn: function () {
        var nm = $('nName').value.trim() || 'mapa', w = parseInt($('nW').value, 10), h = parseInt($('nH').value, 10), T = parseInt($('nT').value, 10);
        if (!(w >= 1 && h >= 1 && w <= 512 && h <= 512)) { toast('Largura e altura entre 1 e 512 tiles.'); return false; }
        if (!newMap(nm, w, h, T, $('nBg').value)) return false;
      }
    });
    showModal('Novo mapa',
      '<div class="grid2"><div><span class="lbl">Nome do mapa</span><input type="text" id="nName" value="rota1"></div><div><span class="lbl">Tamanho do tile (pixels)</span><select id="nT"><option>16</option><option>32</option><option>48</option><option>64</option></select></div></div>' +
      '<div class="grid2"><div><span class="lbl">Largura (tiles)</span><input type="number" id="nW" value="24" min="1" max="512"></div><div><span class="lbl">Altura (tiles)</span><input type="number" id="nH" value="15" min="1" max="512"></div></div>' +
      '<span class="lbl">Cor de fundo</span><input type="color" id="nBg" value="#3b8f2c">' +
      '<div class="hint">A ilha do jogo hoje tem 24 x 15 tiles. Com tile de 16 px, cada tile é 16 x 16 pixels para você pintar. Dá para aumentar o mapa depois em "Tamanho do mapa".</div>', btns);
  }

  function modalTamanho() {
    if (!M) return;
    var anc = { x: 0, y: 0 };
    var g = '';
    for (var r = 0; r < 3; r++) { g += '<div>'; for (var c = 0; c < 3; c++) g += '<button data-ax="' + c + '" data-ay="' + r + '"' + (c === 0 && r === 0 ? ' class="on"' : '') + '>' + (c === 0 && r === 0 ? '■' : '') + '</button>'; g += '</div>'; }
    showModal('Tamanho do mapa',
      '<div class="hint">Agora: ' + M.mw + ' x ' + M.mh + ' tiles. Escolha o novo tamanho e de que lado o mapa cresce (ou encolhe).</div>' +
      '<div class="grid2"><div><span class="lbl">Largura (tiles)</span><input type="number" id="rW" value="' + M.mw + '" min="1" max="512"></div><div><span class="lbl">Altura (tiles)</span><input type="number" id="rH" value="' + M.mh + '" min="1" max="512"></div></div>' +
      '<span class="lbl">Âncora (o mapa atual fica neste canto)</span><div class="anchor" id="rA">' + g + '</div>' +
      '<div class="hint">A área nova é preenchida com a cor de fundo. Dá para desfazer.</div>',
      [{ t: 'Cancelar' }, {
        t: 'Aplicar', cls: 'ok', fn: function () {
          var nw = parseInt($('rW').value, 10), nh = parseInt($('rH').value, 10);
          if (!(nw >= 1 && nh >= 1 && nw <= 512 && nh <= 512)) { toast('Valores entre 1 e 512.'); return false; }
          if (!resizeMap(nw, nh, anc.x / 2, anc.y / 2)) return false;
        }
      }]);
    Array.prototype.forEach.call(document.querySelectorAll('#rA button'), function (b) {
      b.onclick = function () {
        anc.x = +b.getAttribute('data-ax'); anc.y = +b.getAttribute('data-ay');
        Array.prototype.forEach.call(document.querySelectorAll('#rA button'), function (o) { o.className = ''; o.textContent = ''; });
        b.className = 'on'; b.textContent = '■';
      };
    });
  }
  function resizeMap(nw, nh, ax, ay) {
    var T = M.T, W = nw * T, H = nh * T;
    if (W > 8192 || H > 8192 || W * H > 16000000) { toast('Grande demais (máx. 8192 px de lado).', 3500); return false; }
    if (nw === M.mw && nh === M.mh) return true;
    var before = getState(), dx = Math.round((nw - M.mw) * ax), dy = Math.round((nh - M.mh) * ay);
    var art = mkCanvas(W, H), g = art.getContext('2d'); g.fillStyle = M.bg; g.fillRect(0, 0, W, H); g.drawImage(M.art, dx * T, dy * T);
    var blk = new Uint8Array(nw * nh), gr = new Uint8Array(nw * nh), x, y;
    for (y = 0; y < nh; y++) for (x = 0; x < nw; x++) {
      var ox = x - dx, oy = y - dy;
      if (ox >= 0 && oy >= 0 && ox < M.mw && oy < M.mh) { blk[y * nw + x] = M.blk[oy * M.mw + ox]; gr[y * nw + x] = M.gr[oy * M.mw + ox]; }
    }
    var warps = M.warps.map(function (w) { return { x: w.x + dx, y: w.y + dy, to: w.to, tx: w.tx, ty: w.ty, dir: w.dir }; })
      .filter(function (w) { return w.x >= 0 && w.y >= 0 && w.x < nw && w.y < nh; });
    var sp = M.spawn ? { x: M.spawn.x + dx, y: M.spawn.y + dy } : null;
    if (sp && (sp.x < 0 || sp.y < 0 || sp.x >= nw || sp.y >= nh)) sp = null;
    setState({ mw: nw, mh: nh, art: art, blk: blk, gr: gr, warps: warps, spawn: sp });
    var after = getState();
    pushH({ undo: function () { setState(before); fitView(VM, M.art.width, M.art.height); }, redo: function () { setState(after); fitView(VM, M.art.width, M.art.height); } });
    fitView(VM, M.art.width, M.art.height); renderSide(); redraw(); toast('Mapa agora com ' + nw + ' x ' + nh + ' tiles.');
    return true;
  }

  /* ---- zonas de mato ---- */
  function zoneModal(id) {
    var z = id ? clone(M.zones.filter(function (q) { return q.id === id; })[0]) : null;
    var isNew = !z;
    if (isNew) {
      var nid = 1; M.zones.forEach(function (q) { nid = Math.max(nid, q.id + 1); });
      if (nid > 35) { toast('Máximo de 35 zonas.'); return; }
      z = { id: nid, name: 'Mato ' + nid, color: ZCOL[(nid - 1) % ZCOL.length], encounters: [{ name: '', min: 2, max: 5, rate: 30 }] };
    }
    function read() {
      z.name = $('zN').value.trim() || ('Mato ' + z.id); z.color = $('zC').value; z.encounters = [];
      Array.prototype.forEach.call(document.querySelectorAll('.enc'), function (r) {
        var nm = r.querySelector('.en').value.trim(), mn = parseInt(r.querySelector('.el').value, 10) || 1, mx = parseInt(r.querySelector('.ex').value, 10) || mn, rt = parseInt(r.querySelector('.er').value, 10) || 0;
        z.encounters.push({ name: nm, min: Math.min(mn, mx), max: Math.max(mn, mx), rate: rt });
      });
    }
    function open() {
      var rows = z.encounters.map(function (e, i) {
        return '<div class="enc"><input type="text" class="en" placeholder="Valkémon" value="' + esc(e.name) + '" style="flex:3"><input type="number" class="el" value="' + e.min + '" min="1" max="100" style="flex:1"><input type="number" class="ex" value="' + e.max + '" min="1" max="100" style="flex:1"><input type="number" class="er" value="' + e.rate + '" min="0" max="100" style="flex:1"><button class="btn no" data-rm="' + i + '" style="flex:0 0 auto;padding:6px 9px">x</button></div>';
      }).join('');
      var btns = [{ t: 'Cancelar' }];
      if (!isNew) btns.push({ t: 'Apagar zona', cls: 'no', fn: function () { askConfirm('Apagar zona', 'Apagar "' + esc(z.name) + '" e tirar o mato dos tiles? (isso limpa o histórico de desfazer)', 'Apagar', function () { delZone(z.id); }); return false; } });
      btns.push({ t: 'Adicionar Valkémon', fn: function () { read(); z.encounters.push({ name: '', min: 2, max: 5, rate: 10 }); open(); return false; } });
      btns.push({
        t: 'Salvar zona', cls: 'ok', fn: function () {
          read();
          var k = -1; M.zones.forEach(function (q, i) { if (q.id === z.id) k = i; });
          if (k >= 0) M.zones[k] = z; else { M.zones.push(z); zoneSel = z.id; }
          scheduleSave(); renderSide(); redraw();
        }
      });
      showModal(isNew ? 'Nova zona de mato' : 'Editar zona de mato',
        '<div class="grid2"><div><span class="lbl">Nome da zona</span><input type="text" id="zN" value="' + esc(z.name) + '"></div><div><span class="lbl">Cor no mapa</span><input type="color" id="zC" value="' + esc(z.color) + '"></div></div>' +
        '<span class="lbl">Valkémon que aparecem aqui: nome / nível mín. / nível máx. / chance (%)</span>' + rows, btns);
      Array.prototype.forEach.call(document.querySelectorAll('[data-rm]'), function (b) {
        b.onclick = function () { read(); z.encounters.splice(+b.getAttribute('data-rm'), 1); open(); };
      });
    }
    open();
  }
  function delZone(id) {
    M.zones = M.zones.filter(function (q) { return q.id !== id; });
    for (var i = 0; i < M.gr.length; i++) if (M.gr[i] === id) M.gr[i] = 0;
    if (zoneSel === id) zoneSel = 0;
    undoS = []; redoS = []; updBtns(); scheduleSave(); renderSide(); redraw();
  }

  /* ---- entradas ---- */
  function warpModal(t) {
    var idx = -1; M.warps.forEach(function (w, i) { if (w.x === t.x && w.y === t.y) idx = i; });
    var w = idx >= 0 ? M.warps[idx] : { x: t.x, y: t.y, to: '', tx: 0, ty: 0, dir: 'down' };
    var dirs = [['down', 'para baixo (sul)'], ['up', 'para cima (norte)'], ['left', 'para a esquerda'], ['right', 'para a direita']];
    var btns = [{ t: 'Cancelar' }];
    if (idx >= 0) btns.push({ t: 'Apagar entrada', cls: 'no', fn: function () { changeWarps(function (a) { a.splice(idx, 1); }); renderSide(); redraw(); } });
    btns.push({
      t: 'Salvar', cls: 'ok', fn: function () {
        var to = $('wTo').value.trim(); if (!to) { toast('Digite o nome do mapa de destino.'); return false; }
        var nw = { x: t.x, y: t.y, to: slug(to), tx: parseInt($('wX').value, 10) || 0, ty: parseInt($('wY').value, 10) || 0, dir: $('wD').value };
        changeWarps(function (a) { if (idx >= 0) a[idx] = nw; else a.push(nw); }); renderSide(); redraw();
      }
    });
    showModal('Entrada no tile ' + t.x + ', ' + t.y,
      '<div class="hint">Quando o jogador pisar neste tile, vai para o mapa de destino.</div>' +
      '<span class="lbl">Nome do mapa de destino (ex.: centro_interior, rota1)</span><input type="text" id="wTo" value="' + esc(w.to) + '">' +
      '<div class="grid2"><div><span class="lbl">Aparece no tile X</span><input type="number" id="wX" value="' + w.tx + '"></div><div><span class="lbl">Aparece no tile Y</span><input type="number" id="wY" value="' + w.ty + '"></div></div>' +
      '<span class="lbl">Jogador olhando</span><select id="wD">' + dirs.map(function (d) { return '<option value="' + d[0] + '"' + (w.dir === d[0] ? ' selected' : '') + '>' + d[1] + '</option>'; }).join('') + '</select>', btns);
  }

  /* ================= importar PNG e cortar ================= */
  var CV2 = $('ccv'), crop = { img: null, view: makeView(CV2), sel: null, p0: null, hand: false };
  function cropGrid() { return Math.max(0, parseInt($('cGrid').value, 10) || 0); }
  function openCrop() {
    if (!M) { toast('Crie um mapa primeiro.'); return; }
    $('cropM').classList.remove('hidden');
    requestAnimationFrame(function () { if (crop.img) fitView(crop.view, crop.img.width, crop.img.height); drawCrop(); });
  }
  function closeCrop() { $('cropM').classList.add('hidden'); renderSide(); redraw(); }
  function setSelFromPts(a, b) {
    var im = crop.img; if (!im) return; var g = cropGrid();
    var x0 = Math.min(a.x, b.x), x1 = Math.max(a.x, b.x), y0 = Math.min(a.y, b.y), y1 = Math.max(a.y, b.y);
    if (g > 0) { x0 = Math.floor(x0 / g) * g; y0 = Math.floor(y0 / g) * g; x1 = Math.ceil(x1 / g) * g; y1 = Math.ceil(y1 / g) * g; }
    else { x0 = Math.floor(x0); y0 = Math.floor(y0); x1 = Math.ceil(x1); y1 = Math.ceil(y1); }
    x0 = clamp(x0, 0, im.width); x1 = clamp(x1, 0, im.width); y0 = clamp(y0, 0, im.height); y1 = clamp(y1, 0, im.height);
    crop.sel = { x: x0, y: y0, w: x1 - x0, h: y1 - y0 }; syncCropInputs();
  }
  function syncCropInputs() {
    var s = crop.sel || { x: 0, y: 0, w: 0, h: 0 };
    $('cX').value = s.x; $('cY').value = s.y; $('cW').value = s.w; $('cH').value = s.h;
    $('cInfo').textContent = crop.img ? ('Imagem ' + crop.img.width + ' x ' + crop.img.height + ' px. Recorte: ' + s.w + ' x ' + s.h) : 'Nenhum PNG aberto.';
  }
  function drawCrop() {
    var v = crop.view, c = v.ctx; sizeView(v);
    c.setTransform(1, 0, 0, 1, 0, 0); c.fillStyle = '#0b0d14'; c.fillRect(0, 0, v.cv.width, v.cv.height);
    var im = crop.img; if (!im) return;
    c.setTransform(DPR, 0, 0, DPR, 0, 0); c.save(); c.translate(v.ox, v.oy); c.scale(v.s, v.s);
    c.fillStyle = c.createPattern(checker, 'repeat'); c.fillRect(0, 0, im.width, im.height);
    c.imageSmoothingEnabled = v.s < 1; c.drawImage(im, 0, 0);
    var g = cropGrid();
    if (g > 0 && v.s * g >= 6) {
      c.beginPath(); for (var x = 0; x <= im.width; x += g) { c.moveTo(x, 0); c.lineTo(x, im.height); } for (var y = 0; y <= im.height; y += g) { c.moveTo(0, y); c.lineTo(im.width, y); }
      c.lineWidth = 1 / v.s; c.strokeStyle = 'rgba(255,255,255,.3)'; c.stroke();
    }
    var s = crop.sel;
    if (s && s.w > 0 && s.h > 0) {
      c.fillStyle = 'rgba(255,220,60,.18)'; c.fillRect(s.x, s.y, s.w, s.h);
      c.lineWidth = 2 / v.s; c.strokeStyle = '#ffd34a'; c.strokeRect(s.x, s.y, s.w, s.h);
    }
    c.restore();
  }
  gestures(crop.view, {
    pan: function () { return crop.hand || !crop.img; },
    view: drawCrop,
    down: function (p) { crop.p0 = p; setSelFromPts(p, p); drawCrop(); },
    move: function (p) { if (crop.p0) { setSelFromPts(crop.p0, p); drawCrop(); } },
    up: function () { crop.p0 = null; },
    cancel: function () { crop.p0 = null; }
  });
  ['cX', 'cY', 'cW', 'cH'].forEach(function (id) {
    $(id).addEventListener('change', function () {
      if (!crop.img) return;
      var x = parseInt($('cX').value, 10) || 0, y = parseInt($('cY').value, 10) || 0, w = parseInt($('cW').value, 10) || 0, h = parseInt($('cH').value, 10) || 0;
      x = clamp(x, 0, crop.img.width); y = clamp(y, 0, crop.img.height); w = clamp(w, 0, crop.img.width - x); h = clamp(h, 0, crop.img.height - y);
      crop.sel = { x: x, y: y, w: w, h: h }; syncCropInputs(); drawCrop();
    });
  });
  $('cGrid').addEventListener('change', drawCrop);
  $('cHand').onclick = function () { crop.hand = !crop.hand; $('cHand').textContent = 'Mover imagem com 1 dedo: ' + (crop.hand ? 'sim' : 'não'); $('cHand').className = 'btn' + (crop.hand ? ' on' : ''); };
  $('cOpen').onclick = function () { $('fImg').click(); };
  $('cClose').onclick = closeCrop;
  $('fImg').addEventListener('change', function (e) {
    var f = e.target.files && e.target.files[0]; e.target.value = ''; if (!f) return;
    var fr = new FileReader();
    fr.onload = function () {
      var im = new Image();
      im.onload = function () { crop.img = im; crop.sel = null; fitView(crop.view, im.width, im.height); syncCropInputs(); drawCrop(); toast('PNG aberto: ' + im.width + ' x ' + im.height); };
      im.onerror = function () { toast('Não consegui abrir essa imagem.'); };
      im.src = fr.result;
    };
    fr.onerror = function () { toast('Erro ao ler o arquivo.'); };
    fr.readAsDataURL(f);
  });
  $('cUse').onclick = function () {
    var s = crop.sel; if (!crop.img || !s || s.w < 1 || s.h < 1) { toast('Marque um recorte arrastando sobre a imagem.'); return; }
    var c = mkCanvas(s.w, s.h), g = c.getContext('2d'); g.drawImage(crop.img, s.x, s.y, s.w, s.h, 0, 0, s.w, s.h);
    if ($('cKey').checked) {
      var kc = hexRgb($('cKeyC').value), kt = (parseInt($('cKeyT').value, 10) || 0) * 3, img = g.getImageData(0, 0, s.w, s.h), d = img.data;
      for (var i = 0; i < d.length; i += 4) if (Math.abs(d[i] - kc[0]) + Math.abs(d[i + 1] - kc[1]) + Math.abs(d[i + 2] - kc[2]) <= kt) d[i + 3] = 0;
      g.putImageData(img, 0, 0);
    }
    stamp.clip = c; var gr = cropGrid();
    if (gr > 0) stamp.scale = Math.round(M.T / gr * 1000) / 1000;   /* um quadradinho da imagem vira 1 tile do mapa */
    buildStamp(); $('cropM').classList.add('hidden'); tool = 'stamp'; ghost = null;
    renderTools(); renderSide(); redraw();
    toast('Recorte pronto. Arraste no mapa para colar.', 3000);
  };

  /* ================= salvar / abrir / exportar ================= */
  function rowsOf(arr) {
    var out = [], x, y;
    for (y = 0; y < M.mh; y++) { var s = ''; for (x = 0; x < M.mw; x++) s += arr[y * M.mw + x].toString(36); out.push(s); }
    return out;
  }
  function fromRows(rows, mw, mh) {
    var a = new Uint8Array(mw * mh), x, y;
    for (y = 0; y < mh; y++) { var r = (rows && rows[y]) || ''; for (x = 0; x < mw; x++) a[y * mw + x] = parseInt(r.charAt(x) || '0', 36) || 0; }
    return a;
  }
  function dataObj() {
    return {
      format: 'valkmap', version: 1, name: M.name, tileSize: M.T, width: M.mw, height: M.mh, bg: M.bg,
      origem: 'canto superior esquerdo; linha 0 = norte do mapa; block: 1 = bloqueado; grass: id da zona de mato (0 = sem mato, letras = 10, 11...)',
      block: rowsOf(M.blk), grass: rowsOf(M.gr), zones: clone(M.zones), warps: clone(M.warps), spawn: M.spawn ? clone(M.spawn) : null
    };
  }
  var saveTimer = 0;
  function scheduleSave() {
    if (!M) return; clearTimeout(saveTimer);
    saveTimer = setTimeout(function () {
      try { var o = dataObj(); o.art = M.art.toDataURL('image/png'); localStorage.setItem(AUTO, JSON.stringify(o)); } catch (_) {}
    }, 1500);
  }
  function loadProject(o) {
    if (!o || o.format !== 'valkmap' || !o.art) { toast('Arquivo de projeto inválido.'); return; }
    var im = new Image();
    im.onload = function () {
      var T = o.tileSize || 16, mw = o.width, mh = o.height;
      if (!(mw >= 1 && mh >= 1) || im.width !== mw * T || im.height !== mh * T) { toast('A imagem não bate com o tamanho do mapa.'); return; }
      var art = mkCanvas(im.width, im.height), g = art.getContext('2d'); g.drawImage(im, 0, 0);
      M = { name: o.name || 'mapa', mw: mw, mh: mh, T: T, bg: o.bg || '#3b8f2c', art: art, g: g, snap: copyCanvas(art),
        blk: fromRows(o.block, mw, mh), gr: fromRows(o.grass, mw, mh), zones: o.zones || [], warps: o.warps || [], spawn: o.spawn || null };
      resetAfterLoad(); toast('Projeto aberto: ' + M.name);
    };
    im.onerror = function () { toast('Não consegui ler a imagem do projeto.'); };
    im.src = o.art;
  }
  function loadAuto() { try { loadProject(JSON.parse(localStorage.getItem(AUTO))); } catch (_) { toast('Não foi possível continuar o último projeto.'); } }

  /* grava arquivo: no app usa a ponte Android (pasta Download/ValkMapEditor); no navegador baixa normal */
  function saveOne(name, kind, payload, cb) {
    if (window.Android && Android.saveText) {
      var r = kind === 'b64' ? Android.saveBase64(name, payload) : Android.saveText(name, payload);
      cb(String(r)); return;
    }
    var blob;
    if (kind === 'b64') { var bin = atob(payload), u = new Uint8Array(bin.length); for (var i = 0; i < bin.length; i++) u[i] = bin.charCodeAt(i); blob = new Blob([u]); }
    else blob = new Blob([payload], { type: 'text/plain' });
    var a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = name; document.body.appendChild(a); a.click();
    setTimeout(function () { URL.revokeObjectURL(a.href); a.remove(); }, 1000); cb('OK:' + name);
  }
  function saveAll(list, log, done) {
    var i = 0;
    (function next() {
      if (i >= list.length) { done(true); return; }
      var f = list[i++];
      saveOne(f.name, f.kind, f.data, function (r) {
        if (r === 'PERMISSAO') { log('Permita o acesso ao armazenamento e toque de novo.'); done(false); return; }
        if (r.indexOf('OK') !== 0) { log('Falhou: ' + f.name + ' (' + r + ')'); done(false); return; }
        log('Salvo: ' + r.slice(3)); setTimeout(next, 30);
      });
    })();
  }
  function saveProject() {
    var o = dataObj(); o.art = M.art.toDataURL('image/png');
    var nm = slug(M.name) + '.valkmap.json', box;
    showModal('Salvar projeto', '<div id="exLog" class="hint"></div>', [{ t: 'Fechar' }]);
    box = $('exLog');
    saveAll([{ name: nm, kind: 'txt', data: JSON.stringify(o) }], function (m) { box.innerHTML += esc(m) + '<br>'; }, function () {});
  }
  function exportGame() {
    var nm = slug(M.name), png = M.art.toDataURL('image/png'), o = dataObj();
    o.format = 'valkmap-game'; o.image = nm + '.png'; delete o.bg;
    var withPng = clone(o); withPng.png = png;
    var js = '/* Valkémon - mapa "' + nm + '" (gerado pelo Valk Map Editor). Coloque em app/src/main/assets/www/js/ */\n' +
      "(window.VALK_MAPS = window.VALK_MAPS || {})[" + JSON.stringify(nm) + '] = ' + JSON.stringify(withPng) + ';\n';
    showModal('Exportar para o jogo', '<div id="exLog" class="hint">Gravando…<br></div>', [{ t: 'Fechar' }]);
    var box = $('exLog');
    saveAll([
      { name: 'map_' + nm + '.js', kind: 'txt', data: js },
      { name: nm + '.png', kind: 'b64', data: png.split(',')[1] },
      { name: nm + '.json', kind: 'txt', data: JSON.stringify(o, null, 1) }
    ], function (m) { box.innerHTML += esc(m) + '<br>'; }, function (ok) {
      if (ok) box.innerHTML += '<br><b>Pronto!</b> Pasta Download/ValkMapEditor. Copie <b>map_' + esc(nm) + '.js</b> para <b>app/src/main/assets/www/js/</b> do jogo.';
    });
  }
  $('fProj').addEventListener('change', function (e) {
    var f = e.target.files && e.target.files[0]; e.target.value = ''; if (!f) return;
    var fr = new FileReader();
    fr.onload = function () { try { loadProject(JSON.parse(fr.result)); } catch (_) { toast('Esse arquivo não é um projeto válido.'); } };
    fr.readAsText(f);
  });

  /* ================= barra de cima ================= */
  document.querySelector('#top').addEventListener('click', function (e) {
    var b = e.target.closest('[data-top]'); if (!b) return; var a = b.getAttribute('data-top');
    if (a === 'novo') { if (M) askConfirm('Novo mapa', 'O mapa atual será fechado. Salve o projeto antes se quiser guardar (o último estado também fica no autosave).', 'Continuar', modalNovo); else modalNovo(); }
    else if (a === 'abrir') $('fProj').click();
    else if (a === 'salvar') { if (M) saveProject(); else toast('Crie um mapa primeiro.'); }
    else if (a === 'exportar') { if (M) exportGame(); else toast('Crie um mapa primeiro.'); }
    else if (a === 'png') openCrop();
    else if (a === 'tamanho') { if (M) modalTamanho(); else toast('Crie um mapa primeiro.'); }
    else if (a === 'undo') undo();
    else if (a === 'redo') redo();
    else if (a === 'sair') askConfirm('Sair', 'Fechar o editor? O último estado fica guardado no autosave.', 'Sair', function () { if (window.Android && Android.exit) Android.exit(); });
  });

  /* botão voltar do Android */
  window.__back = function () {
    if (modalOpen) { closeModal(); return; }
    if (!$('cropM').classList.contains('hidden')) { closeCrop(); return; }
    askConfirm('Sair', 'Fechar o editor? O último estado fica guardado no autosave.', 'Sair', function () { if (window.Android && Android.exit) Android.exit(); });
  };
  window.addEventListener('resize', function () { redraw(); if (!$('cropM').classList.contains('hidden')) drawCrop(); });
  window.addEventListener('keydown', function (e) {
    if (e.target && /INPUT|SELECT|TEXTAREA/.test(e.target.tagName)) return;
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z') { e.shiftKey ? redo() : undo(); e.preventDefault(); }
  });

  /* ================= início ================= */
  renderTools(); renderSide(); updBtns(); redraw();
  modalNovo();
})();
