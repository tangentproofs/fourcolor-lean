// The drawing-heavy widgets: maps you colour, hypermaps, Kempe chains, reducibility and
// discharging. The logic each one shows lives in the modules that mirror the Lean
// (planemap.js, hypermap.js, kempe.js, reduce.js, discharge.js); these functions only
// draw it and wire up the controls.
import { h, svg, esc, field, row, btn, yes, select, num, illustration, stepper } from "./dom.js";
import * as T from "./traces.js";
import * as PM from "./planemap.js";
import * as HM from "./hypermap.js";
import * as KP from "./kempe.js";
import * as RD from "./reduce.js";
import * as DC from "./discharge.js";
import { tutte, fitBox, biggestFace, graphOfFaces } from "./layout.js";

/** Four map colours, plus a fifth for the maps that need one. */
export const MAP_COLORS = ["#66d9ef", "#e6db74", "#f92672", "#a6e22e", "#ae81ff", "#fd971f"];
/** The Klein four-group colours of Color.lean: c0 reads as "no colour". */
export const TRACE_COLORS = ["#75715e", "#66d9ef", "#e6db74", "#f92672"];
export const colorDot = (i, pal = MAP_COLORS) =>
  `<span class="sw" style="background:${pal[i % pal.length]}"></span>`;
const PALETTE_NOTE = "Colours are the four elements of the Klein four-group <code>Color</code> (Color.lean): c0, c1, c2, c3.";

// ---------------------------------------------------------------- map-color
function mapColorWidget(el, cfg = {}) {
  const k = cfg.colors ?? 4;
  const editable = cfg.editable !== false;
  const show = cfg.show || ["adjacency", "solve"];
  let presetName = cfg.preset && PM.GRID_PRESETS[cfg.preset] ? cfg.preset : "checkerboard";
  let g = PM.presetGrid(presetName);
  let col = {};
  // "paint" = set a colour; "edit" = redraw the regions. An empty map starts in edit mode.
  let mode = PM.regionsOf(g).length ? "paint" : "edit";
  let brush = PM.regionsOf(g)[0] || "A";
  const box = h("div");
  el.append(box);

  const nextRegionName = () => {
    const used = PM.regionsOf(g);
    for (const c of "ABCDEFGH") if (!used.includes(c)) return c;
    return "A";
  };

  function draw() {
    const cell = Math.max(18, Math.min(34, Math.floor(330 / g.w)));
    const S = g.w * cell, H = g.h * cell;
    const sv = svg("svg", { viewBox: `0 0 ${S} ${H}`, class: "diagram-svg map", style: `max-width:${S}px` });
    for (let r = 0; r < g.h; r++) for (let c = 0; c < g.w; c++) {
      const id = PM.at(g, c, r);
      const ci = id != null ? col[id] : null;
      sv.append(svg("rect", { x: c * cell, y: r * cell, width: cell, height: cell, class: "pick",
        fill: id == null ? "#1e1f1c" : ci != null ? MAP_COLORS[ci] : "#2f302a",
        stroke: "#1e1f1c", "stroke-width": 1,
        onclick: () => {
          if (mode === "edit") { g = PM.setAt(g, c, r, brush === "." ? null : brush); }
          else if (id != null) { col[id] = col[id] == null ? 0 : (col[id] + 1) % (k + 1); if (col[id] === k) delete col[id]; }
          run();
        } }));
      if (id != null) sv.append(svg("text", { x: c * cell + cell / 2, y: r * cell + cell / 2 + 4,
        class: "slab" + (ci != null ? " dark" : "") }, id));
    }
    // borders between different regions, drawn heavier
    for (let r = 0; r <= g.h; r++) for (let c = 0; c <= g.w; c++) {
      if (c < g.w && PM.at(g, c, r - 1) !== PM.at(g, c, r))
        sv.append(svg("line", { x1: c * cell, y1: r * cell, x2: (c + 1) * cell, y2: r * cell, stroke: "#1e1f1c", "stroke-width": 2.5 }));
      if (r < g.h && PM.at(g, c - 1, r) !== PM.at(g, c, r))
        sv.append(svg("line", { x1: c * cell, y1: r * cell, x2: c * cell, y2: (r + 1) * cell, stroke: "#1e1f1c", "stroke-width": 2.5 }));
    }
    if (show.includes("corners")) for (const p of PM.corners(g))
      sv.append(svg("circle", { cx: p.x * cell, cy: p.y * cell, r: 4, fill: "none", stroke: "#fd971f", "stroke-width": 2 }));
    return sv;
  }

  function run() {
    const regions = PM.regionsOf(g);
    for (const r of Object.keys(col)) if (!regions.includes(r)) delete col[r];
    const pairs = PM.adjacencyPairs(g);
    const cornerOnly = PM.cornerOnlyPairs(g);
    const bad = pairs.filter(([a, b]) => col[a] != null && col[a] === col[b]);
    const uncolored = regions.filter((r) => col[r] == null);
    const chi = PM.chromatic(g);
    box.innerHTML = "";
    const controls = [field("map", select(Object.keys(PM.GRID_PRESETS), presetName, (v) => {
      presetName = v; g = PM.presetGrid(v); col = {};
      mode = PM.regionsOf(g).length ? "paint" : "edit"; brush = PM.regionsOf(g)[0] || "A"; run();
    }))];
    if (editable) controls.push(btn(mode === "edit" ? "✓ done editing" : "edit regions", () => { mode = mode === "edit" ? "paint" : "edit"; run(); }, { class: mode === "edit" ? "on" : null }));
    if (mode === "edit") controls.push(field("brush", select([...PM.regionsOf(g), nextRegionName(), "."], brush, (v) => { brush = v; run(); })));
    if (show.includes("solve")) controls.push(btn(`colour it with ${k}`, () => { const s = PM.colorSearch(g, k); if (s) col = s; else alert(`No ${k}-colouring exists for this map.`); run(); }, { class: "primary" }));
    controls.push(btn("clear colours", () => { col = {}; run(); }));
    box.append(row(...controls),
      h("p", { class: "small muted", html: mode === "edit" ? "Click a cell to paint it with the brush region (<code>.</code> erases)." : "Click a region to cycle its colour. Two regions are <code>Adjacent</code> when some point of their common border lies in the closure of at most two regions: a shared stretch of border always gives one, a point where three or more regions meet never does." }),
      draw());
    const facts = [];
    if (show.includes("adjacency")) {
      facts.push(`<p><b>Adjacent pairs</b> (${pairs.length}): ${pairs.map(([a, b]) => `<code>${a}${b}</code>`).join(" ") || "none"}</p>`);
      if (cornerOnly.length) facts.push(`<p><b>Touch only where three or more regions meet</b>, so <i>not</i> <code>Adjacent</code>: ${cornerOnly.map(([a, b]) => `<code>${a}${b}</code>`).join(" ")} <span class="small muted">— <code>Adjacent</code> asks for a border point in <code>notCorner</code>, and a point in the closure of three or more regions is not one.</span></p>`);
    }
    if (show.includes("connected")) {
      const disc = regions.filter((r) => !PM.regionConnected(g, r));
      facts.push(`<p><b><code>IsConnectedRegion</code></b>: ${disc.length ? `<b style="color:var(--pink)">fails</b> for ${disc.map((r) => `<code>${r}</code>`).join(", ")} — such a map is not a <code>SimpleMap</code>, so the theorem says nothing about it` : yes(true)}</p>`);
    }
    if (show.includes("corners")) {
      facts.push(`<p><b>Corners</b> (orange rings): ${PM.corners(g).map((p) => `(${p.x},${p.y})·${p.regions.join("")}`).join(" ") || "none"} <span class="small muted">— points in the closure of three or more regions.</span></p>`);
    }
    facts.push(`<p>Colouring: ${uncolored.length ? `<span class="muted">${uncolored.length} region(s) still uncoloured</span>` : bad.length ? `<b style="color:var(--pink)">${bad.map(([a, b]) => a + b).join(", ")} share a colour</b>` : `<b style="color:var(--green)">proper — every adjacent pair differs</b>`}
      ${show.includes("solve") ? `&nbsp;·&nbsp; this map needs <b>${chi ?? "more than 6"}</b> colour(s)` : ""}</p>`);
    box.append(h("div", { html: facts.join("") }),
      h("p", { class: "small muted" }, g.note || ""),
      illustration("Illustration. Grid regions are a model: the Lean's regions are arbitrary open connected subsets of ℝ², and `Adjacent` is about border points, not cells."));
  }
  run();
}

// ---------------------------------------------------------------- hypermap
function hypermapWidget(el, cfg = {}) {
  let name = cfg.preset && HM.PRESETS[cfg.preset] ? cfg.preset : "triangle";
  const show = cfg.show || ["cycles", "relation", "euler", "planar"];
  let edgeTxt = null, nodeTxt = null, nDarts = 6, error = null;
  const box = h("div");
  el.append(box);

  function build() {
    if (name !== "custom") { const H = HM.preset(name); edgeTxt = HM.showCycles(H.edge); nodeTxt = HM.showCycles(H.node); nDarts = H.n; error = null; return H; }
    try {
      const e = HM.permFromCycles(nDarts, HM.parseCycles(edgeTxt, nDarts));
      const nd = HM.permFromCycles(nDarts, HM.parseCycles(nodeTxt, nDarts));
      error = null;
      return HM.mk({ edge: e, node: nd });
    } catch (err) { error = err.message; return null; }
  }

  /** Draw a plain hypermap as a graph: nodes are node-orbits, edges are edge-orbits. */
  function draw(H) {
    if (!HM.plain(H)) return h("p", { class: "small muted" }, "The picture needs a plain hypermap (two darts per edge); the cycles above still describe this one.");
    const ni = HM.orbitIndex(H.node), fi = HM.orbitIndex(H.face);
    const nNodes = HM.cycleCount(H.node);
    const edges = HM.cyclesOf(H.edge).map((c) => [ni[c[0]], ni[c[1]], c]);
    const nbrs = [...Array(nNodes)].map(() => []);
    for (const [a, b] of edges) { nbrs[a].push(b); nbrs[b].push(a); }
    // the outer face: the node-orbits of the darts of the longest face orbit
    const faces = HM.cyclesOf(H.face);
    const big = faces.reduce((a, b) => (b.length > a.length ? b : a), faces[0]);
    let outer = [...new Set(big.map((x) => ni[x]))];
    if (outer.length < 3) outer = [...Array(Math.min(3, nNodes)).keys()];
    const pos = fitBox(tutte(nbrs, outer), 280);
    const sv = svg("svg", { viewBox: "0 0 280 280", class: "diagram-svg" });
    const seen = new Map();
    for (const [a, b, darts] of edges) {
      const key = a < b ? `${a}-${b}` : `${b}-${a}`;
      const mult = (seen.get(key) || 0); seen.set(key, mult + 1);
      const [x1, y1] = pos[a] || [140, 140], [x2, y2] = pos[b] || [140, 140];
      if (a === b) {
        sv.append(svg("path", { d: `M ${x1} ${y1} C ${x1 - 40} ${y1 - 55 - mult * 18}, ${x1 + 40} ${y1 - 55 - mult * 18}, ${x1} ${y1}`, fill: "none", stroke: "#a59f85", "stroke-width": 1.6 }));
      } else {
        const dx = x2 - x1, dy = y2 - y1, L = Math.hypot(dx, dy) || 1, bend = mult * 20;
        sv.append(svg("path", { d: `M ${x1} ${y1} Q ${(x1 + x2) / 2 - (dy / L) * bend} ${(y1 + y2) / 2 + (dx / L) * bend} ${x2} ${y2}`, fill: "none", stroke: "#a59f85", "stroke-width": 1.6 }));
      }
      const mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
      sv.append(svg("text", { x: mx, y: my - 4, class: "elab" }, darts.join(",")));
    }
    for (let v = 0; v < nNodes; v++) {
      const [x, y] = pos[v] || [140, 140];
      sv.append(svg("circle", { cx: x, cy: y, r: 13, fill: "#2f302a", stroke: "#66d9ef", "stroke-width": 1.6 }));
      sv.append(svg("text", { x, y: y + 4, class: "slab" }, String(v)));
    }
    return sv;
  }

  function run() {
    const H = build();
    box.innerHTML = "";
    const controls = [field("map", select(Object.keys(HM.PRESETS), name, (v) => { name = v; run(); }))];
    box.append(row(...controls));
    if (name === "custom") {
      box.append(row(field("darts", num(nDarts, 2, 24, (v) => { nDarts = v; run(); }))),
        row(field("edge", h("input", { type: "text", value: edgeTxt, class: "mono", oninput: (e) => { edgeTxt = e.target.value; run(); } }))),
        row(field("node", h("input", { type: "text", value: nodeTxt, class: "mono", oninput: (e) => { nodeTxt = e.target.value; run(); } }))),
        h("p", { class: "small muted", html: "Cycle notation, e.g. <code>(0 1)(2 3)</code>. <code>face</code> is forced: <code>node * face * edge = 1</code>." }));
    }
    if (!H) { box.append(h("p", { class: "err" }, error || "cannot build this hypermap")); return; }
    const d = HM.describe(H);
    const rows = [];
    if (show.includes("cycles")) rows.push(`<tr><th>edge</th><td class="mono">${esc(HM.showCycles(H.edge))}</td><td>${d.edges} orbit(s)</td></tr>
      <tr><th>node</th><td class="mono">${esc(HM.showCycles(H.node))}</td><td>${d.nodes} orbit(s)</td></tr>
      <tr><th>face</th><td class="mono">${esc(HM.showCycles(H.face))}</td><td>${d.faces} orbit(s)</td></tr>`);
    const facts = [];
    if (show.includes("relation")) facts.push(`<p><code>node * face * edge = 1</code>, i.e. <code>node (face (edge x)) = x</code> for every dart: ${yes(d.relation)} <span class="small muted">— this is the one axiom of <code>Hypermap</code>; giving any two of the three permutations forces the third.</span></p>`);
    if (show.includes("connected")) facts.push(`<p><code>compCount</code> = ${d.comps}, so <code>Connected</code>: ${yes(d.connected)}</p>`);
    if (show.includes("euler") || show.includes("planar")) facts.push(`<p><code>EulerLhs</code> = 2·${d.comps} + ${d.darts} = <b>${d.eulerLhs}</b>; <code>EulerRhs</code> = ${d.edges} + ${d.nodes} + ${d.faces} = <b>${d.eulerRhs}</b>;
      <code>genus</code> = (${d.eulerLhs} − ${d.eulerRhs}) / 2 = <b>${d.genus}</b></p>`);
    if (show.includes("planar")) facts.push(`<p><code>Planar</code> (genus 0): ${yes(d.planar)}</p>`);
    if (show.includes("plain")) facts.push(`<p><code>Plain</code> (two darts per edge): ${yes(d.plain)} · <code>Bridgeless</code>: ${yes(d.bridgeless)}</p>`);
    if (show.includes("cubic")) facts.push(`<p><code>Cubic</code> (three darts per node): ${yes(d.cubic)}${d.plain && d.cubic && d.connected ? ` — and then <code>cubic_Euler</code> says planar ↔ 6·${d.faces} = ${d.darts} + 12, i.e. ${6 * d.faces} = ${d.darts + 12}: ${yes(6 * d.faces === d.darts + 12)}` : ""}</p>`);
    if (show.includes("coloring")) {
      const cs = HM.coloringsOfFaces(H, 4, 2000);
      facts.push(`<p><code>FourColorable</code>: ${yes(cs.length > 0)} — ${cs.length >= 2000 ? "at least 2000" : cs.length} map colouring(s) with four colours, ${d.chromatic ? `and ${d.chromatic} colour(s) are enough` : d.bridgeless ? "and none with five either" : "and no number of colours would help: some face meets its own E-link, i.e. the map has a bridge"}.
        <span class="small muted">A <code>Coloring</code> is one colour per face that differs across every E-link; a map with a bridge has none (<code>FourColorable.bridgeless</code>).</span></p>`);
      if (cs.length) {
        const fc = cs[0];
        facts.push(`<p class="small">One of them, face orbit by face orbit: ${fc.map((c, i) => `${colorDot(c)}${i}`).join(" ")}</p>`);
      }
    }
    box.append(h("div", { class: "scroll" }, h("table", { class: "t left", html: rows.join("") })),
      draw(H), h("div", { html: facts.join("") }),
      h("p", { class: "small muted" }, (HM.PRESETS[name] || {}).note || ""),
      illustration("Illustration. Darts are numbered 0,1,2,…; the picture is a drawing aid (a barycentric embedding) and plays no part in the definitions."));
  }
  run();
}

// ---------------------------------------------------------------- kempe
function kempeWidget(el, cfg = {}) {
  let name = cfg.preset && KP.PRESETS[cfg.preset] ? cfg.preset : "tetrahedron";
  let mode = cfg.mode === "faces" ? "faces" : "edges";
  let M = KP.preset(name), fc = KP.faceColorings(M, 4, 1)[0] || [];
  let pair = [1, 2], picked = 0, history = 0;
  const box = h("div");
  el.append(box);

  const reload = () => { M = KP.preset(name); fc = KP.faceColorings(M, 4, 1)[0] || []; picked = 0; history = 0; };

  function draw(ec, chains) {
    const g = graphOfFaces(M.faces);
    const outer = biggestFace(M.faces);
    const pos = fitBox(tutte(g.nbrs, outer), 290);
    const sv = svg("svg", { viewBox: "0 0 290 290", class: "diagram-svg" });
    const chainOf = new Map();
    chains.forEach((ch, i) => ch.forEach((e) => chainOf.set(e, i)));
    for (const e of M.edges) {
      const [x1, y1] = pos[e.u], [x2, y2] = pos[e.v];
      const ci = chainOf.get(e.i);
      sv.append(svg("line", { x1, y1, x2, y2, stroke: TRACE_COLORS[ec[e.i]] || "#a59f85",
        "stroke-width": ci === picked ? 6 : ci != null ? 4 : 2.2,
        "stroke-dasharray": ci != null && ci !== picked ? "6 3" : null,
        class: ci != null ? "pick" : null,
        onclick: ci == null ? null : () => { picked = ci; run(); } }));
    }
    for (let v = 0; v < M.nVerts; v++) {
      const [x, y] = pos[v];
      sv.append(svg("circle", { cx: x, cy: y, r: 5, fill: "#f8f8f2" }));
    }
    return sv;
  }

  function drawFaces(chains) {
    // the dual drawing: one disc per face, joined when the faces are adjacent
    const n = M.nFaces;
    const nbrs = M.faceNbrs;
    const outer = nbrs[0].length >= 3 ? [0, ...nbrs[0].slice(0, 2)] : [...Array(Math.min(3, n)).keys()];
    const pos = fitBox(tutte(nbrs, outer), 280);
    const sv = svg("svg", { viewBox: "0 0 280 280", class: "diagram-svg" });
    const chainOf = new Map();
    chains.forEach((ch, i) => ch.forEach((f) => chainOf.set(f, i)));
    for (let f = 0; f < n; f++) for (const g2 of nbrs[f]) if (g2 > f) {
      const [x1, y1] = pos[f], [x2, y2] = pos[g2];
      const both = chainOf.get(f) != null && chainOf.get(f) === chainOf.get(g2);
      sv.append(svg("line", { x1, y1, x2, y2, stroke: both ? "#fd971f" : "#5c5b4f", "stroke-width": both ? 3 : 1.4 }));
    }
    for (let f = 0; f < n; f++) {
      const [x, y] = pos[f], ci = chainOf.get(f);
      sv.append(svg("circle", { cx: x, cy: y, r: 13, fill: MAP_COLORS[fc[f]], stroke: ci === picked ? "#fd971f" : "#1e1f1c", "stroke-width": ci === picked ? 3 : 1.5,
        class: ci != null ? "pick" : null, onclick: ci == null ? null : () => { picked = ci; run(); } }));
      sv.append(svg("text", { x, y: y + 4, class: "slab dark" }, String(f)));
    }
    return sv;
  }

  function run() {
    box.innerHTML = "";
    box.append(row(
      field("map", select(Object.keys(KP.PRESETS), name, (v) => { name = v; reload(); run(); })),
      field("Kempe chains in", select(["edges", "faces"], mode, (v) => { mode = v; picked = 0; run(); })),
      field("colours", select(["1,2", "1,3", "2,3", "0,1", "0,2", "0,3"], pair.join(","), (v) => { pair = v.split(",").map(Number); picked = 0; run(); })),
      btn("another colouring", () => { const all = KP.faceColorings(M, 4, 60); fc = all[Math.floor(Math.random() * all.length)]; picked = 0; run(); })));
    if (!fc.length) { box.append(h("p", { class: "err" }, "no four-colouring of this map")); return; }
    const ec = KP.taitEdgeColors(M, fc);
    const problem = KP.edgeColoringProblem(M, ec);
    const chains = mode === "edges" ? KP.edgeChains(M, ec, pair[0], pair[1]) : KP.faceChains(M, fc, pair[0], pair[1]);
    picked = Math.min(picked, Math.max(0, chains.length - 1));
    box.append(
      h("p", { class: "small muted", html: mode === "edges"
        ? "<b>Tait's correspondence.</b> Give each edge the <i>sum</i> of the colours of the two faces it separates. Since adjacent faces differ, no edge gets c0, and the three edges at a node get three different colours. The Lean calls these sums the <code>trace</code> of the colouring."
        : "Kempe chains among the <b>faces</b>: the connected pieces of the subgraph of faces wearing one of the two chosen colours." }),
      mode === "edges" ? draw(ec, chains) : drawFaces(chains));
    const facts = [];
    facts.push(`<p>Face colouring: ${fc.map((c, i) => `${colorDot(c)}${i}`).join(" ")} — proper: ${yes(KP.isProperFaceColoring(M, fc))}</p>`);
    if (mode === "edges") {
      facts.push(`<p>Edge colouring (${M.edges.length} edges): proper 3-edge-colouring: ${yes(!problem)}${problem ? ` <span class="err">${esc(problem)}</span>` : ""};
        at every node the three colours sum to <code>c0</code>: ${yes(KP.nodeSums(M, ec).every((s) => s === 0))}</p>`);
    }
    facts.push(`<p><b>${chains.length}</b> Kempe chain(s) for {${T.NAMES[pair[0]]}, ${T.NAMES[pair[1]]}} — click one in the picture to select it.
      ${chains.length ? `Selected: #${picked + 1} with ${chains[picked].length} ${mode === "edges" ? "edge" : "face"}(s).` : ""}</p>`);
    box.append(h("div", { html: facts.join("") }));
    if (chains.length) box.append(row(btn("swap the two colours on this chain", () => {
      if (mode === "edges") {
        const ec2 = KP.swapChain(ec, chains[picked], pair[0], pair[1]);
        const fc2 = KP.facesFromEdges(M, ec2);
        if (fc2) fc = fc2; else alert("that swap leaves no face colouring (should not happen for a chain)");
      } else {
        fc = KP.swapFaceChain(fc, chains[picked], pair[0], pair[1]);
      }
      history++; run();
    }, { class: "primary" }), h("span", { class: "small muted" }, history ? `${history} swap(s) so far — still a proper colouring: ${KP.isProperFaceColoring(M, fc) ? "yes" : "no"}` : "")));
    box.append(h("p", { class: "small muted" }, (KP.PRESETS[name] || {}).note || ""),
      illustration("Illustration. Kempe's interchange is sound — swapping two colours on a chain keeps the colouring proper — but his 1879 proof that it always repairs a pentagon was wrong. The Lean's Kempe theory is FourColor/Kempe.lean and FourColor/Chromogram.lean."));
  }
  run();
}

// ---------------------------------------------------------------- reducible
function reducibleWidget(el, cfg = {}) {
  let name = cfg.config && RD.PRESETS[cfg.config] ? cfg.config : "birkhoff-diamond";
  let C = RD.preset(name), res = RD.dReducible(C);
  let which = null, i = 0;
  const box = h("div");
  el.append(box);

  function draw(rc, inner) {
    const n = C.ring, S = 250, R = 98, cx = 125, cy = 125;
    const sv = svg("svg", { viewBox: `0 0 ${S} ${S}`, class: "diagram-svg" });
    const rpos = [...Array(n).keys()].map((i2) => { const t = -Math.PI / 2 + (2 * Math.PI * i2) / n; return [cx + R * Math.cos(t), cy + R * Math.sin(t)]; });
    // interior vertices: average of their ring neighbours, pulled towards the centre
    const ipos = C.ringEdges.map((ps) => {
      const ax = ps.reduce((s, p) => s + rpos[p][0], 0) / ps.length, ay = ps.reduce((s, p) => s + rpos[p][1], 0) / ps.length;
      return [cx + (ax - cx) * 0.45, cy + (ay - cy) * 0.45];
    });
    for (let it = 0; it < 150; it++) C.names.forEach((_, k2) => {
      const ns = [...C.ringEdges[k2].map((p) => rpos[p]), ...C.innerEdges.filter(([a, b]) => a === k2 || b === k2).map(([a, b]) => ipos[a === k2 ? b : a])];
      if (!ns.length) return;
      ipos[k2] = [ns.reduce((s, p) => s + p[0], 0) / ns.length, ns.reduce((s, p) => s + p[1], 0) / ns.length];
    });
    for (let i2 = 0; i2 < n; i2++) { const j = (i2 + 1) % n;
      sv.append(svg("line", { x1: rpos[i2][0], y1: rpos[i2][1], x2: rpos[j][0], y2: rpos[j][1], stroke: "#a59f85", "stroke-width": 2 })); }
    C.ringEdges.forEach((ps, k2) => ps.forEach((p) =>
      sv.append(svg("line", { x1: ipos[k2][0], y1: ipos[k2][1], x2: rpos[p][0], y2: rpos[p][1], stroke: "#5c5b4f", "stroke-width": 1.4 }))));
    C.innerEdges.forEach(([a, b]) =>
      sv.append(svg("line", { x1: ipos[a][0], y1: ipos[a][1], x2: ipos[b][0], y2: ipos[b][1], stroke: "#5c5b4f", "stroke-width": 1.4 })));
    rpos.forEach(([x, y], i2) => {
      sv.append(svg("circle", { cx: x, cy: y, r: 14, fill: rc ? MAP_COLORS[rc[i2]] : "#2f302a", stroke: "#1e1f1c", "stroke-width": 2 }));
      sv.append(svg("text", { x, y: y + 4, class: "slab" + (rc ? " dark" : "") }, String(i2)));
    });
    ipos.forEach(([x, y], k2) => {
      sv.append(svg("circle", { cx: x, cy: y, r: 13, fill: inner && inner[k2] >= 0 ? MAP_COLORS[inner[k2]] : "#272822", stroke: "#fd971f", "stroke-width": 2 }));
      sv.append(svg("text", { x, y: y + 4, class: "slab" + (inner && inner[k2] >= 0 ? " dark" : "") }, C.names[k2]));
    });
    return sv;
  }

  function run() {
    const lists = {
      stuck: { label: `not in the co-closure (${res.stuck.length})`, items: res.stuck },
      bad: { label: `do not extend (${res.report.length - res.nGood})`, items: res.report.filter((r) => !r.extendable) },
      good: { label: `extend directly (${res.nGood})`, items: res.report.filter((r) => r.extendable) },
    };
    which ??= ["stuck", "bad", "good"].find((k) => lists[k].items.length) || "good";
    const items = lists[which].items;
    i = items.length ? Math.min(i, items.length - 1) : 0;
    const item = items[i];
    const rc = item ? item.colorings[0] : null;
    const inner = item && item.extendable ? item.witness.inner : rc ? RD.extend(C, rc) : null;
    box.innerHTML = "";
    box.append(row(
      field("configuration", select(Object.keys(RD.PRESETS), name, (v) => { name = v; C = RD.preset(name); res = RD.dReducible(C); which = null; i = 0; run(); })),
      field("show traces that", select(Object.keys(lists), which, (v) => { which = v; i = 0; run(); }, Object.values(lists).map((l) => l.label)))),
      h("p", { class: "small muted", html: "The ring (grey) is the boundary; the orange vertices are the configuration. A colouring of the ring either extends inwards or it does not; the question is whether the ones that fail can be reached from the ones that work by Kempe flips." }),
      draw(rc, inner),
      h("div", { html: `
        <p><b>${res.nTraces}</b> ring traces in all${res.nTraces === T.ringTraceCount(C.ring) ? ` (= (3<sup>${C.ring}</sup> + 3·(−1)<sup>${C.ring}</sup>)/4, every list of ${C.ring} nonzero colours summing to c0)` : ""};
        <b>${res.nGood}</b> extend to the configuration directly.</p>
        <p>The Kempe closure loop starts from all 3<sup>${C.ring}</sup> = ${3 ** C.ring} zero-free colour lists of length ${C.ring},
        sets the ${res.nGood} good traces aside, and works on the <b>${3 ** C.ring - res.nGood}</b> colour lists that are left${3 ** C.ring - res.nGood === 633 ? ' <span class="small muted">(633 of them here — an arithmetical coincidence: these are colour lists of one ring, nothing to do with the 633 configurations of the database)</span>' : ""}.
        It throws out <b>${3 ** C.ring - res.nGood - res.treeSize}</b> of those over ${res.rounds} round(s) — each time a list has no chromogram all of whose matches are still in the set.
        What is left is the largest <code>KempeClosed</code> set disjoint from the good traces: <b>${res.treeSize}</b> list(s). Everything outside it is in the <code>KempeCoclosure</code> of the good traces.</p>
        <p><b>D-reducible</b> (every ring trace in that co-closure): ${yes(res.reducible)}${res.reducible ? "" : ` — ${res.stuck.length} trace(s) are stuck.`}</p>`}));
    if (item) {
      const grams = RD.chromogramsOf(item.trace);
      box.append(h("div", { html: `
        <div class="row steps"></div>
        <p>Trace ${i + 1} / ${items.length}: <code>${item.trace.map((c) => T.NAMES[c]).join(" ")}</code>
          — extends directly: ${yes(item.extendable)}; ${item.colorings.length} ring colouring(s) have it.</p>
        <p class="small muted">Its chromograms (${grams.length}): ${grams.slice(0, 8).map((w) => `<code>${w.map((s) => RD.GRAM_GLYPH[s]).join("")}</code>`).join(" ")}${grams.length > 8 ? " …" : ""}
          <br>A chromogram is the pattern of non-crossing Kempe chords around the ring. <code>(</code> opens a chord; <code>)</code> closes one whose two ends have the same colour and <code>]</code> closes one whose ends differ; <code>·</code> is a ring edge whose trace colour is <code>c1</code>, which opens and closes nothing (<code>matchStep</code> accepts <code>c1</code> only against <code>skip</code>). <code>matchg</code> says which traces fit a pattern, and a Kempe-closed set must answer <i>every</i> chromogram of each of its traces.</p>` }));
      const st = stepper(items.length - 1, (k2) => { i = k2; run(); }, i);
      box.querySelector(".row.steps").replaceWith(st.bar);
    }
    box.append(h("p", { class: "small muted" }, C.note || ""),
      illustration("Illustration. This computes classical D-reducibility by brute force. The Lean checks C-reducibility (`CfReducible`): a *contract* is added, the traces are those of the contracted map, and the co-closure is certified by comparing two `Ctree`s or by a bit-packed mask walk — then proved sound (`check_reducible_valid`), never searched for."));
  }
  run();
}

// ---------------------------------------------------------------- discharge
function dischargeWidget(el, cfg = {}) {
  let name = cfg.preset && DC.PRESETS[cfg.preset] ? cfg.preset : "icosahedron";
  let rule = cfg.rule === "none" ? "none" : "simple";
  let seed = 1;
  let Tri = DC.preset(name, mulberry(seed));
  const box = h("div");
  el.append(box);

  function mulberry(a) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

  function draw(res) {
    const outer = Tri.faces.reduce((a, b) => (b.length > a.length ? b : a), Tri.faces[0]);
    const pos = fitBox(tutte(Tri.nbrs, outer), 300);
    const sv = svg("svg", { viewBox: "0 0 300 300", class: "diagram-svg" });
    for (const [u, v] of Tri.edges) {
      const [x1, y1] = pos[u], [x2, y2] = pos[v];
      sv.append(svg("line", { x1, y1, x2, y2, stroke: "#3e3d32", "stroke-width": 1.2 }));
    }
    if (rule === "simple") for (const [v, w] of res.moves) {
      const [x1, y1] = pos[v], [x2, y2] = pos[w];
      sv.append(svg("line", { x1, y1, x2, y2, stroke: "#fd971f", "stroke-width": 2, "marker-end": "url(#dch)" }));
    }
    sv.append(svg("defs", {}, svg("marker", { id: "dch", viewBox: "0 0 10 10", refX: 12, refY: 5, markerWidth: 5, markerHeight: 5, orient: "auto-start-reverse" },
      svg("path", { d: "M 0 0 L 10 5 L 0 10 z", fill: "#fd971f" }))));
    for (let v = 0; v < Tri.n; v++) {
      const [x, y] = pos[v], f = rule === "simple" ? res.fifths[v] : 5 * Tri.charge[v];
      sv.append(svg("circle", { cx: x, cy: y, r: 11,
        fill: f > 0 ? "#f92672" : f < 0 ? "#3a4a5a" : "#2f302a", stroke: "#a59f85", "stroke-width": 1.2 }));
      sv.append(svg("text", { x, y: y + 4, class: "slab" }, String(Tri.degree[v])));
    }
    return sv;
  }

  function run() {
    const res = DC.discharge(Tri, rule);
    const degs = new Map();
    Tri.degree.forEach((d) => degs.set(d, (degs.get(d) || 0) + 1));
    box.innerHTML = "";
    box.append(row(
      field("triangulation", select(Object.keys(DC.PRESETS), name, (v) => { name = v; Tri = DC.preset(name, mulberry(seed)); run(); })),
      field("rule", select(["simple", "none"], rule, (v) => { rule = v; run(); })),
      name === "random" ? btn("another", () => { seed++; Tri = DC.preset("random", mulberry(seed)); run(); }) : null),
      h("p", { class: "small muted", html: "Each vertex of a triangulation of the sphere starts with charge <b>6 − degree</b>. The number in each disc is its degree; pink means positive charge, blue negative." }),
      draw(res),
      h("div", { html: `
        <p>Degrees: ${[...degs.entries()].sort((a, b) => a[0] - b[0]).map(([d, k]) => `${k}×${d}`).join(", ")}
          &nbsp;·&nbsp; V = ${Tri.n}, E = ${Tri.edges.length}, F = ${Tri.faces.length}</p>
        <p><b>Total charge = Σ (6 − deg v) = ${DC.totalCharge(Tri)}</b> — and 6V − 2E = ${DC.eulerCharge(Tri)}, which Euler's formula pins at 12 for every triangulation of the sphere. So <i>some</i> vertex is positively charged, no matter how big the map is.</p>
        ${rule === "simple" ? `<p>The illustrative rule moved charge along ${res.moves.length} edge(s); ${res.positive.length} vertex/vertices are still positive: ${res.positive.slice(0, 12).map((v) => `${v}(deg ${Tri.degree[v]}, ${res.fifths[v]}/5)`).join(", ")}${res.positive.length > 12 ? " …" : ""}. Charge is conserved, so the total is still ${res.fifths.reduce((a, b) => a + b, 0) / 5}.</p>`
          : `<p>${Tri.charge.filter((c) => c > 0).length} vertex/vertices carry positive charge before any transfer.</p>`}`}),
      h("p", { class: "small muted" }, (DC.PRESETS[name] || {}).note || ""),
      illustration("Illustration. The Lean charges the *faces* of a planar plain cubic hypermap with 60 − 10·arity and proves the total is 120 (`Hypermap.sum_dscore_transversal`) — the same count scaled by ten, in the dual picture. Its rules are thirty-two local patterns (`drule1`…`drule32`; 38 entries with multiplicity in `baseDrules`, 71 once mirrored in `theDrules`), not the one-line rule here."));
  }
  run();
}

export const INTERACTIVE = {
  "map-color": mapColorWidget, hypermap: hypermapWidget, kempe: kempeWidget,
  reducible: reducibleWidget, discharge: dischargeWidget,
};
