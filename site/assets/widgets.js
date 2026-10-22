// Interactive demos. Each widget is mount(el, config) and is self-contained.
// The drawing-heavy ones live in widgets-interactive.js; the logic they all share lives in
// traces.js / hypermap.js / planemap.js / kempe.js / reduce.js / discharge.js /
// compactness.js / layout.js, which mirror the Lean and are covered by tools/test_widgets.mjs.
import { h, svg, esc, field, row, btn, yes, select, num, illustration, stepper } from "./dom.js";
import * as T from "./traces.js";
import * as PM from "./planemap.js";
import * as CP from "./compactness.js";
import { INTERACTIVE, MAP_COLORS, TRACE_COLORS, colorDot } from "./widgets-interactive.js";

// A step's `link` may be a declaration id or an already-written route.
const nodeHref = (link) => (String(link).startsWith("#") ? String(link) : `#/node/${encodeURIComponent(link)}`);

// ---------------------------------------------------------------- outline
function outlineWidget(el, cfg = {}) {
  el.append(h("div", { class: "flow", html: (cfg.steps || []).map((s, i) =>
    `${i ? '<div class="arrow">↓</div>' : ""}<div class="step${s.hard ? " hard" : ""}">${s.link ? `<a href="${nodeHref(s.link)}">${esc(s.text)}</a>` : esc(s.text)}${s.note ? `<div class="small muted">${esc(s.note)}</div>` : ""}</div>`).join("") }));
}

// ---------------------------------------------------------------- walkthrough
// A proof outline you step through, one line at a time, with the nodes each step uses.
function walkthroughWidget(el, cfg = {}) {
  const steps = cfg.steps || [];
  const listBox = h("div", { class: "flow wt" }), detail = h("div", { class: "wtdetail" });
  const bar = h("div");
  let i = 0, all = false;
  el.append(bar, listBox, detail);
  function run() {
    bar.innerHTML = "";
    bar.append(h("div", { class: "row steps" },
      btn("⏮", () => { i = 0; run(); }),
      btn("◀ back", () => { i = Math.max(0, i - 1); run(); }, { disabled: i === 0 ? "" : null }),
      btn("next ▶", () => { i = Math.min(steps.length - 1, i + 1); run(); }, { class: "primary", disabled: i >= steps.length - 1 ? "" : null }),
      h("span", { class: "small muted" }, ` step ${i + 1} / ${steps.length}`),
      btn(all ? "step through" : "show all", () => { all = !all; run(); })));
    listBox.innerHTML = steps.map((s, j) => {
      const on = all || j === i;
      return `${j ? '<div class="arrow">↓</div>' : ""}<div class="step${s.hard ? " hard" : ""}${j === i ? " on" : ""}${on ? "" : " off"}" data-j="${j}">${s.link ? `<a href="${nodeHref(s.link)}">${esc(s.text)}</a>` : esc(s.text)}</div>`;
    }).join("");
    listBox.querySelectorAll(".step").forEach((d) => d.addEventListener("click", (ev) => { if (ev.target.tagName !== "A") { i = +d.dataset.j; run(); } }));
    const s = steps[i] || {};
    const uses = [...(s.uses || []), ...(s.link ? [s.link] : [])].filter((v, k, a) => a.indexOf(v) === k);
    detail.innerHTML = `
      ${s.note ? `<p>${esc(s.note)}</p>` : ""}
      ${s.lean ? `<pre class="lean"><span class="var">${esc(s.lean)}</span></pre>` : ""}
      ${uses.length ? `<div class="small"><b>Nodes used here:</b> <span class="deps">${uses.map((u) => `<a href="${nodeHref(u)}">${esc(String(u).replace(/^#\/node\//, ""))}</a>`).join("")}</span></div>` : ""}`;
  }
  run();
}

// ---------------------------------------------------------------- trace-bits
// One number per trace set: the colourings of a ring of n faces, their traces, and the
// base-3 index Bulk/Digits.lean stores them under.
function traceBitsWidget(el, cfg = {}) {
  let n = Math.min(7, Math.max(2, cfg.n ?? 4));
  let ring = null;
  const box = h("div");
  el.append(box);
  const reset = () => { ring = Array.from({ length: n }, (_, i) => (i % 2 === 0 ? T.C1 : T.C2)); if (ring[n - 1] === ring[0]) ring[n - 1] = T.C3; };
  reset();

  function ringSvg() {
    const R = 62, cx = 95, cy = 95, S = 190;
    const g = svg("svg", { viewBox: `0 0 ${S} ${S}`, class: "diagram-svg ring" });
    const pos = ring.map((_, i) => { const t = -Math.PI / 2 + (2 * Math.PI * i) / n; return [cx + R * Math.cos(t), cy + R * Math.sin(t)]; });
    const et = T.trace(ring);
    // trace marks sit between consecutive faces
    for (let i = 0; i < n; i++) {
      const j = (i + 1) % n;
      const mx = (pos[i][0] + pos[j][0]) / 2, my = (pos[i][1] + pos[j][1]) / 2;
      const ux = (mx - cx), uy = (my - cy), m = Math.hypot(ux, uy) || 1;
      g.append(svg("line", { x1: pos[i][0], y1: pos[i][1], x2: pos[j][0], y2: pos[j][1], stroke: TRACE_COLORS[et[i]], "stroke-width": 3 }));
      g.append(svg("text", { x: mx + (ux / m) * 15, y: my + (uy / m) * 15 + 4, class: "slab" }, T.NAMES[et[i]]));
    }
    ring.forEach((c, i) => {
      const [x, y] = pos[i];
      g.append(svg("circle", { cx: x, cy: y, r: 16, fill: MAP_COLORS[c], stroke: "#1e1f1c", "stroke-width": 2, class: "pick",
        onclick: () => { ring[i] = (ring[i] + 1) % 4; run(); } }));
      g.append(svg("text", { x, y: y + 4, class: "slab dark" }, String(i)));
    });
    return g;
  }

  function run() {
    const m = n - 1;
    const et = T.trace(ring);
    const proper = ring.every((c, i) => c !== ring[(i + 1) % n]);
    const idx = T.indexOf(m, et);
    const back = T.traceOf(m, idx);
    const roundTrip = JSON.stringify(back) === JSON.stringify(et);
    const space = T.indexSpace(n);
    const real = T.popCount(T.ringTraceMask(n));
    const digits = T.partialOf(m, idx).map((c, k) => `${T.digitOfColour(c)}·3<sup>${k}</sup>`).join(" + ");
    box.innerHTML = "";
    box.append(
      row(field("ring size n", num(n, 2, 7, (v) => { n = Math.min(7, Math.max(2, v)); reset(); run(); }))),
      h("p", { class: "small muted", html: "Click a face to recolour it. The colour on each arc is the <b>trace</b> entry: the sum of the two face colours, which is nonzero exactly when the two faces differ." }),
      ringSvg(),
      h("div", { html: `
        <p>face colours <code>${ring.map((c) => T.NAMES[c]).join(" ")}</code> — proper ring colouring: ${yes(proper)}</p>
        <p><code>trace</code> = <code>${et.map((c) => T.NAMES[c]).join(" ")}</code>, sum = <code>${T.NAMES[T.sum(et)]}</code>
        <span class="small muted">(a trace always sums to 0, so the last entry is redundant: <code>completeTrace</code> puts it back)</span></p>
        <p><code>untrace ${T.NAMES[ring[0]]}</code> of that trace = <code>${T.untrace(ring[0], et).map((c) => T.NAMES[c]).join(" ")}</code> — recovers the colouring: ${yes(JSON.stringify(T.untrace(ring[0], et)) === JSON.stringify(ring))}</p>
        <h4>The index</h4>
        <p class="small muted">Only the first ${m} entries are stored. Each is a base-3 digit (<code>digitOfColour</code>: c1↦0, c2↦1, c3↦2), so a trace is one number below 3<sup>${m}</sup> = ${space}, and a <i>set</i> of traces is one number with ${space} bits.</p>
        <p><code>indexOf ${m}</code> = ${digits || "0"} = <b>${idx}</b>; <code>traceOf ${m} ${idx}</code> = <code>${back.map((c) => T.NAMES[c]).join(" ")}</code> — round trip: ${yes(roundTrip)}</p>
        <p>${real} of the ${space} indices are really ring traces (the other ${space - real} have a closing colour of c0): ${yes(T.isRingTraceIndex(n, idx), "this one is", "this one is not")}</p>
        <p class="small muted">Canonical form <code>evenNormTail</code> = <code>${T.evenNormTail(et).map((c) => T.NAMES[c]).join(" ") || "—"}</code>, the form the reducibility check compares.</p>`}),
      h("details", {}, h("summary", { class: "small" }, `the ${space} indices`),
        h("div", { class: "scroll" }, h("div", { class: "strip bits" },
          [...Array(space).keys()].map((i) => h("span", {
            class: "cell bit" + (i === idx ? " now" : "") + (T.isRingTraceIndex(n, i) ? " done" : ""),
            title: `${i}: ${T.traceOf(m, i).map((c) => T.NAMES[c]).join(" ")}`,
            onclick: () => { ring = T.untrace(ring[0], T.traceOf(m, i)); run(); },
          }, String(i)))))),
      illustration("Illustration. The Lean packs these bits into one `Nat` and operates on it with shifts and masks (FourColor/Bulk/); the arithmetic here is the same, the representation is not."));
  }
  run();
}

// ---------------------------------------------------------------- region-lab
// IsOpenRegion / regionClosure / IsConnectedRegion / border / notCorner, on regions that
// are unions of cells of a line arrangement.
function regionLabWidget(el, cfg = {}) {
  let name = cfg.region && PM.REGION_PRESETS[cfg.region] ? cfg.region : "open-square";
  const show = cfg.show || ["open", "closure", "connected"];
  const box = h("div");
  let picked = null;
  el.append(box);

  function draw(P) {
    const { K, regions } = P;
    const S = 260, pad = 26;
    const xs = K.cells.map((c) => c.x), ys = K.cells.map((c) => c.y);
    const x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
    const sx = (x) => pad + ((x - x0) / Math.max(1e-9, x1 - x0)) * (S - 2 * pad);
    const sy = (y) => S - pad - ((y - y0) / Math.max(1e-9, y1 - y0)) * (S - 2 * pad);
    const g = svg("svg", { viewBox: `0 0 ${S} ${S}`, class: "diagram-svg" });
    // grid lines of the arrangement
    for (const x of K.xs) g.append(svg("line", { x1: sx(x), y1: 4, x2: sx(x), y2: S - 4, stroke: "#3e3d32", "stroke-dasharray": "3 3" }));
    for (const y of K.ys) g.append(svg("line", { x1: 4, y1: sy(y), x2: S - 4, y2: sy(y), stroke: "#3e3d32", "stroke-dasharray": "3 3" }));
    const closureKeys = regions.map((r) => new Set(PM.closureCells(K, r.cells).map(K.key)));
    const memberKeys = regions.map((r) => new Set(r.cells.map(K.key)));
    for (const c of K.cells) {
      const k = K.key(c);
      const inWhich = memberKeys.findIndex((s) => s.has(k));
      const inClos = closureKeys.filter((s) => s.has(k)).length;
      const fill = inWhich >= 0 ? MAP_COLORS[inWhich % MAP_COLORS.length] : null;
      const px = sx(c.x), py = sy(c.y);
      if (c.dim === 2) {
        const w = Math.abs(sx(c.x + 0.26) - px) * 2 || 10;
        if (fill) g.append(svg("rect", { x: px - 13, y: py - 13, width: 26, height: 26, fill, opacity: 0.65, rx: 3 }));
      } else {
        if (fill) g.append(svg("circle", { cx: px, cy: py, r: c.dim === 1 ? 6 : 5, fill, opacity: 0.9 }));
      }
      g.append(svg("circle", { cx: px, cy: py, r: c.dim === 0 ? 4.5 : 3, class: "pick",
        fill: inWhich >= 0 ? "#f8f8f2" : show.includes("corner") && inClos >= 3 ? "var(--pink)" : "#75715e",
        stroke: picked === k ? "#fd971f" : "none", "stroke-width": 2.5,
        onclick: () => { picked = k; run(); } }));
    }
    return g;
  }

  function run() {
    const P = PM.presetRegions(name);
    const { K, regions } = P;
    picked ??= K.key(K.cells.find((c) => c.dim === 0 && c.x === 0 && c.y === 0) || K.cells[0]);
    const pickedCell = K.cells.find((c) => K.key(c) === picked);
    const lines = [];
    for (const r of regions) {
      const w = PM.openWitness(K, r.cells);
      const comps = PM.cellComponents(K, r.cells);
      const bits = [];
      if (show.includes("open")) bits.push(`<code>IsOpenRegion</code>: ${yes(!w)}${w ? ` <span class="small muted">— the point (${w.cell.x}, ${w.cell.y}) is in the region, but every rectangle around it meets (${w.outside.x}, ${w.outside.y}), which is not</span>` : ""}`);
      if (show.includes("connected")) bits.push(`<code>IsConnectedRegion</code>: ${yes(comps.length <= 1)}${comps.length > 1 ? ` <span class="small muted">— ${comps.length} pieces</span>` : ""}`);
      if (show.includes("closure")) bits.push(`<code>regionClosure</code> adds ${PM.closureCells(K, r.cells).length - r.cells.length} boundary cell(s) to the ${r.cells.length} of the region`);
      lines.push(`<li><b>${esc(r.name)}</b> ${colorDot(regions.indexOf(r) % MAP_COLORS.length)}<ul class="tight">${bits.map((b) => `<li>${b}</li>`).join("")}</ul></li>`);
    }
    let extra = "";
    if (show.includes("border") && regions.length >= 2) {
      const b = PM.borderCells(K, regions[0].cells, regions[1].cells);
      extra += `<p><code>border m z₁ z₂</code> of ${esc(regions[0].name)} and ${esc(regions[1].name)} is ${b.length} cell(s): ${b.map((c) => `(${c.x}, ${c.y})`).join(", ") || "empty"}.</p>`;
    }
    if (show.includes("corner")) {
      const counts = K.cells.map((c) => PM.closureCount(K, regions.map((r) => r.cells), c));
      const corners = K.cells.filter((c, i) => counts[i] >= 3);
      extra += `<p><code>notCorner m</code> leaves out the ${corners.length} point(s) lying in three or more region closures: ${corners.map((c) => `(${c.x}, ${c.y})`).join(", ") || "none"}.</p>`;
    }
    const pc = pickedCell ? PM.closureCount(K, regions.map((r) => r.cells), pickedCell) : 0;
    box.innerHTML = "";
    box.append(
      row(field("region", select(Object.keys(PM.REGION_PRESETS), name, (v) => { name = v; picked = null; run(); }))),
      h("p", { class: "small muted" }, P.note),
      draw(P),
      h("div", { html: `<ul class="tight">${lines.join("")}</ul>${extra}
        ${pickedCell ? `<p class="small">Selected point (${pickedCell.x}, ${pickedCell.y}): in the closure of <b>${pc}</b> of the ${regions.length} region(s) — <code>cornerMap</code> keeps ${pc}, so it ${pc <= 2 ? "is" : "is not"} in <code>notCorner</code>.</p>` : ""}`}),
      illustration("Illustration. The Lean quantifies over all regions of ℝ²; this model only covers regions built from the dashed lines, where openness, closure and connectedness are decidable."));
  }
  run();
}

// ---------------------------------------------------------------- compactness
function compactnessWidget(el, cfg = {}) {
  const gridName = cfg.preset && PM.GRID_PRESETS[cfg.preset] ? cfg.preset : "nonvacuity";
  const g = PM.presetGrid(gridName);
  const place = ([x, y]) => [x + g.w / 2, y + g.h / 2];
  const ns = CP.interestingLevels(g, 800, place).slice(0, Math.max(2, cfg.n ?? 6));
  const ch = CP.chain(g, ns, 4, place);
  const regions = PM.regionsOf(g);
  const lim = CP.pigeonholeLimit(ch, regions);
  let i = ch.length - 1;
  const box = h("div");
  el.append(box);

  function draw(level) {
    const cell = 26, S = g.w * cell, H = g.h * cell;
    const sv = svg("svg", { viewBox: `0 0 ${S} ${H}`, class: "diagram-svg map", style: `max-width:${Math.min(360, S * 1.3)}px` });
    for (let r = 0; r < g.h; r++) for (let c = 0; c < g.w; c++) {
      const id = PM.at(g, c, r), on = id != null && level.regions.includes(id);
      const col = on && level.col ? level.col[id] : null;
      sv.append(svg("rect", { x: c * cell, y: r * cell, width: cell, height: cell,
        fill: id == null ? "#1e1f1c" : col != null ? MAP_COLORS[col] : "#2f302a",
        opacity: on ? 1 : 0.45, stroke: "#1e1f1c", "stroke-width": 1 }));
      if (id != null) sv.append(svg("text", { x: c * cell + cell / 2, y: r * cell + cell / 2 + 4, class: "slab" + (col != null ? " dark" : "") }, id));
    }
    for (const [x, y] of level.points) {
      if (x < 0 || y < 0 || x > g.w || y > g.h) continue;
      sv.append(svg("circle", { cx: x * cell, cy: y * cell, r: 3.2, fill: "#f8f8f2", stroke: "#1e1f1c" }));
    }
    return sv;
  }

  function run() {
    const level = ch[i];
    box.innerHTML = "";
    const st = stepper(ch.length - 1, (k) => { i = k; run(); }, i);
    box.append(
      h("p", { class: "small muted", html: `Every region of a <code>SimpleMap</code> is open, so it contains one of the countably many scaled grid points <code>stdPoint i = (a/2^s, b/2^s)</code> (white dots). <code>pmap m n</code> keeps the regions met by the first <code>n</code> of them — a <i>finite</i> simple map, which the finite theorem colours.` }),
      st.bar,
      h("p", {}, h("b", {}, `n = ${level.n}`), ` — ${level.regions.length} of ${regions.length} regions met`),
      draw(level),
      h("div", { class: "scroll" }, h("table", { class: "t" },
        h("tr", {}, h("th", {}, "n"), regions.map((r) => h("th", {}, r))),
        ch.map((l, k) => h("tr", { class: k === i ? "on" : null },
          h("th", {}, String(l.n)),
          regions.map((r) => h("td", { class: l.col && l.col[r] != null ? "bit one" : "" },
            l.col && l.col[r] != null ? String(l.col[r]) : "—")))))),
      h("div", { html: lim.limit
        ? `<p><b>The limit.</b> Narrowing the levels one region at a time leaves ${lim.levels.length} level(s) (n = ${lim.levels.map((l) => l.n).join(", ")}) on which every region keeps the same colour: ${regions.map((r) => `${r}↦${lim.limit[r]}`).join(", ")}. That colouring is a colouring of the whole map: ${yes(CP.limitValid(g, lim.limit))}</p>
           <p class="small muted">The Lean does not narrow finitely many times: it takes an ultrafilter refining <code>Filter.atTop</code>, which fixes a limit colour for every grid point at once, and every pairwise constraint then holds in the limit (<code>compactness_extension</code>).</p>`
        : `<p class="err">No level that meets every region has a four-colouring, so there is no limit to take. (That is the point of the <code>islands</code> map: one of its regions is in two pieces, so it is not a <code>SimpleMap</code> and the theorem does not apply to it.)</p>` }),
      illustration("Illustration. The map here is finite, so the limit is reached by pigeonhole; the argument matters because the real map need not be."));
  }
  run();
}

const REGISTRY = { outline: outlineWidget, walkthrough: walkthroughWidget, "trace-bits": traceBitsWidget,
  "region-lab": regionLabWidget, compactness: compactnessWidget, ...INTERACTIVE };

export function mountWidget(container, spec) {
  const box = h("div", { class: "widget" });
  if (spec.title) box.append(h("h3", {}, spec.title));
  container.append(box);
  const f = REGISTRY[spec.type];
  if (!f) { box.append(h("p", { class: "err" }, `unknown widget ${spec.type}`)); return; }
  try { f(box, spec.config || {}); } catch (e) { box.append(h("p", { class: "err" }, e.message)); }
}
export const WIDGET_TYPES = Object.keys(REGISTRY);
