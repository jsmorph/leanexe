// The network map and the one-line diagram of the console as SVG text, on the 820 × 560 canvas of
// Demos/LineRating/console.md.  Both colour each line by its current over the rating that colours
// it and label it with the same text.  The map adds line monitors, weather stations with wind
// arrows, and the sites' outputs, and the one-line diagram draws the 9 buses in the standard
// arrangement of the WSCC system with its transformers, generators, and loads.

import { esc } from "./chart.js";
import { BRANCHES, LINES, SITES } from "./network.js";
import { STATIONS } from "./weather.js";

export const COLOURS = { low: "#5b697b", high: "#b86208", over: "#9f1d1d", wind: "#2c6aa8" };

export const colourOf = ratio => (ratio > 0.95 ? COLOURS.over : ratio >= 0.8 ? COLOURS.high : COLOURS.low);

const LABEL_AT = { "4-5": [150, 448], "4-6": [520, 440], "5-7": [196, 252], "6-9": [486, 238],
  "7-8": [248, 40], "8-9": [500, 66] };

const SITE_LABEL = {
  birch: { x: 136, y: 172, anchor: "end" }, hollis: { x: 386, y: 112, anchor: "start" },
  cedar: { x: 706, y: 180, anchor: "start" }, elm: { x: 192, y: 360, anchor: "end" },
  fairview: { x: 656, y: 396, anchor: "start" }, alder: { x: 448, y: 484, anchor: "start" },
};

const STATION_LABEL = { hollis: [484, 172], cedar: [682, 328], elm: [22, 500] };

function textBox(x, y, lines, o = {}) {
  const width = Math.max(...lines.map(l => l.text.length)) * 6.3 + 14;
  const height = lines.length * 15 + 6;
  const parts = [`<rect x="${x}" y="${y}" width="${width.toFixed(0)}" height="${height}" rx="5" fill="${o.fill ?? "#ffffff"}" stroke="${o.stroke ?? "#d3d8df"}" stroke-width="${o.strokeWidth ?? 1}"/>`];
  lines.forEach((l, i) => parts.push(`<text x="${x + 7}" y="${y + 15 + 15 * i}" class="map-label${l.mono ? " mono" : ""}"${l.bold ? ' font-weight="600"' : ""}${l.colour ? ` fill="${l.colour}"` : ""}>${esc(l.text)}</text>`));
  return parts.join("");
}

const pathOf = pts => pts.map(([x, y], i) => `${i ? "L" : "M"} ${x} ${y}`).join(" ");

/** Each line's halo, its stroke coloured by current over rating, and its hit area, along the
points `paths[l]`. */
function drawLines(parts, m, paths) {
  LINES.forEach((line, l) => {
    const d = pathOf(paths[l]);
    const v = m.lines[l];
    if (v.hot) parts.push(`<path d="${d}" fill="none" stroke="#f4c7c7" stroke-width="16" stroke-linecap="round" stroke-linejoin="round"/>`);
    else if (l === m.selected) parts.push(`<path d="${d}" fill="none" stroke="#f4d9b8" stroke-width="14" stroke-linecap="round" stroke-linejoin="round"/>`);
    const ratio = v.rating ? v.current / v.rating : Infinity;
    const width = ratio > 0.95 ? 6 : ratio >= 0.8 ? 5 : 4;
    const dash = v.open ? ' stroke-dasharray="4 6"' : "";
    parts.push(`<path d="${d}" fill="none" stroke="${colourOf(ratio)}" stroke-width="${width}" stroke-linecap="round" stroke-linejoin="round"${dash} data-stroke="${l}"/>`);
    parts.push(`<path d="${d}" fill="none" stroke="transparent" stroke-width="22" class="hit" data-line="${l}"><title>Select line ${line.id}</title></path>`);
  });
}

/** Each line's label of current, rating, and share at `at(line)`, [x, y, up], the top left of
the box, or its bottom left when `up`. */
function drawLabels(parts, m, at) {
  LINES.forEach((line, l) => {
    const v = m.lines[l];
    const [x, y, up] = at(line);
    const ratio = v.rating ? Math.round((100 * v.current) / v.rating) : null;
    const amps = `${fmt(v.current)} / ${v.rating ? fmt(v.rating) : "no rating"} A${ratio === null ? "" : ` · ${ratio} %`}`;
    const rows = l === m.selected
      ? [{ text: `${line.id} ${line.name} · selected`, bold: true }, { text: amps, mono: true },
        ...(v.hot ? [{ text: `conductor ${v.temp.toFixed(1)} °C`, mono: true, colour: COLOURS.over }] : [])]
      : [{ text: `${line.id} · ${amps}`, mono: true }];
    const top = up ? y - (rows.length * 15 + 6) : l === m.selected ? y - 18 : y;
    const style = l === m.selected
      ? { fill: v.hot ? "#fbeaea" : "#fff6ec", stroke: v.hot ? COLOURS.over : COLOURS.high, strokeWidth: 1.5 }
      : v.hot ? { fill: "#fbeaea", stroke: COLOURS.over } : {};
    parts.push(textBox(x, top, rows, style));
  });
}

/** The map for the model `m`: `lines`, one per line of `LINES`, each { current, rating, temp,
hot }; `selected`, an index; `sites`, MW by site id and transformer loading; `stations`, each {
ambient, wind, from }; and the toggles `wind`, `sensors`, and `static`. */
export function mapSvg(m) {
  const parts = [];
  parts.push(`<rect width="820" height="560" rx="6" fill="#f3f5f7"/>`);
  parts.push(`<g stroke="#e1e5ea">${[112, 224, 336, 448].map(y => `<path d="M 0 ${y} L 820 ${y}"/>`).join("")}${[164, 328, 492, 656].map(x => `<path d="M ${x} 0 L ${x} 560"/>`).join("")}</g>`);
  parts.push(`<path d="M 0 262 C 110 236, 200 292, 300 262 S 470 214, 560 246 S 700 312, 820 290" fill="none" stroke="#c9dbeb" stroke-width="7" stroke-linecap="round"/>`);
  parts.push(`<path d="M 372 0 L 356 210 L 398 560" fill="none" stroke="#cdd3db" stroke-width="1.5" stroke-dasharray="6 5"/>`);
  parts.push(`<path d="M 0 448 L 820 422" fill="none" stroke="#cdd3db" stroke-width="1.5" stroke-dasharray="6 5"/>`);
  drawLines(parts, m, LINES.map(line => line.path));
  if (m.sensors) {
    parts.push(`<g fill="#ffffff" stroke="#17202b" stroke-width="1.5">${LINES.map(line => `<circle cx="${line.monitor[0]}" cy="${line.monitor[1]}" r="5"/>`).join("")}</g>`);
  }
  for (const s of SITES) {
    if (s.kind === "generator") {
      parts.push(`<rect x="${s.x - 10}" y="${s.y - 10}" width="20" height="20" rx="3" fill="#17202b"/><text x="${s.x}" y="${s.y + 4}" text-anchor="middle" fill="#ffffff" class="map-label" font-weight="600">G</text>`);
    } else {
      parts.push(`<rect x="${s.x - 8}" y="${s.y - 8}" width="16" height="16" rx="2" fill="#ffffff" stroke="#17202b" stroke-width="2"/>`);
    }
    const at = SITE_LABEL[s.id];
    const lines = m.sites[s.id];
    lines.forEach((text, i) => parts.push(`<text x="${at.x}" y="${at.y + 14 * i}" text-anchor="${at.anchor}" class="map-label"${i === 0 ? ' fill="#17202b"' : ' fill="#3d4756"'}>${i === 0 ? `<tspan font-weight="600">${esc(text[0])}</tspan>${esc(text[1])}` : esc(text)}</text>`));
  }
  STATIONS.forEach((st, i) => {
    if (m.sensors) parts.push(`<path d="M ${st.x} ${st.y - 8} L ${st.x + 8} ${st.y} L ${st.x} ${st.y + 8} L ${st.x - 8} ${st.y} Z" fill="${COLOURS.wind}"/>`);
    if (!m.wind) return;
    const w = m.stations[i];
    const to = ((w.from + 180) * Math.PI) / 180;
    const len = 18 + 6 * Math.min(w.wind, 5);
    const x2 = st.x + len * Math.sin(to);
    const y2 = st.y - len * Math.cos(to);
    parts.push(`<path d="M ${st.x} ${st.y} L ${x2.toFixed(1)} ${y2.toFixed(1)}" stroke="${COLOURS.wind}" stroke-width="2" marker-end="url(#wind-head)"/>`);
    const [lx, ly] = STATION_LABEL[st.id];
    parts.push(`<text x="${lx}" y="${ly}" class="map-label" fill="#1f4f80"><tspan font-weight="600">${esc(st.name)}</tspan> ${esc(w.ambient.toFixed(1))} °C</text>`);
    parts.push(`<text x="${lx}" y="${ly + 14}" class="map-label" fill="#1f4f80">${esc(w.wind.toFixed(1))} m/s from ${esc(String(Math.round(w.from)).padStart(3, "0"))}°</text>`);
  });
  drawLabels(parts, m, line => LABEL_AT[line.id]);
  parts.push(legend(m));
  parts.push(`<g stroke="#17202b" stroke-width="1.5" fill="none"><path d="M 704 536 L 784 536"/><path d="M 704 531 L 704 541"/><path d="M 744 533 L 744 539"/><path d="M 784 531 L 784 541"/><path d="M 790 20 L 790 46"/><path d="M 784 28 L 790 20 L 796 28"/></g>`);
  parts.push(`<text x="726" y="526" class="map-label" fill="#3d4756">0–20 km</text><text x="801" y="36" class="map-label" font-weight="600">N</text>`);
  const defs = `<defs><marker id="wind-head" orient="auto" markerWidth="6" markerHeight="6" refX="3" refY="3"><path d="M0 0 L6 3 L0 6 Z" fill="${COLOURS.wind}"/></marker></defs>`;
  return `<svg viewBox="0 0 820 560" role="img" aria-label="${esc(m.description)}" class="map" fill="#17202b">${defs}${parts.join("")}</svg>`;
}

function legend(m) {
  const rows = [
    [COLOURS.low, 4, "below 80 %"], [COLOURS.high, 5, "80–95 %"], [COLOURS.over, 6, "above 95 %"],
  ];
  const parts = [`<rect x="16" y="16" width="220" height="${m.sensors ? 116 : 98}" rx="6" fill="#ffffff" stroke="#d3d8df"/>`,
    `<text x="26" y="34" class="map-label" font-weight="600">Current ÷ ${m.static ? "static rating, 1,025 A" : "dynamic rating"}</text>`];
  rows.forEach(([c, w, t], i) => parts.push(`<path d="M 26 ${48 + 16 * i} L 48 ${48 + 16 * i}" stroke="${c}" stroke-width="${w}"/><text x="56" y="${52 + 16 * i}" class="map-label">${t}</text>`));
  parts.push(`<path d="M 26 ${96} L 48 ${96}" stroke="#f4c7c7" stroke-width="8"/><text x="56" y="100" class="map-label">conductor above T_max</text>`);
  if (m.sensors) {
    parts.push(`<circle cx="31" cy="116" r="4.5" fill="#ffffff" stroke="#17202b" stroke-width="1.5"/><text x="42" y="120" class="map-label">line monitor</text>`);
  }
  if (m.sensors && !m.oneLine) {
    parts.push(`<path d="M 128 110 L 134 116 L 128 122 L 122 116 Z" fill="${COLOURS.wind}"/><text x="140" y="120" class="map-label">weather station</text>`);
  }
  return parts.join("");
}

const fmt = x => Math.round(x).toLocaleString("en-US");

/** The one-line diagram's layout: each bus's position and the direction of its bar, each
branch's points from its first bus to its second, the transformers' symbols, the generators and
loads, and each line's label anchor. */
export const ONE_LINE = {
  buses: {
    1: { x: 410, y: 490, vertical: false }, 2: { x: 100, y: 170, vertical: true },
    3: { x: 720, y: 170, vertical: true }, 4: { x: 410, y: 420, vertical: false },
    5: { x: 220, y: 320, vertical: false }, 6: { x: 600, y: 320, vertical: false },
    7: { x: 220, y: 170, vertical: true }, 8: { x: 410, y: 170, vertical: true },
    9: { x: 600, y: 170, vertical: true },
  },
  labels: { "4-5": [150, 400], "4-6": [470, 400], "5-7": [14, 270], "6-9": [608, 236],
    "7-8": [244, 152, true], "8-9": [444, 152, true] },
  generators: { 1: { x: 410, y: 528, site: "alder" }, 2: { x: 45, y: 170, site: "birch" },
    3: { x: 775, y: 170, site: "cedar" } },
  loads: { 5: { x: 205, site: "elm", side: "left" }, 6: { x: 615, site: "fairview", side: "right" },
    8: { x: 410, site: "hollis", side: "right" } },
};

/** The points of branch `b` in the one-line diagram, from its first bus to its second. */
export function oneLinePath(b) {
  const a = ONE_LINE.buses[b.from];
  const c = ONE_LINE.buses[b.to];
  return [[a.x, a.y], [c.x, c.y]];
}

const SITE_TEXT = {
  alder: { x: 432, y: 532, anchor: "start" }, birch: { x: 20, y: 226, anchor: "start" },
  cedar: { x: 800, y: 132, anchor: "end" }, elm: { x: 195, y: 372, anchor: "end" },
  fairview: { x: 625, y: 372, anchor: "start" }, hollis: { x: 420, y: 236, anchor: "start" },
};

/** The one-line diagram for the model `m` of `mapSvg`: the buses, the lines coloured and
labelled as on the map, the transformers with their loading, the generators, and the loads. */
export function oneLineSvg(m) {
  const parts = [`<rect width="820" height="560" rx="6" fill="#f3f5f7"/>`];
  for (const b of BRANCHES.filter(x => x.mva)) {
    const [[x1, y1], [x2, y2]] = oneLinePath(b);
    const [mx, my] = [(x1 + x2) / 2, (y1 + y2) / 2];
    const along = x1 === x2 ? [0, 8] : [8, 0];
    parts.push(`<path d="M ${x1} ${y1} L ${x2} ${y2}" stroke="#17202b" stroke-width="2"/>`);
    parts.push(`<circle cx="${mx - along[0]}" cy="${my - along[1]}" r="9" fill="#f3f5f7" stroke="#17202b" stroke-width="2"/>`);
    parts.push(`<circle cx="${mx + along[0]}" cy="${my + along[1]}" r="9" fill="none" stroke="#17202b" stroke-width="2"/>`);
    const t = m.transformers?.[b.name] ?? b.name;
    parts.push(x1 === x2
      ? `<text x="${mx + 16}" y="${my + 4}" class="map-label" fill="#3d4756">${esc(t)}</text>`
      : `<text x="${mx}" y="${my + 26}" text-anchor="middle" class="map-label" fill="#3d4756">${esc(t)}</text>`);
  }
  drawLines(parts, m, LINES.map(oneLinePath));
  if (m.sensors) {
    parts.push(`<g fill="#ffffff" stroke="#17202b" stroke-width="1.5">${LINES.map(line => {
      const [[x1, y1], [x2, y2]] = oneLinePath(line);
      return `<circle cx="${(x1 + x2) / 2}" cy="${(y1 + y2) / 2}" r="5"/>`;
    }).join("")}</g>`);
  }
  for (const [bus, g] of Object.entries(ONE_LINE.generators)) {
    const b = ONE_LINE.buses[bus];
    parts.push(b.vertical
      ? `<path d="M ${g.x} ${g.y} L ${b.x} ${b.y}" stroke="#17202b" stroke-width="2"/>`
      : `<path d="M ${b.x} ${b.y} L ${g.x} ${g.y}" stroke="#17202b" stroke-width="2"/>`);
    parts.push(`<circle cx="${g.x}" cy="${g.y}" r="14" fill="#17202b"/><text x="${g.x}" y="${g.y + 4}" text-anchor="middle" fill="#ffffff" class="map-label" font-weight="600">G</text>`);
  }
  for (const [bus, d] of Object.entries(ONE_LINE.loads)) {
    const b = ONE_LINE.buses[bus];
    const y0 = b.vertical ? b.y + 22 : b.y;
    parts.push(`<path d="M ${d.x} ${y0} L ${d.x} ${y0 + 34}" stroke="#17202b" stroke-width="2" marker-end="url(#load-head)"/>`);
  }
  for (const [bus, b] of Object.entries(ONE_LINE.buses)) {
    parts.push(b.vertical
      ? `<path d="M ${b.x} ${b.y - 22} L ${b.x} ${b.y + 22}" stroke="#17202b" stroke-width="6"/>`
      : `<path d="M ${b.x - 28} ${b.y} L ${b.x + 28} ${b.y}" stroke="#17202b" stroke-width="6"/>`);
    parts.push(b.vertical
      ? `<text x="${b.x + 8}" y="${b.y + 36}" class="map-label" font-weight="600">Bus ${bus}</text>`
      : `<text x="${b.x + 34}" y="${b.y + (bus === "4" ? 16 : -6)}" class="map-label" font-weight="600">Bus ${bus}</text>`);
  }
  for (const s of SITES) {
    const at = SITE_TEXT[s.id];
    const [first, ...rest] = m.sites[s.id];
    parts.push(`<text x="${at.x}" y="${at.y}" text-anchor="${at.anchor}" class="map-label"><tspan font-weight="600">${esc(first[0])}</tspan>${esc(first[1])}</text>`);
    rest.filter(t => !/^T\d/.test(t)).forEach((t, i) => parts.push(`<text x="${at.x}" y="${at.y + 14 * (i + 1)}" text-anchor="${at.anchor}" class="map-label" fill="#3d4756">${esc(t.split(" · T")[0])}</text>`));
  }
  drawLabels(parts, m, line => ONE_LINE.labels[line.id]);
  parts.push(legend({ ...m, oneLine: true }));
  const defs = `<defs><marker id="load-head" orient="auto" markerWidth="8" markerHeight="8" refX="4" refY="4"><path d="M0 0 L8 4 L0 8 Z" fill="#17202b"/></marker></defs>`;
  return `<svg viewBox="0 0 820 560" role="img" aria-label="${esc(m.description.replace("Map of", "One-line diagram of"))}" class="map" fill="#17202b">${defs}${parts.join("")}</svg>`;
}
