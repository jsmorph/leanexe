// The network map of the console as SVG text, on the 820 × 560 canvas of
// Demos/LineRating/console.md, with each line coloured by its current over the rating that
// colours it, line monitors, weather stations with wind arrows, and the sites' outputs.

import { esc } from "./chart.js";
import { LINES, SITES } from "./network.js";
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
  LINES.forEach((line, l) => {
    const d = pathOf(line.path);
    const v = m.lines[l];
    if (v.hot) parts.push(`<path d="${d}" fill="none" stroke="#f4c7c7" stroke-width="16" stroke-linecap="round" stroke-linejoin="round"/>`);
    else if (l === m.selected) parts.push(`<path d="${d}" fill="none" stroke="#f4d9b8" stroke-width="14" stroke-linecap="round" stroke-linejoin="round"/>`);
    const ratio = v.rating ? v.current / v.rating : Infinity;
    const width = ratio > 0.95 ? 6 : ratio >= 0.8 ? 5 : 4;
    const dash = v.open ? ' stroke-dasharray="4 6"' : "";
    parts.push(`<path d="${d}" fill="none" stroke="${colourOf(ratio)}" stroke-width="${width}" stroke-linecap="round" stroke-linejoin="round"${dash}/>`);
    parts.push(`<path d="${d}" fill="none" stroke="transparent" stroke-width="22" class="hit" data-line="${l}"><title>Select line ${line.id}</title></path>`);
  });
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
  LINES.forEach((line, l) => {
    const v = m.lines[l];
    const [x, y] = LABEL_AT[line.id];
    const ratio = v.rating ? Math.round((100 * v.current) / v.rating) : null;
    const amps = `${fmt(v.current)} / ${v.rating ? fmt(v.rating) : "no rating"} A${ratio === null ? "" : ` · ${ratio} %`}`;
    if (l === m.selected) {
      const lines = [{ text: `${line.id} ${line.name} · selected`, bold: true }, { text: amps, mono: true }];
      if (v.hot) lines.push({ text: `conductor ${v.temp.toFixed(1)} °C`, mono: true, colour: COLOURS.over });
      parts.push(textBox(x, y - 18, lines, { fill: v.hot ? "#fbeaea" : "#fff6ec", stroke: v.hot ? COLOURS.over : COLOURS.high, strokeWidth: 1.5 }));
    } else {
      parts.push(textBox(x, y, [{ text: `${line.id} · ${amps}`, mono: true }], v.hot ? { fill: "#fbeaea", stroke: COLOURS.over } : {}));
    }
  });
  parts.push(legend(m));
  parts.push(`<g stroke="#17202b" stroke-width="1.5" fill="none"><path d="M 704 536 L 784 536"/><path d="M 704 531 L 704 541"/><path d="M 744 533 L 744 539"/><path d="M 784 531 L 784 541"/><path d="M 790 20 L 790 46"/><path d="M 784 28 L 790 20 L 796 28"/></g>`);
  parts.push(`<text x="726" y="526" class="map-label" fill="#3d4756">0–20 km</text><text x="801" y="36" class="map-label" font-weight="600">N</text>`);
  const defs = `<defs><marker id="wind-head" orient="auto" markerWidth="6" markerHeight="6" refX="3" refY="3"><path d="M0 0 L6 3 L0 6 Z" fill="${COLOURS.wind}"/></marker></defs>`;
  return `<svg viewBox="0 0 820 560" role="img" aria-label="${esc(m.description)}" class="map">${defs}${parts.join("")}</svg>`;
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
    parts.push(`<path d="M 128 110 L 134 116 L 128 122 L 122 116 Z" fill="${COLOURS.wind}"/><text x="140" y="120" class="map-label">weather station</text>`);
  }
  return parts.join("");
}

const fmt = x => Math.round(x).toLocaleString("en-US");
