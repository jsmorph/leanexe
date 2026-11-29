// Line charts as SVG text for the console's panels.  A chart maps time in s and a value to a box of
// `width` by `height` user units with margins for the axes' labels.

export const esc = s => String(s).replace(/[&<>"']/g, c =>
  ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c]);

/** An SVG chart.  `series` holds { points: [[t, v], ...], color, width, dash, opacity, step };
`bands` holds { lower: [[t, v]], upper: [[t, v]], color }; `hlines` and `vlines` hold { at,
color, dash, label }; `shade` holds { from, to, color, label }; `marks` holds { t, v, color }. */
export function chart(o) {
  const { width = 460, height = 150, x0, x1, y0, y1, label } = o;
  const left = 38;
  const right = width - 10;
  const top = 8;
  const bottom = height - 18;
  const X = t => left + ((t - x0) / (x1 - x0)) * (right - left);
  const Y = v => bottom - ((v - y0) / (y1 - y0)) * (bottom - top);
  const clipX = t => Math.min(Math.max(X(t), left), right);
  const parts = [];
  for (const s of o.shade ?? []) {
    parts.push(`<rect x="${clipX(s.from).toFixed(1)}" y="${top}" width="${(clipX(s.to) - clipX(s.from)).toFixed(1)}" height="${bottom - top}" fill="${s.color}"/>`);
    if (s.label) parts.push(`<text x="${(clipX(s.from) + 4).toFixed(1)}" y="${top + 10}" class="chart-note" fill="#8a5a00">${esc(s.label)}</text>`);
  }
  for (const v of o.yTicks ?? []) {
    parts.push(`<path d="M ${left} ${Y(v).toFixed(1)} L ${right} ${Y(v).toFixed(1)}" stroke="#e8ebef"/>`);
    parts.push(`<text x="${left - 4}" y="${(Y(v) + 3).toFixed(1)}" text-anchor="end" class="chart-tick">${esc(v.toLocaleString("en-US"))}</text>`);
  }
  for (const t of o.xTicks ?? []) {
    parts.push(`<text x="${X(t).toFixed(1)}" y="${height - 4}" text-anchor="middle" class="chart-tick">${esc(o.xLabel ? o.xLabel(t) : t)}</text>`);
  }
  for (const b of o.bands ?? []) {
    if (b.lower.length < 2) continue;
    const pts = b.lower.map(([t, v]) => `${X(t).toFixed(1)},${Y(v).toFixed(1)}`)
      .concat([...b.upper].reverse().map(([t, v]) => `${X(t).toFixed(1)},${Y(v).toFixed(1)}`));
    parts.push(`<polygon points="${pts.join(" ")}" fill="${b.color}"/>`);
  }
  for (const h of o.hlines ?? []) {
    if (h.at < y0 || h.at > y1) continue;
    parts.push(`<path d="M ${left} ${Y(h.at).toFixed(1)} L ${right} ${Y(h.at).toFixed(1)}" stroke="${h.color}" stroke-width="1.5"${h.dash ? ` stroke-dasharray="${h.dash}"` : ""}/>`);
  }
  for (const s of o.series) {
    const pts = [];
    s.points.forEach(([t, v], i) => {
      if (!Number.isFinite(v)) return;
      const y = Math.min(Math.max(Y(v), top - 2), bottom + 2);
      if (s.step && i > 0 && pts.length) pts.push(`${X(t).toFixed(1)},${pts[pts.length - 1].split(",")[1]}`);
      pts.push(`${X(t).toFixed(1)},${y.toFixed(1)}`);
    });
    if (pts.length < 2) continue;
    parts.push(`<polyline points="${pts.join(" ")}" fill="none" stroke="${s.color}" stroke-width="${s.width ?? 2}"${s.dash ? ` stroke-dasharray="${s.dash}"` : ""}${s.opacity ? ` opacity="${s.opacity}"` : ""}/>`);
  }
  for (const v of o.vlines ?? []) {
    if (v.at < x0 || v.at > x1) continue;
    parts.push(`<path d="M ${X(v.at).toFixed(1)} ${top - 2} L ${X(v.at).toFixed(1)} ${bottom + 2}" stroke="${v.color ?? "#17202b"}"${v.dash ? ` stroke-dasharray="${v.dash}"` : ""}/>`);
  }
  for (const m of o.marks ?? []) {
    parts.push(`<circle cx="${X(m.t).toFixed(1)}" cy="${Y(m.v).toFixed(1)}" r="4" fill="${m.color}"/>`);
  }
  return `<svg role="img" aria-label="${esc(label)}" viewBox="0 0 ${width} ${height}" class="chart">${parts.join("")}</svg>`;
}

/** Hour ticks every `step` hours over [x0, x1]. */
export function hourTicks(x0, x1, step) {
  const out = [];
  for (let t = Math.ceil(x0 / (step * 3600)) * step * 3600; t <= x1; t += step * 3600) out.push(t);
  return out;
}

/** Value ticks: about `n` round values over [lo, hi]. */
export function niceTicks(lo, hi, n = 4) {
  const raw = (hi - lo) / n;
  const p = 10 ** Math.floor(Math.log10(raw));
  const step = [1, 2, 2.5, 5, 10].map(m => m * p).find(s => s >= raw);
  const out = [];
  for (let v = Math.ceil(lo / step) * step; v <= hi + 1e-9; v += step) out.push(Math.round(v * 1e6) / 1e6);
  return out;
}
