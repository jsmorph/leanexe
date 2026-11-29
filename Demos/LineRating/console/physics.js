// The heat balance of IEEE Std 738-2012 for the plant's conductors, with the constants of
// tests/linerating/ieee738.py: a Drake 795 kcmil 26/7 ACSR conductor of diameter 28.14 mm,
// emissivity and absorptivity 0.8, resistance interpolated through 7.283e-5 ohm/m at 25 C and
// 8.688e-5 ohm/m at 75 C, and heat capacity 1,310 J/(m K).  Temperatures are in C, wind speeds in
// m/s, directions in degrees, irradiance in W/m2, heat in W/m, and currents in A.

export const D = 0.02814;
export const EMISSIVITY = 0.8;
export const ABSORPTIVITY = 0.8;
export const R25 = 7.283e-5;
export const R75 = 8.688e-5;
export const MCP = 1310;
export const T_MAX = 100;

/** Density (kg/m3), dynamic viscosity (Pa s), and conductivity (W/(m K)) of air at the film
temperature `tFilm` and the elevation `elevation` in m, from clause 4.4.1 of the standard. */
export function air(tFilm, elevation) {
  const rho = (1.293 - 1.525e-4 * elevation + 6.379e-9 * elevation ** 2) / (1 + 0.00367 * tFilm);
  const mu = 1.458e-6 * (tFilm + 273) ** 1.5 / (tFilm + 383.4);
  const k = 2.424e-2 + 7.477e-5 * tFilm - 4.407e-9 * tFilm ** 2;
  return { rho, mu, k };
}

/** The wind direction factor K at the attack angle `phi` between the wind and the conductor's
axis, in degrees. */
export function angleFactor(phi) {
  const r = (phi * Math.PI) / 180;
  return 1.194 - Math.cos(r) + 0.194 * Math.cos(2 * r) + 0.368 * Math.sin(2 * r);
}

/** The attack angle, 0 to 90 degrees, of a wind from `from` degrees on a conductor of azimuth
`azimuth` degrees. */
export function attackAngle(from, azimuth) {
  const d = (((from - azimuth) % 180) + 180) % 180;
  return Math.min(d, 180 - d);
}

/** Convective cooling: the largest of the two forced forms and the natural form. */
export function convection(ts, ta, v, k, elevation = 0) {
  const { rho, mu, k: kf } = air((ts + ta) / 2, elevation);
  const dt = ts - ta;
  const re = (D * rho * v) / mu;
  const qc1 = k * (1.01 + 1.35 * re ** 0.52) * kf * dt;
  const qc2 = k * 0.754 * re ** 0.6 * kf * dt;
  const qcn = 3.645 * rho ** 0.5 * D ** 0.75 * Math.max(dt, 0) ** 1.25;
  return Math.max(qc1, qc2, qcn);
}

export function radiation(ts, ta) {
  return 17.8 * D * EMISSIVITY * (((ts + 273) / 100) ** 4 - ((ta + 273) / 100) ** 4);
}

export function resistance(t) {
  return R25 + ((R75 - R25) * (t - 25)) / 50;
}

export const solar = irradiance => ABSORPTIVITY * D * irradiance;

/** Cooling at conductor temperature `ts` in the weather `w`: { ambient, wind, phi, irradiance,
elevation }. */
export function cooling(ts, w) {
  return convection(ts, w.ambient, w.wind, angleFactor(w.phi), w.elevation) + radiation(ts, w.ambient);
}

/** The rate of change of the conductor temperature, K/s, at `ts` with current `current`. */
export function slope(ts, current, w) {
  return (current ** 2 * resistance(ts) + solar(w.irradiance) - cooling(ts, w)) / MCP;
}

/** The temperature after `seconds` forward Euler steps of 1 s from `ts`. */
export function advance(ts, current, w, seconds) {
  let t = ts;
  for (let i = 0; i < seconds; i++) t += slope(t, current, w);
  return t;
}

/** The steady temperature with current `current`, by bisection between ambient and 500 C. */
export function steadyTemperature(current, w) {
  let lo = w.ambient;
  let hi = 500;
  for (let i = 0; i < 60; i++) {
    const mid = (lo + hi) / 2;
    if (slope(mid, current, w) > 0) lo = mid;
    else hi = mid;
  }
  return lo;
}

/** The steady-state rating at conductor temperature `tc` with solar heating `qs` W/m. */
export function steadyRating(tc, w, qs = solar(w.irradiance)) {
  return Math.sqrt(Math.max(cooling(tc, w) - qs, 0) / resistance(tc));
}
