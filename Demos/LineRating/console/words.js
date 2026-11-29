// The conversion of the simulated sensors' readings and the scenario's forecast to the input words
// of `rate`, after the sensor table of Demos/LineRating/console.md.  Each bound combines the
// readings of the last 10 minutes with the forecast for the window in the conservative direction,
// widens it by the sensor's margin and the forecast spread, and rounds in the direction that keeps
// the bound, as tests/linerating/linerating.py does: temperatures to cK with the low end down and
// the high end up, wind speed down to cm/s, irradiance up to W/m2, and the direction interval
// outward to tenths of a degree.

import { arcOf, unionArc } from "./weather.js";

/** The forecast spread in normal operation and under the fault "Forecast spread: none". */
export const SPREAD = {
  normal: { ambient: 0.5, wind: 0.2, from: 10, irradiance: 0.05 },
  none: { ambient: 0, wind: 0, from: 0, irradiance: 0 },
};

/** The margins that the sensor service adds to the readings for the sensors' errors. */
export const MARGIN = { conductor: 0.7, ambient: 0.3, wind: 0.2, from: 10, irradiance: 0.03 };

/** The bounds of the sensors' errors. */
export const SENSOR_ERROR = { conductor: 0.5, ambient: 0.2, wind: 0.1, from: 5, irradiance: 0.03 };

export const ck = (celsius, up) => (up ? Math.ceil : Math.floor)(celsius * 100 + 27315);
export const celsius = word => (Number(word) - 27315) / 100;
export const cms = speed => Math.max(0, Math.floor(speed * 100));
export const wm2 = irradiance => Math.ceil(irradiance);

/** The bounds of one station for a window: `readings` holds the readings of the last 10 minutes
of each quantity, and `forecast` the forecast's range of each quantity over the window, the
direction as an arc [lo, hi]. */
export function stationBounds(readings, forecast, spread) {
  const lo = xs => Math.min(...xs);
  const hi = xs => Math.max(...xs);
  const arc = unionArc(arcOf(readings.from), forecast.from);
  const widen = MARGIN.from + spread.from;
  return {
    ambient: [Math.min(lo(readings.ambient), forecast.ambient[0]) - MARGIN.ambient - spread.ambient,
      Math.max(hi(readings.ambient), forecast.ambient[1]) + MARGIN.ambient + spread.ambient],
    wind: Math.max(0, Math.min(lo(readings.wind), forecast.wind[0]) - MARGIN.wind - spread.wind),
    from: [arc[0] - widen, Math.min(arc[1] + widen, arc[0] - widen + 360)],
    irradiance: Math.max(hi(readings.irradiance), forecast.irradiance[1]) *
      (1 + MARGIN.irradiance) * (1 + spread.irradiance),
  };
}

/** The worse bound of the stations' bounds `list` in each quantity: the wider ambient interval,
the lower wind speed, the union of the direction intervals, and the higher irradiance. */
export function worseBounds(list) {
  return list.reduce((a, b) => ({
    ambient: [Math.min(a.ambient[0], b.ambient[0]), Math.max(a.ambient[1], b.ambient[1])],
    wind: Math.min(a.wind, b.wind),
    from: unionArc(a.from, b.from),
    irradiance: Math.max(a.irradiance, b.irradiance),
  }));
}

/** The input words of `rate`, layout version 2, for the snapshot time `time` in s, the line
monitor's reading `reading` in C, the line's bounds, and the direction interval `direction`, its
start and width in tenths of a degree. */
export function rateWords(time, reading, bounds, direction) {
  return [2, time, ck(reading + MARGIN.conductor, true), ck(bounds.ambient[0], false),
    ck(bounds.ambient[1], true), cms(bounds.wind), wm2(bounds.irradiance), ...direction].map(BigInt);
}

/** The full circle, start 0 and width 3,600, whose least attack angle is 0 against every axis. */
export const FULL_CIRCLE = [0, 3600];

/** The direction interval of `bounds` in the words of layout version 2: its start below 3,600
and its width at most 3,600, in tenths of a degree, rounded outward. */
export function directionWords(bounds) {
  const start = Math.floor(bounds.from[0] * 10);
  const end = Math.ceil(bounds.from[1] * 10);
  return [((start % 3600) + 3600) % 3600, Math.min(end - start, 3600)];
}
