// Numerical illustration of Fig. 2D (ADP), unit rates and dilution.
// s = free OmpR-P / EnvZ-P. At fixed s, I increases from 3s to infinity.
(() => {
  const slider = document.getElementById('growth-total');
  const graph = document.getElementById('growth-graph');
  const label = document.getElementById('growth-result');

  function state(y, s) {
    const f = 9 * y / (6 - 11 * y);
    const a = f * (1 / s + 2);
    const r = 2 * f * (1 + 2 * s) + 3 * s;
    return {
      free: y, combined: y + a * y / 3,
      E: y / s + (11 / 3 + 13 * y / 9) * a + y,
      I: 2 * y + a * y + r
    };
  }

  function solve(I, ratio) {
    let lo = 0, hi = 6 / 11;
    for (let i = 0; i < 64; ++i) {
      const y = (lo + hi) / 2;
      if (state(y, ratio(y)).I < I) lo = y;
      else hi = y;
    }
    return state(lo, ratio(lo));
  }

  function render() {
    const I = Number(slider.value);
    const best = solve(I, y => y * Math.sqrt(3 / (6 + y)));
    const X = E => 48 + 110 * (Math.log10(E) + 2);
    const Y = y => 258 - 216 * y / (I / 3);
    const points = [];
    for (let j = -320; j <= 320; ++j) {
      const s = I / (3 * (1 + Math.exp(j / 20)));
      points.push(solve(I, () => s));
    }
    const line = key => points.map((p, j) =>
      (j ? 'L' : 'M') + X(p.E).toFixed(2) + ' ' + Y(p[key]).toFixed(2)).join(' ');
    const ticks = [0.01, 0.1, 1, 10, 100, 1000];
    graph.innerHTML = `
      <title>Equilibrium output as total EnvZ changes at OmpR total ${I}</title>
      <defs><clipPath id="growth-clip"><rect x="48" y="32" width="550" height="226"/></clipPath></defs>
      <g fill="var(--muted)" font-size="15">
        <text x="48" y="20">OmpR-P</text>
        <path d="M48 42H598" stroke="var(--muted)" stroke-dasharray="4 5"/>
        <text x="598" y="30" text-anchor="end">I/3 = ${(I / 3).toFixed(3)}</text>
        ${[0, 1, 2, 3].map(i => `
          <path d="M48 ${258-54*i}H598" stroke="var(--line)"/>
          <text x="40" y="${263-54*i}" text-anchor="end">${(I*i/12).toFixed(2)}</text>`).join('')}
        ${ticks.map(v => `<text x="${X(v)}" y="280" text-anchor="middle">${v}</text>`).join('')}
        <text x="323" y="307" text-anchor="middle">Total EnvZ (log scale)</text>
      </g>
      <g clip-path="url(#growth-clip)" fill="none" stroke-width="3">
        <path d="${line('combined')}" stroke="var(--plasma)" stroke-dasharray="9 4"/>
        <path d="${line('free')}" stroke="var(--accent)"/>
      </g>
      <circle cx="${X(best.E)}" cy="${Y(best.free)}" r="5" fill="var(--accent)"/>`;
    label.textContent = `I = ${I.toFixed(2)}. Free output peaks at ${best.free.toFixed(3)} when E = ${best.E.toFixed(3)}.`;
  }
  slider.addEventListener('input', render);
  render();
})();
