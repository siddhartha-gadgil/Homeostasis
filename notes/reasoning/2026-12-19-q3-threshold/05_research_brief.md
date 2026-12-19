# Balanced growth at the EnvZ–OmpR threshold

**Recommendation** — Adopt as a specific version of Q-3. Aim for the sensitivity transition as the main result. The coefficient is a tractable first milestone. All claims below are informal.

## Model and scope

Use [envz_field](../../../LeanTheory/Design/EnvZOmpR.lean), Fig. 2D, unit rates, species in file order
$(a,z,T,p,r,c,y,h)$ with a = EnvZ-D, p = EnvZ-P, y = free OmpR-P.
Add $m((0,1,0,0,I,0,0,0)-x)$, where $m=μ>0$ and $I=1+Δ$.
The two totals relax toward 1 and I at rate m. At m = 0 impose them independently.
Vary I at fixed m, so the OmpR source varies by m per unit input. Sensitivity to the source itself differs by a factor of 1/m.

At zero dilution positive equilibria have y = 1, c = h = a/2, T = a/2, z = a,
p = 1 − 7a/2 and r = a/p. Hence Δ = a + a/p increases from zero to infinity on
0 < a < 2/7. At threshold the limiting state has only p = y = 1 nonzero.
The deficit e = 1 − y compares to a limiting set point. There is no positive equilibrium at threshold in the closed system.

## Reduction and proof plan

1. **Certify reconstruction in Lean.** Put q = 2 + m, y = 1 − e. Use the h, a, T, y and c balances and the EnvZ total to set

   - h = ay/q, z = (1+m)a + mh, T = z/q
   - c = (1+m)h + my, p = 1 − a − z − T − c − h, r = qc/p.

   The remaining equations are the p balance T = (1+m)c + mp and the OmpR total Δ + e = r+c+h. Both missing field components follow from the totals. Prove both directions with p > 0 and explicit positivity checks. The p balance simplifies to

   $a e = m B,$ where $B=q p+q(1+m)y+qay-a-h.$

   B is affine in a. For a scalar check write B = B₀ + a B₁ and substitute a = m B₀/(e − m B₁) into the OmpR total, retaining denominator signs. Avoid dividing by e at the limiting state.

2. **Prove the coefficient.** A convenient regular system uses
   Δ + e = a L + m M with L = (1+m)y/p + y and M = qy/p + y.
   Set m = t², Δ = td, a = tA, e = tE. Solve the smooth equations
   AE = B and d + E = AL + tM. For t = 0 these give AE = 4 and d + E = 2A.
   At d = 0 the positive solution is A = √2, E = 2√2. The Jacobian determinant
   in (A,E) is E + 2A > 0. Apply the implicit function theorem to the extended equations,
   then restrict to t > 0 and reconstruct. All concentrations are positive by the formulas
   and p → 1. Differentiability gives e = 2√2 t + O(t²). Local uniqueness suffices.
   For a scalar Lean route substitute A = B₀/(E − t B₁) before applying the theorem.
   Check the available implicit-function API early. A sign bracket and a derivative bound
   on the scalar equation are an alternative for the first milestone.

3. **Answer Q-3.** For d in any fixed compact interval the positive root is
   E₀(d) = (√(d²+32) − d)/2. The determinant is √(d²+32). Use smooth dependence
   and a finite cover with local uniqueness to bound E − E₀ and its d derivative by O(t).
   Hence y = 1 − tE₀(d) + O(t²) and
   ∂y/∂I = (1 − d/√(d²+32))/2 + O(t).
   In particular sensitivity tends to 1/2 at threshold. Do not differentiate a value-only remainder.
   For fixed Δ > 0 use the unscaled equations at e = m = 0. Their Jacobian is invertible
   by a > 0 and strict positivity of the derivative of a + a/p. This gives O(m) sensitivity
   uniformly on compact intervals strictly above threshold. The coefficient 8 is local.
   For a wider joint limit use e(Δ+e) = m(BL + eM) and prove localization first.

4. **Generalize after the concrete proof.** Abstract the two smooth balances with B(0), L(0)
   positive and a positive reconstruction. The threshold coefficient is √(B(0)L(0)).
   Test general positive rates and a second network. A vanishing multiplier alone gives
   no guarantee of first-order contact or nonzero forcing. Keep stability separate.

## Evidence and novelty

[Reproduce the numerical probe](computations/check.py) with Python 3. Decimal bisection checks
positivity and all eight original residuals below 1e−43. For m = 1e−6, 1e−8, 1e−12 the ratios
are 2.824190, 2.828002, 2.828423 and central difference sensitivities are 0.499158,
0.499916, 0.499999. At 1e−12, d = −1 and +1 give ratios 3.372276 and 2.372278.
These are numerical checks only.

[Integral structure](https://arxiv.org/abs/1910.05531) and [dilution leakage](https://pmc.ncbi.nlm.nih.gov/articles/PMC5832733/)
are established context. The [reverse reaction preprint](https://arxiv.org/abs/2612.01996)
studies another perturbation according to its abstract. Check its full text and related
boundary bifurcation work before claiming priority. [Expression studies](https://pmc.ncbi.nlm.nih.gov/articles/PMC141058/)
motivate total sensitivity. The unit normalization and balanced sources are model assumptions.
No inference about physiological proximity to threshold or dynamic attraction follows.
