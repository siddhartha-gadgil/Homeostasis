# 224. Two positive equilibria identify every rate and certify stability

See [EnvZPairedRates](../../../LeanTheory/Design/EnvZPairedRates.lean)
in Critical.Paired. Use the rates of 04 and species a,z,t,p,r,c,y,h.
Here z is free EnvZ. Use subscript 0 on the species of a positive
undiluted equilibrium and no subscript on a positive growing equilibrium
with dilution m>0. The two systems share all eleven positive effective
reaction constants. Their totals may differ.

**Theorem.** The two full equilibrium vectors determine all eleven rate
constants in units of growth. With m known they determine all eleven
absolutely. The statement holds at every positive pair in the model.
See identify_pair, recovery, relative_unique and unique.

## Proof and inverse

Each row of the table supplies gu=dv+mw and gu₀=dv₀.
The reference monomials use the closed concentrations.

| g | d | u | v | w |
|---|---|---|---|---|
| B | A | z | a | a+h |
| C | D+F | z | t | t |
| J | O | c | h | y+h |
| b | I+J | pr | c | c |
| k | N+O | ay | h | h |

Multiply the growing balance by v₀ and subtract the closed balance
times v. Thus Δ=uv₀−u₀v=mwv₀/g>0 and

    g/m = w v₀/Δ,       d/m = w u₀/Δ.

All five denominators are strictly positive. Finally

    F/m = ((J/m)c+p+c)/t.

Subtract to obtain D/m, I/m and N/m. The first and third balances
use the summed ADP and phosphorylated regulator pools, respectively.
The other three are single complex balances. The inverse presupposes
compatible data, without asserting that arbitrary observations can be
fit. The determinant formula also identifies a potential source of
sensitivity to errors when a difference of products is small.

## A concentration test using fewer measurements

Write P=y+h, X=a+h, Δ₁=za₀−z₀a, Δ₃=ch₀−c₀h. Closed balance gives
αAa₀=Oh₀. Therefore

    α = P c₀ h₀ Δ₁ / (X z₀ a₀ Δ₃).

See closed_flux, odds_eq and odds_le. The last theorem allows the
comparison after clearing both positive determinants.

**Corollary.** Suppose R≥35E, P≤0.30R and y₀+h₀≤1.2P. Require
either P≥7E and the displayed expression ≤1.6, or P≥8.4E and
the expression ≤2. Then the growing equilibrium is globally
asymptotically stable, with uniform attraction on compact sets of
nonnegative starts. See paired_global and [223](223_output.md).
The positive pair of 223 satisfies this test (example_pair).

This eliminates the sensor-only observation of 223 when the two
equilibria share kinetics. Besides target totals one needs the two
phosphorylated pools, a,z,c,h in each setting, all in common units.
No ATP occupancy, time course or numerical growth value enters the
test. Absolute concentration robustness concerns free y₀, whereas
the displayed bound uses the observable sum as an upper bound.
Resolving both complexes and assuming unchanged rates across a
growth change remain substantial experimental demands. This is
structural identifiability for exact concentrations in the specified
model. No estimate of practical precision or novelty claim follows.
