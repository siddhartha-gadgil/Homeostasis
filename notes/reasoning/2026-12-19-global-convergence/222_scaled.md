# 222. Stability from an absolute phosphorylated pool

Let R,E be regulator and sensor totals, P=y*+h* the phosphorylated
regulator pool, α=CF/[B(D+F)], K=N+O. Keep positive rates, m≥0,
E>0, a positive equilibrium with prescribed totals and the admissible
starts of [221](221_fraction.md).

**Theorem.** Assume R≥35E and P≤0.30R. Either row suffices for
global asymptotic stability and compact-uniform attraction.

| Pool | S | Competition | Chemical exit |
|---|---|---|---|
| P≥8.4E | min(R/35,P/8.4) | αE≤2S | K≥29m |
| P≥7E | min(R/35,P/7) | αE≤1.6S | K≥35m |

See abundant_regulator and moderate_regulator in
[EnvZScaledPools](../../../LeanTheory/Design/EnvZScaledPools.lean).
There is no fixed positive lower bound on P/R. For 24–30%
phosphorylation the first row permits α≤2R/(35E), hence α≤2
at 35-fold abundance. The second row includes 20–30% at
35-fold abundance and removes the upper bound P≤10.5E from 221.

Under the first row's pool assumptions and the closed observations
and cross-condition comparisons of [220](220_windows.md), at m>0 it
suffices to observe at least one third of the initially ADP-free
sensor pool in the ADP-bound state without regulator and a doubling
time at least 29 times the halving time in the removal observation.
See pool_readings. The 35-fold scale and the 27±3% result after
sucrose treatment come from [different](https://pubmed.ncbi.nlm.nih.gov/11973328/)
[studies](https://pmc.ncbi.nlm.nih.gov/articles/PMC3646996/). These
are conditional model tests. Neither observation nor joint calibration
in a common setting is inferred from those studies.

## Scale and feedback

Use E≤S≤R/35. Write Z=2.4 or 2 respectively. Suppose

    αE ≤ GS,   m(y*+E) ≤ NE + LSK,
    L ≥ 0,   G+L ≤ Z,   G≥2 or (4+L−Z−G)² ≤ 8G(Z−G−L).

The two rows use (G,L)=(2,0.4),(1.6,1/3) since P≤10.5S.
With the notation of 221, λE≤m(y*+E), so eE≤LS. The potential
exists since αE≤ZS≤y*. Thus z=(l.a+e)E/S≤G(1−w)+L. The full
transfer share is at most w/(2+w)≤(Z−z)/4. Multiply through
by 2+w. For G≥2 use Z−z≥2w. Otherwise the quadratic has
nonpositive discriminant. See [scaled_budget and scaled_global](../../../LeanTheory/Design/EnvZScaledBudget.lean).

Use the numerical estimates with comparison totals S,35S.
Since P lies in [8.4S,10.5S] or [7S,10.5S], the corresponding
fraction is in [0.24,0.30] or [0.20,0.30]. The actual free
regulator bound can only improve, and c*+P≤r*/2.
No change to the trajectory or to the rates is made. The
pointwise width is bounded by (1+z)S and the centered width by

    (1+z−2zD)S,    D=max(0,h*−S/2)/S.

For D>0 this uses z≤l.a+e and h*−E/2≥h*−S/2.
Increasing the explicit E argument in loopGain to S costs only
nonnegative terms. See [scaled_width and scaled_endpoints](../../../LeanTheory/Design/EnvZScaledWidth.lean).

Use the notation of [203](203_share.md) for numerical certificates.
The new gain bound after scaling is

    ((1+Z)/2−D) A + (3.5+1.5Z)b + (1+Z+ρ) N₀,

where A=a+tD and N₀=n+tD. For Z=2 the old certificates suffice.
For Z=2.4 use the bands [0.24,0.25], [0.25,0.27], [0.27,0.30].
See offset, band_gain and sucrose in
[EnvZScaledShare](../../../LeanTheory/Design/EnvZScaledShare.lean).

## Strict coverage and a vanishing fraction

For m=E=1 and every R≥35 take

    rates=(672/67,759,1518,1,1516,150.7/(R−9.46),1,1505,2400/2479,1,28),
    x*=(0.67,0.01,0.01,0.1,R−9.46,0.01,9.25,0.2).

The equilibrium is globally stable throughout. P=9.45 stays fixed
and P/R tends to zero. Transfer association changes with R, keeping
its product with free regulator constant. At R=35, P/R=0.27 and
even the general test of 221 fails since no G,L meet its bounds
with G+L≤2. See balances, separation, stable and vanishing in
[EnvZScaledFamily](../../../LeanTheory/Design/EnvZScaledFamily.lean).
The example illustrates coverage, without estimating cellular rates.
