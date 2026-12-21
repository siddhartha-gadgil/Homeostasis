# 231. A transfer fraction in place of a rate bound

Use the notation of [230](230_catalysis.md), with concentrations at
a positive equilibrium, positive kinetics and positive growth. Write
Jc for the forward phosphotransfer flux and Oh for catalytic removal.

**Theorem.** Global asymptotic stability with compact-uniform attraction
from all nonnegative starts follows from

    R ≥ 35E,    0.24R ≤ P ≤ 0.30R,    16h ≤ a,    25 Oh ≤ Jc.

Growth accounts for at least 96% of the steady loss of phosphorylated
regulator here, since Jc = Oh + mP. This is a dilution-dominated regime.
The abundance and phosphorylated fractions motivate the first two
conditions. The occupancy and flux bounds remain hypotheses. The
published measurements alone do not establish this regime in vivo.

By [226](226_growing.md), a second steady reading with common kinetics
and growth and c h' ≠ c' h gives O/m = (c' P − c P')/(c h' − c' h)
by elimination from the two flux balances. Thus 24(O/m)h ≤ P is a
concentration test. This exact statement gives no noise tolerance
near a singular determinant.

## Proof

Use [230](230_catalysis.md) unless α > 2 and O > 15m. Then 16ky ≤ K+m
and 12ky ≤ K. Totals imply 130h ≤ y, 8E ≤ y, R ≤ 4.3y and 2R ≤ 3r.
Write G=Aα. From kay=(K+m)h we have kβya=Oh+mβh ≤ 0.05my.
The steady potential identity Ga=mD+kβya and
y ≤ D+αX ≤ 1.13y give

    m(y−αX)+kβya ≤ Ga ≤ 1.18my−mαX.

If αX ≤ 0.8y then 5kβy ≤ G and θ ≤ 0.2. Also (O+G)h ≤ 0.13my.
Since X ≤ 17a/16 this implies 3k(O+G)X < mK by the complex
balance. Apply the averaged norm estimate of 230.

Otherwise (O+G)h ≤ 0.074my. Put w=(O+G)/m. Then kaw ≤ 0.074(K+m)
and 2R ≤ 11.5αa. The return comparison with all weights w closes since

    k[R max(0,2w/α−1)+a(w−1)] ≤ 12.5kaw < K+m.

See [transfer and pairedTransfer](../../../LeanTheory/Design/EnvZFacetFlux.lean).

## Strict extension in catalytic rate

[turnover](../../../LeanTheory/Design/EnvZFacetTurnover.lean) verifies
m=E=1, R=35, P=9.45, O=0.3/h for every 0<h≤0.003, with α>4.
Here O≥100, Oh=0.3 and Jc=9.75. This family varies other rates
along with O and lies outside both alternatives in theorem catalytic.
