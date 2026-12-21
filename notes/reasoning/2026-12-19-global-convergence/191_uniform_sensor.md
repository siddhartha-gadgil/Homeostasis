# 191. A sensor cutoff uniform over transfer binding, growth and regulator totals

[EnvZCopyAllGrowth](../../../LeanTheory/Design/EnvZCopyAllGrowth.lean),
Critical.Copy.Center.all_growth and uniform_sensor. Fix positive kinetic
rates except the transfer association b. There is a single ρ>0 such
that for **all** b,R,m>0 and 0<E<ρ, the positive equilibrium attracts
every nonnegative start, uniformly over compact sets of starts for each
parameter choice, and is Lyapunov stable. The cutoff also works at m=0,
R>s for on-class starts other than the stationary corner.

This closes the gap between 188 and 189, even for simultaneous singular
limits such as b increasing without bound while m and both totals tend
to zero. Compared with 70 the contribution is a direct, fully Lean-checked
proof including stability. The cutoff can depend on dissociation and
catalytic transfer rates I,J. It does not certify a particular measured
concentration or a ratio E/R alone. Its interpretation is that uncertainty
in transfer association, growth and OmpR abundance cannot by itself
invalidate stability at sufficiently low absolute EnvZ concentration.

## Pointwise comparison in place of area contraction

Use 189 with θ=y*/s in (0,1), weighting row H by θ and the others by 1.
Maximize absolute weighted displacement over the compact core, then multiply
all rows by a common signed c so the active row attains its positive weight.
Subtract these normalized rows from their weights to obtain deficits
q,z,r,t,h,v in [0,2]. For θ≤1−l, l>0, the first five deficit derivatives
follow the copying equations of 189 with additive error bounded by

    ε = 2 k E/l + m.

In the V equation, when v=0, both fast terms are nonnegative and the
ordinary contribution is Iq. A peak therefore forces q≤ε/I. At active
Z or A the corresponding deficit is zero. At active T one gets
(D+F)z≤ε, and at active H one gets Kθr≤ε.

[EnvZCopyPropagation](../../../LeanTheory/Design/EnvZCopyPropagation.lean)
applies the upstream estimate of 190 twice, first controlling q from z
and then z from r. It uses the downstream estimate with the common
weighted sum in 190 to control h from q. Thus for some η>0 depending
only on l and the fixed rates, ε≤ηθ forces q,h small enough at any
peak to give

    β(1−q) − θ(1−r) + (1−β)(θ−h) > 0.

Indeed at q=h=0 this is at least βl. This is precisely the signed
output term (1−θ)cβΔy. The common forcing in the deficit equation is
then nonnegative. At the peak copying is nonnegative and dilution is
strictly positive, contradicting zero derivative. This proves collapse.
[EnvZCopyInterior](../../../LeanTheory/Design/EnvZCopyInterior.lean)
combines this with 189, covering every m>0 when E<ρ₁θ and θ≤1−l.

## Both endpoint regimes

[EnvZCopyResidual](../../../LeanTheory/Design/EnvZCopyResidual.lean).
Suppose failure for arbitrarily small E. From 187 and 189 one needs
bE≥L>0 and m≤c₀E. Write a*,y* for equilibrium ADP-bound sensor
and output. The constrained-integrator identity gives

    m(y*−(1+α+β)E) ≤ kβa*(s−y*) ≤ m(E+y*).

Hence y*≥(1−l)s with sufficiently small fixed l would imply m<σE
and R≥s−δ, covered by 188. The interior theorem now forces y*≤CE.
If equilibrium free acceptor were ≥E, its pseudo-first-order association
would be ≥L. The passage estimate of 188 would give E≤Na*+mEw.a
with fixed coefficients, while the displayed inequality gives a*=O(E²).
For small E this is impossible, so R≤(C+2)E.

Finally [uniform_gauge](../../../LeanTheory/Design/EnvZSubcritical.lean)
generalizes 185 using fixed correction coefficients q=2(C+2) and l'=2/L.
At H=(C+2)E≤s/2 one obtains a single rate λ>0 with λW≤2m(E+H)
on every compact core. Thus a≤2m(E+H)/λ there. In 189 only the
bound on a enters the forcing. Replacing E by this bound B in the
balanced test works as soon as kBG<m/2, since θ≤1/2. This holds
for all sufficiently small E independently of m>0 and closes the proof.
