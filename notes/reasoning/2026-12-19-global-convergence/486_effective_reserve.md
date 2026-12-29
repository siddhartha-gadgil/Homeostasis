# 486. A transfer-dependent regulator reserve

**Theorem** ([adaptive_reserve](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
For positive rates and totals write b_eff = bJ/(I+J). Assume

    B ≥ 20 max(A,F),   D+F ≥ 2C,   min(J,O) ≥ 20F,
    R ≥ Y + min(7E, 1.05E + 3F/b_eff).

Then for every dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable. Attraction at fixed parameters is uniform on
compact subsets of admissible starts. At positive growth all
nonnegative starts qualify. At zero growth prescribe the totals and
exclude the absorbing corner.

The effective rate b_eff counts encounters weighted by the fraction
of chemical exits delivering phosphate. The sufficient reserve
decreases towards 1.05E as b_eff grows. For example b_eff E ≥ 3F
makes 2.05E sufficient. This is an upper bound on the reserve needed
for the proof. The formula is not a prediction of a bifurcation.

## Supply at the minimum of r−p

On a compact invariant core minimize r−p, where r is free OmpR and p
is phosphorylated EnvZ. At the minimum the transfer terms cancel,

    0 = O h − F t + m(R−r+p).

Thus 20h ≤ t. Also t ≤ E/3 throughout the core.
Since W ≥ R−Y and W = E+r−p+α(a+h)−(1−τ)t+βh,
we get [r−p ≥ R−Y−1.05E](lean/NetSlowCoreBoundaryWindowMobilePeak.lean).
At equilibrium r* ≥ R−Y−0.05E from the two cases in 484, using
2t* ≤ z* and c*,h* ≤ t*/20.

Put q=F, Q=q(1+I/J), g=br*. On the new branch of the reserve
condition we have br ≥ 3Q and g ≥ bE+3Q. Apply the weighted pool
of 484 with s=3Q. Then 3Js p ≤ (I+s+J)qE gives 180p ≤ 23E.
In particular 180bp ≤ 23(g−3Q). The fast donor row is strictly
inward since 12.68g exceeds 97.32bp+16.4Q. The remaining fast
estimates of 485 only need r* ≥ E. The slow transfer case still
uses the 7E alternative.
