# 353. Uniform robustness to changes in both protein totals at fixed kinetics

**Theorem.** There is a single e₀>0 with the following property. Suppose
s>0, L≥1, B≥10, and the reference

    s (1,2,5,B,600L−3,3,200L−1,1)

in order (a,z,t,P,r,c,y,h) is steady for positive kinetics and positive
growth m. Its totals are E=s(B+12), R=800sL. Independently change the
totals to E',R' with |E'−E|≤e₀E, |R'−R|≤e₀R, keeping m and the entire
rate vector fixed. The new equilibrium is globally asymptotically stable
from all nonnegative starts, uniformly attracting compact sets for each
fixed parameter choice. See [uniform and realize](lean/NetDoseGlobal.lean).

**Quantitative equilibrium bound.** For any 0≤e≤1/10 and changes of
relative size at most e, all eight equilibrium concentrations change by
at most 30e in relative terms. See [sensitivity](lean/NetDoseTotals.lean).
The 10 percent cutoff applies to the sensitivity estimate. We have no
numerical lower bound on the stability tolerance e₀.

The family includes every positive pair of totals and arbitrarily low
complex occupancy. One chooses the reference kinetics once, for instance
by prescribing five rates and solving the other balances. This result
allows independent perturbations in the two protein synthesis rates at
fixed growth, since they are mE and mR. The same relative stability
tolerance works even for extreme abundance ratios and release rates.
The new output need not stay at 25 percent. Neither an arbitrary
baseline profile nor a common relaxation time is covered.

## Proof

Let A,T,W,U,C,Y,H be relative changes (new divided by old, minus one)
of a,t,P,r,c,y,h. Free z has the same change T as t.
[Steady balances](lean/NetDoseCompare.lean) give

    1+H=(1+A)(1+Y),    1+C=(1+W)(1+U),
    T between A and (A+H)/2,
    C between Y and H,    T between C and W.

Indeed the ADP balance weights a,h by (k₀+m)a and mh, with a=h
at the reference. The two other weighted averages follow from
k₇c=my+(k₁₀+m)h and k₄t=(k₇+m)c+mP. Total changes satisfy

    |A+7T+BW+3C+H| ≤ (B+12)e,
    |(600L−3)U+3C+(200L−1)Y+H| ≤ 800Le.

[Orient](lean/NetDoseOrder.lean) all increments by a common sign σ
so A≥0, retaining their names. The product identities now read
H=A+Y+σAY, C=W+U+σWU. In particular H≥Y and C≥Y.

* [Y≥0](lean/NetDoseSame.lean). Then T≥A and H≥A. The totals imply
  W≤3e and U≤2e. By monotonicity of the product on positive factors
  C≤8e. Thus T≤max(C,W)≤8e and H≤24e. The first total now gives
  W≥−30e.
* [Y<0](lean/NetDose.lean). Then H<A, so C≤H<T≤W and U≤0.
  The first total implies W≤3e−11Y/10. Using this in the second
  gives Y≥−6e. Together with A+H≤2T this bounds all changes except U
  by 30e in absolute value.

In each case the second total bounds |U| by 30e. Undo the common sign.
For the new steady profile, keep s,L and replace B by B(1+W).
In the reference coordinates of [352](352_uniform_partition.md) take

    (1+A, 2(1+T), 5(1+T), 10(1+W),
     597+(600−3/L)U−(3−3/L)C, 3(1+C),
     199+(200−1/L)Y−(1−1/L)H, 1+H).

This [normalization](lean/NetDoseNormalize.lean) lies within 18100e
of the center in sup norm, independently of all scales and rates.
For the ε of 352 take e₀=min(1/10,ε/20000).
