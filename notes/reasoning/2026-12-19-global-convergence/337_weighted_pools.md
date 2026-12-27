# 337. How removal occupancy changes the two-pool stability test

In the setting of [336](336_two_pools.md), put P=y+h, Q=r+c,
K=N+O, W=K+m, H=kP and q=CF/(D+F). Here B is ADP capture,
A is ADP release and k is association of OmpR-P with ADP-bound EnvZ.
Assume positive rates, m≥0, E>0 and a positive equilibrium on the
prescribed totals.

**Theorem.** If P,Q≥13E then global asymptotic stability with uniform
attraction on compact sets follows from

    2q(W+H) ≤ (B+m)(W+H)+AW,      BH ≤ K(W+H).

In particular A≥2q(1+H/W) and B≤K suffice. There is no comparison
with transfer association, dissociation or catalysis. At m>0 all
nonnegative starts are admitted. At m=0 use the fixed totals and
the stationary boundary exception. The second inequality compares
chemical exit to ADP capture weighted by an upper bound H/(W+H)
on h/(a+h). It can hold with arbitrarily slow exit if capture is
also slow. The inequalities are sufficient model conditions. No
experimental calibration is presumed.

## General bound

Write α=q/B and ν=1/T as in 336. Let X=a+h, Z=X+z where z is free
EnvZ. Take g≥0 with min(y,r)≥8(1+g)E. It suffices to have

    γα ≤ g,      θ(ν−N) ≤ gK,

where γ=X/Z or 1/2 and θ=h/Z. Upper bounds on either fraction
can be used (if ν≤N the second inequality is automatic).

**Proof.** The ADP stock and removal estimates of
[209](209_complex.md) give separate bounds on the two potentially
positive contributions to the compensating linear form L. The
potential exists by αX≤2γαE≤y. For its coefficients b, e and
rate λ, use νb≤α(ν−λ), 0≤λ≤ν, e=max(0,(λ−N)/K). Then

    νγb ≤ g(ν−λ),    νθe ≤ gλ,     γb+θe ≤ g.

The centered width is at most E+2bX+2eh or E+bE+2eh, according
to the choice of γ. Both give the common upper bound (1+2g)E.
For the pointwise bound on a compact invariant core set
M=max(2y, maximum free OmpR-P there). By split_upper from 209,

    L ≤ (M/y)(γb+θe)E ≤ (M/y)gE.

If M>2y the pool estimate gives M≤y+2E+(M/y)gE. This contradicts
y≥8(1+g)E. Thus L≤2gE and the same endpoint argument as 336 applies
with width (1+2g)E. This step extends the earlier peak estimate to
arbitrary g.

To avoid measuring any sensor states set D₀=(B+m)(W+H)+AW.
The balances Bz=Aa+mX and Wh=kay imply

    X/Z ≤ B(W+H)/D₀,      h/Z ≤ BH/D₀.

Consequently q(W+H)≤gD₀ and BH(ν−N)≤gKD₀ suffice. In the
opening theorem use g=1/2, h,c≤E and ν≤q. Indeed
BH(ν−N)≤K(W+H)q≤KD₀/2.

## Separation at fixed pools

For any P,Q≥13 fix E=m=1. Take u>0 and 100Pu≤v≤1, and use

    (a,z,t,p,r,c,y,h)=(u,0.30,0.25,0.25−2u,Q−0.2,0.2,P−u,u).
    A=16P, B=(16P+2)u/0.30, D=1, N=O=v/2, k=(1+v)/(P−u),
    J=5(P+vu/2), F=4(P+vu/2+0.45−2u), C=5(F+2)/6,
    I=1, b_transfer=(J+2)0.2/(pr).

Here I denotes transfer dissociation. The full equations hold and
B≤v=K, H≤1.1W and q≤3.6P. The simpler sufficient conditions apply.
Yet α≥1/(20u) and ν≥P. Taking v=100Pu to zero makes both α and
ν/K unbounded while the two measured pools stay fixed. For every
G allowed by either pool bound of 336 both alternatives there fail,
since G≤P/4−2 and (ν−N)/K>G. Its growth alternative also requires
α≤G. This is a separation from specific tests. Rates vary across
the family and there is no claim of uniform relaxation as v vanishes.

## Lean

- [weighted_peak](lean/ResidenceWeightedPeak.lean), [weighted_budget and weighted_global](lean/ResidenceWeighted.lean)
- [weighted_ratios and weighted_rates](lean/ResidenceWeightedRates.lean), [weighted_thirteen and weighted_release](lean/ResidenceWeightedRelease.lean)
- [weighted_balances](lean/ResidenceWeightedFamily.lean), [weighted_family](lean/ResidenceWeightedOutside.lean)
- [weighted_gap and weighted_unbounded](lean/ResidenceWeightedGap.lean)

## Separation from slow consecutive capture

At fixed P,Q and v=100Pu approaching zero the preceding family has
Bk approaching zero. Thus [210](210_capture.md) also eventually
applies. The following change of rates removes that overlap.

**Theorem.** For every fixed P,Q≥13 and every L>0 there are positive
rates at m=E=1 giving these pools and global asymptotic stability with

    α>L,    ν/K>L,    Bk>L,    K≤1/(1+L).

Hence all tests of 336 and the small product condition of 210 can
fail simultaneously. This is an existence theorem. It does not assert
stability for every choice of rates meeting those four bounds.

Start with any equilibrium satisfying the opening test with B≤K.
For 0<s≤1 set a′=sa, z′=z+(1−s)a, t₀=z/z′. Keep the remaining
concentrations and change only

    A′=(A+m(1−s))/s,    B′=t₀ B,    C′=t₀ C,    k′=k/s.

Then A′a′+ma′=Aa+ma, and Bz, Cz and kay are unchanged.
All steady balances hold. The first comparison is
2q−B−m≤AW/(W+H). Its new left side is at most t₀ times
the old one. Its new right side is at least the old one since
(A+m(1−s))W/(sW+H)≥AW/(W+H). Also B′≤K. Thus the
transformed equilibrium is globally stable. Competition α is
unchanged and ν′≥t₀ν by the delivery formula.

In the preceding family take v=1/(1+L) and u=v/(100P).
Since a≤z, t₀≥1/2. This leaves ν′/K≥P/(2v)>L and
α≥1/(20u)>L, while B′k′≥Bk/(2s) can be arbitrarily large.
Both A′ and k′ can diverge. Choosing L=P excludes the two-pool
tests as well as B′k′(5R+E)≤1.

Lean proofs are [shift_steady](lean/ResidenceWeightedShift.lean),
[shift_factors and shift_release](lean/ResidenceWeightedScale.lean),
[shift_global and shift_fast](lean/ResidenceWeightedShiftGlobal.lean),
[shift_witness](lean/ResidenceWeightedSimultaneous.lean),
[simultaneous](lean/ResidenceWeightedLimit.lean) and
[separation](lean/ResidenceWeightedSeparation.lean).
