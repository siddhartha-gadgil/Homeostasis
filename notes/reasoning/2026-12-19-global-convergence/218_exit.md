# 218. Fast dissociation independently of the other eight rates

With positive parameters as in [217](217_tilt.md), write k,N,O for
removal association, dissociation and catalytic exit, K=N+O. Then

    32 k(R+E)(m+kR)(O+m) ≤ m² K

suffices for global asymptotic stability and compact-uniform attraction
on all nonnegative starts. Thus for fixed E,R,m,k,O there is a single
positive dissociation threshold that works for every choice of the
remaining eight positive kinetic rates. See dissociation_global and
dissociation_threshold in [Rapid](../../../LeanTheory/Design/EnvZLiftedRapid.lean).
This allows arbitrarily large kR/m if dissociation is sufficiently fast.
The model distinguishes encounters from productive removal. Increasing N
at fixed O shortens chemical residence and reduces the catalytic share.
The conclusion concerns convergence to each parameter choice's own
equilibrium. There is no claim of a common output, a uniform convergence
time across rates, or experimental validation.

In fact rapid_global only requires all three comparisons

    32 k(R+E) ≤ K,   32 k E O ≤ m K,
    [6 m R + 4 k R(4 R + E)] k(O+m) < m²(K+m).

For Aα≤2kR use the last one. With L as in [216](216_transit.md),
C=(1+4kR/m)L bounds the first five lifted peaks by release_flat.
Hence |X|≤2L+4C and a*(M₃−L)≤E(C−L). Keep the entire dissociation
term in return_peak, obtaining

    m (K+m)L/(O+m) ≤ k R (2L+4C) + k E (C−L).

This forces L=0. See capped_stock and limited_global in Rapid.

## A joint maximum

For Aα≥2kR use only the first two comparisons. In the centered rows
of [189](189_centered_supply.md) write s for the set point, θ=y*/s,
β=O/K, U for the largest absolute row at a state and H for row 4.
Set

    c=1+2ks/K,   d=max(0,|H|−θU),   V=U+c d.

Here 2θ≤β and cθ≤1 since ksθ=ky*≤kR. The common forcing has
magnitude z=ka|βΔy|≤ka(4βU+2d) by the output identity. Omitting
dilution, the oriented derivative of an active row is at most ks d+z.
For d>0 the oriented H derivative is at most z−K d. The joint
comparison therefore charges the excess d against chemical exit,
using ks+2(1+c)ka≤cK since 8ka≤K. The resulting upper bound on
the active derivative of V before dilution is 4(1+c)kaβ U.
For d=0 take the active row alone. In both cases choose a supporting
linear functional at the maximizing state, with signs frozen. This
avoids differentiating a maximum. See joint_strict in
[Joint](../../../LeanTheory/Design/EnvZLiftedJoint.lean) and facet_strict,
joint_attract in [Facet](../../../LeanTheory/Design/EnvZLiftedFacet.lean).

Maximize exp(−16kD/K)V on a compact core with D as in 217.
Since D≤R+E and D'≥aAα/2−mD, the effective loss is at least

    m/2+8kaAα/K > 8kaβ+8kaAα/K = 4(1+c)kaβ.

The strict inequality uses 32kEO≤mK. Thus a positive maximum
contradicts stationarity along a complete orbit. See
[exit_global](../../../LeanTheory/Design/EnvZLiftedExit.lean).
