# 214. Either ordering of ADP release and catalytic phosphate removal

Keep the notation of [212](212_lift.md) with positive growth m.
Write A for ADP release, B for ADP binding, k for OmpR-P association
with ADP-bound EnvZ, O for catalytic removal and N for dissociation.
Set

    d = m max(0,2 min(A,O)−m)/(max(A,O)+m).

For every positive sensor abundance E the unique positive equilibrium
is globally asymptotically stable with attraction uniform on compact
sets of nonnegative starts if

    (6B+d)kR ≤ m².

More generally (6B+d)kR(O+m)<m²(N+O+m) suffices. The allowance
is symmetric in A and O even though the chemistry distinguishes them.
Increasing the faster rate reduces the allowance whenever it is positive.
The new case is fast release relative to catalytic removal. No other
rate of the phosphorylation or transfer branch enters the test.
See [separation and symmetric_global](../../../LeanTheory/Design/EnvZLiftedSeparation.lean).

## Proof

Take the lift and notation of 212 with G=H+e, L=max|G|. Add e
to the ADP stock deviation to obtain W=X+e. Thus X−H=W−G.
If m≤2A we prove

    m(A+m) max|W| ≤ m(A+2O)L+4B(A+m)L.

For 2q≥m the unshifted bound of 212 gives |w̄_z|≤c=2qL/m.
Take a different shift only for the ADP row, u=w̄_z−αW (β=−1).
Then su=A(w̄_z−u)−α(AG+OH). Hence

    (A+m)max|u| ≤ Ac+α(A+2O)L.

Apply αW=w̄_z−u and Bα=q to conclude. For 2q≤m use
P=Δ(p+c_complex), T=Δt. As in [213](213_release.md), the
unshifted comparison and conservation give |P|≤2L and
max|T|≤max|X|+max|P|≤max|W|+3L. Since

    sW=A(G−W)+OH+B(−W+e−T−P),

we have (A+m) max|W|≤(A+2O+6B)L. Use 6m≤4(A+m).
See [augmented_rows, augmented_direct and augmented_excess](../../../LeanTheory/Design/EnvZLiftedFast.lean).

For O≤A and m≤2A we thus have m(W−G)≤(4B+d)L at the
oriented G maximum. The transfer estimate and final step are as
in 212. For A≤O use 213 since (2A−m)(A+m)≥2A²−m².
For O≤A and 2A≤m use 213 with zero required allowance.

## Where failure could remain

Under 12BkR≤m² failure of global stability would require all of

    E>7R,   2A²>m²,   O>m,
    m(max(A,O)+m)<2kR(2 min(A,O)−m).

The first three follow from [210](210_capture.md), 213 and
[211](211_saturation.md). The last follows by taking the allowance
m²/(2kR) in separation. See failure_window. These are necessary
conditions for failure, without evidence that failure occurs.
The new coverage concerns sensor-rich systems. For R≥E, 210 already
applies under 6BkR≤m². The new argument does not establish a
physiological range for the rate comparison.
