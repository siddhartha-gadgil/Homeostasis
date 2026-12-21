# 215. A uniform gain from the exact two-stage response

With the positive parameters and notation of [212](212_lift.md),
global asymptotic stability and compact-uniform attraction hold
for every EnvZ abundance E>0 if

    (6B+2 exp(−2)m) kR ≤ m².

More generally (6B+2 exp(−2)m)kR(O+m)<m²(N+O+m) suffices.
In particular 100B≤m and kR≤3m work together at every positive E.
See [response_global, two_rate_global and triple_global](../../../LeanTheory/Design/EnvZLiftedGain.lean).
The association of OmpR-P with ADP-bound EnvZ may therefore have a
maximal pseudo-first-order rate larger than growth even without
assuming any separation of ADP release A and catalytic removal O.
The price in this example is very slow ADP binding B. These
inequalities are sufficient model conditions. They have not been
jointly calibrated. For E≤R the product test of [210](210_capture.md)
already suffices under the displayed non-strict condition, so the
added coverage is again in sensor-rich systems.

## An adjoint estimate

Let s=∂+m. Along a complete lifted orbit with |G|≤L, se=O(G−e)
and |e|≤L, introduce a second bounded filter sX₀=A(G−e−X₀).
We claim |X₀(0)+e(0)|≤(1+2 exp(−2))L. For t≤0 use

    p(t)=exp(At),   q(t)=(A exp(At)−O exp(Ot))/(A−O).

Here q denotes an adjoint coefficient only in this argument.
When A=O use q(t)=(1+At)exp(At). Then q'=Ap+Oq, q(0)=1.
By the mean value theorem q(t)=(1+ut)exp(ut) for an intermediate
rate u, so q≥−exp(−2). Applied to the function u²exp(ut), the same
argument gives q'≤0 at t=−2/min(A,O). Let τ be the last zero
of q' before 0. Then q'≥0 on [τ,0], Oq(τ)=−Ap(τ).

The variable V=OX₀−Ae satisfies (s+A)V=−A²e, hence |V|≤AL by
boundedness on the whole line. On [τ,0] the derivative of

    exp(mt)(p X₀+q e)−qL

is q'(exp(mt)G−L)≤0. At τ we have p X₀+q e=pV/O≤−qL, giving
X₀(0)+e(0)−L≤−2q(τ)L. Reverse all signal signs for the other side.
See [response_floor, crossing, past_abs, adjoint_bound and response_bound](../../../LeanTheory/Design/EnvZLiftedAdjoint.lean).

## The remaining input

Take the second lift through a point attaining the peak of |X+e|
in [214](214_separation.md), using compact closure as in 212.
Set Y=X−X₀, so (s+A)Y=BΔz. Now q=CF/(D+F) again.
Write subscripts max for peak absolute values. Let D₀=max|X₀|.
We have mD₀≤2AL. For 2q≥m, the unshifted comparison gives
max|w̄_z|≤2qL/m. The corrected row w̄_a+αX₀ is driven toward
w̄_z at rate A, so it has the same bound. Their difference is αY.
Thus m max|Y|≤4BL. See [split_exists, ideal_stock and residual_rows](../../../LeanTheory/Design/EnvZLiftedSplit.lean).

For 2q≤m, retain P=Δ(p+c_complex), T=Δt from 214. We have
max|P|≤2L, max|T|≤max|Y|+D₀+2L. Use Δz=−Y−X₀−T−P at a peak of
|Y| to get (m+A)max|Y|≤B(2D₀+4L). Multiply by m to recover
m max|Y|≤4BL. See residual_direct in the gain file.

The adjoint estimate and this bound give

    m(max|X+e|−L) ≤ (4B+2 exp(−2)m)L.

Use the same transfer bound and signed peak argument as in 214.
The method uses the full time response. No frequency approximation
or linearization of either association law enters the proof.
