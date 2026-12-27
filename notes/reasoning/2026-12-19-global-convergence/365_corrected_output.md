# 365. Directional slope bounds in a corrected output coordinate

Keep the assumptions and notation of [364](364_planar_failure.md).
Define positive constants by

    A d=1,   C g=B d,   F t=D g,   β=O/(N+O),   V=t+g.

Put L=(V+d)(a+h)+Vz+t x₂, with x₂ the third sensor species. Define

    v=u−βh−βk u L,    u=y+h.

[Theorem](lean/NetSlowCoreSignFailure.lean). For sufficiently small
J>0 any failure supplies a non-singleton compact invariant core embedded
by (v,c). Write Δ for differences of any two states there. With

    B₁=2J+βkV(JE+mE)+βkVRJ,    B₂=b(R+E)+J/2,

the [directional bounds](lean/NetSlowCoreSigns.lean) are

    |Δu|+|Δc| ≤ 2(|Δv|+|Δc|),
    Δv ≥ 0  implies  Δv' ≤ (J/4) Δv + B₁ |Δc|,
    Δc ≥ 0  implies  Δc' ≤ −(J/2) Δc + B₂ |Δv|.

The two diagonal bounds sum to −J/4. They apply to secants on the
projected set, which need not have interior. No differentiable planar
extension or exclusion of cycles is assumed. The correction uses
concentrations already in the model and kinetic weights. It serves as a
mathematical coordinate for the analysis.

## Cancellation and error size

Write j=Jc. The [exact identities](lean/NetSlowCoreCorrect.lean) are

    L'=V(j+mE)−a−mL,    u'=j−Oh−mu,
    v'=j−mv−βkVu(j+mE)+βr,    r=k(ah−u'L).

In particular the large instantaneous removal flux has disappeared.
The correction first cancels dissociation of the removal complex and
then uses the weighted sensor balance to replace a by an input term
plus a derivative. The remaining products are second order.

For precision put D=|Δu|+|Δc|. By 364, ‖ΔX‖₁≤KJD. For arbitrarily
small J along failures, [uniform constants](lean/NetSlowCoreUniformScale.lean)
A₀,C₀,H₀ bound kZ/J, max(kc,m/J), ku respectively. The linear lag has
weight at most w=V+d. Thus k|L|≤wA₀J and |ΔL|≤wKJD. Also
[k|u'|≤(C₀+OA₀+C₀H₀)J](lean/NetSlowCorePair.lean) and
|Δu'|≤(1+OK+C₀)JD. Expanding products gives the
[two bounds](lean/NetSlowCoreRemainder.lean)

    |Δv−Δu| ≤ sJD,    |Δr| ≤ eJ²D,

where s=max(K,K+H₀wK+wA₀) and
e=2A₀K+(C₀+OA₀+C₀H₀)wK+wA₀(1+OK+C₀).
The [failure limit](lean/NetSlowCorePlaneLimit.lean) permits
sJ≤1/2, eJ≤1/8 and 2b(R+E)s≤1/2 simultaneously.

## Secants

The first inequality of the theorem follows by absorbing sJD. At
Δv≥0 this also gives −Δu≤|Δc|. The term −βkVΔ[u(j+mE)] is thus
bounded above by βkV[(JE+mE)+RJ]|Δc|. The error costs at most
(J/4)(Δv+|Δc|), giving the [first row](lean/NetSlowCoreFluxU.lean).

At Δc≥0, conservation and the binding reaction give

    Δc' ≤ −JΔc+b(R+E) max(‖ΔX‖₁,|Δu|)
         ≤ −JΔc+b(R+E)(|Δv|+sJD).

The last smallness inequality gives the [second row](lean/NetSlowCoreFluxC.lean).
The original embedding and the first bound imply the corrected embedding.

The remaining Green theorem step requires control of flux on a filled
region. A possible route is to approximate the two corrected components
v'−Jv/4 and c'+Jc/2 on the compact set by smooth functions decreasing
in their respective coordinates, then use Tau Ceti's
`TauCeti.Green.green_ac_flux_jordan`. This step is open here.
