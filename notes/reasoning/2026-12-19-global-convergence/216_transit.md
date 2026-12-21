# 216. Stability independently of ADP binding and sensor abundance

Keep the positive parameters of [210](210_capture.md) and the lifted
variables of [212](212_lift.md). Write A for ADP release, B for ADP
binding, R for the OmpR total and k for OmpR-P association with
ADP-bound EnvZ. Put q=CF/(D+F), α=q/B.

For every E>0, the positive equilibrium is globally asymptotically
stable with compact-uniform attraction for all nonnegative starts if

    6 k R ≤ m,    and either (4A+2m) k R ≤ m² or 2Aα ≤ m.

In particular A≤m suffices alongside the first inequality, with
arbitrary B, including arbitrarily fast ADP binding. This complements
[215](215_response.md), where large B makes the sufficient condition
harder to meet. See [binding_global, slow_off_global and slow_path_global](../../../LeanTheory/Design/EnvZLiftedBinding.lean).

A second theorem uses neither A nor B. Write

    τ = 1/q + 1/F + 1/J + (1+I/J)/(bR),

where b,I,J govern transfer association, dissociation and catalysis.
For c≥1 with mτc≥2 it suffices that (8+4c) kR≤m. For c=1 one
can instead use 10 kR≤m. In particular that latter bound together
with any one of 2J≤m, 2F≤m or 2bR≤m suffices. See
[transit_global and slow_transfer_global](../../../LeanTheory/Design/EnvZLiftedTransit.lean).
This time comparison uses the total regulator as an upper bound on
free regulator. It combines several kinetic steps, allowing a test
with a lower bound on their combined duration. Both the association
and slow step conditions are restrictive relative to growth. These
are mathematical regimes, with no claim of joint validation in cells.

## Nucleotide cancellation

Let X,T,P,H be deviations of a+h, t, p+c_complex, h. In this section
write |·| for the peak absolute value on a compact core. Then

    |X| ≤ |H|+2|P|.

Indeed Z=CX−BT cancels the free sensor. Put D'=D+F and s=∂+m.

    (s+D')Z=C(D'−A)X+AC H,    (s+A)Z=B(D'−A)T+AC H.
    (s+A+B+C)X=Z−BP+AH,       (s+D'+B+C)T=−Z−CP.

If A≤D' and |X|>|H| then |Z|≤C|X| by the first identity, giving
|X|≤|H|+|P|. Otherwise for A≥D' the second identity bounds |Z|
by B|T|+C|H|. Thus |T|≤|H|+|P| and the equation
(s+A+B)X=AH−B(T+P) gives the claim. See
[nucleotide_stock](../../../LeanTheory/Design/EnvZLiftedNucleotide.lean).

## The weighted return

Write L=max|G| and M₀,...,M₄ for the absolute peaks of the five
barred rows with no further shift. In their comparison the only
external terms are −AαH in the first row and bp*e in the last
alongside −bp*d̄. Since |H|≤2L, |e|≤L, we have

    Mᵢ ≤ max(L,2AαL/m).

This follows at the largest peak, since the remaining differences
are nonpositive after orientation. If 2Aα≤m then M₃≤L and
|P|≤M₂+M₃≤2L. Hence |X|≤6L. Otherwise αX=w̄_z−w̄_a gives
m|X|≤4AL. To control the remaining term assume 2kR≤m. Then

    a*(M₂−L) ≤ 2(R+p*)L,        a*(M₃−L) ≤ 2RL.

For the first, it suffices to treat 2Aα≥m. Use
(D'+m)M₂≤D'M₁ and Aa*≤Bz* together with

    CF z*/(D'+m) = Ft* ≤ Oh*+m(R+p*) ≤ ma*/2+m(R+p*).

The last inequality uses Oh*≤ka*y*≤ka*R. For the second, if
M₃>L then M₄≥M₃ by the pool row. The transfer row forces
R(M₂−M₄)≥p*(M₄−L) since free regulator never exceeds R.
Combining gives the second inequality. See
[release_flat through weighted_pool](../../../LeanTheory/Design/EnvZLiftedDelivery.lean).
At a signed G peak the strict dissociation loss for L>0 yields

    mL < kR |X| + ka*(M₃−L).

The two cases above now contradict the first theorem's bounds.

## Transit estimate

Combining the first three rows at their respective peaks gives

    M₂ + m(1/q+1/F)M₂ ≤ M₃+2L.

In detail M₀≤M₁+2αL, D'(M₁−M₂)≥mM₂, and
mM₁+C(M₁−M₂)+qM₂≤q(M₃+2L).
When M₃>L, J(M₄−M₃)≥mM₃ and
bR(M₂−M₄)≥mM₃+I(M₄−M₃). Thus mτ M₃≤2L and in either case
M₃≤cL, M₂≤(c+2)L. Nucleotide cancellation now gives
|X|≤(6+4c)L. Use the weighted return when c>1. For c=1
the pool term is already nonpositive. See upstream, downstream,
transit_peak and transit_stock in the transit file.
