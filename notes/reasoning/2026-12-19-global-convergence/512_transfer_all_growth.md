# 512. An explicit slow-transfer test across all dilution rates

[Theorem transfer_all_growth](lean/NetSlowCoreBoundaryWindowLowInputAllTransfer.lean).
For positive kinetics and totals write

    Q = CF/(D+F),    P = B/(AQ),    T = P+1/Q+1/F,
    η = min(J,b(E+R)J/(I+J)).

Suppose H ≥ 1 and

    2R(1+bR/(I+J)) ≤ HE,
    9Q ≤ B,    OP ≥ 1000,    OT ≥ 1000H,    1000 T η H ≤ 1.

Then at every positive dilution the unique positive equilibrium is
globally asymptotically stable from all nonnegative starts. At zero
dilution require R>Y, prescribe the totals and exclude the absorbing
corner. Attraction is uniform on compact sets at fixed parameters.

The same test works for the full growth range. One can take H to be
the larger of 1 and 2(R/E)(1+bR/(I+J)). Thus a high regulator dosage
relative to sensor or strong transfer binding relative to complex exit
tightens the test. There is no restriction on removal association K
or dissociation N, and no assumed location of the closed set point
relative to R at positive growth. These are conservative model-level
inequalities. They give no measurement of the rates in a growing cell.

The qualitative theorem 396 has no dosage condition. Here the threshold
is explicit and C, D and F need not be in a fixed window. The theorem
covers intermediate growth not addressed by the separate tests 510
and 511, with additional hypotheses. It does not establish global
stability for arbitrary rates.

## Positive growth below 8η

The zero-growth conclusion follows from 511. For m ≥ 8η use the
second test of 510. In the remaining case take a compact invariant core
and the maximum M of |Δa|+|Δz|+|Δt|+|Δh|+|Δy|. Use X=ΔZ for the
deviation of Z=a+h+z+t, U=Δ(y+h), C₁=Δc for the transfer complex.
Assume M>0. The [equilibrium bounds](lean/NetSlowCoreBoundaryWindowLowInputBridgeRates.lean)
give Z*≤2T(Jc*+mE)≤E/2 and R≤H p*, since
(I+J)c*≤bp*R. Consequently W*≤E+R and y*≤Y by the integrator
balance. Put θ=y*/Y.

The [signed comparison of 511](lean/NetSlowCoreBoundaryWindowLowInputBridgeCore.lean)
still works with dilution. In the cumulative peak inequalities the
extra terms on the left are nonnegative after adjoining equilibrium.
Use P(Jc*+mE)≤2a*, 100h*≤a* and 100Ky*≤N+O
([gain](lean/NetSlowCoreBoundaryWindowLowInputRestGain.lean)).
In the small a* case the load estimate uses
Jc+mE≤17ηM and |Δy|/O≤T(M/H)/1000. Thus each of the first four
cumulative sensor deviations has magnitude at most M/(40H).
In particular R|X|≤p*M/40. This last inequality is where the dosage
test is used to handle the transfer binding law.

## Two output comparisons

Write λ=Kβ and take

    V = −θW+(1−θ)(y+(1−β)h),    α = (1−θ)J/(I+J+bp*).

The [exact balance](lean/NetSlowCoreBoundaryWindowLowInputTilted.lean) is

    (∂+m)ΔV = (1−θ)J C₁ − λ a Δy.

The sensor bounds imply |ΔV−Δy|≤M/10 and max|ΔV|≥29M/40.
At an absolute peak of C₁ the complex balance

    (∂+m)C₁ = −(I+J+bp*)C₁ − br(C₁+X) − bp*U

gives [|α C₁|≤M/4](lean/NetSlowCoreBoundaryWindowLowInputBridgeCost.lean)
using 4Jbp*≤(I+J+bp*)². Take a joint absolute peak of ΔV and
ΔV+αC₁ and orient it by sign s. At the peak sΔy≥M/4
([selection](lean/NetSlowCoreBoundaryWindowLowInputBridgePeak.lean)).
If the first quantity wins, sC₁≤0 and its derivative points inward.
Otherwise sC₁≥0 and the choice of α cancels the linear C₁ term.
Now sU≥M/5 and r|X|≤p*M/40. The remaining transfer contribution

    −αb [r(sC₁+sX)+p*sU]

is nonpositive. In both cases dilution forces a strictly inward
derivative, [contradicting stationarity](lean/NetSlowCoreBoundaryWindowLowInputBridgeStop.lean).
Thus every core collapses to equilibrium.
