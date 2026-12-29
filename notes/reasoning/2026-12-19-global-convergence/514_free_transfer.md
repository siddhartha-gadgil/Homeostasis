# 514. An explicit slow-transfer theorem without a dosage restriction

[Theorem free_transfer_global](lean/NetSlowCoreBoundaryWindowLowInputFreeTransfer.lean).
With positive rates and totals define Q=CF/(D+F), P=B/(AQ),
T=P+1/Q+1/F and η=min(J,b(E+R)J/(I+J)). Assume

    9Q ≤ B,    OP ≥ 1000,    1000 T η ≤ 1.

Then for every positive dilution the unique positive equilibrium is
globally asymptotically stable from every nonnegative initial state.
At zero dilution require R>Y, prescribe both totals and exclude the
absorbing corner. Attraction is uniform on compact subsets of the
admissible starts for fixed parameters.

In particular 1000 T J ≤ 1 suffices for the third test independently of
both protein totals and all binding speeds. The alternative effective
binding test still depends on the sum of the totals. This removes the
extra hypotheses of 512 and 513, including any regulator reserve above
the closed set point at positive growth. It permits varying expression
at fixed kinetics in the slow catalytic regime. The constants are
conservative mathematical bounds without experimental calibration.

## Signed maxima on a compact invariant core

Use 513 for the effective binding alternative, 511 at zero dilution,
and 510 for m≥8η. Otherwise 0<m≤8η and 1000 T J≤1.
Adjoin equilibrium v to the core and write Δ for deviation from v.
Put D=max|Δc| for transfer complex c, X=ΔZ for mobile sensor Z,
U=Δ(y+h), and p*=v₃. Free unphosphorylated regulator is r.
The [sensor estimate](lean/NetSlowCoreBoundaryWindowLowInputOriented.lean)
with flux JD bounds the first four cumulative deviations by
20 T J D ≤ D/40, including |X| and |Δh|. The
[construction](lean/NetSlowCoreBoundaryWindowLowInputSignedBuild.lean)
uses θ=y*/Y in [0,1], α=(1−θ)J/(I+J+bp*) in [0,1], and

    V=Δ[−θW+(1−θ)(y+(1−β)h)].

Then |V−Δy|≤D/10, |V−U|≤D/8 and
V'=(1−θ)JΔc−Kβ a Δy−mV, where a denotes free ADP-bound EnvZ.

For D>0 choose z at an absolute transfer maximum and s=±1 with
sΔc(z)=−D. Write U₀=sU(z). Stationarity of c gives
(I+J+bp*)D+br(z)D/2 ≤ bp*U₀, using |X|≤D/40.
Thus [D≤U₀, 4αD≤U₀ and r(z)D≤2p*U₀](lean/NetSlowCoreBoundaryWindowLowInputSignedTransfer.lean),
using 4αbp*≤I+J+bp*.

At the maximum of sV, both sV and sΔy are positive. Stationarity
forces α>0 and sΔc>0. At x maximizing s(V+αΔc) we therefore
[still have sΔc(x)>0](lean/NetSlowCoreBoundaryWindowLowInputSignedPeak.lean).
Write U₁=sU(x). Comparing with z gives
U₀≤U₁+αsΔc(x)+D/4, so U₁≥U₀/2.

The [pool comparison](lean/NetSlowCoreBoundaryWindowLowInputSignedPool.lean)
is r(x)D≤16p*U₁. For s=1 regulator conservation gives
r(x)−r(z)=U₀−U₁−D−Δc(x)≤0. For s=−1 it gives
r(x)≤r(z)+U₁+2D≤r(z)+5U₁, and sensor conservation at z
gives D≤2p* because Δc(z)=D and |X(z)|≤D/40.

Consequently r(x)sX(x)+p*U₁≥0. The derivative at x is

    −m s(V+αΔc) − Kβ a sΔy − αb[r(sΔc+sX)+p*U₁] < 0,

a contradiction. If D=0 any nonzero V likewise forces a nonzero
transfer deviation at a signed maximum. Thus all deviations vanish
by the sensor bounds and conservation. See the
[contradiction](lean/NetSlowCoreBoundaryWindowLowInputSignedStop.lean)
and [global argument](lean/NetSlowCoreBoundaryWindowLowInputSignedGlobal.lean).
