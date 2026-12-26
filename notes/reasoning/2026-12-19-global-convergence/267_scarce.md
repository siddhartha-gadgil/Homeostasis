# Global convergence with scarce ADP-bound sensor at high competition

Use [266](266_signed.md) notation. Assume positive kinetics and growth,
R≥35E and 0.24R≤P≤0.30R at a positive equilibrium.

**Theorem.** Global asymptotic stability from all nonnegative starts
with attraction uniform on compact sets follows if

    5a≤E,    100h≤a,    na≥100E.

Here a is ADP-bound EnvZ outside the removal complex. The criterion
allows both ATP throughput and transfer to be fast at any donor share
of the non-ADP pool. It also allows the free ADP fraction to tend
to zero as competition grows. The occupancy and competition thresholds
are model conditions without joint experimental confirmation.

## Proof

Use 230 for O≤15m. On a compact complete core put B=(V+C₀)/r.
Since n≥500, 266 implies X≤EB. Thus D₀=EB and Y≤2EB,
C₀,T≤3EB. The removal gain of 260 is now 0.043 since y≥0.236R
and Qh=kay. Hence H≤0.4EB. Use the intermediate stock estimate
of 266 to obtain

    X−H≤(0.585a+11.5E/n)B≤0.7aB,
    H≤0.043(0.7+0.76)aB≤0.064aB,    X≤0.764aB.

Here V≤rB≤0.76RB. Also B≤1.2 by V≤0.76R, C₀≤E and r≥0.70R−E.
At every point u, 258 gives a(u)+h(u)≥0.83a−E/n≥0.82a.
Since h(u)≤h+H≤0.087a this yields a(u)≥0.73a.

Suppose B>0. At any point, the difference between the residual
displacement ΔW of 247 and ΔP costs at most 2.763EB by the two
quarter estimates of 266 and H≤0.013EB. At a maximum of |ΔW|
choose ε so εΔP≥0. Then

    εΔP ≥ (r−8.526E)B ≥ 14.97EB,
    εΔr ≤ 0,    εΔy ≥ 1.42yB,
    εΔ(U+P) > 0.2(U+P)B.

Indeed r≥0.70R−E and 35E≤R. Since εΔa≥−0.828aB, we get
εΔ(ay)≥(0.73·1.42−0.828)ayB≥0.2ayB. But X≤0.2GB, where
G=z+t+p+c. Subtract the steady residual equation and multiply by ε.
Dilution and removal together cost strictly more than
0.2[m(U+P)+βkay]B=0.2wGB, exceeding the available stock change.
Hence B=0 and recovery finishes.

## Example and Lean

For E=m=1, R=35 take (a,z,t,p,r,c,y,h)=(.2,.198,.2,.2,25.35,.2,9.448,.002).
For all phosphate throughputs T≥201 the rates scarceRates give
A=1, 0.402n=T, 0.398f=T, 0.4g=T−0.4 and Oh=T−9.85.
All concentrations stay fixed as both rates and competition diverge.
The family is a construction, without a claim that cells reach these rates.

See [stock_gap](../../../LeanTheory/Design/EnvZDrivenSignedPeak.lean)
and [scarce_output, scarce_bounds, scarce_global and scarce_family](../../../LeanTheory/Design/EnvZDrivenScarce.lean).
