# Independent variation of both association rates

**Theorem.** At m=1, E=3.2, R=500 take the rates
(0.1,0.21,133,1,131,b,1,130,k,1,10). For every b,k>0 the positive
equilibrium is globally asymptotically stable, with uniform attraction
on compact sets of nonnegative starts for each fixed pair. If b≥10 then

    0.24 ≤ (y*+h*)/R ≤ 0.28,     9.5 k a* ≤ h* ≤ (35/3) k a*.

See NetIndependent, namespace Crossing.Net.Both, theorems independent
and stimulated. This supersedes 315–316 and uses the same background.
Even in the stimulated band, h*/a* can be arbitrarily small or large.
The flux through the removal pathway is limited by the supply of
ADP-bound EnvZ. Fast binding can change its free fraction dramatically
while leaving the total phosphorylation fraction within a narrow range.
The numerical constants are constructed. No uniform relaxation time
over rates or experimental calibration is claimed.

## Equilibrium restrictions

Write u=k a*, q=b p*. Omit stars in this paragraph. As before,

    z=t=c+p/131,   1.1a+h=0.21z,   qr=132c,   uy=12h,   y=130c−11h.

Then 3c≤E, r≥340, q≤1. For b≥3/5 use p≤132c/204 and
E≤3.21(c+p/131)+p to obtain 99≤y+h≤140 and 300≤130/q≤700.
For b≥10 replace 204 by 3400 to get 120≤y+h≤140 and 114≤y≤140,
giving the stated bounds by uy=12h. Crucially if u≥1/20 then y≤240h,
so 130c≤251h≤251·0.21(c+p/131). Hence 500b≤2 by bpr=132c
and r≥340. See NetAssociation.limits. This last restriction allows a
separate estimate precisely where removal would be hardest to control.

## Free ADP-bound sensor in the storage

Let A denote the deviation of free ADP-bound EnvZ, P that of pooled
OmpR-P, C that of the transfer complex. X,Y,U are the cumulative
sensor deviations in 311. Put g=br and s=ky with r,y the current free
concentrations. On stationary support 340≤r≤500 by 314. The rows are

    X' = 0.21Y−1.21X−0.1A,       Y' = 133X−135Y+U+130C,
    U' = 131Y−132U+130C,         P' = 130C−10X+10A−P,
    A' = 0.21Y+(10.79+u)X−(12.1+u+s)A−uP,
    C' = −g(U+C)−q(P+C)−132C.

Thus unbounded s occurs only as damping. Use the storage

    (P²+αX²+βY²+γU²+wA²+λL²)/2.

Use the first applicable row of the table. Set j=wu.

| condition | L | α | β | γ | w | λ | t | box |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| u≥1/20 | C | 1000 | 4 | 4 | 10/u | 200 | 0 | w∈[0,200], g∈[0,2], j=10 |
| b≤3/5 | C | 18000 | 90 | 75 | 100 | 200 | 100 | j∈[0,5], g∈[0,300] |
| otherwise | U+C | 180000 | 440 | 460 | 300 | 130/q | 100 | λ∈[300,700], j∈[0,15], g≥204 |

The mixed P terms are bounded by

    ξ P M−10PX+(10−j)PA ≤ 7P²/8+8450M²+200X²+tA²,

where (ξ,M)=(130−200q,C) in the first two rows and (−130,U) in
the third since λq=130. This follows by completing squares with P²
budgets 1/2, 1/8, 1/4. Drop wsA² and, in the first two rows, 200qC²
from the losses. In the third use g=204 in λgL². The resulting
negative derivative less P²/8 is bounded below by a form affine in
the two indicated box variables. Complete squares in A,X,L,U, leaving Y.
The first four pivots are positive and the final coefficient nonnegative
at all twelve corners (NetEliminate and NetCorners). Interpolation,
then stationary polarization as in 312, proves the result. NetKinetics,
NetAllowance, NetDissipation and NetBothStorage check the substitutions
and cases. No positive lower bound on either binding rate enters.
