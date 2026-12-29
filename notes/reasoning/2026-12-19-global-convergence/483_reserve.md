# 483. A 25-sensor regulator reserve

**Theorem** ([relative](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
Keep the three relative comparisons of 482. The same global stability
conclusion holds for R ≥ Y + 25E. The improved bound permits a larger
sensor pool at any fixed excess R−Y. It is a sufficient estimate
and does not identify a transition in the dynamics.

Use the comparison split at gJ/(I+J)=1.95q, where g=br*, and set
ρ=(q+m)/O and η=q/J. The equilibrium [stock estimate](lean/NetSlowCoreBoundaryWindowMobilePeak.lean)
gives r* ≥ 22.95E. Use the weights

    slow     (23.9, 21, 110, 110+3ρ, 35, 5.65)
    fast     (13.5−16.4η, 13.5, 110, 110+3ρ, 34.9, 16.2).

The common correction now costs 32M, the penalized maximum at most
74M and the two regulator coordinates at most 109M for m ≤ q/5.
For m ≥ q/5 use the direct estimates as before.
The fast donor comparison uses 1.95(12.68−97.32/22.95) > 16.4.

The slow complex estimate uses 1.95(23.9+134/22.95) < 57.995.
Thus |Δc| < 2.9M, |Δz| < 11.2M and |T| < 5.65M.
At the corrected maximum both donor coordinates are at least 4.7M,
so the signed free regulator deviation is at most 106M.
Use 4.7(22.95) > 106 and 19.95−2.9 > 11.2+5.65+110/800
in the [sign argument](lean/NetSlowCoreBoundaryWindowMobileSlow.lean).
