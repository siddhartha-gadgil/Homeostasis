# 504. Scarce sensor and low supply at every transfer association speed

**Theorem** ([interior_supply](lean/NetSlowCoreBoundaryWindowLowInputInterior.lean)).
Fix 0 < r ≤ 1 ≤ T. There is q > 0 such that for all positive
rates and totals with

    A/J, B/J, N/J, O/J in [r,T],    I/J ≤ T,
    r ≤ Y/R ≤ 1−r,    E/R ≤ q,    Q/J ≤ q,

the positive equilibrium is globally asymptotically stable for every
dilution m ≥ 0, with no restriction on transfer association b.
Positive growth permits every nonnegative initial state. At zero
growth use the specified totals and exclude the absorbing corner.
At fixed parameters attraction is uniform on compact sets of these starts.

**Stronger alternative** ([rare_supply](lean/NetSlowCoreBoundaryWindowLowInputMixed.lean)).
Use the relative window of 503, including E/R ≤ T and Y/R ≤ 1−r.
A common cutoff suffices when Q/J ≤ q and either

* Q/(bR) ≤ q, or
* E/R ≤ q and KE/J ≤ q.

Indeed KE/J = (Q/J)(A/B)((N+O)/O)(E/Y), which gives the first
theorem by reducing q. In particular a target strictly inside the
regulator range permits transfer binding to become arbitrarily slow
compared with supply. The phosphorylated sensor can accumulate
when transfer is slow. The proof controls deviations in that pool.
No common settling time, fitted physiological cutoff, or guarantee
at zero association follows.

## Proof

Use 503 when bR/J is above a small threshold. Below that threshold
the two complex deviations are small in units of the maximum M of
all species deviations from equilibrium. For the transfer complex
use its peak equation and b(E+R) small. For the removal complex
use the steady bound on K y* and small KE. The stock estimate of
503 gives p ≤ η r* throughout the core for a small η, where p is
phosphorylated EnvZ and r* is equilibrium free unphosphorylated OmpR.
Here and below η is auxiliary, chosen before the final cutoff.

The new [donor identity](lean/NetSlowCoreBoundaryWindowLowInputDrive.lean)
uses j=J/(I+J), G=Q/(1+B/A+C/(D+F)), γ=(F−G)/(D+F) and

    X = p + (1−j)c,    Z = X + γt − (G/A)(a+h).
    X' = Ft − jbpr − mX,
    Z' = G(E−p−c−h) − jbpr − mZ.

Here r in the dynamics denotes free OmpR. Suppose the maximum P of
|p−p*| is at least σM for a fixed small σ. At a peak of |X−X*|
the transfer term has the sign of X−X* because p ≤ η r*.
The [forward comparison](lean/NetSlowCoreBoundaryWindowLowInputForward.lean)
then gives P ≤ max|Z−Z*| + 3ηM. At a peak of |Z−Z*| the
[reverse comparison](lean/NetSlowCoreBoundaryWindowLowInputReverse.lean)
bounds its maximum by γ max|t−t*| + 5ηM.

Consequently both C/(D+F) and F/(D+F) exceed σ/2. The former
forces γ ≤ 1−δ for some δ > 0 fixed by σ and B/A. The latter
forces C small since Q is small. The [shifted ATP estimate](lean/NetSlowCoreBoundaryWindowLowInputCap.lean)
gives max|t−t*| ≤ P+2ηM. This contradicts 12η < δσ.
The [resulting donor bound](lean/NetSlowCoreBoundaryWindowLowInputSeparation.lean)
and the earlier weighted regulator and sensor comparisons imply
[rigidity](lean/NetSlowCoreBoundaryWindowLowInputComparison.lean).
The [cutoff selection](lean/NetSlowCoreBoundaryWindowLowInputRareCut.lean)
is made in normalized units R=J=1.
