# A weighted dilution test independent of both totals

The full global stability argument in [40](40_diameter.md) is checked
in Lean. [WidthPeak](lean/WidthPeak.lean) handles ties and reflection,
[WidthDrift](lean/WidthDrift.lean) normalizes the maximizing pair,
[WidthLift](lean/WidthLift.lean) verifies the weighted dynamics, and
[WidthCore](lean/WidthCore.lean) excludes nontrivial compact cores.
[WidthGlobal](lean/WidthGlobal.lean) gives global stability and the
following consequences. Use the names of rates from 40.

For every $t\ge1$ it suffices that
$$m\ge\max(tB,C/t)+(O-B+(t-1)A)_+.$$
Indeed $C/t\le C$, so the extra paired constraint in 40 is automatic.
Taking $t=1$ recovers the original four-term test. If $B\le C$,
taking $t=\sqrt{C/B}$ gives
$$m\ge\sqrt{BC}+(O-B+(\sqrt{C/B}-1)A)_+.$$
Thus when $O+(\sqrt{C/B}-1)A\le B$ it suffices to reach the
geometric mean of the two binding rates. This can reduce the cutoff
substantially for asymmetric nucleotide binding. The result is
independent of the transfer rates and the two protein abundances.
It does not imply oscillation at lower growth or give a measured
physiological threshold. The more general Test.global allows
$t<1$ with the equilibrium-dependent side condition from 40.

The separate change of variables of [41](41_exchange_diameter.md)
gives a positive coefficient of $T$ in row 9, since
$gH_9=H_7-b_0 H_8$. The displayed sign has been corrected.
