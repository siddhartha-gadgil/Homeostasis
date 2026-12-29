# 478. No upper bound on ATP return

**Theorem** ([binding_free](lean/NetSlowCoreBoundaryWindowMobileGlobal.lean)).
The global stability conclusion of [477](477_both_free.md) holds with
the upper bound D+F ≤ 3q deleted. The lower bound 2C ≤ D+F remains.
In particular, arbitrarily rapid dissociation of ATP from EnvZ is
compatible with convergence within these inequalities. Changing the
rate also changes the threshold Y. The reserve is checked at the
resulting threshold.

**Proof.** On a compact invariant core put L = max |Δz| and
T₀ = max |T|. Evaluate the ATP equation at its own absolute peak.
It gives (D+F+m)T₀ ≤ C L. At the free sensor peak, therefore,

    (B+C+m)L ≤ 166qM + D T₀ + 43.5qM ≤ 209.5qM + C L.

Cancel C L. This gives L ≤ 10.475M, stronger than the 11.4M
required in the [slow transfer argument](lean/NetSlowCoreBoundaryWindowMobileFree.lean).
There is no need for the two peaks to coincide. All other estimates
of 477 apply unchanged.
