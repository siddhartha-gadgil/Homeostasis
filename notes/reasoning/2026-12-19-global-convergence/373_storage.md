# From a transfer estimate to a global stability test

The Lean theorem `SlowCore.storage_global` in
[NetSlowCoreCriterion](lean/NetSlowCoreCriterion.lean) gives a sufficient
condition for global asymptotic stability in the fixed class. It covers
positive growth and the closed model above threshold with the usual
absorbing state excluded. The criterion still requires bounds on the
admissible compact cores. There is no claim of unconditional stability.

Fix a steady reference v. Use A,B,C,D,F for the five sensor rates,
K,N,O for removal binding, dissociation and catalysis. Lowercase
a,z,t,h denote **deviations** of sensor coordinates 0,1,2,7.
Write y for actual free output, p for reference free output,
U = y-p+h for the pooled deviation, s = p+U and j for the transfer
flux deviation. Assume y,s positive on the core. Set b=K v₀/O.

## Sensor and removal energies

With q=a+h, r=q+z and M=r+t define

    S = [CF q² + BF r² + BD M²]/2
    D₃ = ACF a² + BCF z² + BDF t²
    S' = (BF r+BD M) j − D₃ − ACF a h − 2m S.

The cumulative coordinates cancel internal binding fluxes.
[NetSlowCoreChain](lean/NetSlowCoreChain.lean) proves this identity.
The output term is

    V = s log(s/y)+y−s + b [s−p−p(log s−log p)]
    V' ≤ [log(s/y)+b U/s−h/y] j + K a h − N h²/y.

The derivative bound uses log concavity twice, including for dilution.
See [NetSlowCoreEntropy](lean/NetSlowCoreEntropy.lean) and
[NetSlowCoreCoupling](lean/NetSlowCoreCoupling.lean).
In K S + ACF V the terms in a h cancel exactly. This leaves a
dissipation term D = K D₃ + ACF N h²/y, and a coefficient W of j
given by the same weighted sum of the two input coefficients.
[NetSlowCoreBalance](lean/NetSlowCoreBalance.lean) verifies this.

## Strictness

Add L times the transfer primitive from [372](372_transfer_mean.md)
and subtract ε U h. For L ≥ 0 the resulting derivative is bounded by

    W j + L [53 η² (M²+U²) − j²] − D − 2m K S − ε (U h)'.

Here (U h)' is evaluated algebraically using the vector field.
[NetSlowCoreCorrector](lean/NetSlowCoreCorrector.lean) proves the bound.
The test requires this expression strictly negative off v on every
admissible core. L and ε may depend on the core. Every extremum on
a compact core has zero derivative along a complete trajectory.
Thus both extrema must occur at v, making every point an extremum
and hence equal to v. This avoids any periodicity assumption.

## Remaining estimates

The purpose of the correction is visible in the exact expansion

    (U h)' = j h − O h² + K v₀ U² + K y a U − (K v₀+N+O+2m) U h.

For bounded m, K v₀ bounded above and away from zero and y,s in
a fixed positive window, seek a small ε absorbing the mixed terms
into D and the new U² term. Then take L large to absorb j, followed
by small η. Uniformity outside such windows remains a separate issue.
