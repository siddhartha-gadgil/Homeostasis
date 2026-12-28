# One energy for both size regimes

The two cases proposed in [378](378_product_peak.md) can share a single
compactness argument. Normalize deviations by M, the maximum five-coordinate
magnitude, assumed positive. In this note x,z,t,H,Y,U are normalized and
U=H+Y. Set p=min(2,a*/M). The energy on normalized deviations is

    O S + ACF p U,

where S is the sensor quadratic from 373. The cutoff at 2 keeps the
coefficient bounded even for tiny excursions. In both cases x+p≥0.

[peak_obstruction](lean/NetSlowCorePeakDrift.lean) proves the following
for fixed seven rates, m≤B and p≥d>0. For some ε>0, if η≤ε, a nonzero
excursion on an admissible compact core is impossible when throughout it

    x+p ≥ 0,    Y ≥ −ε,    U ≥ −ε,    (x+p)Y ≤ ε.

At the energy maximum the derivative vanishes. A compact box of pairs
of normalized states at the energy and magnitude maxima suffices.
If ε=0, the mixed dissipation (x+p)H=(x+p)U−(x+p)Y is nonnegative,
forcing x,z,t,H,Y all zero at the energy maximum. At the magnitude
maximum the energy must therefore vanish. This gives U=x+H=z=t=0,
and x=Y≥0 with (x+p)Y≤0 forces x=0, contradicting magnitude one.
See [Clipped](lean/NetSlowCoreClipped.lean), [PeakGap](lean/NetSlowCorePeakGap.lean)
and [PeakPoint](lean/NetSlowCorePeakPoint.lean).

## Next estimates still to formalize

Let P=Ka*, C=linearCost+Ky*. The product estimate gives |Ka Y|≤C.
When a*≥2M, Ka≥P/2, hence |Y|≤2C/P and |(x+p)Y|≤6C/P.
When a*≤2M, Y≥−2Ky*/P and |(x+p)Y|≤2C/P.
At the minimum of U the pooled balance gives U≥−2C/P−η/O.
It remains to ensure P large and M≤constant times a* for a hypothetical
failure of the uniform theorem. See 378 for the supply estimates.
