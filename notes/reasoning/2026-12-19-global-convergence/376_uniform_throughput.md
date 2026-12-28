# A uniform slow-transfer theorem at sustained throughput

[through_uniform](lean/NetSlowCoreThroughUniform.lean) fixes only
A,B,C,D,F,N,O and two constants 0<q≤M. There is δ>0 such that
global asymptotic stability in the prescribed class follows if

    K m E ≤ M,     q ≤ K J c* ≤ M,     0 < J < δ.

Here c* is the transfer complex at an equilibrium in the class.
The initial-state conventions are those of [375](375_equilibrium_stock.md).
The same δ works for all totals and positive b,I,K, including I=J.
Thus the conclusion does not require sensor abundance, regulator
abundance or the transfer-complex residence time to be bounded.
The *scaled* synthesis and actual steady flux are restricted. The
supply inequality entails m q ≤ J M because c* ≤ E, so positive growth
must become slow in this family.

## Uniform constants

Write j=Jc*. From the equilibrium equations and conservation,

    C z* ≥ j,   B z* = (A+m) a* + m h*,   O h* ≤ j.

For m≤1 and 2 C m≤B O this gives B j ≤ 2(A+1)C a*. Also
K a* y* ≤ j(1+N/O). Thus K y* ≤ 2(A+1)C(1+N/O)/B.
See [reference_bounds](lean/NetSlowCoreMeanStock.lean).
The weighted balance at equilibrium bounds scaled mobile sensor by
(r+g)M+(r+g+f)M, with r,g,f from 375. Add the K y* bound to get
refCap. In the formula for the stock bound in 375 replace K m E
by M and K P by M+refCap (for J≤1). This gives capBound.
[scaled_stock](lean/NetSlowCoreStockScale.lean) proves both bounds.

Take H=max(1,refCap,capBound) and
l=min(q/(8H),B q/(2(A+1)C)). The lower bound on K a* follows
from the sensor inequality and that on K y* from j≤(K a*+m)y*.
[through_global](lean/NetSlowCoreThrough.lean) applies 375 for

    J < min(1,q/M,B O q/(2 C M),q/(2 H),O l/H,bandCut).

The products K Y and all coefficients here depend only on the seven
fixed rates and the chosen interval. The unit-flux example in 375
is a concrete illustration with the sharper direct stock test.

## Open extension

Try replacing J by effective speed η throughout the estimates on flux
differences. At a complex extremum expand the binding product about
the reference and bound the free concentrations by their totals.
A further issue is the case of unbounded scaled synthesis or flux.
