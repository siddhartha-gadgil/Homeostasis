# A uniform slow-transfer theorem at sustained throughput

[effective_through_uniform](lean/NetSlowCoreThroughUniform.lean) fixes only
A,B,C,D,F,N,O and two constants 0<q≤M. There is δ>0 such that
global asymptotic stability in the prescribed class follows if

    K m E ≤ M,     q ≤ K J c* ≤ M,     0 < η < δ.

Here c* is the transfer complex at an equilibrium in the class.
The initial-state conventions are those of [375](375_equilibrium_stock.md).
The same δ works for all totals and positive b,I,K, including I=J.
Thus the conclusion does not require sensor abundance, regulator
abundance or the transfer-complex residence time to be bounded.
The *scaled* synthesis and actual steady flux are restricted. The
supply inequality entails m q ≤ η M because Jc* ≤ η E, so positive growth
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
by M and K P by M+refCap (for η≤1 and P=Jc*+ηT*). This gives capBound.
[scaled_stock](lean/NetSlowCoreStockScale.lean) proves both bounds.

Take H=max(1,refCap,capBound) and
l=min(q/(8H),B q/(2(A+1)C)). The lower bound on K a* follows
from the sensor inequality and that on K y* from j≤(K a*+m)y*.
[through_global](lean/NetSlowCoreThrough.lean) applies 375 for

    η < min(1,q/M,B O q/(2 C M),q/(2 H),O l/H,bandCut).

The products K Y and all coefficients here depend only on the seven
fixed rates and the chosen interval. The unit-flux example in 375
is a concrete illustration with the sharper direct stock test.

## Weak binding and rapid catalysis

Here η=min(J,b(E+R)J/(I+J)). For the scaled proof replace P and the
two error terms J M in 375 by Jc*+ηT* and η M, respectively.
At two complex extrema with states u and v, for c(u)>c(v), both
free reactant increments are bounded above by T(v) by conservation.
The increase in the product is at most (E+R)T(v) by expanding one
factor at a time. The complex balance gives the delivery estimate,
and 375 gives the catalytic estimate. Taking the better one yields

    J(c(u)−c(v)) ≤ η T(v).

The equilibrium complex balance also gives Jc* ≤ η E. See
[flux_gap and flux_ref](lean/NetSlowCoreStockSpeed.lean).
The theorem with J in place of η remains a corollary.

[weak_global](lean/NetSlowCoreWeakPair.lean) takes m=0 and the seven
fixed rates and K equal to one. For every I>0, J≥1 and all sufficiently
small s>0, uniformly in both rates, take

    b=(I+J)s²/J,   E=6+1/s+1/J,   R=2+1/s+1/J,
    v=(2,2,1,1/s,1/s,1/J,1,1).

Then Jc*=1 while η≤(8+2/J)s²+2s. At fixed I,J the large free reactant
pools compensate for slow binding. The class is globally asymptotically
stable away from the absorbing state. These are model examples,
without physiological calibration.

The remaining slow-transfer issue includes cases of unbounded scaled
synthesis or flux, and vanishing actual flux when the capacity stays large.
