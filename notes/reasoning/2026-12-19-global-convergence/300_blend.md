# Combining the catalytic and nucleotide comparisons

At positive growth M the removal detection conclusion of
[Variation.last_channels](lean/VariationTransferTest.lean) now holds if
$$
 A/O+(A+M)/J+(D+F+M)/C>1.
$$
The two earlier tests [298](298_removal.md) and [299](299_atp.md)
each omit one of the last two terms. With A=D=F=1, O=J=4, C=6,
M=1/2 the sum is 25/24 while the shorter sums are 5/8 and 2/3.
[VariationBoth](lean/VariationBoth.lean) proves the implications,
strict separation and monotonicity in growth. Thus a check at the
target growth suffices at a hypothetical greatest failing growth.
This connects ADP release and the two catalytic rates to ATP exchange.
The comparison alone does not prove convergence.

Write a=A/O. If the first comparison fails, choose
$$
 \max(0,1-a-(D+F+M)/C)<c<(A+M)/J\le 1-a.
$$
Use the notation of 299 with t=j-cp. Then l+r+g+t=−(a+c)p,
so the sum
$$
 L=(2-a-c)|p|+|l|+|r|+|g|+|t|
$$
dominates both twice the absolute p and twice the absolute l.
[VariationSlowRows](lean/VariationSlowRows.lean) controls the
supporting linear functional for L. If g and t have equal signs,
the estimate of 299 applies with a+c and b scaled by (a+c)/a.
For opposite signs use the identity $a\delta=bg$, hence
$\operatorname{sgn}(g)\delta\ge0$. When t has the sign of p,
the remaining terms are nonpositive. Otherwise their sum is bounded
by $2(Jc-A)|p|$, strictly below ML for L positive by the choice of c
(and directly when p vanishes). See [blend_bound](lean/VariationBlend.lean).
The convention at zero selects the positive sign.
[VariationSlowGrowth](lean/VariationSlowGrowth.lean) proves strict
increase under persistent invisibility, contradicting the same
compact maximum or averaged identity as before.
