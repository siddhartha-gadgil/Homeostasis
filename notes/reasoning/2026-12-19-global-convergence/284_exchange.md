# A sharper threshold for fast nucleotide exchange

Use [41](41_exchange_diameter.md) with $t=b_0$, $g=1-t$,
$L=tD/g$, $H=O/g$, $P=e+t(A-D)$. Recall that
$Y=\max(H,L)+P_+$. Replace the old threshold $\max(X,Fg+Y)$ by
$$\max\{X,Fg,Y,\max(H,L-F)+(Fg+P)_+\}.$$
This is no larger because $F,g>0$. The bounds work at equality.
They give global stability throughout the positive range of both
protein totals and of association, transfer and complex dissociation
rates. The individual thresholds are sufficient only.

For the exceptional pair $u_2=1,u_9=0$, the exact difference is
$$H_2-H_9=(L-F)(1-u_6)+Hu_6+(Fg+P)u_8-eu_4-(A+H)u_5.$$
At positive maximal diameter, all top rows have strictly positive
drift and all bottom rows strictly negative drift by the individual
upper bounds and reflection. Hence $u_5>0$ since row 5 is regular.
The last term makes the joint estimate strict. The same strictness
comes from $-Ou_5/g$ for the pair 8,9. For the pair 2,8 the top drift
would be nonpositive. The other estimates are as in 41.

For a simple consequence, assume
$$B\le C,\quad (B+C)O\le CD,\quad CF+BA\le BD.$$
Then $m\ge D$ suffices by taking $t=B/(B+C)$, since $e=0$,
$Fg+P\le0$ and $H,L\le D$. This describes a regime where the ATP
complex dissociation rate controls the dilution test even if
nucleotide binding is very fast. For $B=C\ge10$, $A=1,D=4,F=3,O=2$,
this works at $m=4$ while **every** weight of the old test fails.
This is a comparison of criteria, without inference about cell growth.

Lean checks the normalized peak equations in [ExchangePeak](lean/ExchangePeak.lean)
and [ExchangeBounds](lean/ExchangeBounds.lean), the dynamical change
of variables in [ExchangeLift](lean/ExchangeLift.lean), the compact
argument in [ExchangeCore](lean/ExchangeCore.lean) and the full
result, comparison, corollaries and strict example in
[ExchangeGlobal](lean/ExchangeGlobal.lean).
