# A second threshold that stays bounded under fast nucleotide binding

All conclusions of [the diameter theorem](40_diameter.md) hold also
with the following alternative threshold. Fix
$0\le b_0\le B/(B+C)$ and put
\[
 g=1-b_0,\quad e=B-b_0 C/g,\quad
 X=\max(D,b_0 D+g A),\quad
 Y=\frac{\max(O,b_0 D)}g+(e+b_0(A-D))_+ .
\]
Then it suffices that
\[
                        m\ge\max(X,Fg+Y).                       \tag{1}
\]
In particular choose $b_0=B/(B+C)$ to get $e=0$. Now B,C enter only
through their ratio. Taking $B=C$ and $A=D=F=O=1$ gives $m\ge5/2$
even for arbitrarily large B and C, unrestricted totals, and arbitrary
other positive rates. This contrasts with the bound of 40 which grows
with B in this example. Taking $b_0=0$ instead eliminates C entirely.

## Two new nodes

Use the coordinates of 40 with $\lambda=1$. Replace nodes 1 and 7 by
\[
          u_8=u_1+x,\qquad u_9=(u_7-b_0u_8)/g .
\]
The seven coordinates are now indexed by $2,3,4,5,6,8,9$. The change
is invertible and preserves constant vectors. Write
\[
 Z=u_4-u_8,\quad T=u_6-u_2+g(u_8-u_9),\quad
 V=u_5-b_0u_8-gu_9,\quad W=u_5-u_6 .
\]
These are the deviations in z,t,$-a$,h respectively. In the undiluted
part of the difference equations, rows 3 through 6 remain regular
(positive combinations of differences from the given row), since
$u_7=b_0u_8+gu_9$. The other rows are
\[
 H_2=FT,\qquad H_8=(B+C)Z-DT+AV,\qquad
 H_9=eZ+(b_0 D/g)T+AV+(O/g)W .
\]
In particular
$H_8-H_9=(CZ-DT-OW)/g$.

## Diameter check

Normalize a maximal difference to one as in 40. At the top,
$H_2\le Fg$ and equality forces $u_6=1$.
For $u_8=1$,
\[
 H_8\le D(1-g(1-u_9))+Ag(1-u_9)\le X,
\]
with equality requiring $u_4=1$. For $u_9=1$,
\[
 H_9\le(e+b_0(A-D))(1-u_8)
            +(b_0D/g)u_6+(O/g)(1-u_6)\le Y ,
\]
with equality requiring $u_5=1$. At the bottom the reversed signs
hold by reflection. Thus equality in any positive top bound is
impossible at a maximum over the omega set, since a regular row would
also be at the top with equal derivative. Likewise for negative bottom
bounds. This deals with any pair containing a regular row and also
with the pair 2,9 using the sum of the two bounds.

For $u_2=1,u_8=0$ we have $T\le0$, hence $H_2-H_8\le X$,
with equality again forcing row 4 to share the bottom.
Finally for $u_8=1,u_9=0$,
\[
 H_8-H_9\le \frac{D b_0+(O-D)_+}g
           \le\frac{\max(O,b_0D)}g\le Y .
\]
In fact $Z\le0$, $T=u_6-u_2+g$, $W=u_5-u_6$.
Reflection covers all remaining orientations. This proves the result
including equality. The non-strict pair bounds give the stated
exponential rate on fixed classes for strict (1).

The global stability statement and a stronger joint estimate are
formalized in [284](284_exchange.md). The separate exponential rate
in the last paragraph remains analytical here.
