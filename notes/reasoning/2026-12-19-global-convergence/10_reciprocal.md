# Complementary test independent of enzyme abundance

Use exactly the notation and limiting construction of the
[projection test](09_projection.md). The same global convergence conclusion
for sufficiently large regulator total and sufficiently small dilution
holds under the alternative condition
\[
                      n E K < a h .
\]
This depends only on rates, since all of $K,a,h$ scale with E.
In particular with other rates fixed it holds for all sufficiently small
positive N. The limiting balances defining $a,z,t,c,h$ do not involve N.
The bounds on regulator total and dilution can still depend on E and N.

## Reciprocal estimate

Use the same hypothetical sequence of failures, normalized averages and
limits as in the projection proof. Denote the rescaled average by brackets.
In the following calculations keep P and T unfiltered until explicitly
replaced. The actual ratio $1+Y$ stays uniformly away from zero along
this sequence. Otherwise translate complete orbits to times with ratio
tending to zero. The absolute concentrations of $a+h,z,t,p+c,h,y+h$
are uniformly bounded with uniformly bounded derivatives by their equations.
Extract a limit on compact time intervals, using the uniform convergence
of free p to zero. The resulting complete nonnegative orbit satisfies the
limiting balances as differential equations. At a zero of free y the
equation forces c and h to vanish, the $p+c$ equation forces t to vanish,
and then z and a vanish, violating the enzyme total.

Multiply the equation for $yY'$ by $1/(1+Y)-1$ and average. The derivative
integrates to zero and the multiplier has bounded norm. Thus
\[
 \left[\left(\frac1{1+Y}-1\right)
            (P+nH-(1+n)V)\right]\simeq0.
\]
For $B=P,H$, apply the arithmetic-geometric mean inequality to
$(1+B)/(1+Y)$ and $(1+U)(1+V)$, recalling $1+V=(1+U)(1+Y)$.
This gives the pointwise bound
\[
 \left(\frac1{1+Y}-1\right)(B-V)
 \ge 2(1+U)(\sqrt{1+B}-1)-B-UV.
\]
At $B=H$ the right side is
$UH-(1+U)(\sqrt{1+H}-1)^2-UV$.
For $B=P$ use the function
\[
 f(x)=
 \begin{cases}
 9x/8 & 0\le x\le 2/3,\\
 3/2-1/(2x)& x\ge 2/3 .
 \end{cases}
\]
It is continuously differentiable with $0\le f'\le9/8$. It satisfies
$f(x)\le\sqrt x$ and $2x(f(x)-1)\ge x-1$: on the first piece the
second inequality reduces to a square, and on the second the first
reduces to $(\sqrt x-1)^2(2\sqrt x+1)\ge0$.
Thus the P contribution is bounded below by
$2(U-P)(f(1+P)-1)-UV$.
Using $(1+n)[UV]\simeq(1+n)[UH]-[UD_1]$ from the U equation, we obtain
\[
 0\ge 2[(U-P)(f(1+P)-1)]+[UD_1]
       +(1-nEK/(ah)) S/h-o(1).
\]
Indeed $-[UH]\simeq S/h$, $1+U\le E/a+o(1)$ pointwise and
$[(\sqrt{1+H}-1)^2]\le[H^2]\le KS/h^2+o(1)$.

## Dissipation through the two filters

We may now use filtered P as in the projection proof. Its ratio remains
nonnegative since the filters are positive and preserve constants.
The replacement error in the product tends to zero by the Lipschitz
bound and Cauchy–Schwarz. Write $g=f(1+P)-1$. Then
\[
 [(Z-P)g]=-uj[f'(1+P)(P')^2]\ge-(9/8)uj\|P'\|^2.
\]
By the Z equation
\[
 [ZD_1]\simeq [Z(Z-P)]+d[Z(Z-T)]
 \ge (u^2+uj+j^2)\|P'\|^2-o(1)
 \ge 3uj\|P'\|^2-o(1),
\]
using $Z=P+(u+j)P'+ujP''$. Put $B_2=K_1^2-2lK_2$.
The expansion in the projection proof gives
\[
 B_2\ge K_2^2(u^{-2}+j^{-2}+z^{-2})\ge 27K_2^2/l^2,\qquad
 \|D_1\|^2\ge l^2\|P'\|^2+B_2\|P''\|^2-o(1).
\]
Integrating by parts once,
\[
 [D_1g]\simeq -[(K_1 P'+K_2 P'') f'(1+P)P']
 \ge -\frac98\left(\frac13+\frac1{2\sqrt{27}}\right)\|D_1\|^2-o(1).
\]
The coefficient is strictly below $1/2$. Substituting $U=Z+D_1/q$
proves $2[(U-P)g]+[UD_1]\ge-o(1)$. The strict test forces $S\to0$,
hence U and Z tend to zero in norm. The filter equations, enzyme total
and final Y estimate of the projection proof again contradict normalization.
