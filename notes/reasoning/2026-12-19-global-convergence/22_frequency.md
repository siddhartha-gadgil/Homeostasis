# A closed-system frequency inequality and a limitation of the filter argument

The [nonlinear stage](20_nonlinear_filter.md) uses small variation
of the dephosphorylation complex ratio H to prove an averaged inequality
on the phosphotransfer side. It fails in general if H is allowed to
vary as an input, even with the remaining balances imposed. However
a different combination of both sides has a strict frequency inequality
at **all** positive closed equilibria. This gives another independent
proof of local exponential stability at zero dilution with a small
certificate. See the [exact checker](computations/verify_frequency.py)
and its [25 monomial pairs](computations/phase_pairs.json).

## Frequency inequality

Use [the equilibrium normalization](15_four_stage.md) with zero dilution.
For this section uppercase variables $A_1,Z,T,P,R,C_1,Y,H$ are complex
amplitudes of deviations in the eight ratios. Write $U=P+R$,
$D=q(A_1-Z)$ and $\langle X,Y\rangle=\operatorname{Re}(X\bar Y)$.
Consider any positive frequency. Multiply the eight equilibrium capacities
by that frequency and write $s=\mathrm i$, so every time derivative is
represented by s with the scaled capacities. Keep the dimensionless
flux ratios q,d,i,n unchanged. Define $u=t/(1+d)$, $v=c/(1+i)$.

Temporarily leave out the binding law for free output. Every nonzero
solution of the remaining balances
\[
\begin{aligned}
 D&=-s(aA_1+hH),& z s Z&=D+C_1-Z+d(T-Z),&
 Z&=(1+us)T,\\
 U&=(1+vs)C_1,& r s R&=H-(1+cs)C_1,&
 p s P&=T-(1+cs)C_1
\end{aligned}
\]
satisfies
\[
 \langle A_1-H,C_1-H\rangle+\langle A_1,D\rangle
                       >\tfrac12|C_1-H|^2 .                       \tag{1}
\]
Here nonzero refers to the displayed variables, excluding the unused Y.

To prove this put $w=p/r$, $k=1/q$, $b=c-v$ and
\[
 M=(1+w)(1+cs)+ps(1+vs),\quad Z_0=1+us,\quad
 G=(1+zs)Z_0+dus,\quad J_0=(1+sak)G+saZ_0 .
\]
Eliminating P and R gives $T=MC_1-wH$. Also
$D=GT-C_1$, $A_1=Z_0T+kD$ and
\[
 (J_0 M-(1+sak))C_1=(wJ_0-sh)H .
\]
Set $H=J_0 M-(1+sak)$ and $C_1=wJ_0-sh$. The checker expands
four times the difference in (1) with these substitutions as a
polynomial in the ten independent positive variables
$a,z,u,b,p,v,w,h,k,d$. Of 938 terms, 25 have negative coefficients.
After a further scaling by four, subtract the 25 specified nonnegative
polynomials $n(X^\alpha+X^\beta-2X^{(\alpha+\beta)/2})$
with positive integer n. The remaining coefficients are nonnegative
with at least one strictly positive. Thus this choice of amplitudes
is nonzero. The displayed scalar linear equation is nontrivial, so
all other nonzero solutions are complex multiples of the checked
solution, proving (1).

For an imaginary eigenvalue the missing equations require
\[
 Y=H-A_1+\eta sH,\qquad ysY=C_1-H-hsH,\qquad
 \eta=h/(1+n).
\]
Take the real inner product of the second equation with Y and
use $\langle A_1,D\rangle=-h\langle A_1,sH\rangle$. The left
side of (1) becomes
\[
 \eta\langle sH,C_1-H\rangle-\eta h|sH|^2
 \le\eta |C_1-H|^2/(4h),
\]
a contradiction. At frequency zero the stationary linear equations
give $A_1=Z=T=C_1=H=U$ and $Y=0$. Both P and R are negative multiples
of this common amplitude by the two linearized totals. Thus $U=P+R$
forces zero. There are no imaginary-axis roots.

The eight positive equilibrium amounts and four positive dimensionless
flux ratios range over a connected orthant. At the all-ones point
in flux time the restricted characteristic coefficients in descending
order are $(1,18,120,366,516,308,64)$ with leading Hurwitz determinants
$18,1794,494964,193927712,48748350592,3119894437888$.
Continuity now proves the Hurwitz property throughout, hence local
exponential stability on each fixed-total class.

## An actual periodically driven obstruction

Take that same all-ones equilibrium and use real ratio variables again.
Prescribe $H(t)=1+\epsilon\cos t$, replacing the normalized association
product $A_1Y$ by $H+H'/2$ in all its occurrences. This is positive
for small $\epsilon$. Impose both totals, so P and Y are determined.
The remaining equations in $A_1,Z,T,C_1,R$ have a positive periodic
solution near equilibrium. Indeed their homogeneous Jacobian at zero
forcing has characteristic polynomial
\[
 s^5+12s^4+48s^3+74s^2+40s+4 .
\]
It has no root at an integer multiple of the imaginary unit, since
$12k^4-74k^2+4\ne0$ for integer k. The time-$2\pi$ fixed-point
equation is therefore invertible in the initial state at zero forcing
and the implicit function theorem applies. All concentrations remain
positive by continuity.

Write the first variations as $\operatorname{Re}(B e^{\mathrm i t})$.
For $A_1,Z,T,C_1,R$ the exact amplitudes are
\[
 \frac1{3413}(-2335-1307\mathrm i,-1028-229\mathrm i,
 -914+228\mathrm i,394-636\mathrm i,242-2383\mathrm i).
\]
The checker substitutes them into the five balances. With $U=PR$
the ordinary period mean therefore satisfies
\[
 \operatorname{mean}((T-U)(U-1))
 =-\frac{425}{2\cdot3413}\epsilon^2+O(\epsilon^3)<0 .
\]
Thus the inequality for the nonlinear stage cannot be deduced from
these balances alone. The forcing does not satisfy the missing binding
law. In particular this example is not an autonomous counterexample.

## One possible nonlinear target

For a compact interior invariant measure of the original closed system
all eight letters now denote real ratios. A direct extension worth
testing on the driven system is
\[
 \left[2A_1\left(\sqrt{C_1/H}-1\right)-(h/a)D\log H\right]>0 .
\]
Here D is $q(A_1-Z)$ and the brackets are ordinary averages.
For the unforced system the expression must be nonpositive.
Indeed average $yY'/Y$, use $V=A_1Y=H+hH'/(1+n)$,
$C_1/Y\ge2A_1\sqrt{C_1/H}-A_1 V/H$ and
$H'/Y\le A_1H'/H$. Integrating by parts gives
$[A_1H'/H]=[D\log H]/a$.
On a driven periodic branch with mean-normalized inputs,
$[C_1-H]=0$. The quadratic term in the proposed test for a single
harmonic is one half the left side of (1) minus
$|C_1-H|^2/8$, hence positive. Finite-amplitude positivity is open.
