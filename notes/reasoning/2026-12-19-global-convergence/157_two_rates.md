# A growth test using only phosphate addition and removal

**Theorem.** With arbitrary positive rate constants and totals, every
nonnegative start converges to the unique positive equilibrium if
\[
                              m\ge 7F+3O .
\]
The sensor adds phosphate at rate F in its ATP-bound state. The
removal complex removes phosphate at rate O. These two rates alone
give a sufficient growth test even when the intermediate delivery rate
J and all nucleotide exchanges become arbitrarily fast together.
For example, at $A=B=C=D=J\to\infty$ with $F=O=1$, the bounds of
[40](40_diameter.md), [41](41_exchange_diameter.md) and
[65](65_catalytic.md) can diverge while $m=10$ works throughout.
This is a mathematical high-growth regime with no physiological
estimate of its applicability.

## A diameter of three pools and zero

On the compact omega set of [04](04_execution_trace.md) write
differences from equilibrium as
\[
 X=\Delta(a+h+z+t),\quad U=\Delta(y+h),\quad G=X-U,\quad
 V=X+P,\quad P=\Delta c,\quad x=\Delta(a+h),\quad H=\Delta h,\quad T=\Delta t .
\]
Here t in T denotes ATP-bound sensor. Write $s=\partial+m$.
Using $g=br$ at the current state and $v=bp_*$ as in
[121](121_rapid_growth.md) gives
\[
 sX=J(V-X)-FT,\qquad sV=I(X-V)-gV+v(G-V)-FT,\qquad
 sG=OH-FT.
\]
Let M be the maximum over the set of the diameter of $0,X,V,G$.
Thus $|X|,|U|,|G|\le M$. At a pair attaining the maximum, take the
derivative of the signed difference on a complete trajectory. The
first two rows have nonpositive contributions at an upper extreme
from terms other than $-FT$, and nonnegative at a lower extreme.
The term $-FT$ cancels between nonzero rows. Consequently
\[
 mM\le f+o,\qquad f=F\|T\|_\infty,\qquad o=O\|H\|_\infty.           \tag{1}
\]

## An integral bound on delivery

Let $d=d(G)$ solve
\[
 (p_*-d)(r_*+G-d)=p_*r_*
\]
with both factors positive. It exists uniquely with $d(0)=0$
and derivative strictly between zero and one. As $p=p_*-V$,
$r=r_*+G-V$, put $e=V-d$, $\lambda=b(r+p_*-d)>0$. Then
\[
 se=-IP-\lambda e-FT-sd,\qquad sP=-(I+J)P-\lambda e .
\]
Taking absolute values gives the upper derivative inequality
\[
 s(|e|+|P|)+J|P|\le |FT+sd|
 =|(1-d')FT+d'OH+m(d-Gd')|\le\max(f,o)+mM,
\]
since both d and $Gd'$ lie between zero and G in either order.
Integrating from the past, uniformly on complete orbits,
\[
 B_0:=\sup_t\int_0^\infty e^{-m\tau}
       (J|P(t-\tau)|+F|T(t-\tau)|)\,d\tau
 \le M+(\max(f,o)+f)/m\le(3f+2o)/m .                         \tag{2}
\]
Take the supremum over the whole set as well. The flux itself
can have a large pointwise coefficient J. Only this discounted
integral will be needed.

## A comparison after clipping the binding input

Set $Z=\Delta z$, $L=ky_*$ and $\ell=ka$ at the current state.
Use the equations
\[
 \begin{aligned}
 s x&=-A(x-H)+BZ,\\
 s Z&=A(x-H)-(B+C)Z+DT+JP,\\
 s T&=CZ-DT-FT,\\
 s H&=Lx-(N+O+L)H+\ell(U-H).
 \end{aligned}
\]
Treat $JP,-FT$ as prescribed external inputs in the first three
rows, and initially regard H as prescribed too. The matrix for
$(x,Z,T)$ without dilution is a column Markov generator Q on
the chain with rates $A,B,C,D$. Its propagator has entries
between zero and one. Thus each input contribution together
is bounded in absolute value by $B_0$.

The transfer kernels from H to x and T are respectively
\[
       K_x=\frac{A(s+C+D)}{(s+A+B)(s+C+D)-BC},
 \qquad -K_T=\frac{-AC}{(s+A+B)(s+C+D)-BC}.
\]
Indeed for this input the sum of the three responses is zero.
Both $K_x,K_T$ are nonnegative convolution operators by the
stable Metzler system in $(x,-T)$ after eliminating Z.
Their masses are at most one, by setting $s=m$. In particular
$\|T\|\le B_0+\|H\|$. Write R for the **actual response operator**
to the two external inputs in the x row using Q. Positivity gives
\[
 |x|\le R(J|P|,F|T|)+K_x |H|.
\]

Put $w=(|H|-M)_+$. Since $|U|\le M$, the term with $\ell$
cannot increase w when active. Since $K_x$ has mass at most one,
\[
 (s+N+O+L)w\le L\,[R(J|P|,F|T|)+K_x w].
\]
This holds almost everywhere, also on the zero set of w. Integrate
from the past and iterate the positive inequality. The loop operator
has sup norm at most $L/(m+N+O+L)<1$. Hence w is bounded by the
solution of the equality with the same inputs. That solution is
the h component of a **four-state Markov chain** with dilution.
Indeed put $\ell=0$ in the displayed four equations, use
$(x-H,Z,T,H)$, and replace the two external inputs by
$J|P|,F|T|$. This adds to Q the reversible edge between a and h
with rates $L,N+O$. All propagator entries before dilution are
again at most one. Consequently $w\le B_0$.

## Conclusion

Equations (1) and (2) imply
\[
 m\|H\|\le m(M+B_0)\le4f+3o,\qquad
 m\|T\|\le m(M+2B_0)\le7f+5o .
\]
If $W=\max(\|H\|/4,\|T\|/7)>0$, the T row gives
$m\|T\|\le(49F+20O)W<7mW$. Hence $\|H\|=4W$,
but now $4f+3o<(28F+12O)W\le4mW$. This is impossible.
Thus $T=H=0$, (1) gives $M=0$, and the remaining rows or
the filters give zero for all deviations. This proves the result.
