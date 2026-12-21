# Forgetting initial conditions under changing growth and delivery

**Theorem.** Fix positive totals and all rates except
\[
 m(t)=\epsilon\lambda(t),\quad J(t)=\epsilon j(t),\quad b(t),\quad I(t).
\]
Let these four functions $\lambda,j,b,I$ take values in fixed compact
positive intervals. They may be continuous with no restriction on
frequency, relative phase or derivatives. For sufficiently small
positive epsilon any two nonnegative solutions driven by the same
input approach one another. For a periodic input there is a unique
positive periodic solution of that period attracting every start.
The smallness bound is independent of the period and waveforms.
Synthesis tracks the instantaneous dilution in the two source terms.

Thus changing growth need not be slow relative to equilibration.
During the same history the efficiency of phosphate delivery can
vary as well. The result predicts agreement of responses to a shared
input, without predicting a constant response or identifying a
particular environmental stimulus with these changes.

## Proof

Allow bounded measurable inputs within the same intervals. We show
uniqueness among bounded entire nonnegative solutions for each common
input on the real line. Totals necessarily equal E,R by their scalar
balances. Use $X=(a,z,t,h)$, $x=(a+h,z,t)$, $U=y+h$, $s=\partial+m$.
By the positive chain estimate of [163](163_delivery.md) driven by
$Jc+mE$, every entire solution has $X=O(\epsilon)$, hence
$|y'|+|U'|=O(\epsilon)$ almost everywhere. All constants below are uniform.
Moreover $y\le S+O(\epsilon)$. Indeed with $\ell$ from 162,
\[
 s(U-S-\beta h-\ell x)=-m(E+S)-k\beta a(y-S).
\]
Where the parenthesis is positive, $y>S$ since
$\ell x\ge(1+\alpha)h$. Its positive part therefore decays at
least at rate $\inf m$, and is zero by boundedness in the past.

Subtract two such solutions, indexed 1 and 2. Put
$D=\|\Delta U\|_\infty$, $P=\mathbf1^\top X$.
The exact transfer difference is
\[
 (\partial+I+J+m+b(r_1+p_2))\Delta c
      =-b(r_1\Delta P+p_2\Delta U).
\]
It gives $\|\Delta c\|_\infty\le D+\|\Delta P\|_\infty$.
The X difference has stable matrix $L(y_1)-m\,\mathrm{Id}$ and
forcing $J\Delta c\,e_z+k a_2\Delta y(e_h-e_a)$. Hence
$\|\Delta X\|_\infty\le C\epsilon(D+\|\Delta X\|_\infty)$.
Absorbing yields $\Delta X=O(\epsilon D)$, $\Delta c=O(D)$,
$\Delta U'=O(\epsilon D)$. At every time t with $\Delta U(t)\ge0$
one further has $\Delta c(t)\le C\epsilon D$. Indeed
$\Delta U(t-v)\ge-C\epsilon Dv$ for $v\ge0$ and the transfer
equation integrates this estimate against an exponentially
decaying kernel with exponent at least $\inf I$.

Consider the corrected difference
\[
 W=\Delta U-\beta\Delta h-(y_1/S)\ell\Delta x .
\]
Using $s\ell\Delta x=J\Delta c-A\alpha\Delta a$ gives exactly
\[
 sW=J(1-y_1/S)\Delta c-k\beta a_2\Delta y
                    -(y_1'/S)\ell\Delta x .
\]
If $D>0$, swap indices so $\sup\Delta U=D$. Then
$\sup W\ge(1-C\epsilon)D$. Wherever $W>D/2$, both
$\Delta U,\Delta y$ are positive. The product
$(1-y_1/S)\Delta c$ is bounded above by $C\epsilon D$
using the one-sided bounds on both factors and the absolute
bounds on them. Thus $W'\le-\epsilon(\inf\lambda)D/2+
C\epsilon^2D<0$ uniformly there. No such point can exist on a
bounded entire trajectory, by integrating backwards. This
contradicts the supremum estimate. Consequently D vanishes
and the preceding norm bounds give equality in all species.

For continuous inputs on the half-line suppose two starts stay
separated along some sequence of times tending to infinity.
Translate to those times. Bounded totals and derivatives give
locally uniform subsequential limits of both trajectories, and
the four input functions have common weak-star subsequential
limits in $L^\infty$ on compact intervals by diagonal extraction.
The interval bounds persist. Each input occurs affinely, so
passing to the integral equations gives entire solutions for
the same limiting input, impossible. Finally for periodic inputs
the time-period map on the compact convex prescribed class has
a fixed point by Brouwer. The two positive sources and reaction
paths give positivity, and uniqueness and attraction follow above.
