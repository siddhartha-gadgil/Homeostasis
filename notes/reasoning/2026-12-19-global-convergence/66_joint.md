# A joint frequency estimate at slow growth

Use the [physical rates](04_execution_trace.md). Measure time in
units with F equal to one. Consider the region
\[
 \boxed{\quad 2/3\le A,B\le 3/2,\qquad J\ge 1,\qquad
                  1/2\le O\le1 .\quad}
\]
C,D,I,N are arbitrary positive numbers. On any compact positive
set of these nine first-order rates in the region, there are constants
$\epsilon>0$ and $K_0<\infty$ such that
\[
         0\le m\le\epsilon,\qquad
         \min(b,k)\min(E,R)\ge K_0
\]
imply global convergence. Use the prescribed totals at zero growth,
with the stationary boundary exception above threshold, and arbitrary
nonnegative starts for positive growth.

In particular both protein totals may be sufficiently large at fixed
association rates, or both associations sufficiently fast at fixed
totals, without comparing their ratios. Neither of the two binding
dissociation rates needs to be fast. The result also treats comparable
large pools at zero growth, where the separated-pool argument in
[45](45_two_pools.md) does not apply.

## Reduction to a complete trajectory on two static graphs

Suppose failures occur with $m\to0$ and $\min(b,k)\min(E,R)\to\infty$.
Pass to limiting first-order rates. Work on compact interior omega
sets disjoint from the attracting equilibrium as in 04. At zero
growth $R$ eventually exceeds the set point $S=A\alpha/(k\beta)$
of 04.

Here are the needed estimates allowing b and k to vary independently.
At equilibrium $Ft_*=(J+m)c_*+mp_*$,
$Jc_*=(O+m)h_*+my_*$,
$Bz_*=(A+m)a_*+mh_*$ and $(D+F+m)t_*=Cz_*$.
They imply $c_*\le K(a_*+mh_*)$ and $h_*\le K c_*$, hence
$h_*+c_*+z_*+t_*\le K'a_*$. The h balance gives $y_*=O(1/k)$.
In fact $c_*$ is bounded below by a positive multiple of
$L_0=\min(E,R)$. Otherwise along a subsequence $c_*,h_*,y_*=o(L_0)$,
so $r_*\ge L_0/2$ and $p_*=(I+J+m)c_* /(br_*)=o(L_0)$.
The t, z and a balances then contradict the enzyme total.
Thus $h_*,a_*$ are also bounded below by positive multiples of
$L_0$ by the same relations and $my_*=o(L_0)$.

Let M be the largest absolute deviation of any species from equilibrium
on the chosen set. Divide deviations by M. The product projections of
45 have errors $o(M)$ before division, since the damping lower bounds
$\sqrt{b(I+J+m)c_*}$ and $\sqrt{k(N+O+m)h_*}$ both diverge.
All forcing estimates there use only bounded first-order coefficients.
Extract a nonzero bounded Lipschitz limit on the whole line through
maximizers. The two limit graphs are single valued over the respective
free differences, with opposite monotonicities, and pass through zero.

In [flux coordinates](44_fast_limits.md) denote the eight limiting
deviations by
\[
                  a A,\ z Z,\ t T,\ P,\ R,\ c C,\ Y,\ h H .
\]
From here onward capital letters inside the balance equations are
signals, R is the free regulator deviation, and the physical rates
when needed carry a subscript b. The capacities are
\[
 q=B_b(D_b+1)/C_b,\quad a=q/A_b,\quad z=q/B_b,\quad
 t=1,\quad d=D_b,\quad u=1/(1+d),\quad
 c=1/J_b,\quad h=1/O_b .
\]
Thus with $s=\partial_t$ the balances are
\[
\begin{aligned}
 s(aA+hH)&=q(Z-A),& zsZ&=q(A-Z)+C-Z+d(T-Z),&
 Z&=(1+us)T,\\
 sP&=T-(1+cs)C,&sR&=H-(1+cs)C,&sY&=C-(1+hs)H,\\
 P&=-aA-zZ-tT-cC-hH,&R&=-cC-Y-hH .
\end{aligned}
\]

### Constant offsets

Any constant limit of time translates of this trajectory must vanish.
Such limits can be approximated by diagonal sequences of the original
trajectories. In a constant limit $A=Z=T=C=H=\xi$,
$P=-L\xi$ and $R=-(c+h)\xi-Y$, where $L=a+z+t+c+h$.
Since $PR\le0$, a nonzero $\xi$ requires Y opposite in sign with
$|Y|\ge(c+h)|\xi|$.

If $a_*/M$ tends to infinity then the actual free a is asymptotic
to its equilibrium value. On the projected graph
$|y_{\rm proj}-y_*|=y_* |a_{\rm proj}-a_*|/a_{\rm proj}=o(M)$
since $y_*/a_*\to0$. This forces $Y=0$. Otherwise take $a_*/M$
bounded, so $y_*/M\to0$ and $Y>0$ would be necessary. The projected
product is $a_*y_*=o(M^2)$, so actual a divided by M tends to zero.
The equilibrium relations for z and t and the common constant
deviation $\xi$ imply that the actual z and t divided by M also
tend to zero: the limiting ratios to $a_*$ at equilibrium are
$z/a$ and $t/a$. The inequalities $J_b c_*\le F_b t_*$ and
$O_b h_*\le J_b c_*$ give the same conclusion for c and h.
But the pointwise bound of 45 gives actual free output at most
$S+K(a_{\rm abs}+z_{\rm abs}+t_{\rm abs}+h_{\rm abs})$,
and $S/M\to0$. This contradicts $Y>0$.

When $\xi=0$ one still needs to exclude a free offset Y.
If $a_*/M$ tends to infinity the preceding projection gives zero.
If it tends to a positive finite value the same formula applies
since the actual a deviation divided by M tends to zero. If it
tends to zero use the pointwise bound again. Thus all constant
limits are zero.

## The joint multiplier

The two graph identities give bounded primitives of $A Y'$ and
$P R'$ separately, and $P'R'\le0$ almost everywhere. Put
\[
           \mathcal Q=L A Y'-P R'+(1+h/q)P'R'.
\]
The integral over any finite interval is bounded above independently
of its endpoints. The factor L is important. With C,Y treated as
independent inputs, the zero-frequency responses are $A=C$ and
$P=-LC$. The leading cross terms of the two primitives therefore
cancel up to a total derivative. The remaining quadratic form has
a positive frequency sign for **both** inputs simultaneously.

To verify this let $s=\mathrm i\omega$ and put
\[
 M_c=1+cs,\ G=1+hs,\ Z_0=1+us,\ L_a=q+as,\quad
 B_0=(1+zs)Z_0+dus,\quad K=B_0 L_a+qasZ_0 .
\]
The stable transfer formulas are
\[
 GH=C-sY,\quad KT=L_a C-qsh H,\quad
 KA=q Z_0 C-sh(B_0+q Z_0)H .
\]
Stability follows from the positive real part of
$K/(L_a Z_0)=1+zs+dus/(1+us)+qas/(q+as)$ on the closed
right half-plane. Recover P and R by the totals. All these maps
from C,Y are proper, and their bounded whole-line responses are unique.

Form the Hermitian matrix of the real pairing $\mathcal Q$ on C,Y
and multiply by $2q|KG|^2/\omega^2$. The apparent singularity
at zero cancels identically. The [exact checker](computations/verify_joint.py)
verifies all transfer identities and expands the determinant of
this matrix divided by $|KG|^2$. Write $a=q l,\ z=q n$.
Use $t=u(1+d)$ before setting $u=1/(1+d)$.
The polynomial substitutions for c,h,l,n respectively are
\[
 \frac{v_1}{1+v_1},\qquad
 \frac{1+2v_2}{1+v_2},\qquad
 \frac{2+3v_3}{3+2v_3},\qquad
 \frac{2+3v_4}{3+2v_4}.
\]
Clear positive denominators with their coordinate degrees and
multiply by $(1+d)^4$. All 19,950 nonzero coefficients in
$\omega^2,q,v_1,v_2,v_3,v_4,d$ are positive. A frequency-independent
term survives on every combination of box faces, including infinite
endpoints interpreted by leading coefficients. Thus the determinant
is strictly positive for all real frequencies. The first diagonal
entry is positive at $\omega=0,q=c=h=l=n=u=1,d=0$ by substitution.
The same determinant test applies there with $d=0$ by the positive
constant-in-d terms (or directly substitute at this one point).
By continuity and connectedness the matrix is positive definite
throughout the region.

## Passing from the frequency sign to the trajectory

For fixed limiting rates the unscaled form dominates
$\epsilon|\mathrm i\omega/(1+\mathrm i\omega)^j|^2$
times $|C|^2+|Y|^2$ for some integer j large enough. This follows
at zero from the scaled matrix, on compact annuli by positivity,
and at infinity by rationality using determinant divided by trace
as a lower bound for the smaller eigenvalue.

Use the [cutoff argument of 44](44_fast_limits.md) on C and Y together.
In detail, multiply both by smooth cutoffs on $[-T,T]$ with unit
transition lengths. The proper stable filters have exponentially
decaying memory apart from their instantaneous terms. The same
estimates apply to their derivatives by using the bounded input
derivatives. Thus the integrated pairing differs from the original
integral on the central interval by a bounded amount, including the
tails. Plancherel and Fatou imply both filtered inputs
$s(1+s)^{-j} C,s(1+s)^{-j}Y$ are square integrable. They are
uniformly continuous and tend to zero at both ends. On any limit
of translates towards either end they vanish identically, forcing
constant inputs and hence a constant trajectory. By the offset
argument these are zero, so all signals decay to zero at both ends.

Repeat the cutoff estimate. The bounded-primitive endpoint terms
now vanish. The transition and memory errors tend to zero too:
the derivatives of $aA-Y$ and $P-R$ tend to zero by the linear
balances, hence each individual free derivative tends to zero in
essential supremum on the tails by the Lipschitz graphs. This gives
the same for the two complexes by the balances. The frequency lower
bound now forces both filtered inputs to vanish identically. This
contradicts the nonzero limiting trajectory and proves convergence.
