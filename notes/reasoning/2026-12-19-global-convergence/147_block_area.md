# A two-block Bendixson criterion for slow delivery

**Theorem.** Use the seven equal unit rates of [144](144_quarter.md),
$0<J\le1$, and suppose
\[
                 m>0,\qquad 2m>3(J-1/20)_+ .
\]
Each of the following suffices for global convergence:
\[
 kR\le2,\qquad kE\le6/7,\qquad k(mE+J\min(E,R))\le2/17 .
\]
In particular all three tests work at any positive growth for
$J\le1/20$. Use [142](142_closed_transfer.md) at zero growth.

The tests bound the **actual peak** of free OmpR-P on the
invariant sets relevant to failure. They require no minimum
equilibrium output. R limits the amount that could be
phosphorylated, E limits how much sensor can participate in an
excursion, and the last test limits the combined supply of new
sensor and return from the transfer complex. All allow arbitrary
transfer association and dissociation. The last permits much
larger totals as both growth and delivery slow. Its bound on
supply is deliberately conservative.

## Peak estimate

On a compact interior invariant set on prescribed totals put
$Y=\max ky$. By [06](06_logarithm.md) we have
\[
                    ky<1+k(3a/2+z+t/2+h).
\]
We claim $Y\le2$ under any of the tests. The first is immediate.
For the second, if $Y>2$ then at the maximum
$2a<Jc+h\le E-a$ by $y'=0$. Thus $3a/2+z+t/2+h<7E/6$.

For the third use cumulative amounts
$C=(h,h+a,h+a+z,h+a+z+t)$ and $P=mE+J\min(E,R)$.
Their derivatives are bounded above componentwise by
\[
 \big(Y(C_2-C_1)-2C_1,\ C_1-2C_2+C_3,\
        C_2-2C_3+C_4+P,\ C_3-C_4+P\big).
\]
The matrix is Metzler and Hurwitz. Its row sums are nonpositive,
with strict loss in the first row accessible from each row.
The affine comparison equilibrium is
$P(Y,Y+2,Y+4,Y+5)$. Comparison from the infinite past bounds
each component by this equilibrium. Thus
\[
 Y<1+\tfrac k2(\max C_2+\max C_3+\max C_4)
 \le1+kP(11+3Y)/2 .
\]
This proves the claim. One may even replace $\min(E,R)$ by
$\min(E,R,bER/(I+J+m))$ using the c balance from the past.

## Two coupled areas

We use the [basin boundary argument](36_transverse.md) and
the idea of estimating coupled blocks of an additive compound
as in [Angeli, Martini, Innocenti and Tesi](https://arxiv.org/abs/2305.03211).
The relevant gain will be certified using two polyhedral norms.

Work on a compact invariant set as above. Omit scalar loss
$-m$ in the variational equation until the end. In the order
$x=(a,z,t,h,w)$, $w=c+r$, use coordinate letters also for
tangent coordinates and denote their axes by $e_i$. With
$L=k y_{\rm actual}$, $l=k a_{\rm actual}$, the tangent equation is
\[
 x'=(A_L+lH)x+Jfc,\qquad
 c'=-Jc-Ic+g(-a-z-t-h-c)+v(w-c),
\]
where $g=br_{\rm actual}$, $v=bp_{\rm actual}$, $f=e_z-e_w$,
$Hx=(e_a-e_h)(h+w)$ and
\[
 A_Lx=(z-(1+L)a+2h,\ a+t-2z,\ z-2t,\ La-2h,\ h)^\top .
\]
In particular $0\le L\le2$, with no restriction on its speed
of variation. The coefficients $I,g,v$ multiply the generators
of replacing c by $0,-a-z-t-h,w$ respectively. The H reset
is $D=1+H$. All resets differ from the identity by rank one,
so their induced exterior-square maps minus the identity give
the exact additive compounds.

For two variations use the coordinates
\[
 T=x_1\wedge x_2,\qquad Z=c_1 x_2-c_2 x_1 .
\]
Use the maximum of a norm on T and a norm on Z. A c replacement
by a row G applied to x keeps T and sends Z to the contraction
of T by G. The H reset acts by $\wedge^2 D,D$ on the two blocks.
Removing the reset terms leaves
\[
 T'=A_L^{[2]}T+Jf\wedge Z,\qquad Z'=A_L Z-J Z .
\]

## Exact bounds

The Z ball is the symmetric hull of seven vectors
\[
 (2e_h-e_z-e_t)/4,\quad e_w,\quad e_t,\quad e_z-e_t,\quad
 e_a-e_z,\quad e_a-e_h,\quad e_a-e_h+e_w .
\]
The T norm is the maximum absolute evaluation by
[273 rows](computations/block_area.json), in lexicographic order
of coordinate pairs. The [checker](computations/verify_block_area.py)
requires python-flint and assertions enabled. It enumerates the
32 pairs of polar vertices of the Z ball by all independent
five-element active sets and signs, and checks that D and
$1+A_L/100$ preserve this ball. The T rows span. For every
Z polar vertex p the rows $G\wedge p$ for the c replacements
belong to the symmetric T row hull K. Thus Z after a reset has
norm at most the old T norm. Every T row q satisfies
\[
 q(\wedge^2 D)\in K,\quad
 d_q=\max_{\|Z\|\le1}|q(f\wedge Z)|\le3,\quad
 q(1+A_L^{[2]}/100)\in(1-d_q/2000)K .
\]
Here use the seven generators for the maximum, and $L=0,2$
suffice by affinity. All 774 distinct nonzero membership tests
are checked by exact rational representations as in 142.
For discovery start with the reset rows $G\wedge p$, close under
the H reset, prune and add failed Euler images with step $1/5$
divided by $1-d_q/100$.

At $J\le1/20$ the input costs at most $d_q/2000$ in the T step.
The Z damping can be separated as scalar loss on that block.
Hence the maximum norm has nonpositive upper derivative.
Larger J contributes at most $3(J-1/20)$ times the norm.
Restoring dilution gives uniform exponential area decay at rate
$2m-3(J-1/20)_+$.

## Why this implies convergence

Under failure the connected relative interior and local basin
of the unique positive equilibrium supply the invariant basin
boundary of 36. Its compact interior support avoids equilibria.
The velocity there has norm bounded above and bounded away from
zero. Wedge a transverse variation with this velocity, which is
itself a solution of the variational equation. Exponential area
decay forces uniform transverse contraction, contradicting the
nonnegative transverse growth measure of 36. This is the
higher-dimensional Bendixson step. The estimate on areas does
not assert contraction of distances between arbitrary solutions.

## Lean coverage

For $0\le J\le1/20$, $m,k>0$ and $b,I\ge0$,
[Support.transverse](lean/AreaTangent.lean) proves the exponential
area estimate along a whole trajectory in a nonempty compact
nonnegative set on prescribed totals satisfying any of the three
tests. At each point the set must contain a two-sided curve tangent
to the vector field. [Support.bound](lean/AreaPeak.lean) uses only
this tangency. For the supply test let $A,B,C,D$ be the four
separate maxima of the cumulative amounts. At the maximizing
points the four balances give
\[
  2A\le Y(B-A),\quad 2B\le A+C,\quad
  2C\le B+D+P,\quad D\le C+P .
\]
Thus $C\le B+2P$, $B\le A+2P$ and $A\le YP$,
recovering the comparison bounds without passing to the infinite past.

[Area.contraction](lean/AreaSystem.lean) works for two variations
whenever $ky\le2$ along the interval. The proof checks 2,440
row images of eight operators in Lean. Run
`lean/check_area.sh` after `lake build LeanTheory`. The replay uses
[exact reconstruction](computations/emit_area.py) from saved
supports and does not require the floating-point search.
The [direct tube argument](275_tube.md) completes the Lean proof of
global stability for $0<J\le1/20$. The extension above $1/20$
remains informal here.

[Support.sharp](lean/AreaPeak.lean) also proves the refined third
test with $bER/(I+J+m)$ by maximizing the transfer complex.
Use this peak estimate with [transverse](lean/AreaTangent.lean).
The lemma `of_core` supplies the required tangency on any nonempty
`Critical.Core`.
