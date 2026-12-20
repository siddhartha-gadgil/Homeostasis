# Global convergence passes from a total quasi-steady limit to fast exchange

Write $K_c=I+J+m,\ K_h=N+O+m$. Use as parameters
\[
 A,B,C,D,F,J,O,E,R>0,\quad m\ge0,\quad
 \gamma_c=b/K_c>0,\quad\gamma_h=k/K_h>0,\quad
 \varepsilon_c=1/K_c,\quad\varepsilon_h=1/K_h .
\]
Allow $0\le\varepsilon_c<1/(J+m)$ and
$0\le\varepsilon_h<1/(O+m)$. A zero means taking the corresponding
root in [55](55_nullclines.md). Thus the family includes the full
equations and all three reductions. At zero, one keeps the binding
ratio fixed while making both association and dissociation fast.
This differs from increasing association alone as in [52](52_lag.md).

**Theorem.** The set of parameters at which global convergence fails
is relatively closed in this enlarged family. Here the conclusion
at positive dilution is convergence to the positive equilibrium,
and at zero dilution the usual classification applies with set point
\[
                         S=\frac{ACF}{B(D+F)O\gamma_h}.
\]
Work on the prescribed class. For the original equations the result
extends to arbitrary nonnegative starts at positive dilution.

Consequently, global convergence for a reduced system implies it in
a whole parameter neighbourhood, including all sufficiently fast
finite values for the eliminated exchanges with no restriction on
their relative speed. In addition, near the closed threshold,
global convergence holds uniformly on compact sets of these parameters,
including both zero inverse speeds. This last assertion is unconditional.

## Boundary and a common drift identity

Use the equations of 55. Each retained complex satisfies, for its
two substrate pools $U,V$,
\[
       \varepsilon q'=\gamma(U-q)(V-q)-q .
\]
An eliminated complex satisfies the same identity at $\varepsilon=0$.
A retained complex and the two free reactants stay nonnegative by
their original production equations. For an eliminated pair it
suffices that both pools stay nonnegative. This follows by the same
zero-coordinate test on the pool equations
\[
 X'=Bz-Aa-mX,\quad P'=Ft-Jc-mP,\quad
 g'=Jc-Oh-mg,\quad R_1'=Oh-Jc+m(R-R_1)
\]
together with the z and t equations. These tests apply on the compact
polytope using individual nonnegative amounts for retained pairs and
pool coordinates for eliminated ones. Its vector field is locally
Lipschitz up to the faces and the totals are fixed.

On a complete orbit, zero of any pool forces all its production
terms to vanish. A free reactant vanishing implies that its pool
vanishes: for an eliminated pair this follows from the root, and
for a retained pair from strictly positive release into that reactant.
A zero complex requires one of its pools to vanish by the root
identity or by zero derivative. If z vanishes then $a,t,c$ vanish
and $m=0$, so $X=0,P=E,R_1=0,g=R$. Conversely zero X or t forces
zero z, and zero P forces zero t. Zero g forces zero c, hence zero
P or $R_1$, the latter impossible when $g=0$. Zero $R_1$ requires
$m=0$ and zero h, hence zero X or g. These implications leave only
the stationary boundary point $P_0$ with $p=E,y=R$ at zero dilution.

Put $\alpha=CF/(B(D+F))$, $\theta=D/(D+F)$ and
\[
 W_0=(1+\alpha)X+z+\theta t+R_1,\qquad
 W=W_0+O\varepsilon_h h .
\]
Direct summation gives
\[
 W'=O\gamma_h a(y-S)+m(E+R-W_0),\qquad y\ge R-W .
\]
Indeed $W_0'=Oh-A\alpha a+m(E+R-W_0)$, and the h identity cancels
$Oh$ even at zero inverse speed. This weight is continuous across
both singular limits. At closed $R\le S$ the backward-limit argument
of [04](04_execution_trace.md) now forces every complete nonnegative
orbit to be $P_0$: W is nonincreasing, strictly decreasing at every
interior point, and zero at the only boundary point. At a closed
limit with $R>S$ any sequence of interior compact invariant sets
has W uniformly bounded away from zero. Indeed at a minimum below
a fixed small positive barrier the first term is positive and the
second nonnegative throughout the parameter tail. The same argument
excludes approach to $P_0$ on any individual nonstationary orbit in
a closed class above threshold by forward invariance of the upper
region. Every closed orbit starting away from $P_0$ enters the
interior at positive times by the zero-coordinate implications.

## Compactness across zero inverse speeds

Consider a sequence of failures converging in the enlarged parameter
space. For each take a compact interior omega set avoiding equilibria.
This uses the preceding boundary analysis, [55](55_nullclines.md)
and the [full local proof](../2026-12-19-growth-stability/05_final_manuscript.md).
At a positive limiting equilibrium the equilibrium equations are
smooth in these parameters even at zero inverse speeds: they are
just the two root equations and the four slow balances. They have
the usual uniqueness because one may realize them at any strictly
positive admissible inverse speeds. The implicit function theorem
applies by the nonsingular doubly reduced Jacobian.

Let Y consist of the four slow coordinates and any complexes whose
limiting inverse speeds are positive. These coordinates have bounded
derivatives. For each remaining complex denote the root by $Q(Y)$,
using the current parameters. Along a complete orbit its displacement
$r=q-Q(Y)$ satisfies
\[
 r'=-\varepsilon^{-1}d(Y,r)r-DQ(Y)Y',\qquad
 d=1+\gamma(U-q+V-Q)\ge1
\]
when the inverse speed is positive, and $r=0$ otherwise. Thus
$|r|\le C\varepsilon$ by integration from the past. The root and
its first two derivatives are uniformly bounded on the physical
domains by compactness and the implicit equation. Extract complete
trajectories by local uniform convergence of Y, use the graph estimate
to recover the other coordinates, and pass to the integral equations.
In particular after Hausdorff extraction of the compact sets in the
common concentration space, every point of the limit lies on a
complete trajectory of the limiting system in the set.

We record a stronger estimate needed at the threshold. Write the Y
equation as $Y'=F(Y,r)$ with r now the vector of all disappearing
lags. All derivatives of F through order one are uniformly bounded.
For differences of two complete orbits at the same parameters write
$\|w\|_\sigma=\sup_{t\le0}e^{\sigma t}|w(t)|$, with $\sigma\ge0$
fixed. Then for $\varepsilon_{\max}$ the largest vanishing inverse
speed (zero for an empty list),
\[
       \|\Delta r\|_\sigma\le C\varepsilon_{\max}\|\Delta Y\|_\sigma .
                                                               \tag{1}
\]
Indeed subtract the two lag equations keeping the first damping
coefficient on the left. The term from the coefficient difference
is bounded by $C(|\Delta Y|+|\Delta r|)$ since the second lag is
$O(\varepsilon)$ for that same complex. The difference of $DQ\,F$
has the same bound. Weighted past integration costs at most
$\varepsilon/(1-\sigma\varepsilon)$ per complex. Sum the finitely
many bounds and absorb the lag differences. These estimates apply
also to a complete orbit compared with a stationary point.

## Excluding collapse at a positive equilibrium

Suppose the limiting system has global convergence. If its relevant
equilibrium is positive, the limiting compact set contains it: at
closed $R>S$ the drift bound excludes the stationary exception.
In Y coordinates the limiting reduced Jacobian at this equilibrium
is Hurwitz by 55 or the full local theorem. We need a uniform basin
because the limiting compact set might also contain other trajectories.

Centre at the nearby equilibrium. A fixed positive definite quadratic
form in $\Delta Y$ from the limiting Lyapunov equation has derivative
at most $-c|\Delta Y|^2+C|\Delta Y||r|$ locally. For the lag energy
$\sum r_i^2/2$ the derivative is at most
$-\sum r_i^2/\varepsilon_i+C|r|(|\Delta Y|+|r|)$, omitting all
identically zero lags. This uses $F(Y_*,0)=0$. On adding and absorbing
the mixed terms, the derivative is strictly negative off equilibrium
on a common small sublevel set for every late member. This contradicts
the approximating invariant sets avoiding equilibrium while having
points tending to it.

## At and below threshold

At a closed limit with $R\le S$ the limiting compact set is the single
point $P_0$ by the drift argument. At this point use the coordinates
$z,t$ together with $a,h$ if h is retained or X if eliminated, and
$r,c$ if c is retained or $R_1$ if eliminated. Here retention refers
to the limiting Y system. They are nonsingular coordinates near the
boundary, using total conservation. Its Jacobian is Metzler and
irreducible. In the full system use the edges
$z\to a\to h\to r\to c\to z$ and $z\leftrightarrow t$.
When eliminating h, replace its pair by X, with first variation
$h=\gamma_h R X/(1+\gamma_h R)$ at $P_0$. When eliminating c replace
its pair by $R_1$, with $c=\gamma_c E R_1/(1+\gamma_c E)$ to first
order. These substitutions keep the positive cycle and off-diagonal
signs. The positive row defining W annihilates the Jacobian at
threshold and gives a nonzero nonpositive row below threshold.
Perron–Frobenius therefore gives strict stability below threshold
and a simple zero with all other modes strictly stable at equality.

For a Hurwitz limiting Jacobian, integrate differences of two complete
orbits from the infinite past using its stable exponential. The
nonlinear remainder has Y Lipschitz constant tending to zero because
the sets shrink to the boundary point and the lag bounds tend to
zero. Its dependence on r is uniformly Lipschitz. Thus (1) at
$\sigma=0$ forces the two orbits to coincide.

At threshold split the limiting Y system into the simple zero
coordinate u and a stable complement, choosing $\sigma>0$ below
the exponential decay rate of the complement. The same remainder
estimate and (1) bound the forcing difference in weighted norm by
$o(1)\|\Delta Y\|_\sigma$. Integration backward from zero on the
centre and forward from minus infinity on the stable subspace gives
\[
            \|\Delta Y\|_\sigma
       \le C|\Delta u(0)|+o(1)\|\Delta Y\|_\sigma .
\]
Thus projection to u is injective on each late set, with Lipschitz
inverse including the lags by (1). The induced scalar field is
Lipschitz there. At its maximum and minimum the complete orbits
are stationary by scalar uniqueness. Both are interior equilibria,
so they coincide by uniqueness. This again contradicts failure.

This proves relative closedness including the singular faces. The
uniform neighbourhood of the closed threshold follows by compactness.
