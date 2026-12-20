# An open set of first-order rates with no restriction on the two association rates

There is a full-dimensional open neighbourhood of
\[
 (A,B,C,D,F,I,J,N,O)=(1,3/4,3/4,2,2,3,1/2,5/4,5/4)
\]
in which the global conclusion of [58](58_polytope.md) holds for
**every** positive b and k, both positive totals and all $m\ge0$.
The neighbourhood is common to these choices. In particular one
need not impose the three rate equalities of 58. At zero growth
the threshold is the actual set point S. A radius is not estimated.

## Moving the conserved row

For the general rates write
\[
 \theta=D/(D+F),\quad \alpha=CF/(B(D+F)),\quad\beta=O/(N+O),
 \qquad L_0=A\alpha/\beta,\quad S=L_0/k.
\]
The equilibrium coefficient $L=k y_*$ lies in $[0,L_0]$ throughout
a neighbourhood, uniformly over dilution. Indeed it suffices that
\[
 B(D+F+m)(1+m/J)(O+m)-CFm
       -B(D+F)O(A+m)(N+O+m)/(A(N+O))\ge0 .
\]
To see this use $Bz_*=(A+m)a_*+mh_*$,
$FCz_* /(D+F+m)\ge(1+m/J)(O+m)h_*$
and $L=(N+O+m)h_* /a_*$. The polynomial in m has zero constant
identically. Its other three coefficients are strictly positive at
the centre by the calculation in 58, so remain positive nearby.

Use the six coordinates and P,Q,H of 58. In place of its M and
$(I-D)U$ together take the actual matrix
\[
 M_Lx=\begin{pmatrix}
 Bz-(A+L)a+(N+O)h\\ Aa+Dt+Jc-(B+C)z\\ Cz-(D+F)t\\
 La-(N+O)h\\ -(I+J)c\\ Oh+Ic
 \end{pmatrix}.
\]
The row $W=(1+\alpha,1,\theta,1+\alpha+\beta,1,1)$ satisfies
$W M_Lx=\beta(L-L_0)a$. At the centre denote this row by $W_*$.
The two endpoints for $M_L$ are now $L=0,L_0$.

## Deforming the ball

Use the columns $v_i$ of 58 in their stored order, starting at index
zero. Let $F$ be the 16 indices with $W_*v_i=-60$. Move just these
columns radially:
\[
 b_i=(-60/(Wv_i))v_i\quad(i\in F),\qquad b_i=v_i\quad(i\notin F).
\]
Define the new ball by the convex hull of both signs of all
$b_i$ and $(\mathrm{Id}+H)b_i$. The second list is important because
some old binding images used exact coincidences between different
radii. At the centre the ball is unchanged: $\mathrm{Id}+H$ fixes
or maps into the original ball. The [checker](computations/verify_polytope_open.py)
below includes an independent interior check for the stepped images,
so even the inclusion of the original unstepped images is not needed
to infer nonexpansion. The ball always spans the space and is symmetric.

The idempotents $\mathrm{Id}+P,\mathrm{Id}+Q$ each map every pair
of consecutive columns (indices $2j,2j+1$) into itself. Each pair
has equal W values since the two columns differ just by opposite
changes in c and r. Thus these maps still preserve the list after
rescaling. Both commute with the idempotent $\mathrm{Id}+H$, so
all three preserve the new ball.

## Strict and relative-interior tests

For each generating point b in the two lists and both endpoint matrices
consider $y=(\mathrm{Id}+M_L/100)b$. At the centre the checker verifies
the following statements with positive rational combinations.

* In 90 cases y is interior to the original ball. The checker requires
  positive weights on the entire signed list with sum one. Full affine
  span makes these inclusions open under small changes of both the
  point and the columns: keep all but seven affinely independent
  weights fixed and solve the seven affine equations.
* The remaining 38 cases have $b=v_i$ at the centre, $i\in F$,
  and either $L=L_0$ or the a component of b zero. These properties
  continue with the rescaled columns, so $Wy=-60$ exactly. At the
  centre let T be the coordinate subspace supported on the nonzero
  entries of y. Symbolic multiplication verifies that any absent
  coordinate vanishes both in b and in the product with a generic
  matrix $M_L$. Thus y stays in this same subspace. The columns of
  F lying in T span T and y is a strictly positive linear combination
  of all of them. The checker verifies these facts including the
  lower-dimensional cases. Their rescalings still span T. Hold the
  nonbasis coefficients fixed and solve for the basis coefficients
  to continue the representation with positive weights. Applying W
  gives sum one, since all these columns and y have mass $-60$.

In each test the checker reserves $10^{-7}$ of every indicated column
before solving the residual conic equations. SciPy suggests a support
and SymPy verifies exact feasibility. The two endpoint matrices
therefore map the new ball into itself after the indicated Euler step.
This extends to every intermediate L by convexity.

The nonincrease and strict face arguments of 58 now apply. For the
kernel argument at zero dilution $WTx=\beta k a^{\rm abs}y$ forces
$y=0$, and then $h=L_0a/(N+O)$, $Bz=Aa$, $(D+F)t=Cz$ and
$Jc=Oh$. The same sign contradiction excludes a nonzero kernel.
This proves the theorem.
