# Unit rates, all protein totals, all dilution rates

**Theorem.** Set all eleven kinetic constants equal to one. Let both
prescribed totals $E,R$ be arbitrary positive real numbers.

* At $m>0$ every nonnegative start converges to the positive equilibrium.
* At $m=0$ use the prescribed totals as the conserved totals. For
  $R\le1$ all starts converge to the boundary equilibrium. For $R>1$
  all starts other than the stationary boundary point converge to the
  positive equilibrium.

This removes the condition $E=1$ of [the earlier unit proof](08_unit_all.md).
The estimates apply to a continuum of parameters. The
[exact checker](computations/verify_unit_totals.py) uses the existing
[linear block](computations/verify_unit.py) and
[integer matrices](computations/unit_totals.json). From this folder run
Python with SymPy installed and assertions enabled.

    python3 computations/verify_unit_totals.py

The checker verifies identities and matrix inequalities with rational
arithmetic. Numerical semidefinite optimization was used to discover
the matrices. No numerical solver or tolerances enter the verification.
The ODE argument is analytical. This is not a Lean formalization.

## Reduction

Use [the boundary argument](04_execution_trace.md) for the closed
classification, existence of compact interior omega sets in the cases
with positive equilibrium, and reduction to the prescribed class.
For $m\ge1$ use [the diameter theorem](40_diameter.md). Hence take
$0\le m\le1$ with a positive equilibrium and work on a compact
interior omega set. Write stars for equilibrium, and abbreviate
\[
 H=p_*,\qquad M=a_*,\qquad G=r_*,\qquad g=M/H .
\]
In particular these four letters are positive numbers. Use the column
of deviations $u=(\tilde a,\tilde z,\tilde t,\tilde c,\tilde h,\tilde r)$.
Write $P=-\sum_{j=1}^5u_j$ and $Y=-u_4-u_5-u_6$ for $\tilde p,\tilde y$.
For parameters $v,w,l,n$ put $f=v u_6+w P$ and $j=l u_1+n Y$,
and define the matrix B by
\[
 B(v,w,l,n)u=
 \begin{pmatrix}
 -u_1+u_2+2u_5-j\\
 u_1-2u_2+u_3+u_4\\
 u_2-2u_3\\
 f-2u_4\\
 j-2u_5\\
 u_5+u_4-f
 \end{pmatrix}.
\]
There are two exact representations of the same nonlinear equation,
\[
 u'=(B(H,r,y,M)-m\,\mathrm{Id})u
    =(B(p,G,y,M)-m\,\mathrm{Id})u.                            \tag{1}
\]
They come from expanding the products $pr,ay$ about equilibrium.
In each region we construct a symmetric positive definite matrix Q
depending on parameters **only**. Write $\mathcal D(Q,J)=-QJ-J^\top Q$.
We make this positive definite for the actual matrix J in one of (1)
at every point of the compact set. Consequently $u^\top Q u$ decreases
strictly there except at zero. At its maximum on a complete orbit the
derivative must vanish, so the whole set is the equilibrium.

## Equilibrium and concentration bounds

The equilibrium equations give
\[
\begin{aligned}
 h_*&=M y_* /(2+m),& z_*&=(1+m)M+mh_*,& t_*&=z_* /(2+m),\\
 c_*&=(1+m)h_*+m y_*,& (1+m)c_*+mH&=t_*,& HG&=(2+m)c_*,\\
 y_*&=\frac{M(1+m)-mH(2+m)}{\Delta},&
 \Delta&=M((1+m)^2-m/(2+m))+m(1+m)(2+m).
\end{aligned}
\]
In particular $y_*\le1$, $h_*\le M/2$ and
$c_*\le M(1+m/((2+m)(1+m)))/(2+m)\le M/2$.
As $z_*\le(1+3m/2)M$ and $t_*\le(1+m)M/2$,
\[
 E\le H+(7/2+2m)M,\qquad R\le1+M+G .
\]
Also
\[
 HG=M+\frac m{1+m}(h_*-(2+m)H),\qquad
                   G\ge g-2m .                               \tag{2}
\]
Since $m(2+m)/(1+m)\le3/2$ on this interval, also $G\ge g-3/2$.

Two further bounds will be used. First, if $H\ge1$ **or** $g\le4$, then
\[
                            R\le R_0:=1+M+g.                 \tag{3}
\]
For $g\le4$, $h_*\le2H$ and (2) gives $G\le g$. For $H\ge1$ the
checker expands $(R_0-R)H\Delta(2+m)/m$ after cancellation as a
polynomial with nonnegative coefficients in $H-1,M,m$.
At zero growth (3) holds with equality.

Second, on the omega set
\[
                      y\le 1+\tfrac32(E-p).                  \tag{4}
\]
Indeed let $L=3a/2+z+t/2+h$ and $V=1+L-y$. Directly
$V'=(a/2)(L-V)+m(1+E-V)$. At a minimum V is positive.
Now $L\le3(E-p)/2$. No upper bound on either total is needed.

## First representation, using a triangle

Suppose $H\ge1$ or $g\le4$. In the first representation drop the
extra dissipation from m. The pair $(r,y)$ lies in the triangle with
vertices $(0,R_0),(R_0,0),(0,0)$ by (3). The checker proves
$\mathcal D(Q,B(H,r,y,M))$ positive semidefinite at the first vertex
and positive definite at the other two. Since $r>0$ this gives strict
dissipation by affinity. The following details explain the checks and
the exceptional kernels.

* When $H\ge1$, take $x=H-1\ge0$, $d=M+g>0$ so $M=Hd/(1+H)$.
  The first set of matrices (key int) gives
  $Q=\sum_{i,j=0}^2 Q_{ij}x^i d^j$. Multiply B by $1+H$.
* When $H<1$ and $g<4$, put $H=x/(1+x)$ and $g=4d/(1+d)$
  with $x,d>0$. The second set (key small) gives Q in the same
  polynomial form. Multiply B by $(1+x)(1+d)$.

At $(0,R_0)$ the dissipation matrix annihilates
$(H,H,H/2,H/2,H/2,1)^\top$. Thus it suffices to check its leading
five-dimensional block by subtracting a multiple of this vector.
At the other two vertices in the second region take the congruence
by $\operatorname{diag}(1,1,1,1,1,1/H)$. All resulting matrices are
polynomial. Each coefficient matrix is positive semidefinite, and
their sum is positive definite. When $x=0$ is allowed, the sum over
the coefficients with $i=0$ is already positive definite. Positive
weighting therefore gives the required signs. The checker also verifies
Q positive definite at $x=d=1$. It remains so throughout each connected
region, since strict dissipation at $(0,0)$ precludes a kernel of Q.
The endpoint $g=4$ for $H<1$ is covered separately next.

## Second representation, small M

It remains to treat $H\le1,\ g\ge4$. Use the second representation.
Here $G\ge5/2$ and $E\le(15/4+2m)M\le23M/4$. First take
$0<M\le1/2$. Drop the extra dissipation from m again. Put $K=23M/4$.
By (4) the pair $(p,y)$ is enclosed by the convex hull of
\[
                 (0,0),(K,0),(K,1),(0,1+3K/2).
\]
Use the pair of matrices A,D with key tiny and $Q=A+MD$.
The checker verifies $A\succeq0$ and $A+D/2\succ0$.
Increasing G from $5/2$ preserves dissipation since both A and D
give positive semidefinite loss on the coefficient of G in B.
At $G=5/2$ and each vertex take the congruence by
$\operatorname{diag}(1,1,1,1,1,1/M)$. Put $M=x/(2(1+x))$,
multiply by $(1+x)^2$, and use the positive coefficient test above.
The endpoint $M=1/2$ is checked directly by taking the limit of the
congruence without the polynomial multiplier.

## Second representation, large M

For $H\le1,\ g\ge4,\ M\ge1/2$, put $d=1/M\in(0,2]$ and $L=G/M$.
From $M=Hg\le g$ and the two bounds after (2),
\[
                   L\ge \max(5/8,1-m/2).
\]
Use the following closed intervals for m. In each row the L intervals
run from the indicated lower bound through the listed cuts to infinity.
Endpoints can be used on either side.

| Growth interval | L starts at | Internal cuts |
|---|---:|---|
| $[0,1/8]$ | $15/16$ | $5/4,2$ |
| $[1/8,1/4]$ | $7/8$ | $2$ |
| $[1/4,1]$ | $5/8$ | none |

Write $m_-,m_+$ and $L_-,L_+$ for the endpoints of a box.
Set $K=15/4+2m_+$ and $U=\min(3K/2,1+L_+)$.
The normalized pair $(p/M,y/M)$ belongs to the convex hull of
\[
 (0,0),(K,0),(K,d),(K-2U/3,d+U),(0,d+U).
\]
Indeed apply (4), $E\le KM$ and $R\le1+G+M$.

For each box use the stored pair A,X (keys big followed by the
zero-based row and interval numbers), and set
$Q=(1-d/2)A+(d/2)X$. The checker verifies $A\succeq0,X\succ0$.
Scale the second matrix in (1) by d, replacing the explicit dilution
loss by $-dm_-\mathrm{Id}$. This is conservative by positivity of Q.
Take both endpoints for L, or for an unbounded interval take the
lower endpoint and check semidefinite loss on the coefficient of L
for both A and X. At each vertex of the normalized polygon the scaled
matrix varies affinely with d. Denote its values at zero and two
by V and W. The checker proves
\[
 \mathcal D(A,V)\succeq0,\quad
 \mathcal D(A,W)+\mathcal D(X,V)\succ0,\quad
 \mathcal D(X,W)\succ0 .
\]
These have respective weights $(1-d/2)^2,(1-d/2)d/2,(d/2)^2$
in the dissipation matrix. This proves strict positivity and finishes
the last region.

## Certificate construction

The search used two features of (1). At the artificial vertex
$r=0,y=R_0$ the neutral direction is known exactly. Imposing it as
a linear constraint before optimizing permits rational reconstruction
inside the remaining subspace. In the unbounded regions a single
constant matrix loses strictness as a rate grows. The affine dependence
of Q on the reciprocal concentration keeps the leading semidefinite
term while the mixed coefficient supplies strictness. To reproduce
the verification only the stored integer matrices are needed.
The checker uses Schur complements, requiring an identically zero
row for any zero pivot. It checks 163 semidefinite and 117 strict
matrix conditions in addition to the algebraic identities.
