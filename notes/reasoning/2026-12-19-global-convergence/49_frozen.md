# Sharp frozen-slope bound and a square-root lower bound on excursions

Let rates range over a compact positive set. For every sequence of
failures with both totals diverging, in the notation of
[45](45_two_pools.md),
\[
               \liminf M/\sqrt E>0 .
\]
This compares an absolute concentration fluctuation with the square
root of an abundance. It is unrelated to the dilution exponent at
the closed threshold. The bound is conditional on failures existing.
It applies also to the oscillations of each free binding reactant by
[46](46_fluctuations.md) and [48](48_fourth_row.md).

## The static system

Take limits of deviations divided by M on the whole line as in 45.
Use physical deviation coordinates with hats. For compactness write
\[
 v=\hat a-\hat y,\quad w=\hat p-\hat r,\quad t=\hat t,\quad
 g=\hat y+\hat h,\qquad z=\hat z=-v-w-t .
\]
Write $\hat a=l v,\ \hat y=-(1-l)v,\ \hat p=(1-r)w,\ \hat r=-r w$.
Here l and r denote slopes in $[0,1]$, with r distinct from the free
regulator coordinate. These formulas include the general static graphs
when the slopes depend on v and w, respectively. Thus
$\hat h=g+(1-l)v,\ \hat c=r w-g$. The linear balances give
\[
 (\partial_t+m)
 \begin{pmatrix}v\\w\\t\\g\end{pmatrix}
 =
 \begin{pmatrix}
 Bz-Alv-J\hat c+O\hat h\\
 Ft-O\hat h\\ Cz-(D+F)t\\ J\hat c-O\hat h
 \end{pmatrix}
 =N(l,r)\begin{pmatrix}v\\w\\t\\g\end{pmatrix}.
\]
The symbol t in the state is the ATP-bound coordinate. Use of
$\partial_t$ always refers to time.

## Exact maximum spectral abscissa for constant slopes

For fixed positive first-order rates, the maximum over $l,r\in[0,1]$
of the spectral abscissa of $N(l,r)$ is the unique positive solution
$\nu$ of
\[
 BOJ=(s+J)s\left(B+s+\frac{C(F+s)}{D+F+s}\right).
\]
Only the corner $(0,0)$ attains it. The right side increases strictly
from zero to infinity. At that corner the characteristic polynomial is
the right side minus the left, multiplied by $D+F+s$.
To check all other roots and slopes take a positive shift $m\ge\nu$
and divide all rates by m so the shift becomes one. Write
$H=1+D+F$, $L=(1+J)(H(1+B)+C(F+1))$ for these rescaled rates.
Then $\theta=HBOJ/L\le1$.

Consider $H\det((s+1)I-N(l,r))$. This is affine separately in l
and r since each affects one column. At corner $(0,0)$ replace the
contribution $-HBOJ(s+H)$ by $-\theta L(s+H)$, leaving every other
term and corner unchanged. Regard $\theta$ temporarily as an independent
parameter in $[0,1]$. Write the resulting polynomial, interpolating the
four corners, as $\sum_{j=0}^4 b_j s^{4-j}$. Only $b_3,b_4$ depend
on $\theta$. The [SymPy checker](computations/verify_double.py)
performs the following exact integer polynomial tests at both endpoints.

* All $b_j$ are strictly positive at every corner except $b_4=0$ at
  $(0,0)$ for $\theta=1$. Each nonzero polynomial has only positive
  nonzero coefficients in the seven rates.
* The third Hurwitz determinant
  $b_1 b_2 b_3-b_0 b_3^2-b_1^2 b_4$ is strictly positive. Expand
  the three factors in corner weights and collect terms with the
  same number of ones in each of the two slope indices. The 16 blocks
  multiply $l^i(1-l)^{3-i}r^j(1-r)^{3-j}$ for $0\le i,j\le3$.
  Each block is nonzero with positive nonzero coefficients, totalling
  46,085 monomials per endpoint.

The determinant is concave in $\theta$, proving its sign throughout.
The second Hurwitz determinant is positive since multiplying it by
$b_3$ gives the third plus $b_1^2b_4$. The quartic is Hurwitz for
$b_4>0$ by Routh–Hurwitz. At the single exception there is a simple
zero and a Hurwitz cubic. Taking the shift exactly $\nu$ proves the
claim. This calculation concerns fixed slopes. It gives no switching
theorem.

## Consequence at the double transition

If $M/\sqrt E\to0$ on a subsequence then $M/E\to0$, and 48 gives
positive limiting m and $B=m U J/((J+m)(O+m))$, where
$U=CF/(D+F+m)$. In particular
\[
 BO < m U < m\left(B+m+C(F+m)/(D+F+m)\right),
\]
so $m>\nu$. Both equilibrium binding products have positive limits
after division by E, since $c_*,h_*$ divided by E have positive
limits by 48. For either pair, with product $P_*=u_*v_*$, the function
$\phi$ in 45 satisfies
\[
 0\le\phi''(d)=2P_*/(d^2+4P_*)^{3/2}\le1/(4\sqrt{P_*}).
\]
The rescaled graph on every bounded argument interval therefore
differs from its tangent at zero by $O(M/\sqrt E)=o(1)$.
After taking subsequences of the two slopes we obtain a linear
constant-slope limit. Its shifted matrix is strictly Hurwitz.
A bounded entire trajectory must be zero by exponential decay from
the past. This contradicts choosing a trajectory attaining M at time
zero, proving the lower bound.

## Width of the remaining parameter regime

In fact every equilibrium free reactant is $O(M)$ along such failure
sequences, now allowing arbitrary $M/E$. If $u_*/M\to\infty$ then
$u_*/\sqrt E\to\infty$, so $\phi\ge u_*/2$ uniformly. The oscillation
of the partner is $O(E M/u_*^2)+o(M)=o(M)$ by the product graph,
contradicting 48. Thus if $M/E\to0$, the four limiting steady balances
in 48 hold with errors $O(M/E)$ using actual scaled equilibrium
concentrations and current rates. Since the scaled h stays bounded
away from zero, both boxed identities there have residual $O(M/E)$.

The next case on the small-relative-fluctuation branch is therefore
$M$ comparable to $\sqrt E$. Both normalised graphs then retain
nonzero curvature. For $M/\sqrt E\to\infty$ the normalised graphs are
translated positive and negative parts after extraction of the bounded
equilibrium offsets divided by M.
