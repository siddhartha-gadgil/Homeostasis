# Area contraction with three independently fast reversible reactions

Use the [physical constants](04_execution_trace.md). Keep
\[
 E,R,F,J,k,O,\quad B/A,\quad C/D
\]
in compact positive ranges, with N bounded above.
There is a common finite threshold such that if
\[
                     \min(A,D,I+J)
\]
exceeds it, global convergence holds for **all** dilution rates
$m\ge0$. The three fast scales are independent. In particular no
restriction at all on the transfer association constant b is needed. The two
nucleotide binding equilibria can be far from symmetric.

The conclusion is convergence from every nonnegative start at
positive growth. At zero growth use the conserved totals and the
usual boundary classification of 04, with only the stationary
boundary start excluded above threshold.

This uses the area method of
[Li and Muldowney](https://doi.org/10.1137/S0036141094266449)
in the [transverse form](36_transverse.md). The obstruction in
[30](30_area.md) concerns one fixed norm on the full area system.
Here the change of variational coordinates follows the concentrations.
We never need to assume global stability of a reduced system.

## A three-dimensional calculation

Put $P=p+c,\ g=y+h,\ X=E-P-h=a+z+t$. For the slow coordinates
$(P,g,h)$ the exact equations are
\[
 P'=Ft-Jc-mP,\quad g'=Jc-Oh-mg,\quad
 h'=ka(g-h)-(N+O+m)h .
\]
Write $\pi=(B/A,1,C/D)/(1+B/A+C/D)$ in order a,z,t.
For a variation, provisionally substitute
\[
 \delta(a,z,t)=\pi\delta X,\qquad
 \delta c=\lambda\delta P-\eta\delta g,\qquad
 \lambda,\eta\ge0,\qquad \lambda+\eta\le1 .
\]
The resulting tangent matrix on slow coordinates is
\[
 L=\begin{pmatrix}
 -f-i&j&-f\\ i&-j&-O\\-u&v&-N-O-u-v
 \end{pmatrix}-m\,\mathrm{Id},
\quad
 f=F\pi_t,\ i=J\lambda,\ j=J\eta,
 u=k\pi_a(g-h),\ v=ka .
\]
All coefficients preceding the dilution term may vary arbitrarily
in bounded nonnegative ranges as long as f and O have positive lower
bounds. The area equation is uniformly exponentially stable under
this entire variation.

Indeed identify the exterior square with three coordinates by the
ordinary cross product. Its generator is
$\operatorname{tr}(L)\mathrm{Id}-L^\top$. Apart from $-2m\,\mathrm{Id}$
it is the sum of the rates times $T-\mathrm{Id}$ for these maps:

| Rate | $T(x,y,z)$ |
|---|---|
| f | $(x,0,x)$ |
| O | $(0,0,z+y)$ |
| N | $(0,0,z)$ |
| i | $(x-y,0,0)$ |
| j | $(0,y-x,0)$ |
| u | $(z,0,z)$ |
| v | $(0,-z,z)$ |

Each map preserves the convex hull of the signed vectors
\[
 e_1,\quad e_2,\quad e_3,\quad (1,0,1),\quad(0,-1,1).
\]
In fact each image is a listed vector up to sign or zero. Applying
O then f gives the zero map. To see the quantitative consequence,
drop dilution and expand the propagator on any unit time interval
by iterated integration after extracting the scalar exponential of
minus the integrated sum of rates. This gives a convex combination
of words in the maps: replacing all maps by the identity gives the
identity. If the sum of rates is bounded by M, the word O then f
has weight at least $e^{-M}O_{\min} f_{\min}/2$. Hence the norm
contracts by a fixed factor below one on each unit interval and
never increases on shorter intervals. Dilution only helps.

## The actual variations

Work along any trajectory in the fixed class. Remove the scalar
$-m\,\mathrm{Id}$ from the full tangent equation by multiplying
every variation by $e^{mt}$. This factor is common to all components.
In what follows the variation symbols denote these rescaled vectors
and the preceding area estimate is used with zero explicit dilution.
All actual concentrations still solve the original equations.

Write $H=I+J$ and $d=H+b(r+p)$. The key is to track two slopes
dynamically rather than differentiate a quasi-steady approximation.
Start both at zero and solve
\[
 \lambda'=br-d\lambda,\qquad \eta'=bp-d\eta .
\]
Both are nonnegative, and on the face $\lambda+\eta=1$ the sum has
derivative $-H$. Consequently they stay in the required triangle
even for unbounded b. These slopes are auxiliary coordinates for
the variational equation and need not equal instantaneous partial
derivatives of any equilibrium graph.

Use $s=\delta(P,g,h)$ and append the fast variables
\[
 n=\delta(a,z,t)-\pi\delta X,\qquad
 w=\delta c-\lambda\delta P+\eta\delta g .
\]
The components of n sum to zero. The transformation and inverse are
uniformly bounded. The diagonal fast terms in the new equations are
\[
 Qn,\quad -dw,\qquad
 Q=\begin{pmatrix}-A&B&0\\ A&-B-C&D\\0&C&-D\end{pmatrix}.
\]
Indeed $Q\pi=0$, and exactly
\[
 w'=br\delta P-bp\delta g-d\delta c-\lambda'\delta P+
 \eta'\delta g-\lambda\delta P'+\eta\delta g'
 =-dw-\lambda\delta P'+\eta\delta g'.
\]
Thus all remaining blocks are uniformly bounded with no derivative
bound on the slopes and no bound on m or b. The slow to
slow block is exactly L. In the fixed weighted metric
$\sum n_j^2/\pi_j$, Q is symmetric and has decay rate at least
$c_0\min(A,D)$ on the zero-sum space for a common $c_0>0$.
Its negative quadratic form is
$A\pi_a(n_a/\pi_a-n_z/\pi_z)^2+
D\pi_t(n_t/\pi_t-n_z/\pi_z)^2$.
The claim follows by compactness and the zero-sum condition.

Pass to the exterior square in these moving coordinates. Split it
into the slow area component U and the remaining components V
with at least one fast factor. The U block is exactly the area
generator just estimated. In the induced Euclidean metric using
the weighted n norm, the fast diagonal terms on V have quadratic
form bounded above by $-\ell |V|^2$ with
$\ell=\min(c_0 A,c_0 D,H)$. This follows by diagonalizing the
symmetric fast block, since exterior eigenvalues are pairwise sums.
All other entries involving V are uniformly bounded.

For clarity, let $C e^{-\sigma t}$ bound the slow area propagator
in Euclidean norm and K bound the remaining blocks involving V.
On any finite interval starting at zero use the supremum norm
weighted by $e^{\sigma t/2}$. Variation of constants gives
\[
 \|U\|\le C|U(0)|+(2CK/\sigma)\|V\|,\qquad
 \|V\|\le |V(0)|+\frac{K}{\ell-K-\sigma/2}\|U\|.
\]
For sufficiently large $\ell$ these inequalities give uniform
exponential area decay. A failure would supply the measure of 36
on a compact interior set away from equilibria. Wedging the flow
vector with a transverse variation shows its projected length
decays exponentially there, since the flow speed has a positive
minimum on that set. This contradicts nonnegative average transverse
growth. The speed minimum need not be uniform in parameters.

In particular the result is uniform in dilution because restoring the
removed scalar factor multiplies the area estimate by $e^{-2mt}$.
The [exact check](computations/verify_slow_area.py) verifies the
compound identity, vertex images and zero product using SymPy.
