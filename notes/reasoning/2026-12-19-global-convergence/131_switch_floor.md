# A dissociation floor for norms uniform in the output coefficient

The [nearly certain transfer theorem](130_transfer_success.md)
allows $I/J$ arbitrarily small while varying the nucleotide
kinetics. Can its norm argument work for arbitrarily small I
with **all other first-order rates fixed**? The following
obstruction applies to every norm of that kind, regardless of
its number of faces or smoothness.

Use the coordinates of [129](129_nine_rays.md). On the four
sensor coordinates $(a,z,t,h)$ put
\[
 G=\begin{pmatrix}
 -A-L_0&B&0&K\\ A&-B-C&D&0\\ 0&C&-D-F&0\\ L_0&0&0&-K
 \end{pmatrix},\qquad
 S(u)=\mathbf 1^\top e^{Gu}e_z .
\]
This transient compartment system loses mass through t at rate
F. It is irreducible, so its leading eigenvalue $-\lambda$ is
simple and strictly negative with strictly positive left and
right eigenvectors. Here $S(u)$ is the probability that a sensor
entering at z has not yet gone through the phosphorylation step
by time u, for the linear system with frozen output coefficient.

**Proposition.** Suppose a norm makes the two transfer binding
steps and $e^{M_L t}$ nonexpansive for all $t\ge0$ at $L=L_0$
and even one fixed $L<L_0$. Then
\[
             I\ \ge\ \lambda+
                  J\left(\sup_{u\ge0} e^{\lambda u} S(u)-1\right)
                       \ >\ \lambda.                         \tag{1}
\]
This tests only a sufficient proof strategy. The argument
uses arbitrary changes of the equilibrium coefficient L.
In the autonomous equation L is fixed along each trajectory,
and at zero growth above threshold it is exactly $L_0$.

## A face shared by the steps

Let $e_w$ have w coordinate one, c zero and all four sensor
coordinates zero. Normalize its norm to one. The limit map of
$e^{M_{L_0}t}$ is $e_w W$ since c decays, G is stable and W
is conserved. Hence W is at most one on the ball. On its
exposed face $W=1$, we necessarily have $a\ge0$, by
differentiating W for the smaller L and using
$WM_L x=\beta(L-L_0)a$. Both transfer steps and the flow at
$L_0$ preserve this face.

Start at $e_w$, replace c by w and flow at $L_0$ for
$\epsilon>0$. The sensor vector is $\epsilon J e_z+O(\epsilon^2)$
and the new w tends to one. Set c to zero by a convex combination
of the two transfer steps, which set c to w or minus the sensor
sum. Flow for a fixed duration u. Now reset c to minus the sensor
sum. Flow again for an arbitrary duration t. Every step stays
on the face, so the final a is nonnegative. Dividing the sensor
coordinates and c by $\epsilon J$ and taking the limit gives a
necessary positivity test. For every u the system
\[
 X'=GX+Jc\,e_z,\quad c'=-(I+J)c,\quad
 X(0)=e^{Gu}e_z,\quad c(0)=-S(u)
\]
must satisfy $X_a(t)\ge0$ for all $t\ge0$.

## Testing the slowest decay mode

The test is a form of external positivity, as in
[Drummond and Turner](https://eprints.whiterose.ac.uk/id/eprint/209068/1/external___paper.pdf).
Write $b(t)=(e^{Gt})_{az}$ and $d=I+J$. By the simple dominant
eigenvalue, $e^{\lambda t}b(t)$ tends to a strictly positive
constant. The required sign becomes
\[
  b(t+u)\ \ge\ J S(u)\int_0^t b(t-v)e^{-dv}\,dv .
\]
After multiplication by $e^{\lambda t}$ the right hand side
diverges if $d\le\lambda$, by restricting to $t-v$ sufficiently
large. Otherwise dominated convergence gives
$e^{-\lambda u}\ge JS(u)/(d-\lambda)$ on cancelling the positive
constant. This proves the weak inequality of (1). Strictness
over $\lambda$ follows from $S(0)=1$ and $S'(0)=0$.

For example keep $N=O=C=F=1$, $B=10$, $A=2$, $J=1/2$,
$D=5$ as in 130. Then $I\le1/40$ fails this test. Indeed
$15\det(x\,\mathrm{Id}-G)=15x^4+316x^3+1712x^2+2341x+60$
is positive on $[-1/40,0]$ by dropping the even terms of positive
degree and bounding the odd terms at the left endpoint. Thus
$\lambda>1/40$. This is no counterexample to convergence.
It motivates keeping L fixed or using the time evolution of the
two binding coefficients in future norm constructions.
