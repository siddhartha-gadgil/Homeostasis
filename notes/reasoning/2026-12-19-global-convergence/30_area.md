# Area contraction and the role of trajectory constraints

Work on a positive fixed-total class with no dilution. Follow
[the closed scaling](15_four_stage.md), abbreviating $A_1,C_1$ to A,C.
A natural application of the second additive compound method is
to prove uniform contraction of the area variational system by a
single norm. Even multiplying that norm by an arbitrary exponential
of an affine function of the state does not suffice in general.
Here the Jacobian is evaluated on the actual class, not on a
relaxation permitting unphysical combinations of concentrations.

Write F for the field in flux time and J for the restricted Jacobian.
The additive compound $J^{[2]}$ sends $u\wedge v$ to
$Ju\wedge v+u\wedge Jv$. For a fixed norm write $\ell$ for its
logarithmic norm. The proposed bound is
\[
                 \ell(J(x)^{[2]}) + b^\top F(x)\le0                 \tag{1}
\]
at every interior state, with arbitrary fixed b. Indeed the second
term is the logarithmic derivative of the scalar factor
$\exp(b^\top x)$. The logarithmic norm is convex by the right
derivative formula for $\|\mathrm{Id}+tJ\|$ at zero and dominates
every real eigenvalue by applying the norm to an eigenvector.

## Exact two-point test

Use equilibrium amounts
$(0.1,0.01,0.1,0.1,100,0.01,100,100)$ in species order and
$q=1/100,d=1/1000,i=1,n=10$. Set
\[
 y_0=1/200,\quad v=31/20,\quad u=400v/3,\quad w=3u/2,\quad
 \tau=(1-y_0)/(uv).
\]
Take $j=1,-\tau$ with probabilities $\tau/(1+\tau),1/(1+\tau)$
respectively. At both points $Z=T=C=1$ and
\[
 A=1+ju,\quad P=1+jw,\quad Y=y_0+jv,\quad
 H=1-j(u+w)/1000,\quad R=3-Y-H .
\]
All coordinates are strictly positive with the same totals as the
equilibrium. Since $[j]=0$, $[j^2]=\tau$, and
$w(v-(u+w)/1000)=uv$, the means of $A,P,H,PR,AY$ are one.
Every component of $[F]$ is zero. Yet the rational
[checker](computations/verify_area.py) gives
\[
 \det(-[J]^{[2]})<0,\qquad \det(\mathrm{Id}-[J]^{[2]})>0 .
\]
Thus the mean area generator has a positive eigenvalue. The compound
here is additive and linear. Averaging (1) and using convexity
contradicts the eigenvalue for every b and every fixed norm.

## Why this obstruction disappears for a stronger test

Every genuine compact interior invariant measure satisfies
$[A A']=0$, strictly violated by the preceding two-point law.
There is also a quantitative exclusion for its entire mean vector.
Write $\lambda=[A]$. The stationary balances force
$[AY]=[H]=[Z]=\lambda$. From $[A A']=0$ and the A equation,
\[
 [A^2Y]=[AH]+\frac q{1+n}[A(Z-A)]
 \le \lambda E\left(\frac1h+\frac{q}{(1+n)z}\right).
\]
Hence by Cauchy--Schwarz applied to $A\sqrt Y,\sqrt Y$,
\[
        [Y]\ge \frac{\lambda}{E(1/h+q/((1+n)z))}.
\]
For the chosen means $\lambda=1$, $[Y]=1/200$, whereas this lower
bound exceeds $0.09$. A nonlinear log scaling or an estimate along
trajectories therefore merits separate analysis. The counterexample
to (1) gives no counterexample to convergence or to true area decay
with a transient prefactor.
