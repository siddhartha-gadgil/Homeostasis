# Growth competing with delivery gives a scalar transient and an optimal dose

Use the physical notation of [04](04_execution_trace.md). Fix positive
totals and rates except $J=\epsilon$, $m=\lambda\epsilon$ with
$\lambda>0$ fixed. Set $K=I/b$, $S=A\alpha/(k\beta)$.
Let $C(u)$ be the unique root
\[
 (E-C)(R-u-C)=KC,\quad 0\le C\le\min(E,R-u).
\]
It is decreasing and 1-Lipschitz by implicit differentiation.

**Theorem.** In slow time $\tau=\epsilon t$, total phosphorylated
regulator $U=y+h$ and free output y both approach the solution of
\[
 \dot u=C(u)(1-u/S)-\lambda u(1+E/S).                        \tag{1}
\]
For fixed initial data on the prescribed class, use as $u(0)$ the
limiting U in the auxiliary problem $J=m=0$ from the same data.
Convergence is uniform over every half-line $\tau\ge\tau_0>0$.
If initially $a=z=t=h=0$, use $u(0)=y(0)$ and the error is
$O(\epsilon)$ uniformly on **all** $\tau\ge0$, even with arbitrary
admissible initial c. The limiting equilibrium $u_*$ lies strictly
between zero and $\min(R,S)$ and satisfies
\[
 \frac{\lambda u_*}{S-u_*}=\frac{C(u_*)}{E+S}.               \tag{2}
\]
This is the limit of eventual free output from every mixture by
[78](78_uniform_transfer.md), with error $O(\epsilon)$ by using
the prepared start. In particular even arbitrarily slow growth
gives an order-one loss at fixed positive growth-to-delivery ratio.
Neither instantaneous transfer equilibrium at time zero nor
equality of any first-order rates is required.

## Proof

In physical time $X=(a,z,t,h)^\top$ satisfies
\[
 X'=(L(y)-m\,\mathrm{Id})X+\epsilon(c+\lambda E)e_z ,
\]
where L is the column generator for $a,z,t$ of 161 extended by
$a\to h$ at rate $ky$ and $h\to a$ at rate $N+O$, killed from t
at F. Its propagator decays uniformly exponentially even for
arbitrary $0\le y\le R$. Indeed take as weights the mean killing
times at $y=R$ (finite by the positive paths to killing).
The h weight exceeds the a weight by $1/(N+O)$, so the weighted
column sums are at most $-1$ throughout. Positivity gives the
claim in weighted absolute sum. Thus $X=O(\epsilon+e^{-\gamma t})$,
and $U'=\epsilon(c-\lambda U)-Oh$ has the same bound. At zero
epsilon this proves existence of the initial projection.

With $P=\mathbf1^\top X$, the equation
\[
 c'=b(E-P-c)(R-U-c)-(I+\epsilon+m)c
\]
gives $c-C(U)=O(\epsilon+e^{-\gamma t})$. Indeed the unperturbed
right side at fixed U has slope at most $-I$ on the physical
interval, and the perturbation and derivative of the moving root
have the given bound. Decrease $\gamma>0$ as needed throughout.
Set $\xi(u)=-L(u)^{-1}e_z(C(u)+\lambda E)$, smooth with bounded
derivative. Subtracting $\epsilon\xi(U)$ from X gives a stable
linear equation with forcing $O(\epsilon^2+\epsilon e^{-\gamma t})$
by the bounds just proved and $y=U-h$. Hence
\[
 X-\epsilon\xi(U)=O(\epsilon^2+e^{-\gamma t}),
\]
with exponential term $O(\epsilon e^{-\gamma t})$ for prepared starts.
The frozen balances give $\xi_a=(C+\lambda E)/(A\alpha)$ and
$O\xi_h=(C+\lambda E)u/S$. Consequently in physical time
$U'=\epsilon f(U)+O(\epsilon^2+e^{-\gamma t})$ with f the right
side of (1), and again the improved exponential for prepared starts.

On $[0,\min(S,R)]$ the derivative of f is at most
$-\lambda(1+E/S)$, and above S the field is strictly negative.
This proves the root claim. On fixed slow intervals the prepared
estimate follows by Gronwall, since the integrated error is
$O(\epsilon)$. For arbitrary starts first match at a fixed large
physical time T by continuous dependence at zero epsilon.
On $[T,L/\epsilon]$ the integrated error is $O_L(\epsilon+e^{-\gamma T})$.
Let epsilon tend to zero then T to infinity, giving convergence
on compact positive slow intervals. Choose L with $u(L)$ strictly
inside the contracting interval. Thereafter the inward signs at
both ends persist for small epsilon and scalar contraction bounds
the error by its value at L plus $O(\epsilon)$. The same estimates
apply to y by the h bound.

## Optimal sensor dose in this limit

**Corollary.** The maximum limiting output v over all E solves
\[
 \frac{\lambda v}{S-v}
 =\frac{R-v}{R-v+(\sqrt S+\sqrt K)^2},\qquad
 E_{\rm opt}=\sqrt{KS}+\frac{(R-v)\sqrt S}{\sqrt S+\sqrt K}.
\]
Indeed at fixed u write $E=c+Kc/(R-u-c)$. To maximize
$c/(E+S)$ minimize $S/c+K/(R-u-c)$, giving the displayed values.
The two sides cross once by strict monotonicity, and the optimizing
c is unique. The finite-epsilon optimizers converge to this dose:
on compact positive E intervals the preceding prepared proof is
uniform (start at $u=0$). Escape to zero is excluded by
$\lambda y_*\le c_*\le E$. For escape to infinity use the
equilibrium lower bound $a_*\ge\epsilon\lambda E
[(m\,\mathrm{Id}-L(y_*))^{-1}]_{az}$ with the entry bounded
away from zero on the compact output and growth ranges. Then
$k a_* y_*=(N+O+m)h_*$ and $Oh_*\le\epsilon R$ imply
$y_*=O(1/E)$. At $R=S$, in the subsequent limit $\lambda\downarrow0$,
$S-v\sim\sqrt{\lambda S}(\sqrt S+\sqrt K)$ by the displayed equation.
This last statement concerns iterated limits.
