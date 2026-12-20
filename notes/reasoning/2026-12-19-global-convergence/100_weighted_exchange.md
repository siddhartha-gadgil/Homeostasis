# Fast exchange with independent catalytic rates

**Theorem.** Fix compact positive ranges for $B/A,C/D,F,J,O$.
For $\min(A,D,N)$ sufficiently large there is global convergence
for **all** $b,k,I,E,R>0$ and **all** $m\ge0$, with the closed
boundary classification of [04](04_execution_trace.md).
In particular the comparison of O with effective phosphorylation
in [99](99_exchange_area.md) can be deleted. No ordering among
the three catalytic rates is needed.

The additional ingredient is a state-dependent scaling of area,
in the spirit of the variable matrix used in the
[geometric stability approach](https://doi.org/10.1137/S0036141094266449).
We choose it using the dynamics of the shifted integrator of
[06](06_logarithm.md). The scaling can become singular in the
limit of exhausted active sensor. Regularization costs only a
small exponential factor which the finite catalytic transfer rate
can absorb.

## The limiting constraint

Use the proof of 99 through its area record. Only the case
$\kappa Q$ bounded with g locally bounded requires a change.
The calculation excluding divergent g used only $d>0$.
In the limiting area equation write
\[
 x=\lim\kappa(Z-h),\quad y_0=\lim\kappa y,\quad
 \sigma=f/O,\quad V=x-y_0+\sigma,\quad D=1+x+y_0 .
\]
All limits here are locally uniform along the extracted trajectories,
by (1) of 99 and the frozen root estimate. In particular
$l=y_0/D,\ j=x/D$ by (2) there. The shifted bound gives
$V\ge0$, and the exact difference of the pool balances gives
\[
 V'=O x(x-V)+a_0,\qquad a_0=\lim m\kappa(1-Z+u)\ge0 .
\]
Indeed $\kappa h\to xy_0$ and $\kappa Ft\to f x$.
The constant $m\kappa$ is bounded since $m=O(Q)$, so the last
limit exists after extraction. All these variables are bounded.

## A weight for backwards propagation

For $\delta>0$ take a positive function w on the range of V with
\[
 \frac{d\log w}{dV}=\frac1{(V+\delta)(1+V+\sigma)},\qquad
 \lambda=-(\log w(V))'-\epsilon,\qquad \epsilon=O\,\delta .
\]
Here O in the product denotes the catalytic rate. We claim
\[
 \lambda\le \min\{Oj,\ f(1-l)-Ol,\ O(l+j),\ f(1-l-j)\}.       \tag{1}
\]
For $x\le V$ use $D\le1+V+\sigma$ and $0\le V-x\le\sigma$.
Thus $\lambda D\le O x(V-x)/(V+\delta)$ is bounded by each
of $Ox,O(V-x),O\sigma$. These suffice since
$D(f(1-l)-Ol)=O(V-x+\sigma x)$.
For $x>V$ only the second bound needs checking. Here
$D\ge1+V+\sigma$ and
$x(x-V)/(V+\delta)\ge x-V-\delta$
(the possible shortfall is at most $\delta$ when $x<V+\delta$).
This proves (1).

For the planar propagator of 99 multiply both q and its determinant
quantity $D_0$ by
\[
           e^{-\epsilon(t-s)} w(V(s))/w(V(t)).
\]
In backward time their equations acquire the same diagonal term
$\lambda$. Denote the scaled variables by $\hat q,\hat D$.
The hexagon remains invariant. At $\hat q_1=1$ use
$\lambda\le Oj$, at $\hat q_2=1$ use $\lambda\le f(1-l)-Ol$,
and on $\hat q_1-\hat q_2=1$ use the last two bounds in (1).
The lower bounds $\hat q_i\ge\hat D-1$ persist as well.
Indeed for $b_i=\hat q_i+1-\hat D$ the computations of 99 become
\[
 \begin{aligned}
 b_1'&\ge(\lambda-j(O+f))b_1+jO-\lambda+f(1-l-j)\hat D,\\
 b_2'&\ge(\lambda-f(1-l))b_2+f(1-l)-Ol-\lambda+Oj\hat D .
 \end{aligned}
\]
In particular $|\hat D-\hat q_i|\le1$.
Also $\hat D(t,s)\le e^{-c(t-s)}$ for a common $c>0$ independent
of $\delta$, since $d-\lambda\ge f(1-l)\ge f/\sup D$.
The adjugate bound with arbitrary initial coordinate vectors
continues to control the scaled planar propagator.

## Paying for regularization

Apply the last-event argument to $Y/w(V)$, with the same scaling
of L. For fixed $\delta$ these are bounded. The hats above are
multiplicative in the scalar factor over adjacent intervals, so
the multiplier bound from a last event of age h is
\[
 e^{\epsilon h}\left[(1-\int_0^h p(r)\,dr)e^{-ch}
          +\int_0^h p(r)e^{-c(h-r)}\,dr\right],
 \qquad p(r)=J e^{-(I+J)r}.
\]
Indeed the term carrying event weight p in 99 uses the scaled
determinant on the final segment times $\hat D-\hat q_i$ on
the initial segment. Extra common dilution damping can be dropped.
The bracket is at most
\[
          B(h)=e^{-Jh}e^{-ch}+\int_0^h J e^{-Jr}e^{-c(h-r)}\,dr ,
\]
by replacing p by the larger density and reducing the mass at zero.
This is strictly below one for positive h, has derivative $-c$
at zero and is at most $(1+Jh)e^{-\min(J,c)h}$. Consequently
$\inf_{h>0}(-\log B(h))/h>0$. Fix $\delta$ so small that
$\epsilon$ is below this infimum and below $J,c$. Then every
positive age gives strict contraction. The scaled no-event
propagator still decays because its L block is bounded by a
constant times $e^{-(J-\epsilon)h}$ and its scalar homogeneous
block by $e^{-(c-\epsilon)h}$.

The translated maximum argument of 99 now applies to the scaled
quantity. The same differential bounds hold on further translates,
and a divergent g again gives the decaying unscaled scalar equation
on the limiting past, where the unscaled variables are bounded.
Thus the area record is impossible. The large-binding proof of 99
uses no comparison between O and f, completing the proof.

The [symbolic check](computations/verify_weighted_exchange.py)
verifies the adjugate equations used for the faces and the two
lower bounds, and the identities for the integrator scaling.
The compactness and last-event arguments are analytical.
