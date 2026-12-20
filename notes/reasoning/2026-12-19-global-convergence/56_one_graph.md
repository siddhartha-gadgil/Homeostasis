# Full kinetic certificates from one complex nullcline

Project h as in [55](55_nullclines.md) and keep the transfer complex
dynamic. Here the error in h is a sixth independent variable, so the
result concerns the original mass-action system.

**Theorem.** Scale time so $A=B=C=D=F=I=J=O=1$. Allow every
$N\ge1$, with $K_h=N+1+m$. Assume
$9/10\le b r_*\le11/10$. Then each of the following rows suffices
for convergence from every nonnegative start.

| Minimum m | Maximum $kR/K_h$ | Maximum $kE/K_h$ |
|---|---|---|
| $1/100$ | $3/20$ | $3/40$ |
| $1/20$ | $3/10$ | $1/4$ |
| $1/10$ | $2/5$ | $2/5$ |

For instance the [outward example](54_outward.md) satisfies the first
row. There $kR/K_h<1/8$, $E<5$, $k/K_h=1/(10y_*)$ and $y_*>38$.
The earlier constant-product projection excluded even a local separated
quadratic at this point. The present certificate separates the lag from
the other variables in the new coordinates.

## Exact equations

Work on the prescribed class. Denote the h root of 55 at the actual
absolute pools by H, and write $e=H-h_{\rm actual}$. Use signed
deviations $X,z,t,g,c$ for the five retained variables. Put
$W=(X,z,t,g,c)^\top,\ p=-X-z-t-c,\ r=-g-c$.
Write $h$ for the signed deviation of the actual complex. Then
\[
 h=\frac{uX+vg}{1+u+v}-e,\qquad
 u=ky_*/K_h,\quad v=k(X_{\rm actual}-H)/K_h.
\]
Here $X_{\rm actual}$ is the absolute first pool. This identity
uses the product difference on the root graph, so no smallness of e
is required. Write $\ell,j$ for the two partial derivatives of H
at the current pools. Differentiation gives
\[
 \ell=\frac{k(g_{\rm actual}-H)}{K_h+k(X_{\rm actual}+g_{\rm actual}-2H)},
 \qquad
 j=\frac{k(X_{\rm actual}-H)}{K_h+k(X_{\rm actual}+g_{\rm actual}-2H)}.
\]
Thus u and $\ell$ range from zero to the second column, v and j
from zero to the third column. With $G=br_*, L=b p_{\rm actual}$,
\[
 W'=\begin{pmatrix}
 z-X+h\\ X-h+t+c-2z\\ z-2t\\ c-h\\ Gp+Lr-2c
 \end{pmatrix}-mW,\qquad
 e'=\ell X'+j g'-\rho e,
\]
where $\rho=K_h+k(y_{\rm actual}+X_{\rm actual}-H)\ge2+m$.
Indeed the two products in the actual h equation and on its root
graph differ by $e(y_{\rm actual}+X_{\rm actual}-H)$.

## Verification

Use $W^\top QW+\gamma e^2$ with the integer Q and $\gamma>0$
from the [checker](computations/verify_h_graph.py). It checks $Q\succ0$
and $Qe_5=-Q_{55}\nabla_W r$. The contribution of L to the derivative
is therefore $-2Q_{55}Lr^2\le0$. At the stated minimum dilution
drop this contribution and replace $\rho$ by 2. The checker verifies
strict loss at the 32 vertices in $(\ell,j,u,v,G)$.
The matrix is affine in $\ell,j,G$ separately. After multiplication
by $1+u+v$ it is also affine in u and v, so the sign holds throughout
the intervals. For each additional unit of dilution the derivative
is bounded above by
\[
              -2W^\top Q W-2\gamma e(\ell X+jg+e)
\]
in addition to the preceding bound. Four further strict tests at
the vertices of $(\ell,j)$ certify its sign. All three rows together
give 108 strict dissipation tests by rational arithmetic.
The energy vanishes only at equilibrium and has strictly negative
derivative elsewhere on the class. The omega set argument of
[04](04_execution_trace.md) proves the theorem.
