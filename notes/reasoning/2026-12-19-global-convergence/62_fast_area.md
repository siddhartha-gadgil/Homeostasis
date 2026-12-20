# Fast reversibility with unrestricted binding, abundance and dilution

Use the [physical notation](04_execution_trace.md). Suppose
\[
 \boxed{\min\{BD/(C+D),\ D,\ N+O,\ I+J\}
              \ge 4000\max(F,J,O).}
\]
Then global convergence holds for **all** positive A, b, k, E and R
and all $m\ge0$. The numerical factor is only a sufficient bound.
There is no ordering
of the four fast scales and no condition on the binding ratios, even
relative to the totals. Use the usual closed boundary exception
above threshold and the classification in 04.

The key difficulty is that an area decay rate in the two slow
coordinates can approach zero much faster than the inverse speeds.
We estimate the time integral of the coupling to the fast variables
by the time integral of the actual decay rate, with uniform constants.
All calculations are for the full kinetic variational equation.
Rescale time so $\max(F,J,O)=1$ throughout the proof.

## A moving two-dimensional system

As in [61](61_area.md), multiply tangent variations by $e^{mt}$ to
remove scalar dilution. Use $P=p+c,\ g=y+h$. In this proof uppercase
S and Y denote rescaled variations
\[
 S=(\delta P,\delta g)^\top,\qquad
 Y=(\delta h,\delta(h+a),\delta(h+a+z),\delta c)^\top .
\]
Then $\delta t=-\delta P-Y_3$. Set
$u=ky,\ v=ka,\ d=I+J+b(r+p)$ at the actual concentrations. Exactly
\[
\begin{aligned}
 S_1'&=-F(S_1+Y_3)-JY_4,& S_2'&=JY_4-OY_1,\\
 Y_1'&=u(Y_2-Y_1)-(N+O+v)Y_1+vS_2,\\
 Y_2'&=A(Y_1-Y_2)+B(Y_3-Y_2),\\
 Y_3'&=C(Y_2-Y_3)-D(Y_3+S_1)+JY_4,\\
 Y_4'&=br S_1-bp S_2-dY_4 .
\end{aligned}
\]
Write these equations as $S'=L_0 S+L_1Y,\ Y'=Q Y+U S+H Y$
where H contains only the $JY_4$ term of row three. The three
matrices $L_0,L_1,H$ are uniformly bounded.

The homogeneous fast block Q contracts a weighted maximum norm at
rate $\ell=2000$. Indeed take weights $(1,1,1-\delta,1)$ with
$\delta=D/(2(C+D))$. Applied to these weights, the Metzler matrix
Q gives $(-(N+O+v),-B\delta,-D/2,-d)^\top$.
The same conclusion holds for time-dependent coefficients by taking
the upper derivative at any maximizing coordinate.

Solve $T'=QT+U$ from zero. Write
\[
 T=\begin{pmatrix}
 -l_1&q_1\\-l_2&q_2\\-l_3&q_3\\
 \lambda&-\eta
 \end{pmatrix}.
\]
All eight displayed scalar parameters are in $[0,1]$. The first
three entries of each unsigned column solve the cooperative three
row system with nonnegative forcing respectively $(0,0,D)$ and
$(v,0,0)$, with the all-ones vector a supersolution. The last row
is the slope equation of 61. For each fixed system $1-l_3$ has a
strict positive lower bound independent of time. Indeed the deficits
$1-l_j$ start at one and satisfy the homogeneous first three rows
with forcing $(N+O+v,0,0)$. Compare successively with constant lower
bounds
\[
 d_1=\frac{N+O}{N+O+kR},\qquad
 d_2=\frac{A}{A+B}d_1,\qquad d_3=\frac{C}{C+D}d_2 .
\]

Let $Z=Y-TS$. The exact equations become
\[
 S'=LS+L_1 Z,\qquad Z'=(Q+H-TL_1)Z+G S,
 \qquad L=L_0+L_1T,\quad G=HT-TL .
\]
In particular
\[
 L=\begin{pmatrix}
 -F(1-l_3)-J\lambda &-Fq_3+J\eta\\
 J\lambda+Ol_1&-J\eta-Oq_1
 \end{pmatrix},\qquad
 \rho=-\operatorname{tr}L=F(1-l_3)+J(\lambda+\eta)+Oq_1 .
\]
Thus $\rho\ge Fd_3>0$ for the given system, but this bound is
not used to choose the fast threshold.

## Integral comparison of the binding responses

On every interval $[s,t]$ the second and third equations for q give
\[
 \begin{pmatrix}A+B&-B\\-C&C+D\end{pmatrix}
 \int_s^t\binom{q_2}{q_3}=
 \binom{A\int_s^t q_1}{0}
 +\binom{q_2(s)-q_2(t)}{q_3(s)-q_3(t)} .
\]
The inverse is nonnegative and maps $(A,0)^\top$ to a vector bounded
by one componentwise. Its maximum row sum is at most
$(C+D)/(BD)+1/D+1/(C+D)\le1$, by dividing the numerator of
each row sum by the determinant $A(C+D)+BD$ termwise. Hence for
$q_*=\max(q_1,q_2,q_3)$
\[
                 \int_s^t Oq_*\le 3\int_s^t\rho+2.             \tag{1}
\]

## Exact triangularization

Put $Z=VS+W$, solving from $V(0)=0$ the matrix equation
\[
 V'=QV+H M-M L_*,\qquad M=T+V,\quad L_*=L_0+L_1M .
\]
The maximum over entries of V divided by the corresponding row
weight stays at most one. Indeed up to first contact all entries
of M have modulus at most two. The entries of $L_*$ have modulus
at most five, since
\[
 L_*=\begin{pmatrix}
 -F(1+M_{31})-JM_{41}&-FM_{32}-JM_{42}\\
 JM_{41}-OM_{11}&JM_{42}-OM_{12}
 \end{pmatrix}.
\]
Thus $HM-ML_*$ has entries of modulus at most 22, giving upper
derivative at most $-\ell+44<0$ at contact. This also proves
global existence of V.

Write $x_j$ for the weighted maximum norm of the first three
entries of column j of V and put
\[
 X=x_1+O x_2+J\max_j |V_{4j}|,\qquad r_0=\rho+X .
\]
The row weights lie in $[1/2,1]$. Directly
\[
 J|M_{4j}|\le r_0,\quad |(L_*)_{11}|,|(L_*)_{22}|\le2r_0,
 \quad |(L_*)_{21}|\le r_0+2O,\quad
 O|(L_*)_{12}|\le Oq_*+2r_0 .
\]
For a top row i, $O|M_{i2}|\le Oq_*+X$. In column one the forcing
$HM-ML_*$ thus has modulus at most
$r_0+4r_0+2r_0+2(Oq_*+X)\le9r_0+2Oq_*$.
In column two after multiplication by O it is at most
$r_0+2(Oq_*+2r_0)+4r_0$. In the last row after multiplication by
J the bound is $10r_0$, since the last row of H vanishes.
Taking upper derivatives in the three norms separately now gives
\[
 D^+X\le-\ell X+46r_0+8Oq_* .
\]
Using $X(s)\le3$ and (1) yields
\[
                \int_s^t X\le\frac{19+70\int_s^t\rho}{\ell-46}.
\]
In particular
$|\operatorname{tr}(L_*-L)|\le4X$ gives
\[
 \int_s^t\operatorname{tr}L_*\le 1-\tfrac12\int_s^t\rho
                \le 1-\tfrac12 Fd_3(t-s).
\]

## Area decay

The resulting system is
\[
 S'=L_* S+L_1 W,\qquad
 W'=(Q+H-ML_1)W .
\]
The W block contracts at rate at least $\ell-20$ since the ordinary
maximum row sums of $H-ML_1$ are at most $1+4\cdot2=9$ and the
weights cost a factor at most two. The slow propagator has norm
at most $\exp(10(t-s))$, but its determinant decays exponentially
by the trace estimate.

On the exterior square the diagonal propagators are this determinant,
the tensor product of the slow and fast propagators, and the exterior
square of the fast propagator. All three decay exponentially. The
off-diagonal generators are bounded, so successive variation of
constants gives exponential decay of the entire area system
(decreasing the exponent if necessary). All changes of coordinates
after removing dilution have bounded matrices and inverses. Restoring
dilution contributes $e^{-2mt}$. As in [61](61_area.md) this
contradicts the [necessary transverse instability](36_transverse.md)
at any failure, proving the theorem.

The [symbolic check](computations/verify_fast_area.py) derives the
Jacobian from the pool balances, verifies the weighted row identity
and triangularization, and checks the final numerical margins.
The integral inequalities and the dynamical argument are analytical.
