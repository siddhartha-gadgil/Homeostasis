# A positive filter criterion for the high-regulator limit

Keep the notation, hypotheses on the model and conclusion of the
[projection test](09_projection.md). Here is a further **alternative**
sufficient test. With $u,j,K_1,K_2$ as in that proof define
\[
 B_x(s)=l+K_1s+K_2s^2,\qquad B(s)=l+q(u+j)+(K_1+quj)s+K_2s^2,\qquad
 P_0(s)=q+sB(s),\qquad L(s)=P_0(s)+(q/a)B_x(s).
\]
Put $N_0(s)=(1+us)(1+js)+B_x(s)/a=b_0+b_1s+b_2s^2$.
Suppose $L$ has three real roots $-\sigma_i$ with
$0<\sigma_1\le\sigma_2\le\sigma_3$ and
\[
 b_1\ge b_2(\sigma_1+\sigma_2),\qquad N_0(-\sigma_1)\ge 0,\qquad
             \gamma=\frac{1+n h/E}{1+n}>\frac{13}{16}.
\]
This test permits arbitrary n when $h/E>13/16$. For example fix
$a=z=t=c=1$, $h=20$, $d=9$, and take q sufficiently small and positive.
At zero q the cubic is $s(3+2.1s+0.1s^2)$ with three simple real roots.
The smallest positive decay rate grows as $(1/a+1/l)q+O(q^2)$.
The remaining rates can be chosen by the positive limiting balances
with arbitrary positive y, n, f and transfer binding and dissociation rates.

## Proof

Use the same sequence of failures as in the
[reciprocal proof](10_reciprocal.md). Both $1+Y$ and $1+H$ are uniformly
bounded below by positive constants. For the latter, in the limiting
complete-orbit argument, a zero of the complex forces a zero of free y
or a. A zero of a forces z zero and then t and c zero, again impossible.

With s denoting differentiation, the linear relations for the filtered
signals of the projection proof give
\[
 qU\simeq P_0(s)P,\qquad x=B_x(s)P,\qquad
 aU+x\simeq-hH,\qquad D_1\simeq s B_x(s)P.
\]
Hence
\[
 D_1\simeq(qh/a)(\mathcal K H-H),\qquad
 \mathcal K=qN_0(s)/L(s).
\]
Indeed $L(s)P\simeq-(qh/a)H$ and $L-qN_0=sB_x$.
To justify eliminating P, each inverse $1/(s+\sigma)$ means integration
from the past against $\exp(-\sigma t)$ on $t\ge0$. These operators
have norm at most $1/\sigma$ by averaging, and invert the corresponding
first-order operators on bounded complete signals. The proper rational
operator $sB_x/L$ is bounded by partial fractions. Thus its application
preserves the vanishing norm errors.

The convolution kernel of $\mathcal K$ is nonnegative and has mass one.
The mass follows at $s=0$. For the sign expand the numerator polynomial
$N_0$ in the basis $(s+\sigma_1)(s+\sigma_2), s+\sigma_1,1$.
All coefficients are nonnegative by hypothesis, and division by L gives
positive multiples or zero multiples of convolutions of decaying exponentials.

For any increasing function g on the range of H, invariant averaging gives
$[(\mathcal K H-H)g(H)]\le0$: apply the supporting line inequality to
a convex primitive for each time shift and integrate. Here use
$g(H)=\log(1+H)-(h_*/E)H$ where $h_*$ is the actual equilibrium complex.
It is increasing because $1+H\le E/h_*$. The uniform lower bound on the
ratio gives bounded rescaled norm for g. Consequently
\[
 [D_1\log(1+H)]\le (h/E)[D_1 H]+o(1)
 \simeq -(a/E)[D_1 U],
\]
where $[D_1 x]\simeq0$.

Repeat the reciprocal proof, applying the same square-root inequality
only to the P contribution. For the H contribution use the exact complex
equation $H'=\nu(V-H)$ with $\nu=(N+O+m)/f$ tending to $(1+n)/h$.
Since $1+V=(1+U)(1+Y)$,
\[
 H'/(1+Y)\le (1+U)H'/(1+H).
\]
The difference on the right is $\nu(V-H)^2/((1+Y)(1+H))$.
Integration by parts using $aU'\simeq-D_1-hH'$ gives
\[
 [H'/(1+Y)]\le [UH'/(1+H)]
 \simeq [D_1\log(1+H)]/a\le -[D_1 U]/E+o(1).
\]
It follows that
\[
 [(1/(1+Y)-1)(H-V)]\ge \frac{h}{(1+n)E}[D_1 U]-o(1).
\]
Using $-[UV]\simeq S/h+[UD_1]/(1+n)$, the resulting estimate is
\[
 0\ge 2[(U-P)(f_1(1+P)-1)]+\gamma[UD_1]+S/h-o(1),
\]
where $f_1$ is the piecewise function in the reciprocal proof.

The same filter calculation suffices with one improvement. For
$X=l\|P'\|$ and $Y_0=\sqrt{B_2}\|P''\|$, bound the sum
$K_1\|P'\|^2+K_2\|P'\|\|P''\|$ by
\[
 X^2/3+XY_0/\sqrt{27}
 \le (1/6+1/\sqrt{27})(X^2+Y_0^2).
\]
The largest eigenvalue gives the last bound.
Since $(9/4)(1/6+1/\sqrt{27})<13/16$ and $(9/4)/3<13/16$,
both the $D_1/q$ and Z contributions are controlled by
$\gamma[UD_1]$. Thus $S\to0$ and the earlier contradiction applies.
