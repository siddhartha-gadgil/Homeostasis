# A phosphate supply test independent of ADP release

**Theorem.** Let
\[
 B,D>O,\qquad (B-O)(D-O)\ge OC .
\]
Global convergence holds for arbitrary remaining positive reaction
rates and totals when
\[
              m\ge \max\left\{\frac{3FC}{m+D+F},
                              \frac{4FC}{m+C+D}\right\}.
\]
Compared to [158](158_phosphate_supply.md) the growth bound is
independent of the ADP release rate A. For example at $B=C=D=F=1$,
$O=1/4$ the condition allows $m=5/4$ even as A and all three
transfer rates diverge. The condition on B and D compares ADP
binding and ATP release to phosphate removal. It is sufficient,
not an estimate of the kinetics of any particular organism.

## Potentials on complete trajectories

Use [07](07_reaction_coordinates.md) on the compact omega set.
Write $s=\partial+m$, $x=\Delta(a+h)$, $H=\Delta h$, $L=ky_*$,
$\ell=ka$, and choose bounded potentials with
$su_2=F\Delta t$. Explicitly add $u_2$ to each of the four
coordinates of 158, and put $u_1=\Delta t+u_2$. The bounded
convolution defining $u_2$ is continuous on the set by exponential
decay and uniqueness of the whole trajectory. Thus
\[
 \begin{aligned}
 su_1&=C(u_4-u_1-x)+D(u_2-u_1),& su_2&=F(u_1-u_2),\\
 su_3&=br_*(u_2-u_3)+bp(u_6-u_3)+I(u_4-u_3),&
 su_4&=J(u_3-u_4),\\
 su_5&=\ell(u_4-u_5)+Lx-(N+L)H,& su_6&=OH,\qquad H=u_5-u_6,\\
 sx&=A(H-x)+B(u_4-u_1-x).
 \end{aligned}
\]
For $P=(s+A+B)(s+C+D)-BC$ eliminate the first and last rows:
\[
 x=K_x H+Z,\quad K_x=\frac{A(s+C+D)}P,\quad
 Z=\frac{B(s+D)}P u_4-\frac{BD}P u_2,\qquad
 u_1=\frac{C(s+A)}P u_4+\frac{D(s+A+B)}P u_2-\frac{CA}P H.
\]

## The filter

Define
\[
 \mathcal R=(s+N+O+L-LK_x)^{-1},\quad r=\mathcal R(m),\qquad
 W=u_5+(N+L-LK_x)u_6/O.
\]
The equations give
\[
 u_6=O\mathcal R W,\qquad u_5=(s+O)\mathcal R W,\qquad
 sW=\ell(u_4-u_5)+LZ .                                      \tag{1}
\]
The important point is that $\mathcal R$ is positive and
$1-(s+O)\mathcal R$ is also positive as a convolution. Indeed
$\mathcal R$ is the first diagonal entry of $(s\,\mathrm{Id}-M)^{-1}$ for
\[
 M=\begin{pmatrix}
 -N-O-L&L&0\\ A&-A-B&B\\0&C&-C-D
 \end{pmatrix}.
\]
Positive diagonal similarity makes M symmetric. Its eigenvalues are
at most $-O$, since
$M v\le -Ov$ for $v=(1,1,C/(C+D-O))^\top$ by the rate condition
(use the maximum row sum after scaling by v). Thus
$\mathcal R=\sum_i w_i/(s+\lambda_i)$ with $w_i\ge0$,
$\sum_i w_i=1$ and $\lambda_i\ge O$, by the spectral theorem.
The second convolution has numerators $w_i(\lambda_i-O)$.
In particular at a positive signed maximum of W, $u_5$ has
the same signed value at least $(m+O)r\|W\|$.

## Maximum argument

Put $q=FC/(m+D+F)$ and
$M_0=\max(\|u_2\|,\|u_3\|,\|u_4\|,\|u_6\|)$ with supremum norms.
The filter estimates of 158 with D replacing $D+F$ give
\[
 \|Z\|\le \frac{3B}{m+A+B}M_0 .
\]
Indeed the first kernel costs at most twice $B/(m+A+B)$ and
the second at most once. With $\rho=L/(N+O+m+L)$, use the
equilibrium bound of 158 and $K_x(m)\le A/(A+m)$ to get
\[
 Lr\|Z\|=\frac{\rho\|Z\|}{1-\rho K_x(m)}
 \le \frac{3q}{O+m}\frac{A+m}{A+B+m}M_0.                     \tag{2}
\]
At a signed absolute maximum of H, the identity
$(s+N+O+L+\ell)H=Lx+\ell(u_4-u_6)$ gives
$\|H\|\le\max(2M_0,Lr\|Z\|)=2M_0$. Thus if $M_0=0$
all deviations vanish. Otherwise divide the signals by $M_0$.

Rows three and four cannot attain absolute value one, by positive
dilution. Neither can row two. Indeed at its signed maximum of
one, the formula for $u_1$ gives
\[
 m\le F\left(\frac{4C}{m+C+D}+\frac{D(m+A+B)}{P(m)}-1\right)
   < \frac{4FC}{m+C+D}.
\]
Here the first kernel costs at most $2C/(m+C+D)$ by 158,
the last at most $C/(m+C+D)$ before multiplication by H,
and the middle kernel is positive with mass strictly below one.

Hence $\|u_6\|=1$ and $Or\|W\|\ge1$. At a signed maximum of
W the signed value of $u_5$ exceeds one. By (1) the binding
term points inward, so $m\|W\|\le L\|Z\|$. Multiplying by Or
and using (2) gives $m<3q$, impossible.
