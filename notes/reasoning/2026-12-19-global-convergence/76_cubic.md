# A cubic dissipation test for the two-stage return

Use the [large-sensor reduction](72_transfer_limits.md) and notation
of [73](73_return_phase.md). In time units with $A=B=C=D=F=O=1$,
**no limiting failure** is possible for
\[
                  12\le l\le32,\qquad 2\le\tau\le l/4 .
\]
There is no further restriction on $N>0$, $g\ge1$ or regulator
abundance. This includes the static sign reversal at $l=16$,
$\tau=3.99$ for all fluxes, removing the abundance restriction
of [75](75_return_sector.md) there.

In original units take any compact positive range for N. Then for
all sufficiently large $E/R$ there is convergence for arbitrary
$k,m$ (positive association, nonnegative dilution) if
\[
 12\le\frac{bE+I+J}{JbE}\le32,\qquad bE+I+J\le1/2 .
\]
Indeed any sequence of failures would have a subsequence as in
[74](74_output_graph.md) with limiting times in the displayed
region. Use the usual closed boundary classification at zero growth.
The argument gives no numerical threshold on $E/R$.

## A general test

For now allow all seven rates to be arbitrary positive. Write
$V=UY$, $Q=y_b(1-Y)$ and use the stable transfers of (7) in 72:
\[
 V-1=\mathcal F Q,\quad U-1=G Q,\qquad
 \mathcal F=\frac{(1+\eta s)P}{h_bP+W},\quad
 G=\frac{L_1-h_b s D_1P}{h_bP+W}.
\]
Here $s$ denotes differentiation, $G$ is proper, and $\mathcal F$
has a derivative term. Use invariant probability averages on the
hypothetical compact invariant set separated from equilibria.
The trajectories are smooth with bounded derivatives and positive
coordinates there. The product rule gives
\[
               [V'Y]=\tfrac12[U'Y^2].                         \tag{1}
\]
The left side is strictly positive. Indeed at $s=i\omega$ for
$\omega>0$, $\Im\mathcal F>0$ since
$\Re(P\overline W)=l$ and
$\omega\Im(P\overline W)=(\omega l)^2-\omega^2 l\tau+
(\omega^2l\tau)^2>0$. Thus $-s\mathcal F$ has positive real part
off DC and $V'=-y_b s\mathcal F Y$. If Y were constant on a complete
trajectory, the stable transfers back to S,H,U and the other states
would give an equilibrium. Here and below the frequency pairing
uses the spectral theorem for the unitary time shifts on invariant
$L^2$. A smooth observable with bounded time derivatives is in
the corresponding generator domains by dominated convergence.
Stable convolutions act by their Fourier multipliers, and spectral
support at zero alone implies constancy along almost every trajectory
by continuity.

Let $K(t)$ be minus the time derivative of the strictly proper
impulse response of G for $t>0$. For $J_1=sG$, integration by parts
gives
\[
 J_1Y=G(\infty)Y'+\int_0^\infty K(t)(Y-Y_{-t})\,dt .
\]
A sufficient condition excluding the invariant set is
\[
 \Re J_1(i\omega)\ \ge\
 \int_0^\infty K_-(t)(1-\cos\omega t)\,dt,\qquad
 K_-=\max(0,-K).                                               \tag{2}
\]
Indeed, for $x=Y,z=Y_{-t}$, stationarity gives
$[(x-z)x^2]=[D(z,x)]$ with
\[
 D(z,x)=(z^3-x^3)/3-x^2(z-x),\qquad
 (z^{3/2}-x^{3/2})^2\le3D(z,x)\le2(z^{3/2}-x^{3/2})^2 .
\]
The two gaps are $x^{3/2}(\sqrt z-\sqrt x)^2(2\sqrt z+\sqrt x)$ and
$z(\sqrt z-\sqrt x)^2(z+2\sqrt{zx}+3x)$, respectively.
The derivative term pairs to zero. Thus
\[
 3[(J_1Y)Y^2]\ge
 \int_0^\infty(K-K_-)(t)[(Y^{3/2}-Y_{-t}^{3/2})^2]\,dt\ge0.
\]
The last inequality integrates twice the difference in (2)
against the spectral measure of $Y^{3/2}$, using the same
integration by parts for the real part of $J_1$. This contradicts
(1) since $U'=-y_b J_1Y$. This argument tolerates a signed kernel.

## Exact certificate

Return to the six unit rates. Multiply G and K by g throughout
(2), which is homogeneous. Use $T,Z,\Delta$ of 73. In this
calculation only put $a=1/l,b=1/\tau$ and
\[
 B=(s+1)(s+b)+ab,\quad D=\Delta B/4,\quad
 n=(2abT-s(B-s-b)Z)/4,\qquad gG=n/D .
\]
Since $n/D=-1/2+1/s+O(s^{-2})$, the Laplace transform of $gK$
is $k/D$ with $k=D-s(n+D/2)$. We prove
\[
 gK(t)+c e^{-dt}\ge0,\qquad
 \Re(i\omega n/D)\ge\frac{c\omega^2}{d(d^2+\omega^2)}
 \quad(s=i\omega),\qquad d=3/10 .
\]
The right side is exactly the integral in (2) for the exponential
majorant. The [checker](computations/verify_cubic.py) uses rows
$(L,H,10000c)$ covering $L\le l\le H$. It checks the larger rectangle
$1/H\le a\le1/L$, $4/H\le b\le1/2$. Each parameter is replaced by
$(\mathrm{low}+\mathrm{high}\,x)/(1+x)$ with independent nonnegative
variables. Clear denominators by positive powers of their product u.
For the frequency sign take the real part of
$(sn(d^2-s^2)d+cs^2D)\overline D$ divided by $\omega^2$.
Each of the nine parameter coefficients is positive at zero and
has no positive roots in $\omega^2$ by exact root counting.

For the kernel sign start with
$R=k(s+d)+cD$, $A_0=D(s+d)$ monic of degree six. Repeat 32 times,
writing z for the leading coefficient of the degree-five R:
\[
 \frac{R}{A_0}=\frac{z}{s+4}+
 \frac{1}{s+4}\frac{(s+4)R-zA_0}{A_0}.
\]
Replace R by the new numerator on the right. The code tracks
$u^{i+1}R$ after i steps and checks z by coefficient signs. For
the final R, successive division by $s+p$ with p in the list
\[
                   .199,\ .300,\ .610,\ 1,\ 1.556,\ 3.250
\]
gives nonnegative remainders by the same check. Thus R is a
nonnegative combination of prefix products of these factors.
Each prefix divided by $A_0$ has a nonnegative impulse measure.
Indeed the rates of the three poles of $\Delta$ are bounded above
respectively by $.199,1.556,3.250$ by alternating signs. The two
rates for B are bounded by $.610,1$ since $B(-.610)<0$ even at
$a=1/12,b=1/2$ and $B(-1)>0$. Pair each numerator factor with
its corresponding denominator factor, using
$(s+p)/(s+r)=1+(p-r)/(s+r)$ for $p\ge r$. The unpaired inverse
factors also have positive kernels. Convolution and the recursion
prove the first sign. All coefficient arguments include rectangle
endpoints by continuity.
