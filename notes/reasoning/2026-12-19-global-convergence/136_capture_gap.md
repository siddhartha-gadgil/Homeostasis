# Expansion with fixed capture in the middle interval

The gap in [135](135_nucleotide_weights.md) cannot be filled by
adding more directions to the ball while keeping the same tests.
This holds even with a fixed capture rate and bounded, arbitrarily
weak changes in the other transfer coefficient. We use an impulse
response sign test as in [external positivity](https://eprints.whiterose.ac.uk/209068/1/external___paper.pdf)
and a periodic product as in [switched systems](https://liberzon.csl.illinois.edu/research/survey.pdf).
Unlike [131](131_switch_floor.md), we never vary the coefficient
of the free phosphorylated sensor error.

**Proposition.** Use $N=O=C=F=1$, $A=2,B=10,D=5,J=1/2$,
$I=1/1000$ and any fixed $1/3\le g\le7/10$.
Let $T_L=M_L+gP$ in [129](129_nine_rays.md).
For every $0<L_1<L_0=1/15$ and $v>0$ the three generators
\[
                 T_{L_0},\qquad T_{L_0}+vQ,\qquad T_{L_1}
\]
admit a periodic switching with a real multiplier greater than
one. In particular they have no common nonexpanding norm.

## Impulse response

At $L_0$ the subsystem on $(a,z,t,h,c)$ has matrix
\[
 D=\begin{pmatrix}
 -2-L_0&10&0&2&0\\
 2&-11&5&0&1/2\\
 0&1&-6&0&0\\
 L_0&0&0&-2&0\\
 -g&-g&-g&-g&-g-I-J
 \end{pmatrix}.
\]
The Laplace transform from initial unit c to a is
$5(x+2)(x+6)/p(x)$ with $p(x)=\det(x\,\mathrm{Id}-D)$.

The [exact checker](computations/verify_capture_gap.py) uses
Sturm counts at the two endpoints of the g interval. At both,
p is positive on $[-2,\infty)$, and its signs at
$-13.5,-13.4,-5.6,-5.5,-2.1,-2$ are $-,+,+,-,-,+$.
These carry to every intermediate g by affinity.
The coefficient signs in descending order of $p(-2-x)$ are
$-,+,*,-,-,+$, also by affinity. Descartes' rule gives at most
three roots below $-2$, hence exactly the three isolated above.
The final conjugate pair has real part in $(-1,0)$ by the
coefficient $g+64703/3000$ of degree four and the intervals for
the other three roots. Neither pole cancels. The leading term
of the response is therefore a decaying sinusoid of nonzero
amplitude, so at some finite time t its sign is negative.

## A periodic product

Use the w coordinate of 129, where $Qe_w=e_c$ and
$T_{L_0}e_w=0$. The stable subsystem and conservation of W give
$\exp(sT_{L_0})\to e_wW$. Start at $e_w$ and apply the generator
$T_{L_0}+vQ$ for a short time $\epsilon$. The resulting vector is
$e_w+\epsilon v e_c+O(\epsilon^2)$ and still has W value one.
Flow under $T_{L_0}$ for the t above. Now a is negative for
sufficiently small positive $\epsilon$. Switch briefly to
$T_{L_1}$. Since $W'=\beta(L_1-L_0)a>0$ initially, the resulting
product B satisfies $WB e_w>1$. Thus
$\exp(sT_{L_0})B$ approaches a rank-one matrix with simple
eigenvalue $WB e_w>1$. The real eigenvalue persists for some
finite s, proving the assertion.

For each fixed product the strict expansion even survives small
positive dilution and small positive lower bounds on the Q and
H coefficients by continuity. It does not give an orbit of the
autonomous network. In particular L is tied to a single equilibrium.
Tests using a different norm for each L, or using the concentration
dynamics to constrain switching, avoid this obstruction.
