# A test of feedback through total phosphorylated OmpR

At zero growth, use the [flux scaling](15_four_stage.md) with uppercase
ratios and lowercase equilibrium concentrations. Prescribe the signal
$u=y(Y-1)+h(H-1)$ externally. Keep the five equations for $A,Z,T,C,H$,
recover P by enzyme conservation and impose
$r(R-1)=-u-c(C-1)$ and $y(Y-1)=u-h(H-1)$. The autonomous feedback
equation would be $u'=C-H$.

For fixed zero input, the enzyme linearization in amount coordinates
is a conservative irreducible Markov generator. Indeed the two
associations contribute additional reverse rates from c to p and h
to a because free ligand decreases with bound ligand. The generator
is Hurwitz on the zero-sum subspace. Thus small sinusoidal inputs
give nearby positive periodic solutions by the implicit function
theorem for the time-period map.

Take $(a,z,t,p,r,c,y,h,q,d,i,n)=(.1,.1,10,.1,.1,.1,10,.1,10,.1,.1,.1)$.
The [exact transfer calculation](computations/verify_port.py) for
$G:u\mapsto H-C$ gives
$G(0)=214/2141$, $\Re G(\mathrm i)<-G(0)$ and
$G(s)=111.1/s+O(s^{-2})$. In particular the impulse response must
change sign, since a nonnegative kernel would give
$|G(\mathrm i)|\le G(0)$. This excludes the scalar monotone response
needed for a direct application of
[Sontag's feedback approach](https://arxiv.org/pdf/math/0503311).

For every fixed $b\ge0$ the proposed mean inequality
$[(u+b u')(H-C)]\ge0$ fails for a small periodic input. Its quadratic
coefficient for amplitude one in the linearization, apart from the
factor one half, is $\Re G(\mathrm i\omega)+b\omega\Im G(\mathrm i\omega)$.
For b zero take frequency one, and for b positive take sufficiently
large frequency. Closing the loop gives $-b[(u')^2]$ for this mean.
The forced trajectories give no example of autonomous recurrence.

## A wider obstruction

Allow a multiplier M acting on u, with real and imaginary parts
nonnegative on positive frequencies. This includes nonnegative
combinations of a constant, a derivative, and filters
$1-1/(1+s\tau)$ for $\tau>0$. At closure the mean of
$(Mu)(H-C)$ is nonpositive by the imaginary-part condition.
For forced signals a nonnegative mean would require
$\Re(M\overline G)\ge0$ on all frequencies.

Take $(a,z,t,p,r,c,y,h,q,d,i,n)=(.01,.1,1,.1,1000,.0001,10,10000,1,.001,1000,.1)$.
The second exact check gives $\Re G(2\mathrm i)<-.002$ and
$\Im G(2\mathrm i)<-.014$. Thus every such multiplier nonzero
at frequency two fails. By continuity the same holds in a neighbourhood,
excluding all nonzero rational multipliers in this quadrant.
