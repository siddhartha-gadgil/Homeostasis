# Bounding the loss from free output by its rate of replenishment

Use the physical rates and notation of [161](161_flux_form.md).
A large output concentration need not vary rapidly. Only increases
of the output can hurt the sign of the diagonal filter term.
A temporal estimate inspired by the
[monotone multiplier approach](https://personalpages.manchester.ac.uk/staff/joaquin.carrasco/Carrasco16.pdf)
uses the mass that can become available during a single delay.
The weight here is another chemical concentration.

**Theorem.** In (1) of 161 replace $Y/8$ multiplying $e^2$ by
\[
 \min\{Y/8,\ (j_c Q_{aa}+h_b)/2\},\qquad
 j_c=J\min(E,R),\quad
 h_b=\min\{E,R,kY a_b/(N+O)\}.
\]
One can improve the second entry further to
\[
 \frac12 \left(j_c Q_{aa}+
 h_b N [( (m+N+O)\mathrm{Id}-M)^{-1}]_{aa}\right).
\]
Here $a_b=(j_c+mE)/(A\alpha)$, and Y may be any upper
bound on y on the invariant set, including [162](162_peak.md).
Use the same boundary convention as in 161. The gain is independent
of the free output peak once the bound on bound OmpR-P is specified.

## Proof

The comparison of 161 gives $h\le h_b$. For $v\ge0$ we have
\[
 y(t+v)-y(t)\le j_c v+
                 h(t)\frac N{N+O}(1-e^{-(N+O)v}).             \tag{1}
\]
Indeed integrate the linear h balance with input $kay$ and zero
dilution as an upper comparison. In the integrated y equation each
unit of this input costs one and returns at most $N/(N+O)$ by
the end of the interval. Discard that net loss and the dilution
loss from y to get (1).

As in 161, $V=s\mathcal Q_{aa}H$ is a convex mixture of
$V_\lambda=sH/(s+\lambda)$, for the spectral weights of $-M$
in the a coordinate. Write $\kappa(v)=\lambda e^{-(m+\lambda)v}$.
Since this kernel has mass at most one and $y\ge0$, twice the
product of H with its past value is bounded by the sum of squares,
giving by invariance
\[
 -2[yHV_\lambda]\le
 \int_0^\infty\kappa(v)[H(t)^2(y(t+v)-y(t))]\,dv .
\]
We dropped $-2(1-\int\kappa)[yH^2]$.
By (1) the right side is at most
\[
 \frac{\lambda}{m+\lambda}
 \left(\frac{j_c}{m+\lambda}+
 \frac{h_b N}{m+\lambda+N+O}\right)e^2 .
\]
Drop the leading fraction and average over the spectral weights.
This proves both replacements, using $N/(m+\lambda+N+O)\le1$.
The other terms in 161 are unchanged.

## A regime stated in equilibrium amounts

**Corollary.** Write lower case letters for closed positive equilibrium
amounts as in (3) of 161. Global convergence with the usual stationary
exception holds if
\[
 \begin{aligned}
 y&\ge10\big((1+\alpha)(a+h)+z+t+h^2/a\big),\\
 c&\ge4y,\qquad r\le c,\qquad
 p\ge5\left((a+z+t)^2/c+h^2/y\right).
 \end{aligned}
\]
The open kinetic choices here include arbitrary dissociation
rates of both protein complexes and arbitrary reverse ATP
exchange with the other rates adjusted to hold the flux and
amounts fixed. There is no upper bound on $h/a$. For $h/a\ge16$
the previous test cannot hold even if the exact free output
peak equals y, because the $H_1^2$ coefficient is already negative.
The new conditions concern substantial trapping of EnvZ and OmpR
in the transfer complex, and a free phosphorylated pool large
relative to the remaining nucleotide and removal states. They
do not identify a measured operating regime.

Indeed $j_c/(Jc)\le R/c\le5/2$, so the bound of 161 gives
$M_0\le5y/4$, $M_1\le1/4$, $Y\le5y/3$, $h_b\le25h/6$.
At zero dilution $Jc Q_{aa}=(1+\alpha)a$ by solving the three
linear equations. Thus the new diagonal loss in (3) is at most
\[
 \frac h{2a}\left(\frac52(1+\alpha)a+\frac{25}6 h\right)
 \le \frac5{24} y .
\]
The transfer square costs at most $(cD_1^2+yH_1^2)/8$ by weighted
Cauchy-Schwarz and the lower bound on p. Finally
$Y|D_1H_1|\le2yD_1^2+(25/72)yH_1^2$.
These losses leave both diagonal coefficients strictly positive.
For example $a=z=t=1$, $\alpha=1$, $h=16$, $y=3000$,
$c=r=12000$, $p=1$ satisfy all the conditions.
