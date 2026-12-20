# Why a common area norm for arbitrary schedules can fail at slow release

Use the equal six rates of [108](108_rapid_area.md) and zero growth.
In the variational equation replace the four binding derivatives by
independent nonnegative time functions. Write $K=I+J$ and $q=J/K$.
If
\[
                        q(14/9+2/(3K))>2,
\]
there are positive periodic schedules with exponentially growing area.
For example take $J=1,I=1/100$. This holds for every fixed $N>0$.
This is an obstruction to the method only. The reset and long wait
below are externally imposed. No autonomous counterexample follows.

The calculation uses a neutral Jordan block as in the
[resonance literature](https://liberzon.csl.illinois.edu/teaching/resonance-marginal-stability-switched-systems.pdf).
All letters below are tangent coordinates. Keep the coefficient of a
in the h equation arbitrarily large, forcing $a=0$, and set the other
three coefficients to zero except for a brief pulse of the coefficient
of free r in the c equation, which resets $c\gets W$ at unchanged
$W=r+c$ and $P=p+c$. In the wait the rows reduce to
\[
 z'=t+Jc-2z,\quad t'=z-2t,\quad c'=-Kc,\quad
 h'=z,\quad W'=h-Jc,\qquad P=-z-t-h .
\]
The neutral plane has $z=t=c=0$ and coordinates $(h,W)=(u,v)$.
Its area is unchanged under the wait. The other three eigenvalues
are $-1,-3,-K$, so the exterior square of the wait converges to
a rank-one projection even though W has a linear drift.

Starting on that plane and pulsing gives $c(0)=v$. The Laplace
transform of z is
\[
              \frac{Jv(s+2)}{(s+K)(s+1)(s+3)} .
\]
Its integral is $2qv/3$ and its first moment is
$qv(5/9+2/(3K))$. Hence at the end of a long wait of duration T,
after subtracting T times the final h from W, the limiting map is
\[
          (u,v)\mapsto
          (u+2qv/3,\ v[1-q(14/9+2/(3K))]).
\]
The shear does not change the determinant. Thus the limit of the
area return map has one nonzero eigenvalue, the displayed coefficient
of v, of modulus greater than one.

For clarity the limits are realizable in operator norm. First choose
the waiting time finite and large. In coordinates $a+h,z,t,W,c,h$ the
fast h equation is $h'=G(a+h)-(G+N+1)h$ where the parenthesis denotes
the combined coordinate. All other rows have bounded coefficients
independent of G during the wait. Exponential averaging and Gronwall
give the stated projection and evolution at fixed positive time as
$G\to\infty$. For fixed G take the pulse height H and length
$1/\sqrt H$. Only $c'=H(W-c)-Kc$ has a large coefficient, giving the
specified reset by the same argument. Continuity of spectral radius
preserves strict growth at finite choices and then for smooth strictly
positive approximations. A sufficiently small positive dilution also
preserves it.

The problematic pulse would require high free phosphorylated sensor
followed by negligible binding derivatives throughout the wait. A
way to constrain such changes is $p'\ge-(br+m)p$ in the original
concentrations. A large drop of $bp$ requires integrated $br+m$,
which also acts on the transfer perturbation.
