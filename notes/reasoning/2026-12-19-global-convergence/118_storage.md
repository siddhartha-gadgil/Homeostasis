# A stored transfer perturbation can defeat arbitrary switching

Consider the four-row limit from [116](116_overlap.md) before
rescaling time, now writing $S=-\delta c$, $d=I+J$, $K=N+O$.
At zero growth it reads
\[
 X'=-f(X-H)-JS,\quad U'=-OH-JS,\quad
 H'=l(X-H)+w(U-H)-KH,\quad S'=g(X-S)+v(U-S)-dS .
\]
The norm proofs of 116 and [117](117_transfer_faster.md)
allow arbitrary bounded nonnegative functions $l,w,g,v$.
That freedom really does need attention on the remaining side.

**Proposition.** If $J(d+O)>2d^2$, for any fixed positive f,K
there are smooth strictly positive periodic choices of the four
functions for which the area period map has spectral radius greater
than one. For instance take $J=1,I=1/10,O=2$. This proposition
concerns external schedules only.

First reset $H\gets X,S\gets U$. For time T retain $H=X$
but let $S'= -dS$. The induced two-row map on X,U is
\[
 \begin{pmatrix}
 1&-a(T)\\
 -OT&1-a(T)+O\int_0^T a(s)\,ds
 \end{pmatrix},\qquad a(s)=(J/d)(1-e^{-ds}).
\]
Thus its determinant tends to $1-J/d-OJ/d^2<-1$. Choose fixed
finite T giving determinant below minus one. The full four-row
period operator, ending with the reset instead of beginning with
it, maps into the reset subspace. Its exterior square on the area
line of that subspace therefore has this eigenvalue.

To approximate by ordinary systems, put $w=g=0,l=n$ throughout,
$v=0$ during the hold, and $v=n$ on a final interval of length
$n^{-1/2}$. In the hold the rows are uniformly bounded on fixed
time intervals by variation of constants for H and Gronwall on
X,U. The error $H-X$ solves a scalar equation with damping $n+K$
and bounded forcing $-KX-X'$, so its time integral in absolute
value tends to zero. This gives the stated limiting hold map even
from arbitrary initial H. On the short interval both H and S are
bounded in terms of the initial data and the running supremum
of X,U by averaging. Thus X,U vary by $O(n^{-1/2})$ for bounded
initial data and the two fast rows approach the stipulated values.
Matrix convergence and continuity of spectral radius prove the
strict inequality for large finite n. Smooth periodic approximation
in integral norm and a small positive offset preserve it.

## A restriction on the real gains

The example requires the coefficient writing U into S to fall
rapidly after the reset, while the coefficient writing X stays
small. In the chemistry $v=bp$, $g=br$ obey
\[
 v'=b(Ft+Ic)-(g+m)v,\qquad
 g'=b(Oh+Ic+mR)-(v+m)g .
\]
In particular $v(t)\ge v(s)\exp(-\int_s^t(g+m))$ for $s\le t$.
More quantitatively put $D(s,t)=\exp(-\int_s^t(d+m+g+v))$,
the retention factor of the transfer row. Then
\[
 v(s)D(s,t)\le v(t)e^{-d(t-s)}e^{-\int_s^t v},\qquad
 g(s)D(s,t)\le g(t)e^{-d(t-s)}e^{-\int_s^t g}.
\]
These inequalities survive limits with locally convergent gains.
For example the weight on U from all ages at least T is at most
$v(t)e^{-dT}/d$. At fixed rates, making v small after a large
pulse also erases its stored contribution. The corresponding
time constraint deserves to be retained in a proof using the
actual transfer row. No failure of the biochemical model follows
from the externally driven example.
