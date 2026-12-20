# Two area estimates using catalytic turnover

Use the [physical rate notation](04_execution_trace.md). The global
conclusions and the closed boundary exception are as in 04.

## An all-abundance dilution bound using just J and O

For arbitrary positive rates and totals there is convergence whenever
\[
                           2m\ge J+O.
\]
This complements the [diameter bounds](40_diameter.md), which can
be preferable when J is large. Here the nucleotide kinetics, including
the phosphorylation step, do not enter the test.

Use the exact [row representation](63_copy.md). Adjoin the zero
row as a permanent seventh point. On the exterior square use the
maximum of
\[
 |\det(a,b)|,\qquad \tfrac12|\det(a-c,b-c)|
\]
over all triples of rows. Each expression inside absolute values
is linear in the pair determinants, so this defines a norm even
on general area vectors. Copies, including F, do not increase it.

Both J and O subtract a selected row d from a subset containing
that row. The operator norm is at most two. Indeed if the initial
norm is one, a pair with both rows translated gives an old triangle,
of modulus at most two, and a pair with one translated gives a sum
of two determinants of modulus at most one. A triangle with some but
not all points translated changes by a signed determinant of d
against the difference of the two points with matching translation.
That change is at most two. This proves the bound.

Restore the scalar dilution factor $e^{-2mt}$. Over each unit interval
the expected bound from the two clocks is at most
$e^{-2m}\mathbb E[2^{n_J+n_O}]=e^{J+O-2m}\le1$.
There is a strict gap for each fixed system. For example prescribe
only clocks N,A,C,F,I in that order, which set h,y,z,x,s to zero
and kill all areas. The probability is uniformly positive over all
starting times since all actual rates are bounded on the fixed class.
The norm of the expected area operator therefore contracts by a
fixed factor below one. As in [36](36_transverse.md) this excludes
failure of convergence.

## Large enzyme abundance or strong transfer association

Put F,J,O in compact positive ranges. Assume either N has a positive
lower bound or the isolated ATP fraction
\[
             \pi=\frac{AC}{A(C+D)+BD}
\]
has a positive lower bound. Then there is a common finite threshold
such that global convergence holds when
\[
                  \min\{BD/(C+D),D,I+\pi bE\}
\]
exceeds it. The remaining parameters, including k, R and m, are
unrestricted within their physical domains. In particular I can be
arbitrarily close to zero. The argument uses the actual free
concentrations and does not apply to arbitrary switching of all
four binding derivatives.

### A uniform time-window bound

By the first theorem take m bounded. Along any sequence in which
the indicated minimum tends to infinity we claim for every fixed
window length $T>0$ that
\[
       \inf_{\rm windows}\int_0^T (I+b(p+r))\,dt\longrightarrow\infty.
                                                               \tag{1}
\]
The infimum is over translated windows of trajectories in the
fixed class. Here p,r are actual free reactants. If this fails,
translate the offending windows to start at zero. I is bounded,
$\pi bE\to\infty$, and the integrals of $bp,br$ are bounded.
In fact both scaled amounts are uniformly bounded on $[0,T/2]$.
Indeed $p'\ge-(br+m)p$ and $r'\ge-(bp+m)r$. Any large value
would persist up to a fixed positive factor throughout the next
half window, contradicting the integral bound.

Write $L=T/2$. Integrating the two exact equations
\[
 p'=Ft+Ic-bpr-mp,\qquad
 r'=Oh+Ic-bpr+m(R-r)
\]
on $[0,L]$ gives $\int (t+h)=O(1/b)$, since $R-r\ge0$.
Here t inside concentration sums is ATP-bound enzyme. The complex
satisfies $c'\le K/b-Jc$, so $c(s)\le E e^{-Js}+K/(bJ)$.
Since $bE\to\infty$ and J is bounded below, on $[L/2,L]$
we have $E-p-c\ge\epsilon E$ with a fixed $\epsilon>0$ for all
late windows.

The reverse bound uses two nested time cutoffs. Choose smooth
nonnegative functions $\phi,\psi$ supported inside $(0,L)$, with
$\phi$ nonzero and supported in $(L/2,L)$ and $\psi=1$ throughout
the support of $\phi$. Integrate
\[
 t'=Cz-(D+F+m)t,\qquad
 (z+t)'=Aa-Bz-Ft-m(z+t)+Jc+mE
\]
against $\psi,\phi$ respectively. Integration by parts gives, with
constants depending on the window but uniform along the sequence,
\[
 C\int\psi z\le K D\int t,\qquad
 A\int\phi a\le K B\int\psi z+K\int t .
\]
Here B,D eventually exceed one. Therefore
\[
 \int\phi(a+z+t+h)
 \le\frac Kb\left(1+\frac DC+\frac{BD}{AC}+\frac1A\right)
 \le \frac{K'}{b\pi}.
\]
For the last step use $BD/C\ge1$ and the formula for $\pi$.
But $a+z+t+h=E-p-c$, so the lower bound on the support of $\phi$
contradicts $\pi bE\to\infty$. This proves (1).

### Inserting the bound into the copying proof

Use the proof of [63](63_copy.md) with the same three slow clocks.
The row denoted s there is rewritten at copy rate $d=I+b(p+r)$.
On an interval of length t with no slow events its probability of
retaining its initial value is $\exp(-\int d)$. By (1), for every
fixed $\delta>0$ this tends to zero uniformly for $t\ge\delta$.
Its integral over possible interval lengths in any fixed bounded
range also tends to zero, uniformly with either endpoint fixed,
by splitting at $\delta$ and then sending $\delta$ to zero.

For clarity these are all uses of a fast I in 63:

* The Dp death bound for the no-slow-event interval, in either
  version, requires forgetting the initial s by a fixed time.
* The Dp classification at the first slow event or the endpoint T,
  and the comparison with discarding rows at consecutive slow events,
  use the integrated estimate and the fixed-time endpoint estimate.
  The exceptional probabilities are now $o(1)$, which suffices.
* After a warning the extra delay is at least a fixed $\delta$.
  The s error tends to zero by (1), after the delay has been chosen.
  The bound on waiting-state mass in colour g for s uses the slow
  J clock, still bounded below.

All other fast estimates use only $BD/(C+D)$ and D. In particular
the arguments with two backward paths concern h,y,z alone.
The resulting integral bounds and exponential area decay thus hold
for every late system. The proof is uniform over starting times
on each trajectory, which suffices for the transverse contradiction.
This rules out a sequence of failures and proves the theorem.
