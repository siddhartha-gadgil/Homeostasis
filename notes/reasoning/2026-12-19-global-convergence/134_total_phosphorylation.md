# A growth-dependent reserve and the range of total phosphorylation

Use [133](133_regulator_capture.md), with $m>0$. Fix the rates
except k and fix the totals. Write $u=y_*+h_*$ and
\[
 T=1/F+(1+B/(A+m))(D+F+m)/(CF).
\]

**Global convergence for every k.** A sufficient condition is
\[
 b\left[R-\frac{E(J+m)}{m[1+T(J+m)]}\right]\ge G.
\]
Indeed, suppressing stars, the balances give
\[
 Jc=Oh+mu,\quad Ft=(J+m)c+mp,\quad
 E=c+p+T Ft+Ah/(A+m).
\]
Hence $u+c\le (J+m)c/m$ and $E\ge[1+T(J+m)]c$. Substitute
in $r=R-u-c$ and use 133. The subtracted term is decreasing
in m since its reciprocal is $(m/(J+m)+mT)/E$ and $mT$
increases. This is a lower bound on free OmpR obtained from
limited phosphate supply even when binding of OmpR-P is weak.

**Exact output test.** For $E<u<R$ put
\[
 c_0=mu/J,\quad p_0=(I+J+m)c_0/[b(R-u-c_0)],\quad
 E_0(u)=c_0+p_0+T[(J+m)c_0+mp_0].
\]
There is exactly one positive k realizing u if $c_0<R-u$
and $E_0(u)<E$, and none otherwise. This part only requires
$CF\le BO$. If also $b(R-u-E)\ge G$ under the hypotheses on
first-order rates of 133, this output attracts every initial
mixture by $c<E$.

To prove the test, vary h from zero keeping u fixed. Set
\[
 c=(Oh+mu)/J,\quad p=(I+J+m)c/[b(R-u-c)],\quad
 t=((J+m)c+mp)/F,\quad z=(D+F+m)t/C,\quad a=(Bz-mh)/(A+m).
\]
Here $Bz>mh$ since $Ft\ge Oh$ and $CF\le BO$.
The sensor cost above increases strictly from $E_0(u)$ and
diverges as $r\downarrow0$ or exceeds E by $h=u$ if this
endpoint comes first, since the cost includes h. Thus precisely
under the stated test it equals E at a unique $0<h<u$ before
any pole. Set $k=(N+O+m)h/[a(u-h)]$. This restores the remaining
balance. Conversely any equilibrium must have this form.

The feasible outputs above E, if any, form an interval since
$E_0$ increases continuously to infinity at the pole. On it
$k(u)$ is continuous by strict increase of the cost in h and
injective by uniqueness of equilibrium for fixed k. It tends to
zero at the upper endpoint where $E_0=E$ and $h\to0$, so it is
strictly decreasing.

## Comparison with a phosphorylation assay

Use the last example in 133, now with $I=1/100$, $m=1/1000$
and k variable. Then $T>36.98$ and the lower bound on r is
greater than 9. Thus every k works for convergence here and
at every larger m. Direct substitution gives
$0.314<E_0(8.05)<0.315$ and $0.369<E_0(9.45)<0.370$.
Hence every total phosphorylated fraction from 23% to 27%
can occur at this positive growth rate by varying k alone.
These endpoints correspond to mean fractions reported for two
different treatments by [Barbieri, Wu and Stock](https://pmc.ncbi.nlm.nih.gov/articles/PMC3646996/).
This is a compatibility calculation. It does not infer that the
treatments change k or that the rates fit the cells.
