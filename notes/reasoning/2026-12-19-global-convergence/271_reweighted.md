# Reweighting removal at two percent occupancy

Keep the positivity, abundance and equilibrium output assumptions
of [270](270_one_percent.md). Global asymptotic stability, including
uniform attraction on compact sets, holds for

    50h≤a,   with sufficient kinetic condition 15kR≤Q=N+O+m.

Here h/a is relative to uncomplexed ADP-bound EnvZ. Both comparisons
are hypotheses for experimental testing. Neither implies weak removal
flux when catalytic exit is rapid.

## Exact identity

Replace β=O/Q in the residual W by b=O/(Q+ky) using equilibrium
free output y. Write X=a+h here and Δ for displacement. Then

    W_b=P−bh+(1−θ)U+θjc+lt,
    W_b'=−wΔX+θjb₀ p(x)Δr−mΔ(U+P)−bk[a(x)Δy+yΔX],
    wG=m(U+P)+bk(a+h)y,

where b₀ is the donor association rate. Indeed W_b=W+(β−b)h
and b(Q+ky)=O. The removal term has no separate complex deviation.
These identities hold at arbitrary positive rates and growth.

## Estimates

Use 270's reductions and write X₀ for the peak absolute ΔX, D₀=EB.
Now kR≤0.085Q by y≥0.236R. Use X₀≤D₀, the stock gap of 266
and X₀−H≤5.1aB as in 269 (G≥0.8E if E≥5.1a). Thus

    H≤0.15D₀,    nH≤0.115naB+D₀,    H≤0.5aB.

At a peak u of |ΔW_b| with sign ε assume B>0. The residual correction
costs at most 2.9D₀. Hence εΔW_b≥(r−5.9E)B, εΔP≥(r−8.8E)B,
εΔy≥1.38yB. In 270's gap use L=W_b+(1−s)Z+(b−δ)h.
Since 0<b≤1 and r≥22.9E+0.30δE, the gap is at least
(11.1+2θ)D₀≥2K+1.6D₀. Also the signed input estimate of 266
improves to 0.52 via 11.5E+0.30δE≤0.52r.

For d=−εΔX(u), J₀=w+n(A+m), the same calculation gives

    J₀E(nd+1.6D₀) ≤ n[EnAH+0.52w·1.44G·D₀].

Use EnA≤1.03J₀G, wE≤J₀(a+h) and the nH estimate to obtain
Ed≤0.89aGB. Set c=0.89a/E. Then d≤cGB and
d+c(a+h)B≤0.89aB. For ε=1, a(u)≥0.67a. Indeed for B≤0.1 use
d≤0.09a and H≤0.05a. Otherwise the signed gap implies
nX(u)≥0.83na+D₀. Subtract nh(u)≤nh+0.115naB+D₀ with B≤1.2.

If a(u)≥0.67a then 1.38·0.67>0.89 gives

    ε[a(u)Δy+yΔX] ≥ c(a+h)yB.

Otherwise ε=−1 and the left side is at least a εΔy−yH since
εΔa≥0 and y(u)≥0. For c≤0.8 use H≤0.5aB. For c≥0.8 use
0.8E≤a and H≤0.15EB. Either way H+c(a+h)B≤1.38aB.
Now εΔ(U+P)>c(U+P)B and εΔr≤0, contradicting stationarity of W_b.
Recovery for B=0 is unchanged.

## Example and Lean

At E=m=1 and R=35 take (a,z,t,p,r,c,y,h)=(.5,.092,.1,.1,25.35,.2,9.442,.008).
Then h/a=.016 and the example rates satisfy the kinetic test, n=20,
A=1 and Oh=10.41 compared with m(U+P)=9.75.

See [EnvZDrivenReweighted.lean](../../../LeanTheory/Design/EnvZDrivenReweighted.lean)
for removal_row, tilted_gap, tilted_input, tilted_stock, tilted_output,
double_removal, two_percent_global, two_percent_test and two_percent_example.
