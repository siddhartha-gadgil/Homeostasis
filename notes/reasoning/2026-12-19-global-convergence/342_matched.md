# 342. Two dissociation rates invisible to the equilibrium

Use positive growth, rates and supplies. In the notation of
[341](341_retries.md), choose arbitrary positive replacement
dissociation rates I',N'. Change only the two binding reactions,

    t=(I'+J+m)/(I+J+m),     v=(N'+O+m)/(N+O+m),
    (b,I,k,N) ↦ (tb,I',vk,N').

**Theorem.** Every positive equilibrium at this growth rate is
preserved. Whenever the full three-vertex test of 312 holds, the
same equilibrium is globally asymptotically stable with compact
uniform attraction from all nonnegative starts for every such pair.

**Proof.** The transfer and removal equations at equilibrium
bpr=(I+J+m)c and kay=(N+O+m)h are multiplied by t and v respectively.
All other balances are unchanged after elimination of these fluxes.
The prices λ=J/(bp*) and ν=O/(ka*) become λ/t and ν/v.
The only combinations involving the changed rates and prices in
the triangle form are

    λb,  λ(I+J+m),  νk,  ν(N+O+m).

Each is unchanged. The same three inequalities therefore suffice.
See [matched_steady and matched_vertex](lean/NetMatched.lean)
and [matched_global](lean/NetMatchedGlobal.lean).

In particular [Shared.all_exits](lean/NetMatchedGlobal.lean) applies
to the constructed example of 312 at m=1, E=3.49, R=500, with
26.04 percent pooled phosphorylation and h=20a. At this growth
rate even exact steady concentrations at many totals cannot
distinguish the two dissociation rates when association rates
are also unknown. This stability certificate handles the whole
ambiguity. It gives no common time of relaxation.

**Donor variant.** Arbitrary retuning of the removal pair alone
preserves the two-point donor test of 341. Its reserve is independent
of removal kinetics and the two products involving ν are unchanged.
For transfer the donor form need not be invariant. Combine this
removal result with the endpoint interpolation of 341 for t≥1.
The example at E=6.2, R=21.1 thus admits two independent parameters,
t≥1 and N'>0. See [removal_donor](lean/NetMatchedDonor.lean),
[matched_ray and two_parameters](lean/NetMatchedRay.lean).
