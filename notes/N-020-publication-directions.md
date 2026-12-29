# Research directions after the EnvZ–OmpR stability campaign

## Metadata

| Field | Value |
| --- | --- |
| ID | N-020 |
| Title | Research directions after the EnvZ–OmpR stability campaign |
| Kind | Research approach |
| Addresses | G-2, G-3, G-4, Q-3, Q-11 |
| Depends on | N-008, N-009, N-013, N-015, N-018 |
| Dependency requirement | Use the deterministic proofs only for their stated mechanisms. A stochastic comparison requires a separately justified growth and division process. |
| Produces | Publication priorities and criteria for pursuing generalizations |
| Difficulty | Research. A shared scalar balance, a dynamical certificate and a stochastic stationary law require different hypotheses. |
| Status | Exploratory |
| Implementation status | Two manuscripts and a [proof guide](papers/README.md) available. General classifications proposed here are open. |
| Implementation evidence | [Reference manuscript](envz-growth.tex), [stability proofs](reasoning/2026-12-19-global-convergence/lean) |
| Lean evidence | Growth.Boxes.compact_transition, DoseShape.lean, NetCubeGlobal.lean. These support examples only. |
| Audit evidence | Generalizations unaudited |
| Last updated | 2026-12-29, publication and research priorities |

## Publication sequence

1. [Mathematical biology](papers/envz-robustness.tex). Explain the dose optimum, threshold rounding, assay correction, loss identifiability and transfer of the mechanism. State when these are long-time predictions.
2. [Dynamical systems](papers/envz-stability.tex). Establish all-rate local stability and global results by contraction, oriented areas and singular limits. Preserve the distinction between growth and closed classes.
3. Reserve stability from observations for a case study alongside PlasmaLean in the proposed ITP 2027 and/or Annals of Formalized Mathematics submission. Compare how a symbolic reduction, a certificate generator and a checked mathematical proof interact. Record dependencies, resource costs and trusted axioms. Separate kinetic identifiability from stability for every compatible rate vector. The steady-profile theorem needs all eight concentrations up to scale. A measured phosphorylation percentage alone does not certify it.

## Research questions and decision criteria

* **Growth and robustness.** Starting from N-009, classify when a vanishing integrator coefficient gives a deficit of order m^(1/j). Derive transversality, positivity and uniform remainder hypotheses from the network. Test them on two-component circuits, futile cycles and antithetic feedback, including failures of the reduction. A common scalar equation alone does not establish a classification by topology.
* **Optimal enzyme abundance.** Determine which conservation and sequestration patterns give a unique maximizing dose. Look for a necessary condition or counterexample to the persistence of the paired-dose identity under additional binding steps.
* **Dynamics from static measurements.** Describe the fiber of kinetics compatible with a measured profile. Find computable error tolerances and minimal observable subsets. Compare one growing profile with paired profiles and finite time samples.
* **Global dynamics.** The unrestricted search is paused. Reopen it for a mechanism applicable across rate regimes or a credible recurrent counterexample. Explore an invariant-set argument using topology or a Lyapunov function on the recurrent set. The expanding plane in [470](reasoning/2026-12-19-global-convergence/470_area_obstruction.md) rules out a particular common-metric approach. Local stability leaves remote recurrent sets possible.
* **Low copy numbers.** First review prior work on extinction and open stochastic ACR networks. Specify synthesis, growth and partition at division. Use N-013 and N-015 to compare extinction in the closed model with stationary or lineage distributions. Test whether noise displaces the optimum and whether the weak-growth and large-volume limits commute.

For biological prioritization require joint, condition-matched evidence for any proposed experimental parameter range. An existential threshold or separate measurements in different strains are insufficient for a physiological claim.
