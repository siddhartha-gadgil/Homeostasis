# EnvZ–OmpR manuscripts

| Manuscript | Sources | Main results |
| --- | --- | --- |
| [Growth dilution, robustness and optimal sensor abundance in the EnvZ–OmpR system](envz-robustness.pdf) | [LaTeX](envz-robustness.tex) | Titration, threshold crossover, assay correction, loss identification, comparison mechanisms and global recovery near the threshold |
| [Local and global stability of the EnvZ–OmpR reaction network](envz-stability.pdf) | [LaTeX](envz-stability.tex) | Unconditional local stability, polyhedral contraction, seven equal rates, the basin argument, slow transfer and slow supply |

Both papers address the same eight-species model. The shared setup and equilibrium facts are included in each so that either can be read independently. The [reference manuscript](../envz-growth.tex) remains a separate record. The unrestricted global problem is open. The [research note](../N-020-publication-directions.md) reserves the observational case study for the joint formalization paper.

See the [stability referee responses](stability-formalization.md) for direct theorem links and verification scope.

## Proof guide

Links in the text point to fixed revisions. Rates and species are indexed from zero in Lean. In the standalone files the regulator total is often called R and the transfer dissociation rate I. The papers generally call them I and U. The crossover variable in the Lean statements is the positive square root of dilution.

| Claim | Entry points |
| --- | --- |
| Equilibrium and strict dose shape | [Unique equilibrium](../../LeanTheory/Design/EnvZOptimum.lean#L300), [paired doses and strict monotonicity](../reasoning/2026-12-19-global-convergence/lean/DoseShape.lean#L99) |
| Uniform crossover and measured pools | [Compact transition](../../LeanTheory/Design/EnvZBoxes.lean#L207), [assay coefficients and uniform errors](../../LeanTheory/Design/EnvZAssayScaling.lean), [limits of solutions](../reasoning/2026-12-19-global-convergence/lean/AssayPrediction.lean#L30) |
| Identification and other mechanisms | [Loss routes](../../LeanTheory/Design/EnvZLoss.lean), [ATP-dependent EnvZ](../../LeanTheory/Design/ATPGrowth.lean), [IDH](../../LeanTheory/Design/IDHGrowth.lean), [higher powers](../../LeanTheory/Design/ACRPowers.lean) |
| Boundary, decay and crossover dynamics | [Boundary limits](../reasoning/2026-12-19-global-convergence/lean/BoundaryLimits.lean), [output tails](../../LeanTheory/Design/EnvZOutputTail.lean), [critical band](../../LeanTheory/Design/EnvZCriticalGlobal.lean#L297), [moving band](../reasoning/2026-12-19-global-convergence/lean/NetSlowCoreBoundaryBand.lean#L35) |
| Local stability | [Certificate driver](../reasoning/2026-12-19-growth-stability/computations/verify_blocks.py), [assembled theorem template](../reasoning/2026-12-19-growth-stability/lean/Conclude.lean.in) |
| Independent kinetic inequalities | [Nine.rate_order](../reasoning/2026-12-19-global-convergence/lean/NineOrder.lean#L49) |
| Seven equal rates | [Area.center_global](../reasoning/2026-12-19-global-convergence/lean/AreaCenter.lean#L25), [combined exit](../reasoning/2026-12-19-global-convergence/lean/FaceGlobal.lean#L27), [area contraction](../reasoning/2026-12-19-global-convergence/lean/AreaSystem.lean#L39), [basin](../reasoning/2026-12-19-global-convergence/lean/AreaBasin.lean#L37) |
| Slow effective transfer | [Uniform cutoff](../reasoning/2026-12-19-global-convergence/lean/NetSlowCoreThinUniform.lean#L49), [Jordan flux](../reasoning/2026-12-19-global-convergence/lean/NetSlowCoreGreen.lean), [excursions](../reasoning/2026-12-19-global-convergence/lean/NetSlowCoreEnergy.lean) |
| Slow effective supply | [Relative cutoffs](../reasoning/2026-12-19-global-convergence/lean/NetSlowCoreBoundaryWindowLowInputPairSupply.lean#L53) |

## Local reproduction

Run from the repository root. The documents use pdfLaTeX, Latin Modern and standard TeX Live packages including PGFPlots. The bibliographies are embedded.

~~~sh
mkdir -p .lake/papers
for name in envz-robustness envz-stability; do
  for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=.lake/papers "notes/papers/$name.tex" || exit 1
  done
done
~~~

Use the pinned Lean 4.37.0, Mathlib and TauCeti dependencies. Obtain the dependency caches as for the main project. The standalone proofs import additional TauCeti modules including the Jordan and variational results. The following commands are for a local machine with sufficient memory. The block computation can take hours and tens of GiB per worker.

~~~sh
lake build LeanTheory
lake build --try-cache TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
lake env lean scripts/check_axioms.lean
python3 notes/reasoning/2026-12-19-growth-stability/computations/verify_blocks.py --jobs 1
~~~

Pass the directory printed by the block driver as the argument to the following command, replacing BLOCK_DIRECTORY. The driver keys the directory by source contents. The assembly imports all 196 blocks, including the five early cases. The standalone replay is also substantial.

~~~sh
python3 notes/papers/check_proofs.py BLOCK_DIRECTORY
~~~

The [replay driver](check_proofs.py) discovers standalone Lean modules linked in the manuscripts, orders their imports and compiles them into a temporary directory. The [audit](Axioms.lean.in) checks the axioms of imported project theorems and prints named results. With an existing compiled module search path, passing --audit-existing uses LEAN_PATH and skips standalone recompilation. This mode cannot establish that an arbitrary cache matches a source checkout.

## Verification record for the December 2026 manuscripts

The library build and script audited 14,379 library declarations. The paper audit imported 205 directly cited standalone modules and their dependencies, checking 32,781 theorem declarations across 1,890 modules, including the library and generated certificates. The counts overlap. Only propext, Classical.choice and Quot.sound were permitted.

For this edition we compiled the new proofs, recompiled selected main results and reassembled EnvZVerified against the existing 196 Lean 4.37 blocks. The broader import audit used existing compiled dependencies. A fresh replay of every block and standalone dependency was not performed for this edition. The formal statements concern the mathematical models. Biological interpretations, reported measurements and the correspondence between the prose and Lean require human review.
