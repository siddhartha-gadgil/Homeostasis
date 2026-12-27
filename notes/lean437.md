# Lean 4.37.0 compatibility and benchmarks

The upgrade pairs Lean and Tau Ceti v4.37.0 with the Mathlib revision
from Tau Ceti. As of 27 December 2026 this was the newest matched stable
pair. Lean 4.37.1 had no corresponding Tau Ceti tag.

The theory server passed `lake build --try-cache --wfail theory_loop`.
The library passed `lake build --try-cache --wfail LeanTheory` and
`lake env lean scripts/check_axioms.lean` (14,368 declarations).
The standalone proofs in [the convergence directory](reasoning/2026-12-19-global-convergence/lean/)
also have independent checks. Run these from that directory after the library build.

- `bash check_box.sh --both` checks both earlier rate families.
- `bash check_nine.sh --success` checks the nine-ray and slow-dissociation proofs.
- `bash check_observable.sh` checks the connected limit set and scalar observations.
- `bash check_chemical.sh` checks the association bounds, strict ordering, continuous inverse and exact phosphorylation ceiling.
- `bash check_chemical.sh --affine` also regenerates the convex hull certificates and checks the transfer and dissociation theorems, including [the abundance-independent exit test](reasoning/2026-12-19-global-convergence/lean/TransferReturn.lean).

The [observable theorem](reasoning/2026-12-19-global-convergence/lean/Observable.lean)
uses Tau Ceti's compact lifting result to link accumulation values of a
continuous observable to full-state limit points. If a nonnegative solution
fails to converge, some species must repeatedly attain every interior value
in an interval of positive length. This argument does not single out free OmpR-P.

## Polynomial checks

Three identical generated sources from the removal-block verification ran
sequentially on each toolchain using single-threaded Lean. Times are wall
seconds and peak resident memory is in GiB. Other jobs shared the host.

| Block | 4.36 time | 4.37 time | 4.36 memory | 4.37 memory |
|---|---:|---:|---:|---:|
| 0005 | 37.02 | 47.20 | 6.25 | 6.04 |
| 0140 | 63.72 | 75.49 | 7.23 | 6.92 |
| 0032 | 81.61 | 86.85 | 7.83 | 7.49 |

All six checks passed. A repeat of 0005 took 47.80 and 56.95 seconds
respectively. This small sample gives no evidence of faster kernel checks.
The expected benefit is access to additional theorems.

The [block verifier](reasoning/2026-12-19-growth-stability/computations/verify_blocks.py)
keys its cache on toolchain, manifest and library sources. The [4.36 verification](reasoning/2026-12-19-growth-stability/09_blocks.md)
passed all 196 blocks and the assembled theorem before the local checkout
changed. The 4.37 replay uses an independent cache.
