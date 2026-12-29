"""Replay the standalone proof modules cited in these manuscripts, then audit axioms.

Use after lake build LeanTheory and verify_blocks.py. By default compile the
global proofs from source in a fresh directory. --audit-existing uses an
already populated LEAN_PATH, for a quick check of compiled proofs only.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = ROOT / "notes/reasoning/2026-12-19-global-convergence/lean"


def modules():
    """Read explicit links and compute a dependency-first order of local imports."""
    cited = set()
    for source in HERE.glob("envz-*.tex"):
        cited.update(re.findall(r"\\gc\{lean/(\w+)\.lean", source.read_text()))
    if not {"AreaCenter", "AssayPrediction", "NetSlowCoreThinUniform"} <= cited:
        raise ValueError("Missing principal proof links")
    ordered = {}

    def visit(name):
        if name in ordered:
            return
        path = PROOFS / (name + ".lean")
        for dep in re.findall(r"^(?:public )?import\s+([\w.]+)", path.read_text(), re.M):
            if (PROOFS / (dep + ".lean")).exists():
                visit(dep)
        ordered[name] = path

    for name in sorted(cited):
        visit(name)
    print(f"{len(cited)} cited standalone modules, {len(ordered)} including dependencies",
          flush=True)
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=Path, help="Directory containing EnvZVerified.olean")
    parser.add_argument("--audit-existing", action="store_true")
    args = parser.parse_args()
    blocks = args.blocks.resolve()
    if not (blocks / "EnvZVerified.olean").is_file():
        parser.error("Assembled Hurwitz certificate missing")
    ordered = modules()
    with tempfile.TemporaryDirectory() as tmp:
        lake = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=ROOT, text=True).strip()
        paths = [tmp, str(blocks), lake]
        if args.audit_existing:
            paths.append(os.environ["LEAN_PATH"])
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        if not args.audit_existing:
            for i, (name, path) in enumerate(ordered.items(), 1):
                print(f"[{i}/{len(ordered)}] {name}", flush=True)
                subprocess.run(["lean", "-j2", "-R", PROOFS, "-o",
                                Path(tmp) / (name + ".olean"), path],
                               cwd=ROOT, env=env, check=True)
        audit = Path(tmp) / "PaperAudit.lean"
        imports = "".join(f"import {name}\n" for name in ordered)
        audit.write_text(imports + (HERE / "Axioms.lean.in").read_text())
        subprocess.run(["lean", "-j2", "-DwarningAsError=true", audit],
                       cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
