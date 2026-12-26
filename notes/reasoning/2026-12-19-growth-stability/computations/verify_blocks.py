"""Generate and kernel-check the removal blocks. Run from the repository root.

Use --jobs 1 on smaller hosts. Each worker runs Lean with one thread. Generated
sources, logs and compiled modules stay in .lake. Re-running resumes a partial
build with the same inputs. Only the final Lean theorem establishes coverage.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
from itertools import product
import os
from pathlib import Path
import re
import resource
import subprocess
import time

NS = "LeanTheory.CRN.Design.Growth.Jacobian"
ROOT = Path(__file__).resolve().parents[4]
NOTES = Path(__file__).resolve().parents[1]
TUPLES = sorted((x for x in product(range(6), repeat=4)
                 if x[0]+x[2]+max(x[1], x[3]) <= 5), key=lambda x: (sum(x), x))
assert len(TUPLES) == 196


def build_key():
    h = hashlib.sha256()
    for p in [Path("lean-toolchain"), Path("lake-manifest.json"),
              *sorted(Path("LeanTheory").rglob("*.lean"))]:
        h.update(str(p).encode())
        h.update(p.read_bytes())
    return h.hexdigest()[:20]


def name(t):
    return 'EnvZBlock' + ''.join(map(str, t))


def statement(t):
    return 'check' + ''.join(map(str, t))


def source(t):
    if sum(t) == 0:
        return (NOTES/'lean/Prefix.lean').read_text()
    if sum(t) == 1:
        v = 'LMNO'[t.index(1)]
        return (NOTES/f'lean/Linear{v}.lean').read_text()
    return f"""import LeanTheory.Design.EnvZGrowthSlice

namespace {NS}

theorem {statement(t)} (i j : Bool) : RemovalCheck i j {' '.join(map(str,t))} := by
  unfold RemovalCheck
  cases i <;> cases j <;> kernel_fact

#print axioms {statement(t)}
end {NS}
"""


def check(directory, env, module, content, resume=True):
    src = directory / (module + '.lean')
    out = src.with_suffix('.olean')
    log = src.with_suffix('.log')
    if (resume and src.exists() and src.read_text() == content and out.exists()
            and log.exists() and log.read_text().endswith('verified\n')):
        return 'cached'
    src.write_text(content)
    tmp = src.with_suffix('.pending.olean')
    start = time.monotonic()
    with log.open('w') as stream:
        proc = subprocess.run(['lean', '-j1', '-R', str(directory), '-o', str(tmp), str(src)],
                              env=env, stdout=stream, stderr=subprocess.STDOUT)
    text = log.read_text()
    reports = re.findall(r'depends on axioms: \[([^\]]+)\]',text)
    allowed = {'propext','Classical.choice','Quot.sound'}
    if (not reports or any(a.strip() not in allowed for r in reports for a in r.split(','))
            or proc.returncode or 'warning:' in text or 'error:' in text or
            'depends on axioms:' not in text or 'sorryAx' in text):
        raise RuntimeError(f'{module} exited {proc.returncode}, see {log}')
    tmp.replace(out)
    with log.open('a') as stream:
        stream.write('verified\n')
    return f'{time.monotonic()-start:.1f}s'


def split_source(t):
    """Separate declarations release the kernel cache after each endpoint."""
    symbol = statement(t)
    values = ' '.join(map(str,t))
    lines = ['import LeanTheory.Design.EnvZGrowthSlice', '', f'namespace {NS}', '']
    for i,j in product(['false','true'],repeat=2):
        lines.extend([f'private theorem {symbol}_{i}_{j} : RemovalCheck {i} {j} {values} := by',
                      '  unfold RemovalCheck', '  kernel_fact', ''])
    lines.extend([f'theorem {symbol} (i j : Bool) : RemovalCheck i j {values} := by',
                  '  cases i <;> cases j'])
    for i,j in product(['false','true'],repeat=2):
        lines.append(f'  · exact {symbol}_{i}_{j}')
    lines.extend(['',f'#print axioms {symbol}',f'end {NS}',''])
    return '\n'.join(lines)


def assembly():
    imports = 'import LeanTheory.Design.EnvZGrowthSlice\n'
    imports += ''.join(f'import {name(t)}\n' for t in TUPLES)
    decls = [f'namespace {NS}', 'open Set', '']
    decls.append("""
set_option maxHeartbeats 8000000 in
theorem all_blocks (t : ℕ → ℝ) (hp : ∀ n, n ≠ 13 → 0 < t n) (hm : 0 ≤ t 13) :
    cornerTests (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) := by
  apply corners_after_linear t hp hm corner_prefix_nine
    (fun i j => ⟨linearL_check i j, linearM_check i j, linearN_check i j, linearO_check i j⟩)
  intro i j l m n o h₂ h₅
  have hl : l ≤ 5 := by omega
  interval_cases l""")
    for l in range(6):
        decls.append(f'  · have hn : n ≤ {5-l} := by omega\n    interval_cases n')
        for n in range(6-l):
            limit = 5-l-n
            decls.append(f'    · have hm₁ : m ≤ {limit} := by omega\n      have ho : o ≤ {limit} := by omega')
            decls.append('      interval_cases m <;> interval_cases o' if limit else '      interval_cases m; interval_cases o')
            for m,o in product(range(limit+1), repeat=2):
                t = (l,m,n,o)
                proof = 'omega' if sum(t)<2 else f'exact {statement(t)} i j'
                decls.append('      · '+proof)
    decls.append((NOTES/'lean/Conclude.lean.in').read_text())
    return imports+'\n'+'\n'.join(decls)+'\n\nend '+NS+'\n'


def block(directory,env,t):
    content = source(t)
    if sum(t) >= 2:
        path = directory / (name(t)+'.lean')
        # Accept previously checked single-declaration versions with identical statements.
        if not (path.exists() and path.read_text()==content and
                path.with_suffix('.olean').exists() and path.with_suffix('.log').exists()
                and path.with_suffix('.log').read_text().endswith('verified\n')):
            content = split_source(t)
    return check(directory,env,name(t),content)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--max-gib', type=int, default=26,
                        help='virtual memory cap for each worker, zero for unlimited')
    args = parser.parse_args()
    os.chdir(ROOT)
    subprocess.run(['lake','build','LeanTheory.Design.EnvZGrowthSlice'],check=True)
    directory = ROOT/'.lake'/'growth-blocks'/build_key()
    directory.mkdir(exist_ok=True,parents=True)
    print(directory, flush=True)
    lean_path = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    env = dict(os.environ, LEAN_PATH=f'{directory}:{lean_path}')
    if args.max_gib:
        resource.setrlimit(resource.RLIMIT_AS, (args.max_gib << 30, resource.getrlimit(resource.RLIMIT_AS)[1]))
    failures = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        work = {pool.submit(block,directory,env,t): t for t in TUPLES}
        for k, task in enumerate(as_completed(work),1):
            try:
                result = task.result()
            except RuntimeError as err:
                failures.append(work[task])
                result = str(err)
            print(f'{k}/{len(TUPLES)} {name(work[task])} {result}',flush=True)
    if failures:
        raise SystemExit(f'Incomplete blocks {failures}')
    print('Combined proof',check(directory,env,'EnvZVerified',assembly(),resume=False),flush=True)
    print((directory/'EnvZVerified.log').read_text())


if __name__ == '__main__':
    main()
