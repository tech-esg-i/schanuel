"""Local diagnostics only. MathDB supplies the actual problem and judges the submission."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from source import lean_code

ROOT = Path(__file__).resolve().parent.parent
PROBLEM = 'FtpEvalBench.NSchanuel_schanuel_conjecture'
STATEMENT = 'OAI.NumberTheory.Transcendence.Schanuel.Statement'
BOUND = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore'
TARGET = ROOT / 'tools/mathdb-target.lean.txt'
TARGET_HASH = 'dbdd6705b1f6ea3dbc12c02115d2747f117e48f0b8899933dce0c9e9f36ea1ba'
# A source screen, not an emulation of the service's elaborator or policy.
PROHIBITED = re.compile(
    r'\b(?:sorry|admit|sorryAx|axiom|opaque|run_cmd|run_tac|run_elab|'
    r'unsafe|native_decide|implemented_by|initialize|builtin_initialize|'
    r'partial\s+def|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|'
    r'meta|register_option|register_builtin_option|builtin_command_elab|'
    r'command_elab|term_elab|tactic_elab)\b|#eval\b')
IMPORT = re.compile(r'(?m)^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)')


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def target_bytes():
    raw = TARGET.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == TARGET_HASH, 'MathDB target snapshot changed')
    require(raw.count(b'import MathDBUtil\n') == 1, 'Unexpected target import')
    return raw


def check_screen():
    """Regression cases for disallowed declarations, comments and strings."""
    for sample in ('private partial def f := f', 'partial /- gap -/ def loop := loop',
                   'scoped elab "event" : tactic => pure ()', 'elab_rules : tactic',
                   'local macro "shortcut" : tactic => term', 'macro_rules',
                   'syntax "myTac" : tactic', 'public meta section', 'run_cmd action',
                   'register_option trace.test : Bool := opts', 'axiom x : False'):
        require(PROHIBITED.search(lean_code(sample)), 'Source screen missed ' + sample)
    sample = '/- partial def /- macro -/ elab -/\nexample : String := "syntax" -- #eval\n'
    require(not PROHIBITED.search(lean_code(sample)), 'Source screen matched comments or strings')


def preflight():
    check_screen()
    target_bytes()
    require(not (ROOT / 'FtpEvalBench').exists(), 'Remove any local FtpEvalBench directory')
    require(not (ROOT / 'MathDBUtil.lean').exists(), 'Remove any local MathDBUtil module')
    require((ROOT / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.34.1', 'Lean version')
    packages = json.loads((ROOT / 'lake-manifest.json').read_bytes())['packages']
    direct = [p for p in packages if not p['inherited']]
    require(len(direct) == 1 and direct[0]['name'] == 'mathlib' and
            direct[0]['url'] == 'https://github.com/leanprover-community/mathlib4.git' and
            direct[0]['rev'] == 'd13f23b723b8a846827a245b89c10fc7d3f11612', 'Mathlib dependency')
    violations = []
    seen, todo = set(), ['Submission']
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        path = ROOT / (n.replace('.', '/') + '.lean')
        require(path.is_file() and not path.is_symlink(), 'Missing regular file for ' + n)
        raw = path.read_text(encoding='utf-8')
        # Strip comments and literals only when a candidate needs inspection.
        if PROHIBITED.search(raw):
            code = lean_code(raw)
            for bad in PROHIBITED.finditer(code):
                line = code.count('\n', 0, bad.start()) + 1
                violations.append('{}:{}: {}'.format(path.relative_to(ROOT), line, bad.group()))
        imports = IMPORT.findall(raw)
        if n == 'Submission':
            require(imports == [PROBLEM, 'Affine.AuxEnd'] and
                    raw.startswith('import ' + PROBLEM + '\n') and
                    'theorem solution : Problem.Target :=' in raw, 'Unexpected submission entry point')
        for dep in imports:
            if dep == PROBLEM and n == 'Submission':
                continue
            if dep in ('Lean', 'Mathlib', 'Init') or dep.startswith(('Lean.', 'Mathlib.', 'Init.')):
                continue
            require(dep == 'ArithmeticAssembly' or dep.startswith(('Affine.', 'OAI.')),
                    'Unexpected import ' + dep + ' in ' + n)
            todo.append(dep)
    require(not violations, 'Review these Lean source constructs\n' + '\n'.join(violations))
    require(len(seen) == 1897 and {BOUND, STATEMENT, 'Affine.AuxEnd'} <= seen,
            'Unexpected MathDB project dependency set')
    return seen


def local_check(env, data, parse):
    """Compile the unedited entry point against the frozen statement body in scratch space."""
    original = target_bytes()
    data['mathdb/target.lean.txt'] = original
    data['mathdb/Submission.lean'] = (ROOT / 'Submission.lean').read_bytes()
    with tempfile.TemporaryDirectory(prefix='schanuel-target-') as tmp:
        tmp = Path(tmp)
        e = dict(env, LEAN_PATH=str(tmp) + os.pathsep + env['LEAN_PATH'])

        def run(label, *args):
            proc = subprocess.run(list(map(str, args)), cwd=ROOT, env=e, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            path = 'mathdb/' + label + '.log'
            data[path] = proc.stdout
            require(proc.returncode == 0, 'See ' + path + '\n' + proc.stdout.decode('utf-8', 'replace')[-2000:])
            return proc.stdout

        # Only the utility import changes. No service namespace is committed as a Lean module.
        fixture = tmp / (PROBLEM.replace('.', '/') + '.lean')
        fixture.parent.mkdir()
        fixture.write_bytes(original.replace(b'import MathDBUtil\n', ('import ' + STATEMENT + '\n').encode()))
        data['mathdb/local-target.lean.txt'] = fixture.read_bytes()
        run('target', 'lean', '-j2', '--root=' + str(tmp), '-o', fixture.with_suffix('.olean'), fixture)
        run('submission', 'lean', '-j2', '--root=.', '-o', tmp / 'Submission.olean', 'Submission.lean')
        audit = tmp / 'Audit.lean'
        audit.write_text('import Submission\n'
                         'example : Problem.Target = OAI.NumberTheory.Transcendence.Schanuel.Conjecture := rfl\n'
                         '#check (Submission.solution : Problem.Target)\n'
                         '#print axioms Submission.solution\n')
        data['mathdb/Audit.lean.txt'] = audit.read_bytes()
        out = run('audit', 'lean', '-j2', '--root=' + str(tmp), audit)
        result = parse('Submission', out.decode(), ['Submission.solution'])[0]
        require(result['status'] == 'PASS', 'Submission.solution axiom check failed')
        for name in [BOUND, 'Submission']:
            out = run('replay-' + name, 'leanchecker', '-v', name)
            require(('replaying ' + name + '\n').encode() in out, 'Kernel replay missing for ' + name)
        return result['axioms']


if __name__ == '__main__':
    projects = preflight()
    print('Local source preflight passed for Submission.lean and {} library modules.'.format(len(projects)-1))
    print('Lean compilation and official MathDB verification are separate checks.')
