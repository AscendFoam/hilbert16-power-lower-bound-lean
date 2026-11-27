"""Check delivered bytes, build the project, and audit the Lean declarations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / 'lean'
VERIFY = ROOT / 'verification'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def command(*args):
    subprocess.run(list(args), cwd=PROJECT, check=True)

def manifests():
    m = json.loads((VERIFY/'source-manifest.json').read_text())
    expected = m['content_sha256']
    for name, digest in expected.items():
        path = ROOT/name
        if not path.is_file() or sha(path) != digest:
            raise SystemExit('Missing or changed distributed file: ' + name)
    names = sorted(p.relative_to(PROJECT).as_posix() for p in PROJECT.rglob('*.lean')
                   if not any(part.startswith('.') for part in p.relative_to(PROJECT).parts))
    intended = sorted(k[5:] for k in expected if k.startswith('lean/') and k.endswith('.lean'))
    if names != intended:
        raise SystemExit('Unexpected project Lean sources')
    cfg = json.loads((VERIFY/'final-gate.json').read_text()); actual = json.loads((PROJECT/'config.json').read_text())
    if set(actual['permitted_axioms']) != set(cfg['allow_axioms']) or sha(PROJECT/'Hilbert16/Target.lean') != cfg['locked_definition_sha256']:
        raise SystemExit('Frozen target or allowed axioms differ')
    modules = [n[:-5].replace('/','.') for n in names if n!='lakefile.lean']
    print('Source hashes verified:',len(modules),'project modules',flush=True)
    return modules

def audit_group(modules, modern):
    header = ('module\nmeta import Lean\n' if modern else 'import Lean\n')
    header += ''.join(('import all ' if modern else 'import ') + m + '\n' for m in modules)
    names = ', '.join(json.dumps(m) for m in modules)
    return header + '''\nopen Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods : List String := [MODULES]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless mods.contains (env.header.moduleNames[idx]!).toString do continue
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    seen := seen + 1
  if seen == 0 then throwError "No project declarations audited"
  logInfo m!"Declarations audited in this group: {seen}"
'''.replace('MODULES',names)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    modes=cli.add_mutually_exclusive_group()
    modes.add_argument('--sources-only', action='store_true')
    modes.add_argument('--main-only',action='store_true')
    args=cli.parse_args(); modules=manifests()
    if args.sources_only: return
    if args.main_only:
        command('lake','build','+Solution')
    else:
        command('lake','build')
        for start in range(0, len(modules), 80):
            command('lake','build',*('+'+m for m in modules[start:start+80]))
    command('lake','env','lean',str(VERIFY/'AuditMain.lean'))
    if args.main_only: return
    modern_modules = set()
    for m in modules:
        src = (PROJECT/(m.replace('.','/')+'.lean')).read_text()
        if re.search(r'^module(?:[ \t]*(?:--[^\n]*)?$)',src,re.M): modern_modules.add(m)
    with tempfile.TemporaryDirectory() as scratch:
        for modern in (False, True):
            group = [m for m in modules if (m in modern_modules)==modern]
            for start in range(0,len(group),64):
                script=Path(scratch)/'Audit.lean'
                script.write_text(audit_group(group[start:start+64],modern))
                command('lake','env','lean',str(script))
    print('All project declarations passed the allowed-axiom audit.',flush=True)

if __name__=='__main__': main()
