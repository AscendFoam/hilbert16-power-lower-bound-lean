"""Check the exact witness comparison and run the packaged Python checkers."""
from pathlib import Path
from fractions import Fraction
from tempfile import TemporaryDirectory
from hashlib import sha256
from collections import Counter
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RAW = ROOT / 'candidate/hilbert16_367_roots.json'
VERSION = {v: ROOT / v / 'certificate_data.json' for v in ('v1', 'v2')}
WITNESS = ROOT / 'lean/Paper/Certificate/WitnessData.lean'


def parse_file(path):
    return json.loads(path.read_bytes())


def need(test, message):
    if not test:
        raise ValueError(message)


def unpack(d):
    p = d['parameters_dyadic']
    atom = lambda x: [int(x['m']), int(x['e'])]
    return {'a': atom(p['a']), 'gamma': atom(p['gamma0']),
            'pairs': [[atom(x), atom(y)] for x,y in zip(p['alphas'],p['bs'])],
            'roots': [[[int(b['u_m']),int(b['e'])],[int(b['v_m']),int(b['e'])]]
                      for b in d['positive_root_brackets']]}


def value(p):
    return Fraction(p[0]) * Fraction(2) ** p[1]


def coordinates(row):
    return tuple(value(x) for x in row)


def relation(first, other):
    a,b = coordinates(first)
    c,d = coordinates(other)
    if a == c and b == d:
        return 'equal'
    if a <= c and d <= b:
        return 'contains'
    if c <= a and b <= d:
        return 'contained_by'
    if b < c or d < a:
        return 'disjoint'
    return 'overlaps'


def item_lines(path, field):
    s = path.read_text(encoding='utf-8')
    start = re.search(r'"'+field+r'"\s*:\s*\[',s).end()
    offsets = []
    while True:
        while s[start].isspace() or s[start] == ',':
            start += 1
        if s[start] == ']':
            return offsets
        offsets.append(s.count('\n',0,start)+1)
        _, length = json.JSONDecoder().raw_decode(s[start:])
        start += length


def check_lean_witness(d):
    s = WITNESS.read_text(encoding='utf-8')
    for label, raw_name in [('a','aRaw'),('gamma','gammaRaw')]:
        m = re.search(r'def '+raw_name+r'.*? := \((-?\d+), (-?\d+)\)',s)
        need(m and list(map(int,m.groups())) == d[label], 'Lean atom mismatch: '+label)
    for label, raw_name in [('pairs','pairRaw'),('roots','bracketRaw')]:
        body = s.split('def '+raw_name,1)[1].split('#[',1)[1].split(']',1)[0]
        rows = re.findall(r'\(\((-?\d+),\s*(-?\d+)\),\s*\((-?\d+),\s*(-?\d+)\)\)',body)
        parsed = [[[int(a),int(b)],[int(c),int(e)]] for a,b,c,e in rows]
        need(parsed == d[label], 'Lean literal array mismatch: '+label)


def check_v2_lean(d):
    directory = ROOT / 'v2/lean4_data'
    params = (directory/'CertParams.lean').read_text(encoding='utf-8')
    atom = r'⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩'
    for k,name in [('a','paramA'),('gamma','paramGamma0')]:
        found = re.search(r'def '+name+r'\s*:\s*DyadicAtom\s*:=\s*'+atom,params)
        need(found and list(map(int,found.groups())) == d[k], 'v2 Lean atom mismatch: '+k)
    for index,name in enumerate(('paramAlphas','paramBs')):
        arr = params.split('def '+name,1)[1].split('#[',1)[1].split(']',1)[0]
        need([list(map(int,x)) for x in re.findall(atom,arr)] == [row[index] for row in d['pairs']],
             'v2 Lean parameter mismatch: '+name)
    rows = []
    for i in range(6):
        s = (directory/f'CertChunk{i}.lean').read_text(encoding='utf-8')
        for lo,hi,exp in re.findall(r'⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩',s):
            rows.append([[int(lo),int(exp)],[int(hi),int(exp)]])
    need(rows==d['roots'],'v2 Lean bracket mismatch')


def check_v2_appendix(data):
    lines = (ROOT / 'v2/appendix-certdata.tex').read_text(encoding='utf-8').splitlines()
    line = lambda n: lines[n-623]
    need(sha256(VERSION['v2'].read_bytes()).hexdigest() in line(629),'v2 appendix digest')
    atoms = re.findall(r'(\d+)\\cdot 2\^\{(-?\d+)\}',line(634))
    need([list(map(int,t)) for t in atoms] == [data['a'],data['gamma']], 'v2 appendix a/gamma')
    for i in range(49):
        row=re.findall(r'-?\d+',line(652+i))
        need(list(map(int,row))==[i+1,*data['pairs'][i][0],*data['pairs'][i][1]],'v2 appendix pair')
    need('e = -52' in line(705) and '(u_{m,k}+2)' in line(705),'v2 appendix bracket convention')
    brackets = {}
    for n in range(720,781):
        for label,m in re.findall(r'(\d+)\s*&\s*\\texttt\{(\d+)\}',line(n)):
            need(int(label) not in brackets,'duplicate appendix bracket label')
            brackets[int(label)]=[[int(m),-52],[int(m)+2,-52]]
    need([brackets[i] for i in range(1,184)] == data['roots'],'v2 appendix brackets')


def comparison():
    A = parse_file(RAW)
    B = unpack(parse_file(VERSION['v2']))
    C = unpack(parse_file(VERSION['v1']))
    check_lean_witness(A)
    check_v2_lean(B)
    check_v2_appendix(B)
    need(all(len(x['pairs'])==49 and len(x['roots'])==183 for x in (A,B,C)),'shape mismatch')
    vlines = {f:item_lines(VERSION['v2'],f) for f in ('alphas','bs','positive_root_brackets')}
    clines = {f:item_lines(RAW,f) for f in ('pairs','roots')}
    pairs = [{'i':i, 'alpha_equal':value(x[0])==value(y[0]),'b_equal':value(x[1])==value(y[1]),
              'v2_alpha_line':vlines['alphas'][i],'v2_b_line':vlines['bs'][i],'candidate_line':clines['pairs'][i]}
             for i,(x,y) in enumerate(zip(A['pairs'], B['pairs']))]
    brackets = [{'i':i, 'v2_relative_to_candidate':relation(y,x),
                 'v2_relative_to_v1':relation(y,z),
                 'v2_line':vlines['positive_root_brackets'][i],'candidate_line':clines['roots'][i]}
                for i,(x,y,z) in enumerate(zip(A['roots'],B['roots'],C['roots']))]
    chunks = parse_file(VERSION['v2'])['lean4_verification_hints']['parallel_chunks']
    covered = [i for ch in chunks for i in range(ch['start_idx'],ch['end_idx_exclusive'])]
    need(covered==list(range(183)),'v2 chunk coverage')
    return {
        'index_base':0, 'sha256':{str(f.relative_to(ROOT)):sha256(f.read_bytes()).hexdigest()
                                  for f in [*VERSION.values(), RAW, WITNESS]},
        'same_a':value(A['a'])==value(B['a']), 'same_gamma':value(A['gamma'])==value(B['gamma']),
        'v2_and_v1_parameters_equal':all(C[k]==B[k] for k in ('a','gamma','pairs')),
        'same_pair_indices':[x['i'] for x in pairs if x['alpha_equal'] and x['b_equal']],
        'v2_relative_to_candidate':dict(Counter(x['v2_relative_to_candidate'] for x in brackets)),
        'v2_relative_to_v1':dict(Counter(x['v2_relative_to_v1'] for x in brackets)),
        'v2_appendix_equal_to_v2_json':True, 'v2_lean_data_equal_to_v2_json':True,'witnessdata_lean_raw_equal_to_candidate_json':True,
        'pairs':pairs,'brackets':brackets}


def run(script, *args):
    subprocess.run([sys.executable,'-I','-B',str(script),*map(str,args)],check=True)


def main():
    report = comparison()
    if sys.argv[1:] == ['--json']:
        print(json.dumps(report,sort_keys=True,indent=2))
        return
    need(not sys.argv[1:],'usage: python3 reproduce.py [--json]')
    need(report==parse_file(ROOT/'evidence/comparison.json'),'comparison changed from recorded result')
    for version in ('v1','v2'):
        print('\n'+version+' original checker',flush=True)
        run(ROOT/version/'verify_certificate_exact.py')
    print('\nProject 960-bit checker on the literal project witness',flush=True)
    run(ROOT/'candidate/verify_template.py', RAW)
    print('\nProject 960-bit checker on v2 data, losslessly converted to its input schema',flush=True)
    with TemporaryDirectory() as tmp:
        converted=Path(tmp)/'v2-data.json'
        converted.write_text(json.dumps(unpack(parse_file(VERSION['v2']))),encoding='utf-8')
        run(ROOT/'candidate/verify_template.py', converted)
    print('\nAll integer replays, exact comparisons and Lean data comparisons passed.')


if __name__ == '__main__':
    main()
