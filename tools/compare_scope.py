#!/usr/bin/env python3
"""Physical lines in a source import graph. No Lean compilation or network access."""
import argparse
from pathlib import Path
import hashlib
import re

IMPORTS=re.compile(r'(?m)^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)')
PREFIX='OAI.NumberTheory.Transcendence.Schanuel.'
PROOF=PREFIX+'Proof'
PINNED_PROOF='e5f5234e3cdc7934d3f27bbd0764a687f3febf02fe914fd363066f1b6a4fcd80'
BASE=Path(__file__).resolve().parent.parent

def reachable(root,locate):
    seen={}
    work=[root]
    while work:
        name=work.pop()
        if name in seen: continue
        data=locate(name).read_bytes()
        seen[name]=data
        for dep in IMPORTS.findall(data.decode('utf-8')):
            if dep.startswith('Affine.'): dep=dep[7:]
            if dep.startswith('OAI.') or ('.' not in dep and dep not in ('Lean','Init','Mathlib')):
                work.append(dep)
    return seen

def show(label,files):
    def count(group):
        return len(group),sum(len(b.splitlines()) for b in group.values())
    focus={k:v for k,v in files.items() if k.startswith(PREFIX) or not k.startswith('OAI.')}
    print(label,'all',count(files),'Schanuel subtree and local sources',count(focus))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--original-lean',type=Path,help='lean directory of the pinned OpenAI checkout')
    p.add_argument('--project',type=Path,default=BASE)
    args=p.parse_args()
    def lean(n):return n.replace('.','/')+'.lean'
    def local(n):
        root='' if n.startswith('OAI.') or n=='ArithmeticAssembly' else 'Affine'
        return args.project/root/lean(n)
    here=reachable('Finish',local)
    print('Counts are (files, physical lines). Mathlib and checking tools are excluded.')
    show('Integrated',here)
    routes={}
    for name in ['SingleTest','Terminal','FlatEnd','AuxEnd']:
        route=reachable(name,local)
        routes[name]=route
        show(name,route)
        own={k:v for k,v in route.items() if not k.startswith('OAI.') and k!='ArithmeticAssembly'}
        print('  Affine only',len(own),sum(len(b.splitlines()) for b in own.values()))
    left,right=routes['SingleTest'],routes['Terminal']
    show('Shared imports',{n:left[n] for n in left.keys() & right.keys()})
    show('SingleTest only',{n:left[n] for n in left.keys() - right.keys()})
    show('Terminal only',{n:right[n] for n in right.keys() - left.keys()})
    if args.original_lean:
        old=reachable(PROOF,lambda n:args.original_lean/lean(n))
        if hashlib.sha256(old[PROOF]).hexdigest()!=PINNED_PROOF:
            raise SystemExit('Unexpected original Proof.lean. See upstream/ORIGIN.md for the pinned revision.')
        show('Original',old)
        show('Identical files',{k:v for k,v in here.items() if old.get(k)==v})
        show('Only in original',{k:v for k,v in old.items() if k not in here})
        show('Only in integrated',{k:v for k,v in here.items() if k not in old})

if __name__=='__main__':
    main()
