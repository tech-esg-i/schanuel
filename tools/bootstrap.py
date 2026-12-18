#!/usr/bin/env python3
"""Install the checked toolchain and the selected Mathlib cache under an empty directory."""
import hashlib, json, os, shutil, subprocess, sys, tarfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

tools = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
root.mkdir(parents=True, exist_ok=True)
os.chdir(root)
pin = {n:h for h,n in (x.split() for x in (tools/'downloads.sha256').read_text().splitlines())}
mathrev = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
tool = 'https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-linux.tar.zst'

def run(*args, **kw):
    subprocess.run(list(map(str,args)), check=True, **kw)

def unpack(name, url, dest, rev=None):
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    run('curl','-fsSL','--retry','5','--retry-all-errors','--connect-timeout','30',url,'-o',name)
    with open(name,'rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=pin[name]:
            raise ValueError(f'archive digest mismatch for {name}')
    if rev:
        with tarfile.open(name) as tg:
            if tg.pax_headers.get('comment')!=rev:
                raise ValueError(f'commit mismatch for {name}')
    run('tar','-xf',name,'--strip-components=1','--exclude=*.a','-C',dest)
    Path(name).unlink()

unpack('lean.zst', tool, 'lean')
unpack('math.tgz','https://codeload.github.com/leanprover-community/mathlib4/tar.gz/'+mathrev[:8],
       'mathlib',mathrev)

def getdep(p):
    name=p['name']
    url=p['url'].replace('github.com','codeload.github.com').removesuffix('.git')+'/tar.gz/'+p['rev']
    unpack(name+'.tgz',url,'mathlib/.lake/packages/'+name,p['rev'])

with ThreadPoolExecutor(4) as pool:
    list(pool.map(getdep,json.loads(Path('mathlib/lake-manifest.json').read_text())['packages']))

os.environ['PATH']=str(root/'lean/bin')+os.pathsep+os.environ['PATH']
run('lean','--version')
# This cache utility is built separately and never appears on the proof import path.
cache=root/'fetch'
(cache/'Batteries/Tactic').mkdir(parents=True, exist_ok=True)
(cache/'Cache').mkdir(parents=True, exist_ok=True)
(root/'mlcache').mkdir(exist_ok=True)
os.chdir('mathlib')
packages=[Path.cwd(), *sorted(Path('.lake/packages').resolve().glob('*'))]
os.environ['MATHLIB_CACHE_DIR']=str(root/'mlcache')
os.environ['LEAN_SRC_PATH']=os.pathsep.join(map(str,packages))
os.environ['LEAN_PATH']=os.pathsep.join([str(cache),*(str(d/'.lake/build/lib/lean') for d in packages)])
run('lean','--root=.lake/packages/batteries','-o',cache/'Batteries/Tactic/OpenPrivate.olean',
    '.lake/packages/batteries/Batteries/Tactic/OpenPrivate.lean')
for mod in ['Lean','IO','Hashing','Env','Infra','Requests']:
    run('lean','-o',cache/('Cache/'+mod+'.olean'),'Cache/'+mod+'.lean')
shutil.copyfile(tools/'Get.lean','Get.lean')
wanted=(tools/'mathlib-modules.txt').read_text().split()
run('lean','--run','Get.lean',*wanted)
missing=[m for m in wanted if not Path('.lake/build/lib/lean',m.replace('.','/')+'.olean').is_file()]
if missing: raise RuntimeError(f'missing Mathlib objects {missing[:5]}')
os.chdir(root)
shutil.rmtree(root/'mlcache')
shutil.rmtree(cache)
print('Dependency installation complete.')
