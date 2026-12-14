"""Recompute the paper's results and compare the transcripts. Python 3.12+."""
import argparse
from pathlib import Path
import os
import subprocess
import sys

base=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--full',action='store_true',help='include two full retrograde solvers and all independent checks')
args=parser.parse_args()
env=os.environ.copy()
env.setdefault('NUMBA_NUM_THREADS',str(min(12,os.cpu_count() or 1)))
env['PYTHONUTF8']='1'


def run(script,*params,answer=None):
    print("Checking",script,*params,flush=True)
    p=subprocess.run([sys.executable,"-B",script,*map(str,params)],cwd=base,env=env,
                     stdout=subprocess.PIPE,check=True,text=True,encoding="utf8")
    if answer:
        expected=(base/answer).read_text(encoding='utf-8-sig')
        if p.stdout.splitlines()!=expected.splitlines():
            raise RuntimeError(f"Output differs from {answer}")
        print("Matched",answer,flush=True)
    else:
        print(p.stdout,flush=True)


run("short.py")
run("verify.py")
if args.full:
    run("small.py",answer='direct123.txt')
    run("extensions.py",answer='extensions.txt')
    run("transfer.py",10,answer='transfer.txt')
    run("frontier.py",10,answer='frontier.txt')
    for n in (4,5):
        run("solve.py",n,answer=f'direct{n}.txt')
        run("factored.py",n,answer=f'factor{n}.txt')
        run("audit.py",n,answer=f'audit{n}.txt')
    run('spectra.py',answer='spectra5.txt')
    run('goals.py',answer='goals5.txt')
    run('independent_goals.py',answer='independent5.txt')
run("check.py")
print("PASS", "full recomputation" if args.full else "four-board proof and transcript checks")
