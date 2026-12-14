"""Independently verify the large-board totals by scanning one square at a time.
The integer arrays have three 40-bit digits for F(1), four for F(2).
These suffice up to side ten because 2**100 < 2**120 and 3**100 < 2**160.
"""
from pathlib import Path
import numpy as np
import sys
from numba import njit, prange


@njit(inline="always")
def allowed(t,tests,count):
    ok=True
    for i in range(count):
        if t & tests[i,0]:
            x=t & tests[i,1]
            p=0
            while x:
                x &= x-1
                p+=1
            if p>tests[i,2]:
                ok=False
    return ok


@njit(parallel=True)
def step(src,dst,size,tests,count):
    width=len(src)
    for ii in prange(size):
        v=np.int64(ii)
        a=v>>1
        b=a+(width>>1)
        lo=allowed(v,tests,count)
        hi=allowed(v+width,tests,count)
        carry=0
        for j in range(7):
            if j==3:
                carry=0
            z=(src[a,j] if lo else 0) + (src[b,j] if hi else 0)
            if j>=3 and (v&1):
                z*=2
            z+=carry
            dst[v,j]=z & ((1<<40)-1)
            carry=z>>40


def scan(n):
    pending=[[] for _ in range(n*n)]
    for x in range(n*n):
        r,c=divmod(x,n)
        neighbours=[i*n+j for i in range(max(0,r-1),min(n,r+2))
                    for j in range(max(0,c-1),min(n,c+2)) if (i,j)!=(r,c)]
        end=max([x]+neighbours)
        pending[end].append((1<<(end-x),sum(1<<(end-u) for u in neighbours),len(neighbours)//2))
    width=1<<(2*n+2)
    src=np.zeros((width,7),dtype=np.int64)
    dst=np.zeros_like(src)
    src[0,0]=src[0,3]=1
    for i,tests in enumerate(pending):
        arr=np.asarray(tests,dtype=np.int64).reshape((-1,3))
        step(src,dst,min(width,1<<(i+1)),arr,len(tests))
        src,dst=dst,src
    # Each digit sum fits in a signed 64-bit word since 40 + (2n+2) <= 62.
    s=list(map(int,src.sum(axis=0)))
    return tuple(sum(v<<(40*j) for j,v in enumerate(digits)) for digits in (s[:3],s[3:]))


if __name__=="__main__":
    last=int(sys.argv[1]) if len(sys.argv)>1 else 10
    if not 1<=last<=10:
        raise ValueError(last)
    data=Path(__file__).with_name("transfer.txt").read_text(encoding="utf-8-sig").splitlines()
    for n in range(1,last+1):
        L,M=scan(n)
        f=list(map(int,data[2*n-1].split()[1:]))
        if L!=sum(f) or M!=sum(x<<i for i,x in enumerate(f)):
            raise ArithmeticError((n,L,M))
        print("side",n,"L",L,"M",M,"reachable",M-L+1,flush=True)
    print("PASS")
