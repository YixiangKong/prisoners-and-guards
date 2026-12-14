"""Directly check the extension bounds on every relevant occupancy, n <= 5."""
import numpy as np
from numba import njit
from solve import layers


@njit
def verify(labels,m):
    cases=0
    exchanges=0
    eligible=0
    for s in range(len(labels)):
        k=int(labels[s])-1
        if k<0:
            continue
        cases+=1
        h=m-4*k
        if h<=0:
            continue
        eligible+=1
        direct=0
        for i in range(m):
            if s & (1<<i)==0 and labels[s | (1<<i)]:
                direct+=1
        if direct<h:
            raise ArithmeticError("too few direct additions")
        if h<2:
            continue
        for x in range(m):
            if s & (1<<x)==0:
                continue
            exchanges+=1
            w=s ^ (1<<x)
            choices=0
            for i in range(m):
                if s & (1<<i):
                    continue
                for j in range(i):
                    if s & (1<<j)==0 and labels[w | (1<<i) | (1<<j)]:
                        choices+=1
            if 2*choices<(h+3)*(h-1):
                raise ArithmeticError("too few exchanges")
    return cases,eligible,exchanges


if __name__=="__main__":
    print("n legal positive_bound designated_removals")
    for n in range(1,6):
        m=n*n
        masks=[sum(1<<j for j in range(m)
                   if max(abs(i//n-j//n),abs(i%n-j%n))==1) for i in range(m)]
        capacity=[s.bit_count()//2 for s in masks]
        labels=layers(np.array(masks,dtype=np.int64),np.array(capacity,dtype=np.int64))
        print(n,*verify(labels,m))
    print("PASS")
