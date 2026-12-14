"""Boolean game objectives for the five-by-five board. No numerical tie breaking.
The truth flags are evaluated simultaneously. Bits 0..7 belong to Blue,
bits 8..15 to Red. Each bit has its own existential strategy.
"""
from solve import layers, permutations, orbits, pop, expand_half
import numpy as np
from numba import njit, prange
from collections import Counter
from itertools import combinations

BLUE = ["win", "win only taking Red", "win only using II",
        "win with size 13 or 14", "win taking Red with size 13 or 14",
        "win with size 13 or 14 using only II",
        "force size 13 or 14", "win by at least two"]
RED = ["force 13", "force 14", "margin >= -1", "force 13 with margin >= -1",
       "force 14 with margin >= -2", "draw or better",
       "force 13 with margin >= -1 taking Blue after opening",
       "force 13 or 14 with margin >= -1"]


@njit
def final_flags(k, d):
    win = d < 0
    near = k == 13 or k == 14
    goals = (win, win, win, win and near, win and near, win and near,
             near, d <= -2, k==13, k==14, d>=-1, k==13 and d>=-1,
             k==14 and d>=-2, d>=0, k==13 and d>=-1, near and d>=-1)
    r = 0
    for j in range(16):
        if goals[j]:
            r |= 1<<j
    return r


@njit(parallel=True)
def previous(k, reps, nxt, nxt_reps, index, perm):
    """Entry (s,a) contains the sixteen guaranteed goals. a is a local
    subset of the occupied squares of s, ordered by increasing square index.
    For a move s -> t, the next mover owns only the old opponent's survivors.
    """
    m = perm.shape[1]
    width = 1 << k
    cut = k // 2
    nlo, nhi = 1 << cut, 1 << (k-cut)
    scores = np.empty((len(reps),width),np.uint16)
    counts = np.empty((len(reps),2),np.int64)
    for ii in prange(len(reps)):
        row = np.int64(ii)
        s = reps[row]
        pos = np.empty(m,np.int64)
        guards = np.empty(m,np.int64)
        low = np.empty(nlo,np.int64)
        high = np.empty(nhi,np.int64)
        step = np.empty(k,np.int64)
        p,q = 0,0
        for j in range(m):
            if s & (1 << j):
                pos[p] = j
                p += 1
            else:
                guards[q] = 1 << j
                q += 1
        # Enumerate I with d=-1, II with d in [0,k).
        options = np.empty(q+k*q*(q-1)//2,np.int64)
        howmany = 0
        for j in range(q):
            t = s | guards[j]
            if index[t] >= 0:
                options[howmany] = t
                howmany += 1
        counts[row,0] = howmany
        for d in range(k):
            base = s ^ (1 << pos[d])
            for j in range(q):
                x = base | guards[j]
                for l in range(j):
                    t = x | guards[l]
                    if index[t] >= 0:
                        options[howmany] = t
                        howmany += 1
        counts[row,1] = howmany-counts[row,0]
        if howmany == 0:
            for a in range(width):
                d=(2*pop(a)-k)*(1-2*(k%2))
                scores[row,a] = final_flags(k, d)
            continue
        # For speed, temporarily order this row by the opponent's subset.
        for a in range(width):
            scores[row,a] = 65280 if k%2 else 255
        for it in range(howmany):
            t = options[it]
            rem=0
            for x in range(k):
                if not ((t>>pos[x])&1):
                    rem=1<<x
            code = index[t]
            child, g = code >> 3, code & 7
            z = nxt_reps[child]
            for j in range(k):
                x = pos[j]
                if t & (1 << x):
                    y = perm[g,x]
                    step[j] = 1 << pop(z & ((1 << y)-1))
                else:
                    step[j] = 0
            # Two disjoint lookup tables implement the subset projection.
            expand_half(low, step, 0, cut)
            expand_half(high, step, cut, k-cut)
            for h in range(nhi):
                hbase = high[h]
                off = h*nlo
                for l in range(nlo):
                    v = np.int64(nxt[child,hbase | low[l]])
                    prev=scores[row,off+l]
                    # A bit in the current opponent's colour subset indicates
                    # a capture exactly if it matches the removed square.
                    if k%2:
                        if ((off+l)&rem)==0:
                            v &= ~18
                        if rem==0:
                            v &= ~36
                        scores[row,off+l]=((prev|v)&255) | ((prev&v)&65280)
                    else:
                        if k and ((off+l)&rem)==0:
                            v &= ~(1<<14)
                        scores[row,off+l]=((prev&v)&255) | ((prev|v)&65280)
        # Complement the index to recover the mover's subset.
        for a in range(width//2):
            b = width-1-a
            z1 = scores[row,a]
            scores[row,a] = scores[row,b]
            scores[row,b] = z1
    return scores, counts


def solve(n, plain=False):
    m=n*n
    adj=np.array([sum(1<<j for j in range(m)
                     if max(abs(i//n-j//n),abs(i%n-j%n))==1)
                  for i in range(m)],dtype=np.int64)
    cap=np.array([int(x).bit_count()//2 for x in adj],dtype=np.int64)
    labels=layers(adj,cap)
    maximum=int(labels.max())-1
    group=permutations(n,plain)
    inv=np.array([next(i for i,q in enumerate(group) if np.all(q[p]==np.arange(m)))
                  for p in group],dtype=np.int64)
    index=np.full(len(labels),-1,np.int32)
    nxt_reps=np.empty(0,np.int64)
    nxt=np.empty((0,1),np.uint16)
    print("side", n, "capacity", maximum, "group size",len(group))

    sam={}
    for k in range(maximum,-1,-1):
        boards=np.flatnonzero(labels==k+1).astype(np.int64)
        rep,wt=orbits(boards,group,inv,index)
        scores,counts=previous(k,rep,nxt,nxt_reps,index,group)
        if k<=2:
            sam[k]=(rep,scores)
        nxt_reps,nxt=rep,scores
    def value(s,mine):
        k=s.bit_count()
        rep,tab=sam[k]
        r,g=divmod(int(index[s]),8)
        j=0
        for x in range(m):
            if mine & (1<<x):
                y=int(group[g,x])
                j |= 1 << (int(rep[r]) & ((1 << y)-1)).bit_count()
        return int(tab[r,j])
    root = value(0,0)
    for i,label in enumerate(BLUE+RED):
        print("Blue" if i<8 else "Red",label,":",int((root>>i)&1))
    print("root flags",root)
    print("one-square flags", [value(1<<i,0) for i in range(m)])
    flags = Counter()
    print("all-Blue pair flags")
    for a,b in combinations(range(m),2):
        h = value((1<<a)|(1<<b),0)
        flags[h] += 1
        print(a,b,h)
    print("frequencies",sorted(flags.items()))


if __name__=="__main__":
    solve(5)
