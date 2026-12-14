"""Exact game values on boards of side 1 through 5. Python 3.12, NumPy, Numba.
No pruning, no opening theorem and no precomputed game data.
Run python solve.py 5. Use --plain for the same recursion without symmetry.
Positive values in the opening tables favour Red.
"""
import argparse
from collections import Counter
from itertools import combinations
import numpy as np
from numba import njit, prange


@njit(inline="always")
def pop(x):
    a = np.int64(x)
    c = 0
    while a:
        a &= a - 1
        c += 1
    return c


@njit(parallel=True)
def layers(adj, cap):
    m = len(adj)
    labels = np.empty(1 << m, np.uint8)
    for ii in prange(len(labels)):
        s = np.int64(ii)
        size = 0
        for x in range(m):
            if (s >> x) & 1:
                if pop(adj[x] & s) > cap[x]:
                    size = -1
                    break
                size += 1
        labels[ii] = size + 1
    return labels


def permutations(n, plain):
    group = []
    for flip in range(2):
        for r in range(4):
            row = []
            for j in range(n*n):
                a, b = divmod(j,n)
                if flip:
                    b = n-1-b
                for _ in range(r):
                    a,b = b,n-1-a
                row.append(a*n+b)
            group.append(row)
    return np.array(group[:1] if plain else group, dtype=np.int64)


@njit
def orbits(boards, perm, inverse, index):
    reps = np.empty(len(boards), np.int64)
    weight = np.empty(len(boards), np.int32)
    count = 0
    for s in boards:
        if index[s] >= 0:
            continue
        reps[count] = s
        size = 0
        for g in range(len(perm)):
            t = 0
            for j in range(perm.shape[1]):
                if s & (1 << j):
                    t |= 1 << perm[g,j]
            if index[t] < 0:
                index[t] = (count << 3) | inverse[g]
                size += 1
        weight[count] = size
        count += 1
    return reps[:count].copy(), weight[:count].copy()


@njit(inline='always')
def expand_half(table, step, off, h):
    table[0] = 0
    for j in range(h):
        v = step[off+j]
        for t in range(1 << j):
            table[t + (1 << j)] = table[t] | v


@njit(parallel=True)
def previous(k, reps, nxt, nxt_reps, index, perm):
    """Entry (s,a) is the mover's guaranteed final margin. a is a local
    subset of the occupied squares of s, ordered by increasing square index.
    For a move s -> t, the next mover owns only the old opponent's survivors.
    """
    m = perm.shape[1]
    width = 1 << k
    cut = k // 2
    nlo, nhi = 1 << cut, 1 << (k-cut)
    scores = np.empty((len(reps),width),np.int8)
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
                scores[row,a] = 2*pop(a)-k
            continue
        # For speed, temporarily order this row by the opponent's subset.
        for a in range(width):
            scores[row,a] = -100
        for it in range(howmany):
            t = options[it]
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
                    v = -np.int64(nxt[child,hbase | low[l]])
                    if v > scores[row,off+l]:
                        scores[row,off+l] = v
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
    nxt=np.empty((0,1),np.int8)
    print("side", n, "capacity", maximum, "group size",len(group))
    print("k occupancy reps terminal type_I type_II colourings value_sum squared_sum")
    sam={}
    total=0
    for k in range(maximum,-1,-1):
        boards=np.flatnonzero(labels==k+1).astype(np.int64)
        rep,wt=orbits(boards,group,inv,index)
        scores,counts=previous(k,rep,nxt,nxt_reps,index,group)
        if scores.min() < -maximum or scores.max() > maximum or wt.sum()!=len(boards):
            raise ArithmeticError("invalid layer")
        terminal=int(wt[np.all(counts==0,axis=1)].sum())
        c1,c2=(int(t) for t in (wt @ counts))
        z1=int(scores.sum(axis=1,dtype=np.int64) @ wt)
        z2=int(np.einsum('ij,ij->i',scores,scores,dtype=np.int64) @ wt)
        print(k,len(boards),len(rep),terminal,c1,c2,len(boards)<<k,z1,z2,flush=True)
        total+=len(boards)<<k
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
    print("total labelled positions",total)
    print("value Red-Blue",value(0,0))
    print("fixed openings Red-Blue",[-value(1<<i,0) for i in range(m)])
    if n==1:
        return
    print("unrestricted all-Blue pairs",sorted(Counter(
          value((1<<i)|(1<<j),0) for i,j in combinations(range(m),2)).items()))
    print("first square, I and II histograms of Red-Blue")
    for i in range(m):
        rest=[j for j in range(m) if j!=i]
        I=Counter(value((1<<i)|(1<<j),1<<i) for j in rest)
        II=Counter(value((1<<a)|(1<<b),0) for a,b in combinations(rest,2))
        if min(list(I)+list(II)) != -value(1<<i,0):
            raise ArithmeticError("inconsistent opening")
        print(i,sorted(I.items()),sorted(II.items()))
    print("all-Blue pairs grouped by D4 (squares zero-based)")
    full=permutations(n,False)
    for i,j in combinations(range(m),2):
        orbit={tuple(sorted((int(p[i]),int(p[j])))) for p in full}
        if (i,j)==min(orbit):
            print(i,j,len(orbit),value((1<<i)|(1<<j),0))


if __name__=="__main__":
    arg=argparse.ArgumentParser()
    arg.add_argument("n",type=int,choices=range(1,6))
    arg.add_argument("--plain",action="store_true")
    a=arg.parse_args()
    solve(a.n,a.plain)
