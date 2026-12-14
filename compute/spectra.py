"""Optimal terminal-size spectra. Every entry packs the signed margin
in the high bits and a size set in the low 16 bits. The script also
extracts three optimal continuations from the same specified opening.
"""
from itertools import combinations
from collections import Counter
import numpy as np
from numba import njit, prange
from solve import pop, layers, permutations, orbits, expand_half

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
    scores = np.empty((len(reps),width),np.int32)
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
                scores[row,a] = ((2*pop(a)-k)<<16)|(1<<k)
            continue
        # For speed, temporarily order this row by the opponent's subset.
        for a in range(width):
            scores[row,a] = -100<<16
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
                    v = np.int64(nxt[child,hbase | low[l]])
                    x = -(v>>16)
                    old = scores[row,off+l]
                    if x > old>>16:
                        scores[row,off+l] = (x<<16)|(v&65535)
                    elif x==old>>16:
                        scores[row,off+l] = old|(v&65535)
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
    nxt=np.empty((0,1),np.int32)
    print("side", n, "capacity", maximum, "group size",len(group))
    print("k occupancy reps terminal type_I type_II colourings value_sum squared_sum")
    sam={}
    total=0
    for k in range(maximum,-1,-1):
        boards=np.flatnonzero(labels==k+1).astype(np.int64)
        rep,wt=orbits(boards,group,inv,index)
        scores,counts=previous(k,rep,nxt,nxt_reps,index,group)
        if (scores.min()>>16) < -maximum or (scores.max()>>16)>maximum or wt.sum()!=len(boards):
            raise ArithmeticError("invalid layer")
        terminal=int(wt[np.all(counts==0,axis=1)].sum())
        c1,c2=(int(t) for t in (wt @ counts))
        base=scores>>16
        z1=int(base.sum(axis=1,dtype=np.int64) @ wt)
        z2=int(np.einsum('ij,ij->i',base,base,dtype=np.int64) @ wt)
        print(k,len(boards),len(rep),terminal,c1,c2,len(boards)<<k,z1,z2,flush=True)
        total+=len(boards)<<k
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
        return int(tab[r,j])>>16, tuple(i for i in range(16) if (int(tab[r,j])>>i)&1)
    print("total labelled positions",total)
    print("value Red-Blue",value(0,0))
    print("fixed openings Blue-Red",[value(1<<i,0) for i in range(m)])
    if n==1:
        return
    print("unrestricted all-Blue pairs",sorted(Counter(
          value((1<<i)|(1<<j),0) for i,j in combinations(range(m),2)).items()))

    def options(s,a):
        occ=[i for i in range(m) if (s>>i)&1]
        emp=[i for i in range(m) if not (s>>i)&1]
        for old in [-1]+occ:
            d = 0 if old<0 else 1<<old
            for xy in combinations(emp,1+(old>=0)):
                t=(s^d)|sum(1<<x for x in xy)
                if labels[t]:
                    b=(s^a)&t
                    yield t,b,old,xy,value(t,b)
    def form(x):
        return "-" if x<0 else chr(65+x)
    def fmt(a):
        return "".join(form(x) for x in sorted(a))
    def show(s):
        return fmt(j for j in range(m) if s>>j&1) or "-"
    def choose(s,a,goal):
        v,ls=value(s,a)
        cands=[]
        for t,b,x,xy,(nv,nl) in options(s,a):
            if -nv!=v or goal not in nl:
                continue
            key=(-len(nl), x<0 or bool(a & (1<<x)), x, xy)
            if s==0:
                key=(xy!=(12,), key)
            if s==(1<<12):
                key=(xy!=(0,24), key)
            cands.append((key,t,b,x,xy,nl))
        return min(cands)
    paths={}
    for goal in (11,13,15):
        s=a=0
        path=[]
        print("goal",goal)
        print("ply player remove add Red Blue remaining-optimal-sizes")
        for k in range(1,goal+1):
            _,s,a,x,xy,nl=choose(s,a,goal)
            r=(s^a) if k%2 else a
            print(k,"R" if k%2 else "B",form(x),fmt(xy),show(r),show(s^r),nl)
            path.append((form(x),fmt(xy)))
        if list(options(s,a)) or 2*r.bit_count()-goal!=-1:
            raise ArithmeticError("bad path")
        paths[goal]=path
    pre=0
    while pre<11 and len({p[pre] for p in paths.values()})==1:
        pre+=1
    print("common prefix length",pre)


if __name__=="__main__":
    solve(5)
