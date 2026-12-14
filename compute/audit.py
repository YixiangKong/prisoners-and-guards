"""Compare the scores, state by state, between the two independent recursions.
Run with a side length in 1..5. No hashes are used for score comparisons.
"""
import sys
import numpy as np
from numba import njit, prange
import solve as direct
import factored as alt


@njit(parallel=True)
def differences(ss, index, perm, reps, direct_tab, alt_tab, k, m):
    errors = np.zeros(len(ss),np.int64)
    for i in prange(len(ss)):
        s = np.int64(ss[i])
        code = index[s]
        row = code // 8
        transform = code % 8
        rep = reps[row]
        a = np.empty(k,np.int64)
        p=0
        for x in range(m):
            if s & (1<<x):
                y = perm[transform,x]
                j = 0
                for z in range(y):
                    if rep & (1<<z):
                        j += 1
                a[p] = 1 << j
                p += 1
        # Convert fixed Red labels to local mover labels on the representative.
        lookup = np.empty(1<<k,np.int64)
        lookup[0] = 0
        for l in range(k):
            for b in range(1<<l):
                lookup[(1<<l)+b] = lookup[b] | a[l]
        for r in range(1<<k):
            u = lookup[r]
            if k%2:
                u ^= (1<<k)-1
            score = (1-2*(k%2))*direct_tab[row,u]
            if score != alt_tab[i,r]:
                errors[i]+=1
    return errors.sum()


def run(n):
    m=n*n
    adj=np.array([sum(1<<j for j in range(m) if j!=i
                  and abs(i//n-j//n)<2 and abs(i%n-j%n)<2)
                  for i in range(m)],np.int64)
    cap=np.array([int(z).bit_count()//2 for z in adj],np.int64)
    dlabels=direct.layers(adj,cap)
    alayers,arank=alt.generate(n)
    if int(dlabels.max())!=len(alayers) or (dlabels!=0).sum()!=sum(map(len,alayers)):
        raise ValueError("different legal board counts")
    perm=direct.permutations(n,False)
    inv=np.array([next(i for i,q in enumerate(perm) if np.all(q[p]==np.arange(m)))
                  for p in perm],dtype=np.int64)
    index=np.full(1<<m,-1,np.int32)
    old_reps=np.empty(0,np.int64)
    dt=np.empty((0,1),np.int8)
    at=np.empty((0,1),np.int8)
    print("side",n)
    print("k occupancy terminal colourings discrepancies")
    checked = 0
    for k in range(len(alayers)-1,-1,-1):
        ss=alayers[k]
        if np.any(dlabels[ss]!=k+1) or not np.all(arank[ss]==np.arange(len(ss))):
            raise ValueError("different legal board lists")
        # Direct solver uses its own sorted enumeration of the orbits.
        boards=np.flatnonzero(dlabels==k+1).astype(np.int64)
        reps,wt=direct.orbits(boards,perm,inv,index)
        dt,counts=direct.previous(k,reps,dt,old_reps,index,perm)
        old_reps=reps
        z,t,y=alt.single(ss,arank,m,k,at)
        del at
        if k:
            aux=alt.pair(alayers[k-1],arank,m,k,z,t,y)
            del t,y
            at,terminal=alt.combine(ss,arank,m,k,z,*aux)
            del aux
        else:
            at=z
            terminal=np.zeros(1,dtype=np.int8)
        del z
        if not np.all(terminal==np.all(counts[index[ss]>>3]==0,axis=1)):
            raise ValueError("different terminal status")
        bad=differences(ss,index,perm,reps,dt,at,k,m)
        print(k,len(ss),int(terminal.sum()),at.size,bad,flush=True)
        if bad:
            raise ValueError("different scores")
        checked+=at.size
    print("PASS",checked,"entries, Red-Blue =",int(at[0,0]))


if __name__=="__main__":
    side=int(sys.argv[1])
    if not 1<=side<=5:
        raise ValueError(side)
    run(side)
