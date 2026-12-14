"""Independent retrograde calculation. No spatial symmetry and no move lists.
The index of a colouring is always its Red subset. The payoff is always Red-Blue.
The three passes implement the linear-time factorisation in the paper.
Usage: python factored.py 5. Peak memory is about 6 GiB on side five.
"""
import sys
import numpy as np
from numba import njit, prange

LOW = -60


def generate(n):
    """Build legal masks row by row. Test the middle row of each triple."""
    w = 1 << n
    rank = np.full(1 << (n*n), -1, np.int32)
    # For each internal or boundary row, precompute allowable successors.
    tables = {}
    for layer in range(n):
        d = 1 + int(layer > 0) + int(layer < n-1)
        if d in tables:
            continue
        lookup = {}
        for top in range(w):
            for row in range(w):
                tests=[]
                for i in range(n):
                    if row & (1<<i):
                        strip = (7 << i) >> 1 & (w-1)
                        capacity = (d*strip.bit_count() - 1)//2
                        limit = capacity+1-(top & strip).bit_count()-(row & strip).bit_count()
                        tests.append((strip,limit))
                lookup[top,row] = [b for b in range(w) if all(
                    (b & strip).bit_count() <= lim for strip,lim in tests)]
        tables[d] = lookup
    rows = list(range(w))
    for i in range(n):
        d = 1+int(i>0)+int(i+1<n)
        ll = tables[d]
        out = []
        for s in rows:
            a = ((s >> ((i-1)*n)) & (w-1)) if i else 0
            r = (s >> (i*n)) & (w-1)
            if i+1 == n:
                if 0 in ll[a,r]:
                    out.append(s)
            else:
                out.extend(s | (b << ((i+1)*n)) for b in ll[a,r])
        rows = out
    sets = [[] for _ in range(n*n+1)]
    for s in rows:
        sets[s.bit_count()].append(s)
    ans = []
    for ss in sets:
        if not ss:
            break
        arr = np.array(ss,dtype=np.int32)
        rank[arr] = np.arange(len(arr),dtype=np.int32)
        ans.append(arr)
    return ans,rank


@njit(inline="always")
def insert(t, cut, red):
    # Insert a new colour bit at the rank represented by cut.
    return t + (t & (-cut)) + red*cut


@njit(parallel=True)
def single(ss, index, m, k, values):
    """Best and runner-up among single additions at different sites."""
    red = 1 - k%2
    sign = 2*red-1
    width = 1<<k
    a = np.full((len(ss),width), LOW, np.int8)
    b = np.full_like(a,LOW)
    arg = np.full_like(a,-1)
    for i in prange(len(ss)):
        s = np.int64(ss[i])
        cut = 1
        for y in range(m):
            if (s >> y) & 1:
                cut *= 2
                continue
            target = index[s + (1<<y)]
            if target < 0:
                continue
            for t in range(width):
                v = sign*values[target,insert(t,cut,red)]
                if v > a[i,t]:
                    b[i,t] = a[i,t]
                    a[i,t] = v
                    arg[i,t] = y
                elif v > b[i,t]:
                    b[i,t] = v
    return a,b,arg


@njit(parallel=True)
def pair(ww,index,m,k,one,two,arg):
    """For W of size k-1, summarise all pairs and all single-site exclusions."""
    red = 1 - k%2
    width = 1<<(k-1)
    best = np.full((len(ww),width),LOW,np.int8)
    p = np.full_like(best,-1)
    q = np.full_like(best,-1)
    ex_p = np.full_like(best,LOW)
    ex_q = np.full_like(best,LOW)
    for i in prange(len(ww)):
        s = np.int64(ww[i])
        cut = 1
        for z in range(m):
            if (s>>z)&1:
                cut *= 2
                continue
            u = index[s+(1<<z)]
            if u<0:
                continue
            for t in range(width):
                l=insert(t,cut,red)
                v=one[u,l]
                if v > best[i,t]:
                    best[i,t]=v
                    p[i,t]=z
                    q[i,t]=arg[u,l]
        cut=1
        for z in range(m):
            if (s>>z)&1:
                cut *= 2
                continue
            u=index[s+(1<<z)]
            if u<0:
                continue
            for t in range(width):
                l=insert(t,cut,red)
                y=arg[u,l]
                a=one[u,l]
                b=two[u,l]
                x1=p[i,t]
                x2=q[i,t]
                if z!=x1:
                    v=b if y==x1 else a
                    if v>ex_p[i,t]:
                        ex_p[i,t]=v
                if z!=x2:
                    v=b if y==x2 else a
                    if v>ex_q[i,t]:
                        ex_q[i,t]=v
    return best,p,q,ex_p,ex_q


@njit(parallel=True)
def combine(ss,index,m,k,out,best,p,q,ex_p,ex_q):
    """Combine direct placements with every deletion and its best legal pair."""
    width=1<<k
    sign=1-2*(k%2)
    terminal=np.zeros(len(ss),np.int8)
    for i in prange(len(ss)):
        s=np.int64(ss[i])
        cut=1
        for x in range(m):
            if not (s >> x)&1:
                continue
            u=index[s-(1<<x)]
            for t in range(width//2):
                v=best[u,t]
                if p[u,t]==x:
                    v=ex_p[u,t]
                elif q[u,t]==x:
                    v=ex_q[u,t]
                j=insert(t,cut,0)
                if v>out[i,j]:
                    out[i,j]=v
                if v>out[i,j+cut]:
                    out[i,j+cut]=v
            cut*=2
        if out[i,0]==LOW:
            terminal[i]=1
            out[i,0]=-k
            for u in range(1,width):
                out[i,u]=out[i,u & (u-1)]+2
        else:
            for u in range(width):
                out[i,u]*=sign
    return out,terminal


def main(n):
    if n not in range(1,6):
        raise ValueError(n)
    layers,index=generate(n)
    print("side",n,"capacity",len(layers)-1)
    print("k occupancy terminal colourings mover_value_sum squared_sum")
    val=np.empty((0,0),np.int8)
    early={}
    for k in range(len(layers)-1,-1,-1):
        ss=layers[k]
        a,b,y=single(ss,index,n*n,k,val)
        del val
        if k:
            summary=pair(layers[k-1],index,n*n,k,a,b,y)
            del b,y
            val,term=combine(ss,index,n*n,k,a,*summary)
            del summary
        else:
            val=a
            term=np.zeros(1,dtype=np.int8)
        del a
        if val.min()<-n*n or val.max()>n*n:
            raise ArithmeticError("invalid score")
        print(k,len(ss),int(term.sum()),val.size,int(val.sum())*(1-2*(k%2)),
              int(np.einsum('ij,ij->',val,val,dtype=np.int64)),flush=True)
        if k<=2:
            early[k]=val
    print("value Red-Blue",int(val[0,0]))
    print("fixed openings Red-Blue",[int(early[1][index[1<<j],1]) for j in range(n*n)])
    if n>=2:
        print("first two occupied cells i < j, Red-Blue in cases BB, RB, BR, RR")
        for i in range(n*n):
            for j in range(i+1,n*n):
                print(i,j,*map(int,early[2][index[(1<<i)+(1<<j)]]))


if __name__=="__main__":
    main(int(sys.argv[1]))
