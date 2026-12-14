"""Count the legal occupancies by population. Python 3.10+, standard library.
A row is a bit mask. A set of rows is also a bit mask, with bit c denoting row c.
In each weight the coefficients of F(z) use base 2**(n*n+1). There is no carry.
"""
import sys


def counts(n):
    w=1<<n
    all_rows=(1<<w)-1
    cells=[(7<<j)>>1 & (w-1) for j in range(n)]
    window=[[ (x & mask).bit_count() for x in range(w)] for mask in cells]
    # compatible[j][r] encodes the possible next rows with <= r ones at j and its neighbours.
    compatible=[[sum(1<<c for c in range(w) if v[c]<=r) for r in range(4)] for v in window]
    shifts=[x.bit_count()*(n*n+1) for x in range(w)]
    def bands(b,d):
        return [(j,(d*cells[j].bit_count()-1)//2+1-window[j][b])
                for j in range(n) if b>>j&1]
    def allowed(a,tests):
        ok=all_rows
        for j,capacity in tests:
            budget=capacity-window[j][a]
            if budget<0:
                return 0
            if budget<3:
                ok &= compatible[j][budget]
        return ok

    # table[b][a] records the last row b and penultimate row a.
    table=[{0:1<<shifts[b]} for b in range(w)]
    for i in range(n):
        d=1+(i>0)+(i+1<n)
        dst=[{} for _ in range(w)]
        total=0
        for b,incoming in enumerate(table):
            tests=bands(b,d)
            if i+1==n:
                total+=sum(weight for a,weight in incoming.items() if allowed(a,tests)&1)
                continue
            grouped={}
            for a,weight in incoming.items():
                mask=allowed(a,tests)
                if mask:
                    grouped[mask]=grouped.get(mask,0)+weight
            acc=[0]*w
            for mask,weight in grouped.items():
                while mask:
                    bit=mask & -mask
                    c=bit.bit_length()-1
                    acc[c]+=weight
                    mask-=bit
            for c,z in enumerate(acc):
                if z:
                    dst[c][b]=z<<shifts[c]
        table=dst
    out=[]
    while total:
        out.append(total & ((1<<(n*n+1))-1))
        total >>= n*n+1
    return out


if __name__=="__main__":
    last=int(sys.argv[1]) if len(sys.argv)>1 else 10
    for n in range(1,last+1):
        f=counts(n)
        L=sum(f)
        M=sum(x<<k for k,x in enumerate(f))
        if f[:2]!=[1,n*n] or sum(f)>1<<(n*n):
            raise ArithmeticError("invalid coefficients")
        print("side",n,"capacity",len(f)-1,"L",L,"M",M,"reachable",M-L+1,flush=True)
        print("coefficients",*f,flush=True)
