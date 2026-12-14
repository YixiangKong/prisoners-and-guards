"""Fixed-colour, symmetry-free check of strategic claims on the 5 x 5 board.
This uses the two-stage extension tables of factored.py. Each predicate is
evaluated separately, with +1 for Red's objective and -1 for Blue's.
"""
import numpy as np
from numba import njit, prange
from factored import LOW, generate, single, pair, insert

TASKS=("Red forces 13 and d>=-1","Red forces 14 and d>=-2",
       "Blue wins by captures","Blue wins on {13,14} using II",
       "Blue wins on {13,14} by captures")


@njit(parallel=True)
def finish(ss,index,k,task,out,best,p,q,ex_p,ex_q):
    width=1<<k
    sign=1-2*(k%2)
    only_ii=(k%2==1 and task>=2)
    only_red=(only_ii and (task==2 or task==4))
    for i in prange(len(ss)):
        s=np.int64(ss[i])
        # End of play is always tested under the unrestricted rules.
        can_play=out[i,0]!=LOW
        if only_ii:
            for r in range(width):
                out[i,r]=LOW
        cut=1
        for x in range(25):
            if not (s >> x)&1:
                continue
            u=index[s-(1<<x)]
            for t in range(width//2):
                v=best[u,t]
                if p[u,t]==x:
                    v=ex_p[u,t]
                elif q[u,t]==x:
                    v=ex_q[u,t]
                if v!=LOW:
                    can_play=True
                j=insert(t,cut,0)
                # Only j+cut is a parent in which the deleted prisoner was red.
                if not only_red and v>out[i,j]:
                    out[i,j]=v
                if v>out[i,j+cut]:
                    out[i,j+cut]=v
            cut*=2
        if not can_play:
            for r in range(width):
                d=-k
                a=r
                while a:
                    a=a & (a-1)
                    d+=2
                if task==0:
                    good_red = k==13 and d>=-1
                elif task==1:
                    good_red = k==14 and d>=-2
                elif task==2:
                    good_red = d>=0
                else:
                    good_red = d>=0 or (k!=13 and k!=14)
                out[i,r]=1 if good_red else -1
        else:
            for r in range(width):
                # A Blue turn with no policy-compliant move fails Blue's objective.
                out[i,r]=1 if out[i,r]==LOW else sign*out[i,r]
    return out


def run(task, layers, index):
    val=np.empty((0,0),np.int8)
    for k in range(15,0,-1):
        ss=layers[k]
        a,b,y=single(ss,index,25,k,val)
        del val
        all_pairs=pair(layers[k-1],index,25,k,a,b,y)
        del b,y
        val=finish(ss,index,k,task,a,*all_pairs)
        del a,all_pairs
        if k==2 and task>=2:
            corners={0,4,20,24}
            region=corners|{i for i in range(25) if i//5==2 or i%5==2}
            win={int(s) for s,z in zip(ss,val[:,0]) if z<0}
            sites=(corners if task==2 else region if task==3 else set())
            if win!={(1<<i)|(1<<j) for i in sites for j in sites if i<j}:
                raise ValueError("unexpected set of admissible first pairs")
            print("successful all-blue pairs",len(win))
    # On a one-prisoner board the opening prisoner is red.
    answers=[int(val[index[1<<i],1]) for i in range(25)]
    expected=-1 if task in (2,3) else 1
    if answers!=[expected]*25:
        raise ValueError(answers)
    print(TASKS[task], "after all openings", "YES" if task!=4 else "NO", flush=True)


if __name__=="__main__":
    ss,idx=generate(5)
    for goal in range(5):
        run(goal,ss,idx)
    print("PASS")
