"""Check all published summaries against saved full transcripts; no dependencies."""
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent


def read(file):
    return (HERE/file).read_text(encoding="utf-8-sig").splitlines()


def check(x,message):
    if not x:
        raise ValueError(message)


def verify_data(n):
    simple=read(f"direct{n}.txt")
    second=read(f"factor{n}.txt")
    both=read(f"audit{n}.txt")
    maximum={4:9,5:15}[n]
    L=M=reachable_edges=incidences=0
    term={}
    for i in range(2,maximum+3):
        k,l,rep,t,a,b,h,s,q=map(int,simple[i].split())
        check(k==maximum+2-i and (l<<k)==h, "layer size")
        check(list(map(int,second[i].split()))==[k,l,t,h,s,q], "layer aggregates")
        check(list(map(int,both[i].split()))==[k,l,t,h,0], "pointwise comparison")
        if t:
            term[k]=t
        M+=h
        L+=l
        reachable_edges+=(a+b)*((1<<k)-int(k>0))
        incidences+=k*h//2
    print("side",n,"occupancies",L,"labelled",M,"reachable",M-L+1)
    print("terminals",term,"reachable moves",reachable_edges,"incidences",incidences)
    check(term==({9:16,8:224} if n==4 else {15:2,14:554,13:2425,12:93,11:8}),"terminal counts")
    check(simple[maximum+4]==second[maximum+3]=="value Red-Blue "+str(n-6),"root value")
    check(simple[maximum+5]==second[maximum+4]=="fixed openings Red-Blue "+str([n-6]*(n*n)), "opening value")
    vs={}
    for line in second[maximum+6:]:
        a,b,bb,rb,br,rr=map(int,line.split())
        vs[a,b]=bb
        check(rb==br==n-4, "Rule I")
    check(len(vs)==n*n*(n*n-1)//2,"missing pairs")
    print("all-blue pairs",sorted(Counter(vs.values()).items()))
    if n==4:
        check(Counter(vs.values())=={-2:40,-1:80}, "four-board pairs")
        for a in range(16):
            c=sum(1 for pair,z in vs.items() if a not in pair and z==-2)
            check(c==[33,38,31][int(a//4 in (0,3))+int(a%4 in (0,3))],"opening class")
        return
    corners={0,4,20,24}
    D=corners|{i for i in range(25) if i//5==2 or i%5==2}
    goals=read('goals5.txt')
    check(goals[17]=='root flags 40815' and goals[18]=='one-square flags '+str([40815]*25),'guarantees')
    for line in goals[20:-1]:
        a,b,bits=map(int,line.split())
        inside={a,b}<=D
        check(vs[a,b]==(-1 if inside else 0),'winning pair graph')
        check(bits==(40815 if {a,b}<=corners else 40813 if inside else 48960),'strategy masks')
    check(len(goals[20:-1])==300,'missing goals')
    check(read("independent5.txt")[-1]=="PASS","independent strategic tests")


def valid(s):
    for i in s:
        neighbours={j for j in range(25) if max(abs(i//5-j//5),abs(i%5-j%5))==1}
        if len(neighbours & s)>len(neighbours-s):
            return False
    return True


def decode(s):
    return {ord(ch)-65 for ch in s if ch!='-'}


def paths():
    lines=read("spectra5.txt")
    check("value Red-Blue (-1, (11, 13, 15))" in lines,"optimal lengths")
    check("unrestricted all-Blue pairs [((-1, (11, 13, 15)), 78), ((0, (12, 14)), 222)]" in lines,"spectrum by pair")
    out={}
    for k in [11,13,15]:
        i=lines.index("goal "+str(k))+2
        R,B=set(),set()
        moves=[]
        for j,line in enumerate(lines[i:i+k],1):
            m,who,x,y,r,b,_=line.split(maxsplit=6)
            old,new=decode(x),decode(y)
            check(who==("R" if j%2 else "B") and int(m)==j, "turn")
            check(old<=(R|B) and not new&(R|B) and len(old)<=1 and len(new)==len(old)+1, "move")
            R-=old
            B-=old
            if who=="R":
                R|=new
            else:
                B|=new
            check(R==decode(r) and B==decode(b) and valid(R|B), "colour update")
            moves.append((x,y))
        s=R|B
        free=set(range(25))-s
        check(len(R)-len(B)==-1 and not any(valid(s|{j}) for j in free),"terminal I")
        check(not any(valid((s-{x})|set(uv)) for x in s for uv in combinations(free,2)),"terminal II")
        out[k]=(moves,R,B)
    check(out[11][0][:9]==out[13][0][:9]==out[15][0][:9],"common prefix")
    return out


def larger_boards():
    rows=read("transfer.txt")
    independent=read("frontier.txt")
    check(len(rows)==20 and independent[-1]=="PASS","transfer length")
    for n in range(1,11):
        c=list(map(int,rows[2*n-1].split()[1:]))
        L=sum(c)
        M=sum(t<<k for k,t in enumerate(c))
        check(c[:2]==[1,n*n],"constant and linear terms")
        check(len(c)-1==[0,1,2,6,9,15,22,28,39,49,59][n],"degree")
        total=f"L {L} M {M} reachable {M-L+1}"
        check(rows[2*n-2]==f"side {n} capacity {len(c)-1} "+total,"transfer total")
        check(independent[n-1]==f"side {n} "+total,"frontier total")
        if n in (4,5):
            allsets=read(f"direct{n}.txt")
            check(c==[int(row.split()[1]) for row in allsets[2:len(c)+2]][::-1],"small coefficients")
    print("Matched distribution checks through side 10")


if __name__=="__main__":
    larger_boards()
    for n in (4,5):
        verify_data(n)
    for k,(p,r,b) in paths().items():
        print(k,len(r),len(b),p)
    print("PASS")
