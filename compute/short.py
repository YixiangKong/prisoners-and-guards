from itertools import combinations as C
if not __debug__:
    raise RuntimeError("Run without -O")
X = set(range(16))
N = [{j for j in X if max(abs(i//4-j//4), abs(i%4-j%4)) == 1}
     for i in range(16)]
def valid(s):
    return all(len(s & N[i]) <= len(N[i] - s) for i in s)
L = [[set(a) for a in C(X,k) if valid(set(a))] for k in range(17)]
assert len(L[9]) == 16 and not any(L[10:])
def read(w):
    a, _, b = w.partition('/')
    return {int(i,16) for i in a+b}, {int(i,16) for i in b}
def orbit(s,r):
    for _ in range(4):
        yield s,r
        yield {i^3 for i in s}, {i^3 for i in r}
        s,r = [{4*(i%4)+3-i//4 for i in a} for a in (s,r)]
W = ['3C', '036C 36C/1 03C/7',
     '3468C/1 036C/19 039C/47 03579C 0379AC 036BC/4 '
     '056BC/2 0379C/B 036CF/8 0369CF',
     '02469ABC 02468ABD 03468ABD 0136ABCD 0346ABCD 0356ABCD '
     '01379BCE 03479BCE 03579BCE 03568ACF 03478ACF']
A = [[read('')]] + [list(map(read,w.split())) for w in W]
for j in range(4):
    targets = [p for a in A[j+1] for p in orbit(*a)]
    n = 0
    for s,r in A[j]:
        assert len(s) == 2*j and valid(s)
        moves = [t for t in L[2*j+1] if len(s-t) <= 1]
        assert moves
        n += len(moves)
        for t in moves:
            red = (t-s) | (r&t)
            assert any(len(t-u) == 1 and ((t-u)|p) <= red
                       for u,p in targets)
    print(2*j,n)
for s,r in A[4]:
    assert len(s) == 8 and valid(s) and not r
    assert all(len(s-u) >= 2 for u in L[9])
for k in (2,4,6):
    for s in L[k]:
        blocked = [x for x in s if not any(valid((s-{x}) | set(a))
                   for a in C(X-s,2))]
        assert len(blocked) <= int(k == 6)
print("PASS")
