"""Independent set-based proof of the 4 x 4 counterexample. Python 3.10+.

Each word is a list of occupied squares. After a slash are extra occupied
squares that must be RED. Before the slash the colours are unrestricted.
The coordinates are 0, 1, ..., 9, A, ..., F in row-major order.
No files, external packages, optimiser, game search or randomness are used.
"""
from collections import Counter
from itertools import combinations

WORDS = {
    0: [""],
    2: ["3C"],
    4: """036C 36C/1 03C/7""".split(),
    6: """3468C/1 036C/19 039C/47 03579C 0379AC 036BC/4 056BC/2
          0379C/B 036CF/8 0369CF""".split(),
    8: """02469ABC 02468ABD 03468ABD 0136ABCD 0346ABCD 0356ABCD
          01379BCE 03479BCE 03579BCE 03568ACF 03478ACF""".split(),
}

Q = frozenset(range(16))
near = {i: frozenset(j for j in Q if i != j and abs(i//4-j//4) <= 1
                     and abs(i%4-j%4) <= 1) for i in Q}


def require(condition, *context):
    if not condition:
        raise ValueError(context)


def legal(s):
    return all(len(s & near[i]) <= len(near[i] - s) for i in s)


def decode(word):
    a, _, b = word.partition("/")
    s = frozenset(int(x, 16) for x in a+b)
    r = frozenset(int(x, 16) for x in b)
    require(len(s) == len(a+b) and legal(s), "bad pattern", word)
    return s, r


def images(s, r):
    for _ in range(4):
        yield s, r
        yield frozenset(x ^ 3 for x in s), frozenset(x ^ 3 for x in r)
        s, r = [frozenset(4*(x%4) + 3-x//4 for x in u) for u in (s, r)]


def label(s):
    return ''.join(format(i, 'X') for i in sorted(s))


REP = {k: [decode(a) for a in words] for k, words in WORDS.items()}
FAM = {k: {pair for s, r in rep for pair in images(s, r)}
       for k, rep in REP.items()}


def replies(s, r, t):
    """Given certified pattern (s,r) and Red's result t, yield Blue's targets."""
    known_red = (t & r) | (t - s)
    for u, p in FAM[len(s) + 2]:
        removed = t - u
        if len(removed) == 1 and (removed | p) <= known_red:
            yield u, p


def verify():
    layer = {k: [s for c in combinations(range(16), k) if legal(s := frozenset(c))]
             for k in range(17)}
    print("Legal occupancy counts:", [len(v) for v in layer.values()])
    require(max(k for k in layer if layer[k]) == 9, "capacity")
    print("P(4) = 9; sample =", label(layer[9][0]))
    print("k  patterns  images   Rule I  Rule II  covered  missed  min_replies")
    for k in [0, 2, 4, 6]:
        one = two = hit = 0
        minimum = len(FAM[k+2])
        for s, r in REP[k]:
            require(len(s) == k, "size", s)
            count = 0
            for t in layer[k+1]:
                if len(s-t) > 1:
                    continue
                count += 1
                one += s <= t
                two += not (s <= t)
                n = sum(1 for _ in replies(s, r, t))
                require(n > 0, "uncovered", s, r, t)
                hit += 1
                minimum = min(minimum, n)
            require(count > 0, "premature termination", s)
        print(f"{k:1} {len(REP[k]):9} {len(FAM[k]):7} {one:8} {two:8}"
              f" {hit:8} {one+two-hit:7} {minimum:12}")
    dist = Counter(min(len(s-u) for u in layer[9]) for s in layer[8])
    print("8-board distances to layer 9:", sorted(dist.items()))
    print("Terminal 8-boards:", sum(n for d, n in dist.items() if d >= 2))
    for s, r in FAM[8]:
        require(len(s) == 8 and not r, "terminal pattern", s, r)
        require(all(len(s-u) >= 2 for u in layer[9]), "not terminal", s)
    print("Verified terminal patterns:", len(REP[8]), "images:", len(FAM[8]))
    print("PASS. Blue forces an 8-prisoner terminal board with at least 5 blue.")

    # Independent small bound on Red's losses. Check every possible removal.
    for k in [2, 4, 6]:
        targets = set(layer[k+1])
        histogram = Counter()
        exceptions = set()
        for s in layer[k]:
            guards = Q - s
            blocked = frozenset(x for x in s if not any(
                ((s-{x}) | {a, b}) in targets for a, b in combinations(guards, 2)))
            histogram[len(blocked)] += 1
            if blocked:
                exceptions.add(min((label(u), label(v)) for u, v in images(s, blocked)))
        print(f"k={k} blocked counts:", sorted(histogram.items()),
              "exception orbits:", sorted(exceptions))
        require(max(histogram) <= int(k == 6), "blocked removal", k)
    print("PASS. Red can keep the loss to at most two after every first move.")


if __name__ == "__main__":
    verify()
