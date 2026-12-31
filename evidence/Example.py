"""Independent check of the background examples in Theorem.md, Section 5."""
from collections import defaultdict
from itertools import combinations
import json


def key(edges):
    return tuple(sum(v in e for e in edges) for v in "123456")


def components(fibre):
    # Simple, binary states have the same degree vector. A symmetric
    # difference of size four then consists of one alternating square.
    pending = set(fibre)
    sizes = []
    while pending:
        todo = [pending.pop()]
        size = 0
        while todo:
            G = todo.pop()
            size += 1
            neighbors = {H for H in pending if len(G ^ H) == 4}
            pending.difference_update(neighbors)
            todo.extend(neighbors)
        sizes.append(size)
    return sorted(sizes)


def check():
    support = [''.join(e) for e in combinations("123456", 2)
               if ''.join(e) not in {"14", "25", "36"}]
    assert len(support) == 12
    fibres = defaultdict(list)
    for size in (3, 5, 6):
        for edges in combinations(support, size):
            fibres[key(edges)].append(frozenset(edges))
    plus = frozenset(("12", "34", "56"))
    minus = frozenset(("16", "23", "45"))
    result = {}
    for name, common, expected in [
            ("bare", set(), (1, 1, 1, 1, 1, 1)),
            ("Ogawa_Figure_1", {"26", "35"}, (1, 2, 2, 1, 2, 2)),
            ("saturated", {"13", "15", "35"}, (3, 1, 3, 1, 3, 1))]:
        X, Y = plus | common, minus | common
        assert key(X) == key(Y) == expected
        F = fibres[expected]
        assert X in F and Y in F and len(X ^ Y) == 6
        cc = components(F)
        if name == "bare":
            assert cc == [8]
        if name == "Ogawa_Figure_1":
            assert cc == [8]
            state = Y
            for rem, add in [({"16", "45"}, {"15", "46"}),
                             ({"15", "26"}, {"12", "56"}),
                             ({"23", "46"}, {"26", "34"})]:
                assert rem <= state and add <= set(support) - state
                assert len(set("".join(rem))) == 4
                assert set("".join(rem)) == set("".join(add))
                state = (state - rem) | add
                assert key(state) == expected and state in F
            assert state == X
        if name == "saturated":
            assert cc == [1, 1]
        result[name] = dict(common=sorted(common), degrees=expected, edges=len(X),
                            states=len(F), components=cc)
    small = [F for k, F in fibres.items() if sum(k) == 6]
    assert sum(map(len, small)) == 220
    assert all(len(components(F)) == 1 for F in small)
    return dict(examples=result, mass_three_fibres=len(small), mass_three_states=220)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print(json.dumps(check(), indent=2))
