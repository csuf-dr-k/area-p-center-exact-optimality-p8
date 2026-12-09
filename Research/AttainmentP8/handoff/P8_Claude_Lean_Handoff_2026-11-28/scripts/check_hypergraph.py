#!/usr/bin/env python3
"""Independent exploratory finite hypergraph p-colorability checker.

The input JSON is {"n": <number of vertices>, "p": <colors>,
"edges": [[vertex indexes], ...]}. It checks only COMBINATORICS.
It does not certify geometry and is not a Lean proof.

Usage:
  python scripts/check_hypergraph.py cert.json
  python scripts/check_hypergraph.py --selftest
"""
import itertools
import json
import sys


def colorability(n, p, raw_edges):
    if not 1 <= p or n < 0:
        raise ValueError("Require p>=1 and n>=0")
    edges = [tuple(sorted(set(e))) for e in raw_edges]
    for e in edges:
        if len(e) < 1 or any(v < 0 or v >= n for v in e):
            raise ValueError("Invalid vertex in edge or empty edge")
    # Prioritize vertices incident to many edges. Fixed order ensures symmetry
    # breaking by canonical first use of color names is complete.
    degree = [0] * n
    for edge in edges:
        for v in edge:
            degree[v] += 1
    order = sorted(range(n), key=lambda v: (-degree[v], v))
    incident = [[] for _ in range(n)]
    for edge in edges:
        for v in edge:
            incident[v].append(edge)
    col = [-1] * n
    nodes = [0]

    def backtrack(depth, used):
        nodes[0] += 1
        if depth == n:
            return col.copy()
        v = order[depth]
        # Color labels are interchangeable; use the existing labels and
        # at most one new label. This does not eliminate any color partition.
        for c in range(min(used + 1, p)):
            col[v] = c
            ok = True
            for e in incident[v]:
                if all(col[u] == c for u in e):
                    ok = False
                    break
            if ok:
                sol = backtrack(depth + 1, max(used, c + 1))
                if sol is not None:
                    return sol
        col[v] = -1
        return None

    ans = backtrack(0, 0)
    return ans, nodes[0]


def main():
    if len(sys.argv) == 2 and sys.argv[1] == "--selftest":
        # Toy K9 is 9-chromatic; not a geometric witness for p=8.
        K9 = list(itertools.combinations(range(9), 2))
        assert colorability(9, 8, K9)[0] is None
        assert colorability(9, 9, K9)[0] is not None
        print("SELFTEST PASS: abstract K9 requires 9 colors. NO p=8 geometric claim.")
        return
    if len(sys.argv) != 2:
        raise SystemExit("Usage: check_hypergraph.py <json> | --selftest")
    d = json.load(open(sys.argv[1], encoding="utf-8"))
    ans, nodes = colorability(int(d["n"]), int(d["p"]), d["edges"])
    print("Search nodes:", nodes)
    if ans is None:
        print("COMBINATORIAL DIAGNOSTIC: no proper p-coloring found by exhaustive search")
        print("Not a geometric certificate; reproduce in Lean with checked data and proof.")
    else:
        print("COLORABLE: a valid p-coloring was found:", ans)


if __name__ == "__main__":
    main()
