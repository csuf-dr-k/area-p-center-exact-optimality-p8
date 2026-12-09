"""Untrusted generator (2026-12-03, formal assembly): exact certificate of the ROOT-TO-FRONTIER skeleton.

Replays the pre-order frontier trace of the C++ engine (`discovery/loc8r front CONSTS 10 FILE ...`):
every pre-node is closed with gen8's exact node test where the C++ engine closed it (witness, empty,
anchor exclusion, Lagrangian leaf; fallback splits otherwise), split at the C++ split value otherwise,
and every frontier leaf j becomes the region instruction ('R', j).  The REGIONS are the exact boxes
reached at the frontier leaves (`front`), not the C++ boxes: the C++ engine contracts with
TAU = fl(R_MS + 1e-9) < Ln/Ld = 0.260300107, so its boxes can be a few units of 2^-30 too tight for
the Lean threshold.  `inC[j]` records whether exact leaf j lies inside int_box(C++ box j) (the rounding
used for the pilot subtree roots), in which case a pilot certificate of subtree j applies directly.

usage: python3 -I genskel.py CONSTS FRONT_FILE out.pkl
"""
import sys, os, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen8 as G

def root_box(lo, hi):
    return G.int_box(lo, hi)

def parse(tr):
    out = []
    for t in tr:
        if t[0] == 'S':
            q, v = t[1:].split(':'); out.append(('S', int(q), float(v)))
        elif t[0] == 'F': out.append(('F', int(t[1:])))
        else: out.append((t,))
    return out

class Skel:
    def __init__(self, tr, front):
        self.tr = tr; self.front = front; self.ins = []; self.st = {}; self.leaf = []; self.inC = []
    def bump(self, k): self.st[k] = self.st.get(k, 0) + 1
    def solve(self, B, pos):
        tok = self.tr[pos]
        if tok[0] == 'F':
            j = tok[1]
            assert j == len(self.leaf)
            self.leaf.append(tuple(tuple(b) for b in B))           # exact frontier box j (a region)
            self.inC.append(G.boxSub(B, self.front[j]))             # inside int_box(C++ frontier box j)?
            self.ins.append(('R', j)); self.bump('R')
            return pos + 1
        want = tok[0] == 'G'
        pre, ok, B = G.close_node(B, want_leaf=want or tok[0] != 'S')
        self.ins.extend(pre)
        for I in pre: self.bump(I[0])
        if ok:
            return G.skip(self.tr, pos) if tok[0] != 'S' else self.skip_front(pos)
        if tok[0] == 'S':
            f, a, m, b1, b2 = G.split_box(B, tok[1], int(round(tok[2] * G.SC)))
            self.ins.append(('S', f, a, m)); self.bump('S')
            p = self.solve(b1, pos + 1)
            return self.solve(b2, p)
        # C++ closed this pre-node but the exact test did not: unguided exact subtree
        self.bump('fallback')
        g = G.Gen([]); g.solve(B, None); self.ins.extend(g.ins)
        for I in g.ins: self.bump(I[0])
        return pos + 1
    def skip_front(self, pos):
        # node closed exactly although C++ split it: skip its subtree in the trace (frontier leaves unused)
        def sk(p):
            if self.tr[p][0] == 'S': return sk(sk(p + 1))
            return p + 1
        return sk(pos)

if __name__ == '__main__':
    consts, frontf, out = sys.argv[1:4]
    lines = open(frontf).read().split('\n')
    rv = [float(x) for x in lines[0].split()[1:]]
    root = root_box(rv[:16], rv[16:])
    tr = parse(lines[1].split()[1:])
    front = []
    for l in lines[2:]:
        if l.startswith('BOX'):
            v = [float(x) for x in l.split()[1:]]; front.append(G.int_box(v[:16], v[16:]))
    sys.setrecursionlimit(100000)
    s = Skel(tr, front)
    end = s.solve(root, 0)
    print('trace consumed', end, 'of', len(tr))
    print('stats', s.st)
    print('frontier leaves inside int_box(C++ box):', sum(s.inC), 'of', len(s.inC))
    pickle.dump({'root': root, 'cfront': front, 'front': s.leaf, 'inC': s.inC, 'ins': s.ins, 'st': s.st}, open(out, 'wb'))
