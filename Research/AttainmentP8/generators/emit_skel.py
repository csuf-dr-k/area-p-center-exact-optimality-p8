"""Emit the data of the formal assembly (2026-12-03; untrusted, re-checked exactly here and by the kernel):
root box, the 632 frontier boxes, the packed root-to-frontier skeleton certificate (regions = frontier),
and the two acceptance boxes with their symmetry and relabeling.

usage: python3 -I emit_skel.py CONSTS skel.pkl out.lean.part
"""
import sys, os, pickle
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen8 as G

consts, pk, outf = sys.argv[1:4]
d = pickle.load(open(pk, 'rb'))
root, front, ins = d['root'], d['front'], d['ins']
SC = G.SC

# ---------------------------------------------------------------- exact mirror of P8X.runG (stack machine)
def run_check(ins, regs, B0):
    stk = [list(B0)]
    for I in ins:
        assert stk, 'stack empty'
        B = stk.pop(); t = I[0]
        if t == 'W': assert G.inQN(I[1], I[2]) and G.allFar(B, I[1], I[2]), 'W'
        elif t == 'E': assert G.emptyN(B[I[1]]), 'E'
        elif t == 'N': assert G.ancFar(I[1], B[I[1]]), 'N'
        elif t == 'L': assert G.leafOK(B, I[1]), 'L'
        elif t == 'R': assert I[1] < len(regs) and G.boxSub(B, regs[I[1]]), 'R'
        elif t == 'C':
            _, i, px, py, nb = I
            assert G.inQN(px, py) and G.othersFar(B, i, px, py) and G.conValid(B[i], px, py, nb), 'C'
            B = list(B); B[i] = tuple(nb); stk.append(B)
        elif t == 'A':
            _, k, nb = I
            assert G.conValid(B[k], G.ANCN[k][0], G.ANCN[k][1], nb), 'A'
            B = list(B); B[k] = tuple(nb); stk.append(B)
        elif t == 'S':
            _, i, ax, m = I; b = B[i]
            lo = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3])
            up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
            B1 = list(B); B1[i] = lo; B2 = list(B); B2[i] = up
            stk.append(B2); stk.append(B1)          # runG: B1 is processed first
        else: raise Exception('unknown ' + t)
    assert not stk, 'stack not empty'
    return True

# ---------------------------------------------------------------- exact mirror of P8A.rootOK
RT = Fr(260300106, 10 ** 9)
def anchorQ(k): return (Fr(G.ANCN[k][0], SC), Fr(G.ANCN[k][1], SC))
def rootOne(k, b):
    a = anchorQ(k)
    return (b[0] <= SC * max(0, a[0] - RT) and SC * min(1, a[0] + RT) <= b[1] and
            b[2] <= SC * max(0, a[1] - RT) and SC * min(1, a[1] + RT) <= b[3])
def rootOK(B):
    return all(rootOne(k, B[k]) for k in range(7)) and B[7][0] == 0 and SC <= B[7][1] and B[7][2] == 0 and SC <= B[7][3]
def sepOK():
    for i in range(7):
        for j in range(7):
            if i != j:
                a, b = anchorQ(i), anchorQ(j)
                if (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 < Fr(7, 25): return False
    return True

# ---------------------------------------------------------------- acceptance boxes (exact mirror of accOK)
MSC = [(Fr(208603, 10 ** 6), Fr(155694, 10 ** 6)), (Fr(791397, 10 ** 6), Fr(155694, 10 ** 6)),
       (Fr(208603, 10 ** 6), Fr(844306, 10 ** 6)), (Fr(791397, 10 ** 6), Fr(844306, 10 ** 6)),
       (Fr(179393, 10 ** 6), Fr(1, 2)), (Fr(820607, 10 ** 6), Fr(1, 2)),
       (Fr(1, 2), Fr(246782, 10 ** 6)), (Fr(1, 2), Fr(753218, 10 ** 6))]
HB = Fr(1, 400)
def msBox(i): c = MSC[i]; return (c[0] - HB, c[0] + HB, c[1] - HB, c[1] + HB)
def imgRect(g, b):
    x0, x1, y0, y1 = [Fr(v, SC) for v in b]
    return [(x0, x1, y0, y1), (1 - x1, 1 - x0, y0, y1), (x0, x1, 1 - y1, 1 - y0), (1 - x1, 1 - x0, 1 - y1, 1 - y0),
            (y0, y1, x0, x1), (1 - y1, 1 - y0, x0, x1), (y0, y1, 1 - x1, 1 - x0), (1 - y1, 1 - y0, 1 - x1, 1 - x0)][g]
def rectSubQ(a, b): return b[0] <= a[0] and a[1] <= b[1] and b[2] <= a[2] and a[3] <= b[3]
def accOK(A, g, pi): return all(rectSubQ(imgRect(g, A[pi[i]]), msBox(i)) for i in range(8))

acc = []
for ln in open(consts):
    t = ln.split()
    if t and t[0].startswith('ACC') and t[0] != 'ACC' and t[0][3:].isdigit():
        v = [float(x) for x in t[2:]]
        lo, hi, s, perm = v[:16], v[16:32], int(v[32]), [int(x) for x in v[33:41]]
        # inward rounding of the float box to the 2^-30 grid
        A = []
        for f in range(8):
            ax0 = -((-Fr(lo[2 * f]) * SC) // 1); ax1 = (Fr(hi[2 * f]) * SC) // 1
            ay0 = -((-Fr(lo[2 * f + 1]) * SC) // 1); ay1 = (Fr(hi[2 * f + 1]) * SC) // 1
            A.append((int(ax0), int(ax1), int(ay0), int(ay1)))
        inv = [perm.index(i) for i in range(8)]          # pi(i) = labeled facility carrying MS facility i
        gs = [g for g in range(8) if accOK(A, g, inv)]
        assert gs, 'no symmetry accepts ACC%d' % len(acc)
        acc.append((A, gs[0], inv, perm, s))

# ---------------------------------------------------------------- checks
assert sepOK(), 'anchor separation'
assert rootOK(root), 'rootOK'
run_check(ins, front, root)
inside = [[j for j in range(len(front)) if G.boxSub(A, front[j])] for A, *_ in acc]
print('exact checks passed: anchors, rootOK, skeleton (%d instructions, %d regions); acceptance boxes inside frontier boxes %s'
      % (len(ins), len(front), inside))

# ---------------------------------------------------------------- packing (same encoding as emit8.py / P8X.decode3)
def packC(ct):
    kind, fa, fb, fc, side, own, mu = ct; assert 0 < mu < (1 << 48)
    return kind | (fa << 2) | (fb << 5) | (fc << 8) | (side << 11) | (own << 13) | (mu << 16)
def pack(I):
    t = I[0]
    for v in I[1:]:
        if isinstance(v, int): assert 0 <= v < (1 << 32), I
    if t == 'W': return 0 | (I[1] << 4) | (I[2] << 36)
    if t == 'E': return 1 | (I[1] << 4)
    if t == 'C': _, i, px, py, nb = I; return 2 | (i << 4) | (px << 7) | (py << 39) | (nb[0] << 71) | (nb[1] << 103) | (nb[2] << 135) | (nb[3] << 167)
    if t == 'S': return (4 if I[2] else 3) | (I[1] << 4) | (I[3] << 7)
    if t == 'R': return 5 | (I[1] << 4)
    if t == 'N': return 6 | (I[1] << 4)
    if t == 'A': _, k, nb = I; return 8 | (k << 4) | (nb[0] << 7) | (nb[1] << 39) | (nb[2] << 71) | (nb[3] << 103)
    if t == 'L':
        cs = I[1]; assert len(cs) < 256; v = 7 | (len(cs) << 4)
        for k, ct in enumerate(cs): v |= packC(ct) << (12 + 64 * k)
        return v
    raise Exception(t)
# decoding mirror (P8X.decode3) to make sure packing round-trips
def fld(n, off): return (n >> off) & 0xFFFFFFFF
def fld3(n, off): return (n >> off) & 7
def decode(n):
    t = n & 15
    if t == 0: return ('W', fld(n, 4), fld(n, 36))
    if t == 1: return ('E', fld3(n, 4) % 8)
    if t == 2: return ('C', fld3(n, 4) % 8, fld(n, 7), fld(n, 39), (fld(n, 71), fld(n, 103), fld(n, 135), fld(n, 167)))
    if t == 3: return ('S', fld3(n, 4) % 8, False, fld(n, 7))
    if t == 4: return ('S', fld3(n, 4) % 8, True, fld(n, 7))
    if t == 5: return ('R', fld(n, 4))
    if t == 6: return ('N', fld3(n, 4) % 7)
    if t == 8: return ('A', fld3(n, 4) % 7, (fld(n, 7), fld(n, 39), fld(n, 71), fld(n, 103)))
    raise Exception('unexpected tag %d' % t)
packed = [pack(I) for I in ins]
dec = [decode(n) for n in packed]
norm = [(I[0], I[1], bool(I[2]), I[3]) if I[0] == 'S' else (I if I[0] not in ('C', 'A') else I[:-1] + (tuple(I[-1]),)) for I in ins]
assert dec == norm, 'pack/decode mismatch'
run_check(dec, front, root)

def rbox(B): return '⟨' + ', '.join('⟨%d, %d, %d, %d⟩' % tuple(b) for b in B) + '⟩'
def fin8(v): return '![' + ', '.join(str(x) for x in v) + ']'
CH = 300
with open(outf, 'w') as o:
    o.write('\n/-! # Part A data (generated by `generators/genskel.py` and `generators/emit_skel.py`)\n\n'
            'Root box, the %d frontier boxes (exact boxes reached by the skeleton; the subtree roots of the\n'
            'localization tree), the packed root-to-frontier skeleton (%d instructions, frontier boxes as regions),\n'
            'and the two acceptance boxes (exact `P8R.msBox` images rounded inward to the 2^-30 grid). -/\n\n'
            'namespace P8A\n\nopen P8X\n\n' % (len(front), len(ins)))
    o.write('def rootBox : Box8 := %s\n\n' % rbox(root))
    chunks = [front[i:i + 100] for i in range(0, len(front), 100)]
    for ci, ch in enumerate(chunks):
        o.write('def front_%d : List Box8 := [\n  %s]\n\n' % (ci, ',\n  '.join(rbox(B) for B in ch)))
    nest = 'front_%d' % (len(chunks) - 1)
    for ci in range(len(chunks) - 2, -1, -1): nest = 'front_%d ++ (%s)' % (ci, nest)
    o.write('/-- The frontier: subtree roots of the localization tree. -/\ndef frontier : List Box8 := %s\n\n' % nest)
    chunks = [packed[i:i + CH] for i in range(0, len(packed), CH)]
    for ci, ch in enumerate(chunks):
        o.write('noncomputable def skel_%d : List ℕ := [\n  %s]\n\n' % (ci, ',\n  '.join(str(v) for v in ch)))
    nest = 'skel_%d' % (len(chunks) - 1)
    for ci in range(len(chunks) - 2, -1, -1): nest = 'skel_%d ++ (%s)' % (ci, nest)
    o.write('/-- Packed root-to-frontier skeleton certificate. -/\nnoncomputable def skelIns : List ℕ := %s\n\n' % nest)
    for a, (A, g, inv, perm, s) in enumerate(acc):
        o.write('/-- Acceptance box %d (inside frontier box %s): labeled facility `k` near the image of the\n'
                'Melissen–Schuur facility `%s[k]` under symmetry code %d; accepted with `dsym %d`. -/\n'
                % (a, inside[a], perm, s, g))
        o.write('def accBox%d : Box8 := %s\n\n' % (a, rbox(A)))
        o.write('def accSym%d : Fin 8 := %d\n\n' % (a, g))
        o.write('def accPerm%d : Equiv.Perm (Fin 8) := mkPerm %s %s (by decide) (by decide)\n\n' % (a, fin8(inv), fin8(perm)))
    o.write('end P8A\n')
print('wrote', outf, 'frontier', len(front), 'skeleton', len(packed), 'acceptance', [(g, inv) for A, g, inv, p, s in acc])
