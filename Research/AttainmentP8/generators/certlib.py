"""Shared helpers for the compact certificate emitters (2026-12-04): exact re-check of a generator stream
(Parser), compact packing (tags 9/10, hexadecimal), and an exact mirror of P8X.runC with the compact decoder
P8X.decK.  Extracted verbatim from emit_comp.py (which produced P8CompPilot.lean).  Untrusted; the Lean kernel
re-checks everything.  Call init(RADC, SYMS) before parsing streams with radial leaves."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import radgen
from gen8 import *

RADC = None; SYMS = None
ACCB = []          # acceptance boxes (exact), for streams with acceptance regions


def init(radc, syms, accb=()):
    global RADC, SYMS, ACCB
    RADC = radc; SYMS = syms; ACCB = [tuple(tuple(r) for r in A) for A in accb]


class Parser:
    """exact re-check of the generator's instruction stream (as emit_near.py); radial leaves become regions"""
    def __init__(self, stream): self.s = stream; self.pos = 0; self.cnt = {}; self.rads = []

    def chk(self, c, msg):
        if not c: raise Exception('exact check failed: %s at %d' % (msg, self.pos))

    def parse(self, B):
        start = self.pos; pre = []; B = list(B)
        while True:
            I = self.s[self.pos]; self.pos += 1; self.cnt[I[0]] = self.cnt.get(I[0], 0) + 1
            t = I[0]
            if t == 'C':
                _, i, px, py, nb = I
                self.chk(inQN(px, py) and othersFar(B, i, px, py) and conValid(B[i], px, py, nb), 'C'); pre.append(I); B[i] = tuple(nb)
            elif t == 'A':
                _, k, nb = I
                self.chk(conValid(B[k], ANCN[k][0], ANCN[k][1], nb), 'A'); pre.append(I); B[k] = tuple(nb)
            elif t == 'W': self.chk(inQN(I[1], I[2]) and allFar(B, I[1], I[2]), 'W'); return {'pre': pre, 'end': I, 'w': self.pos - start}
            elif t == 'E': self.chk(emptyN(B[I[1]]), 'E'); return {'pre': pre, 'end': I, 'w': self.pos - start}
            elif t == 'N': self.chk(ancFar(I[1], B[I[1]]), 'N'); return {'pre': pre, 'end': I, 'w': self.pos - start}
            elif t == 'L': self.chk(leafOK(B, I[1]), 'L'); return {'pre': pre, 'end': I, 'w': len(pre) + 1 + 6 * len(I[1])}
            elif t == 'Q':
                _, e, Bq, kap, ds, Pv = I
                self.chk(tuple(tuple(b) for b in Bq) == tuple(tuple(b) for b in B), 'Q box')
                lo, hi = radgen.ms_box(B, SYMS[e], RADC['x0'])
                self.chk(radgen.rad_ok(RADC, lo, hi, kap, list(ds), list(Pv)), 'Q radOK')
                self.rads.append((tuple(B), e, kap, ds, Pv))
                return {'pre': pre, 'end': ('R', len(self.rads) - 1), 'w': len(pre) + 1}
            elif t == 'R':
                self.chk(I[1] < len(ACCB) and boxSub(B, ACCB[I[1]]), 'R acceptance')
                return {'pre': pre, 'end': ('ACC', I[1]), 'w': len(pre) + 1}
            else:
                _, i, ax, m = I; b = B[i]
                lo_ = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3]); up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
                B1 = list(B); B1[i] = lo_; B2 = list(B); B2[i] = up
                l = self.parse(B1); r = self.parse(B2)
                return {'pre': pre, 'end': I, 'l': l, 'r': r, 'lbox': tuple(B1), 'rbox': tuple(B2), 'w': len(pre) + 1 + l['w'] + r['w']}


def flat(node, out):
    out.extend(node['pre']); out.append(node['end'])
    if node['end'][0] == 'S': flat(node['l'], out); flat(node['r'], out)


# ---------------------------------------------------------------- packing (old encoding, P8X.decode3) and compact tags
def packC(ct):
    kind, fa, fb, fc, side, own, mu = ct; assert 0 < mu < (1 << 48)
    return kind | (fa << 2) | (fb << 5) | (fc << 8) | (side << 11) | (own << 13) | (mu << 16)


def pack_old(I):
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


def setSide(b, s, v):
    b = list(b); b[s] = v; return tuple(b)


def compact(ins, B0, stats):
    """convert an instruction list (executed from box B0) to packed numbers with the compact tags"""
    out = []; stk = [list(B0)]
    for I in ins:
        B = stk.pop(); t = I[0]
        if t == 'C':
            _, i, px, py, nb = I; b = tuple(B[i]); nb = tuple(nb)
            diff = [s for s in range(4) if nb[s] != b[s]]
            if len(diff) == 1:
                s = diff[0]; out.append(9 | (i << 4) | (s << 7) | (px << 9) | (py << 41) | (nb[s] << 73)); stats['C1'] = stats.get('C1', 0) + 1
            else:
                out.append(pack_old(I)); stats['Cfull'] = stats.get('Cfull', 0) + 1
            B = list(B); B[i] = nb; stk.append(B)
        elif t == 'A':
            _, k, nb = I; b = tuple(B[k]); nb = tuple(nb)
            seq = []; cur = b; ok = True
            for s in range(4):
                if nb[s] != b[s]:
                    nxt = setSide(cur, s, nb[s])
                    if not conValid(cur, ANCN[k][0], ANCN[k][1], nxt): ok = False; break
                    seq.append(10 | (k << 4) | (s << 7) | (nb[s] << 9)); cur = nxt
            if ok and cur == nb:
                out.extend(seq); stats['A1'] = stats.get('A1', 0) + len(seq)
            else:
                out.append(pack_old(I)); stats['Afull'] = stats.get('Afull', 0) + 1
            B = list(B); B[k] = nb; stk.append(B)
        elif t == 'S':
            out.append(pack_old(I)); _, i, ax, m = I; b = B[i]
            lo_ = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3]); up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
            B1 = list(B); B1[i] = lo_; B2 = list(B); B2[i] = up
            stk.append(B2); stk.append(B1)
        else:
            out.append(pack_old(I))
    assert not stk
    return out


# ---------------------------------------------------------------- exact mirror of P8X.runC (decK + stepOK + next)
def fld(n, off): return (n >> off) & 0xFFFFFFFF
def fld3(n, off): return (n >> off) & 7
def decL(n, k):
    out = []
    for _ in range(k):
        c = n & 0xFFFFFFFFFFFFFFFF
        out.append((c & 3, fld3(c, 2) % 8, fld3(c, 5) % 8, fld3(c, 8) % 8, (c >> 11) & 3, fld3(c, 13) % 8, c >> 16)); n >>= 64
    return out
def decK(B, n):
    t = n & 15
    if t == 9:
        i = fld3(n, 4) % 8; return ('C', i, fld(n, 9), fld(n, 41), setSide(B[i], (n >> 7) & 3, fld(n, 73)))
    if t == 10:
        k = fld3(n, 4) % 7; return ('A', k, setSide(B[k], (n >> 7) & 3, fld(n, 9)))
    if t == 0: return ('W', fld(n, 4), fld(n, 36))
    if t == 1: return ('E', fld3(n, 4) % 8)
    if t == 2: return ('C', fld3(n, 4) % 8, fld(n, 7), fld(n, 39), (fld(n, 71), fld(n, 103), fld(n, 135), fld(n, 167)))
    if t == 3: return ('S', fld3(n, 4) % 8, False, fld(n, 7))
    if t == 4: return ('S', fld3(n, 4) % 8, True, fld(n, 7))
    if t == 5: return ('R', fld(n, 4))
    if t == 6: return ('N', fld3(n, 4) % 7)
    if t == 8: return ('A', fld3(n, 4) % 7, (fld(n, 7), fld(n, 39), fld(n, 71), fld(n, 103)))
    return ('L', decL(n >> 12, (n >> 4) & 255))
def runC_check(packed, regs, B0):
    stk = [list(B0)]
    for n in packed:
        assert stk, 'stack empty'
        B = stk.pop(); I = decK(B, n); t = I[0]
        if t == 'W': assert inQN(I[1], I[2]) and allFar(B, I[1], I[2]), 'W'
        elif t == 'E': assert emptyN(B[I[1]]), 'E'
        elif t == 'N': assert ancFar(I[1], B[I[1]]), 'N'
        elif t == 'L': assert leafOK(B, I[1]), 'L'
        elif t == 'R': assert I[1] < len(regs) and boxSub(B, regs[I[1]]), 'R'
        elif t == 'C':
            _, i, px, py, nb = I
            assert inQN(px, py) and othersFar(B, i, px, py) and conValid(B[i], px, py, nb), 'C'
            B = list(B); B[i] = tuple(nb); stk.append(B)
        elif t == 'A':
            _, k, nb = I
            assert conValid(B[k], ANCN[k][0], ANCN[k][1], nb), 'A'
            B = list(B); B[k] = tuple(nb); stk.append(B)
        else:
            _, i, ax, m = I; b = B[i]
            lo_ = (b[0], b[1], b[2], m) if ax else (b[0], m, b[2], b[3]); up = (b[0], b[1], m, b[3]) if ax else (m, b[1], b[2], b[3])
            B1 = list(B); B1[i] = lo_; B2 = list(B); B2[i] = up
            stk.append(B2); stk.append(B1)
    assert not stk, 'stack not empty'


def rbox(B): return '⟨' + ', '.join('⟨%d, %d, %d, %d⟩' % tuple(b) for b in B) + '⟩'
def strip_import(s):
    assert s.startswith('import Mathlib')
    return s[len('import Mathlib'):]
def hx(v): return '0x%x' % v
def dec_len(v): return len(str(v))

