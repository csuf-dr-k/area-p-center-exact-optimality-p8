"""Emit the compact second pilot (2026-12-03, size reduction).  Untrusted; everything is re-checked exactly here
(stack-machine mirror of P8X.runC with the compact decoder P8X.decK) and by the Lean kernel.

Encoding: a contraction that changes one side of a facility rectangle is stored as tag 9 (facility, side, sample
point, new value) instead of tag 2 (sample point and the whole new rectangle); an anchor contraction is stored as
one tag-10 instruction per changed side (each step re-checked against the box at that step).  Literals are
hexadecimal.  The file is P8Assembly (without footer) + Part C (parts/P8LocC.lean.part) + P8Rad + bridge + the
near-field certificate + certificates whose roots are frontier boxes of P8A.frontier, each with
`fK_root_eq : frontier[K]? = some fK_root` and `fK_good : ∀ Goal, Good Ln Ld Goal fK_root`.

usage: python3 -I emit_comp.py CONSTS rad.pkl gen.pkl skel.pkl ../P8Assembly.lean ../parts/P8LocC.lean.part
           ../P8Rad.lean ../parts/p8near_bridge.lean out.lean [NSEG]
"""
import sys, os, pickle, json
sys.setrecursionlimit(1000000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import radgen
import __main__ as _mm
_mm.Con = radgen.Con; _mm.WP = radgen.WP
from gen8 import *

consts, radpk, pk, skpk, asmf, locc, radf, brf, outf = sys.argv[1:10]
NSEG = int(sys.argv[10]) if len(sys.argv) > 10 else 8000
RADC = pickle.load(open(radpk, 'rb'))[0]
SYMS = radgen.load_syms(consts)
res = pickle.load(open(pk, 'rb'))
SK = pickle.load(open(skpk, 'rb'))
FIDS = [json.loads(l)['i'] for l in open(os.path.join(os.path.dirname(pk), 'roots.jsonl'))]
ids = sorted(res)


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
            elif t == 'R': raise Exception('acceptance regions are not used in this pilot')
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

Q = radgen.Q
PARGS = '(Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2)'
CH = 400
FOOT = '\n/-! ## Elaborated statements (fidelity review) -/'
asm = open(asmf).read(); asm = asm[:asm.index(FOOT)]
stats = {}; names = []
bytes_cert = 0
with open(outf, 'w') as o:
    o.write(asm.replace('import Mathlib\n', 'import Mathlib\n\n/-! # P8CompPilot: the formal assembly (P8Assembly), the compact runner (Part C) and compact certificates of\nfrontier subtrees (second pilot, size reduction).  Generated by `generators/emit_comp.py`. -/\n', 1))
    o.write(open(locc).read())
    o.write('\n')
    o.write(strip_import(open(radf).read()))
    o.write('\n')
    o.write(open(brf).read())
    o.write('\nnamespace P8N\n\nopen P8X P8Rad\n\n')
    radgen.emit_data(RADC, o, pre='nf')
    o.write('set_option maxHeartbeats 0 in\ntheorem nf_L2 : nf.L2 = ((%d : ℕ) : ℚ) ^ 2 / ((%d : ℕ) : ℚ) ^ 2 := by decide +kernel\n\n' % (Ln, Ld))
    for e, S in enumerate(SYMS):
        sw, rx, ry, perm, pinv = S
        o.write('def sym%d : Sym := { sw := %s, rx := %s, ry := %s, perm := ![%s], pinv := ![%s] }\n\n'
                % (e, str(sw).lower(), str(rx).lower(), str(ry).lower(), ', '.join(map(str, perm)), ', '.join(map(str, pinv))))
        o.write('theorem sym%d_ok : sym%d.ok = true := by decide +kernel\n\n' % (e, e))
    o.write('end P8N\n\n/-! # Compact certificates of frontier subtrees (threshold `L = Ln / Ld`) -/\n\nnamespace P8A\n\nopen P8X P8Rad P8N\n\n')
    pos0 = o.tell()
    for sid in ids:
        root, ins, st = res[sid]
        if 'error' in st or not st.get('complete'):
            raise SystemExit('subtree %d incomplete: %s' % (sid, st))
        fid = FIDS[sid]
        assert tuple(tuple(b) for b in root) == tuple(tuple(b) for b in SK['front'][fid]), 'root is not frontier box %d' % fid
        P = Parser(ins); tree = P.parse(root); assert P.pos == len(ins)
        nm = 'f%d' % fid; names.append(nm)
        nrad = len(P.rads); segs = []; cst = {}
        old_dec = 0; old_n = 0

        def skel(node, box, out):
            if node['w'] <= NSEG and box is not None:
                lst = []; flat(node, lst); segs.append((box, lst)); out.append(('SEGREF', len(segs) - 1)); return
            out.extend(node['pre']); out.append(node['end'])
            if node['end'][0] == 'S': skel(node['l'], node['lbox'], out); skel(node['r'], node['rbox'], out)
        if tree['w'] <= NSEG:
            single = []; flat(tree, single); sk = None
        else:
            sk = []; skel(tree, None, sk); single = None
        rads_boxes = [r[0] for r in P.rads]
        seg_boxes = [tuple(tuple(b) for b in B) for B, _ in segs]
        packed_segs = []
        for B, lst in segs:
            pk_ = compact(lst, B, cst); runC_check(pk_, rads_boxes, B); packed_segs.append(pk_)
            old_dec += sum(dec_len(pack_old(I)) + 4 for I in lst); old_n += len(lst)
        if sk is not None:
            sk2 = [('R', nrad + x[1]) if x[0] == 'SEGREF' else x for x in sk]
            packed_sk = compact(sk2, root, cst); runC_check(packed_sk, rads_boxes + seg_boxes, root)
            old_dec += sum(dec_len(pack_old(I)) + 4 for I in sk2); old_n += len(sk2)
        else:
            packed_single = compact(single, root, cst); runC_check(packed_single, rads_boxes, root)
            old_dec += sum(dec_len(pack_old(I)) + 4 for I in single); old_n += len(single)

        def emit_list(base, lst):
            chunks = [lst[i:i + CH] for i in range(0, len(lst), CH)]
            for ci, ch in enumerate(chunks):
                o.write('noncomputable def %s_%d : List ℕ := [%s]\n\n' % (base, ci, ', '.join(hx(v) for v in ch)))
            nest = '%s_%d' % (base, len(chunks) - 1)
            for ci in range(len(chunks) - 2, -1, -1): nest = '%s_%d ++ (%s)' % (base, ci, nest)
            o.write('noncomputable def %s : List ℕ := %s\n\n' % (base, nest))
        p0 = o.tell()
        o.write('/-! ## Frontier box %d: %d nodes, %d instructions, %d radial leaves -/\n\n' % (fid, st['nodes'], len(ins), nrad))
        o.write('def %s_root : Box8 := %s\n\n' % (nm, rbox(root)))
        o.write('/-- `%s_root` is frontier box %d. -/\ntheorem %s_root_eq : frontier[%d]? = some %s_root := by\n  decide +kernel\n\n' % (nm, fid, nm, fid, nm))
        o.write('theorem %s_mem : %s_root ∈ frontier := List.mem_of_getElem? %s_root_eq\n\n' % (nm, nm, nm))
        for j, (Bq, e, kap, ds, Pv) in enumerate(P.rads):
            o.write('def %s_rB%d : Box8 := %s\n' % (nm, j, rbox(Bq)))
            o.write('def %s_rd%d : Fin 16 → ℚ := %s\n' % (nm, j, radgen.vec(ds)))
            o.write('def %s_rP%d : Fin 16 → ℚ := %s\n' % (nm, j, radgen.vec(Pv)))
            o.write('set_option maxHeartbeats 0 in\ntheorem %s_rad%d_ok : nf.radOK (msLo sym%d nf.x0 %s_rB%d) (msHi sym%d nf.x0 %s_rB%d) %s %s_rd%d %s_rP%d = true := by\n  decide +kernel\n'
                    % (nm, j, e, nm, j, e, nm, j, Q(kap), nm, j, nm, j))
            o.write('theorem %s_rad%d (Goal : (Fin 8 → P8X.RealPoint) → Prop) : Good Ln Ld Goal %s_rB%d :=\n'
                    '  rad_good nf nf_ok Ln Ld (by decide) nf_L2 sym%d sym%d_ok %s_rB%d _ _ _ %s_rad%d_ok Goal\n\n'
                    % (nm, j, nm, j, e, e, nm, j, nm, j))
        RC = 40
        rch = [list(range(i, min(nrad, i + RC))) for i in range(0, nrad, RC)]
        for ci, js in enumerate(rch):
            o.write('def %s_rads%d : List Box8 := [%s]\n\n' % (nm, ci, ', '.join('%s_rB%d' % (nm, j) for j in js)))
            o.write('theorem %s_rads%d_good (Goal : (Fin 8 → P8X.RealPoint) → Prop) : ∀ R ∈ %s_rads%d, Good Ln Ld Goal R := by\n  intro R hR\n'
                    '  simp only [%s_rads%d, List.mem_cons, List.not_mem_nil, or_false] at hR\n  rcases hR with %s\n'
                    % (nm, ci, nm, ci, nm, ci, ' | '.join(['rfl'] * len(js))))
            for j in js: o.write('  · exact %s_rad%d Goal\n' % (nm, j))
            o.write('\n')
        if rch:
            nest = '%s_rads%d' % (nm, len(rch) - 1)
            for ci in range(len(rch) - 2, -1, -1): nest = '%s_rads%d ++ (%s)' % (nm, ci, nest)
        else:
            nest = '[]'
        o.write('def %s_rads : List Box8 := %s\n\n' % (nm, nest))
        o.write('theorem %s_rads_good (Goal : (Fin 8 → P8X.RealPoint) → Prop) : ∀ R ∈ %s_rads, Good Ln Ld Goal R := by\n  intro R hR\n' % (nm, nm))
        if rch:
            if len(rch) == 1:
                o.write('  simp only [%s_rads] at hR\n  exact %s_rads0_good Goal R hR\n\n' % (nm, nm))
            else:
                o.write('  simp only [%s_rads, List.mem_append] at hR\n' % nm)
                o.write('  rcases hR with %s\n' % ' | '.join('h%d' % ci for ci in range(len(rch))))
                for ci in range(len(rch)): o.write('  · exact %s_rads%d_good Goal R h%d\n' % (nm, ci, ci))
                o.write('\n')
        else:
            o.write('  simp [%s_rads] at hR\n\n' % nm)
        if single is not None:
            emit_list('%s_ins' % nm, packed_single)
            o.write('set_option maxHeartbeats 0 in\ntheorem %s_ok : runC %s %s_rads %s_ins [%s_root] = true := by\n  decide +kernel\n\n'
                    % (nm, PARGS, nm, nm, nm))
            o.write('/-- Frontier box %d contains no anchor-labeled covering of radius at most `L`. -/\n'
                    'theorem %s_good (Goal : (Fin 8 → P8X.RealPoint) → Prop) : Good Ln Ld Goal %s_root :=\n'
                    '  runC_sound Ln Ld (by decide) Goal %s_rads (%s_rads_good Goal) _ _ %s_ok\n\n' % (fid, nm, nm, nm, nm, nm))
        else:
            for k, (B, lst) in enumerate(segs):
                o.write('def %s_R%d : Box8 := %s\n\n' % (nm, k, rbox(B)))
                emit_list('%s_S%d' % (nm, k), packed_segs[k])
                o.write('set_option maxHeartbeats 0 in\ntheorem %s_S%d_ok : runC %s %s_rads %s_S%d [%s_R%d] = true := by\n  decide +kernel\n\n'
                        % (nm, k, PARGS, nm, nm, k, nm, k))
            SCK = 40
            sch = [list(range(i, min(len(segs), i + SCK))) for i in range(0, len(segs), SCK)]
            for ci, ks in enumerate(sch):
                o.write('def %s_segs%d : List Box8 := [%s]\n\n' % (nm, ci, ', '.join('%s_R%d' % (nm, k) for k in ks)))
                o.write('theorem %s_segs%d_good (Goal : (Fin 8 → P8X.RealPoint) → Prop) : ∀ R ∈ %s_segs%d, Good Ln Ld Goal R := by\n  intro R hR\n'
                        '  simp only [%s_segs%d, List.mem_cons, List.not_mem_nil, or_false] at hR\n  rcases hR with %s\n'
                        % (nm, ci, nm, ci, nm, ci, ' | '.join(['rfl'] * len(ks))))
                for k in ks:
                    o.write('  · exact runC_sound Ln Ld (by decide) Goal %s_rads (%s_rads_good Goal) _ _ %s_S%d_ok\n' % (nm, nm, nm, k))
                o.write('\n')
            nest = '%s_segs%d' % (nm, len(sch) - 1)
            for ci in range(len(sch) - 2, -1, -1): nest = '%s_segs%d ++ (%s)' % (nm, ci, nest)
            o.write('def %s_segs : List Box8 := %s\n\n' % (nm, nest))
            o.write('def %s_regs : List Box8 := %s_rads ++ %s_segs\n\n' % (nm, nm, nm))
            emit_list('%s_skel' % nm, packed_sk)
            o.write('set_option maxHeartbeats 0 in\ntheorem %s_skel_ok : runC %s %s_regs %s_skel [%s_root] = true := by\n  decide +kernel\n\n'
                    % (nm, PARGS, nm, nm, nm))
            o.write('/-- Frontier box %d contains no anchor-labeled covering of radius at most `L`. -/\n'
                    'theorem %s_good (Goal : (Fin 8 → P8X.RealPoint) → Prop) : Good Ln Ld Goal %s_root := by\n'
                    '  apply runC_sound Ln Ld (by decide) Goal %s_regs _ _ _ %s_skel_ok\n'
                    '  intro R hR\n  rw [%s_regs, List.mem_append] at hR\n  rcases hR with hR | hR\n'
                    '  · exact %s_rads_good Goal R hR\n'
                    '  · simp only [%s_segs%s] at hR\n' % (fid, nm, nm, nm, nm, nm, nm, nm, '' if len(sch) == 1 else ', List.mem_append'))
            if len(sch) == 1:
                o.write('    exact %s_segs0_good Goal R hR\n\n' % nm)
            else:
                o.write('    rcases hR with %s\n' % ' | '.join('h%d' % ci for ci in range(len(sch))))
                for ci in range(len(sch)): o.write('    · exact %s_segs%d_good Goal R h%d\n' % (nm, ci, ci))
                o.write('\n')
        nbytes = o.tell() - p0
        stats[fid] = dict(nodes=st['nodes'], instructions=len(ins), counts=dict(P.cnt), radial=nrad,
                          segments=len(segs) if sk is not None else 1, compact=cst, bytes=nbytes,
                          packed=sum(len(x) for x in packed_segs) + (len(packed_sk) if sk is not None else len(packed_single)),
                          old_format_instr_bytes=old_dec, old_format_instr=old_n)
    bytes_cert = o.tell() - pos0
    o.write('/-- The frontier boxes certified in this file. -/\ndef pilotRoots : List Box8 := [%s]\n\n' % ', '.join('%s_root' % n for n in names))
    o.write('/-- **Second pilot.**  Each listed frontier box contains no anchor-labeled covering of radius at most `L`. -/\n'
            'theorem pilot_good : ∀ B ∈ pilotRoots, B ∈ frontier ∧ ∀ Goal : (Fin 8 → P8X.RealPoint) → Prop, Good Ln Ld Goal B := by\n'
            '  intro B hB\n  simp only [pilotRoots, List.mem_cons, List.not_mem_nil, or_false] at hB\n  rcases hB with %s\n'
            % ' | '.join(['rfl'] * len(names)))
    for n in names: o.write('  · exact ⟨%s_mem, %s_good⟩\n' % (n, n))
    o.write('\nend P8A\n')
    o.write(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'parts', 'footer_assembly.lean.part')).read())
    o.write('#check @P8X.runD_sound\n#check @P8X.runC_sound\n#check @P8A.pilot_good\n')
json.dump({'subtrees': stats, 'certificate_bytes': bytes_cert}, open(outf + '.stats.json', 'w'), indent=1)
tn = sum(s['nodes'] for s in stats.values()); ti = sum(s['instructions'] for s in stats.values())
print('subtrees', len(stats), 'nodes', tn, 'instructions', ti, 'packed', sum(s['packed'] for s in stats.values()),
      'radial', sum(s['radial'] for s in stats.values()))
print('certificate bytes %d (%.0f per node); old-format instruction bytes %d (%.0f per node)'
      % (bytes_cert, bytes_cert / tn, sum(s['old_format_instr_bytes'] for s in stats.values()),
         sum(s['old_format_instr_bytes'] for s in stats.values()) / tn))
agg = {}
for s in stats.values():
    for k, v in s['compact'].items(): agg[k] = agg.get(k, 0) + v
print('compact conversions', agg)
print('written', outf, os.path.getsize(outf), 'bytes')
