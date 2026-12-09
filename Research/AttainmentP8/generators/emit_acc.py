"""Emit the acceptance pilot (2026-12-03, formal assembly): the assembly file P8Assembly.lean (without its
footer) + the near-field theory P8Rad + the bridge P8N.rad_good + the near-field certificate + certificates of
the two frontier subtrees that contain the acceptance boxes.  Regions of these certificates are the radial
leaves (good for every goal, via P8N.rad_good), the two acceptance boxes (good for the localization goal, via
P8A.acc0_good / acc1_good) and the segments.  Final theorem P8A.nonatt_of_rest: P8-NONATT follows from pure
exclusion certificates of the other 630 frontier boxes.  Untrusted; everything is re-checked exactly here and
by the Lean kernel.

usage: python3 -I emit_acc.py CONSTS rad.pkl gen.pkl skel.pkl ../P8Assembly.lean ../P8Rad.lean ../parts/p8near_bridge.lean out.lean [NSEG]
"""
import sys, os, pickle, json
sys.setrecursionlimit(1000000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import radgen
import __main__ as _mm
_mm.Con = radgen.Con; _mm.WP = radgen.WP
from gen8 import *

consts, radpk, pk, skpk, asmf, radf, brf, outf = sys.argv[1:9]
NSEG = int(sys.argv[9]) if len(sys.argv) > 9 else 8000
RADC = pickle.load(open(radpk, 'rb'))[0]
SYMS = radgen.load_syms(consts)
res = pickle.load(open(pk, 'rb'))
SK = pickle.load(open(skpk, 'rb'))
ACCB = [tuple(tuple(r) for r in A) for A in json.load(open(os.path.join(os.path.dirname(pk), 'acc.json')))]
FIDS = [json.loads(l)['i'] for l in open(os.path.join(os.path.dirname(pk), 'roots.jsonl'))]   # frontier index per subtree
ids = sorted(res)


class Parser:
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


def flat(node, out):
    for c in node['pre']: out.append(pack(c))
    out.append(pack(node['end']))
    if node['end'][0] == 'S': flat(node['l'], out); flat(node['r'], out)


def rbox(B): return '⟨' + ', '.join('⟨%d, %d, %d, %d⟩' % tuple(b) for b in B) + '⟩'


def strip_import(s):
    assert s.startswith('import Mathlib')
    return s[len('import Mathlib'):]


Q = radgen.Q
PARGS = '(Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2)'
CH = 300
stats = {}
FOOT = '\n/-! ## Elaborated statements (fidelity review) -/'
asm = open(asmf).read()
assert FOOT in asm
asm = asm[:asm.index(FOOT)]
names = {}
with open(outf, 'w') as o:
    o.write(asm.replace('import Mathlib\n', 'import Mathlib\n\n/-! # P8AccPilot: the formal assembly (P8Assembly) plus certificates of the two acceptance subtrees\n\n'
            'Generated by `generators/emit_acc.py`. -/\n', 1))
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
    o.write('end P8N\n\n/-! # Certificates of the two acceptance subtrees (threshold `L = Ln / Ld`) -/\n\nnamespace P8A\n\nopen P8X P8Rad P8N\n\n')
    o.write('def accs : List Box8 := [accBox0, accBox1]\n\n')
    for sid in ids:
        root, ins, st = res[sid]
        if 'error' in st or not st.get('complete'):
            raise SystemExit('subtree %d incomplete: %s' % (sid, st))
        fid = FIDS[sid]
        assert tuple(tuple(b) for b in root) == tuple(tuple(b) for b in SK['front'][fid]), 'root is not frontier box %d' % fid
        P = Parser(ins); tree = P.parse(root); assert P.pos == len(ins)
        nm = 'a%d' % fid; names[sid] = (nm, fid)
        nrad = len(P.rads); nacc = len(ACCB)
        segs = []

        def fix(node):
            # map leaf markers to packed region instructions: radial j -> R j, acceptance j -> R (nrad + j)
            if node['end'][0] == 'ACC': node['end'] = ('R', nrad + node['end'][1])
            if node['end'][0] == 'S': fix(node['l']); fix(node['r'])
        fix(tree)

        def skel(node, box, out):
            if node['w'] <= NSEG and box is not None:
                lst = []; flat(node, lst); segs.append((box, lst)); out.append(('SEG', len(segs) - 1)); return
            for c in node['pre']: out.append(pack(c))
            out.append(pack(node['end']))
            if node['end'][0] == 'S': skel(node['l'], node['lbox'], out); skel(node['r'], node['rbox'], out)
        if tree['w'] <= NSEG:
            single = []; flat(tree, single); sk = None
        else:
            sk0 = []; skel(tree, None, sk0); single = None
            sk = [pack(('R', nrad + nacc + x[1])) if isinstance(x, tuple) else x for x in sk0]
        stats[fid] = dict(nodes=st['nodes'], instructions=len(ins), counts=dict(P.cnt), radial=nrad,
                          segments=len(segs) if sk else 1, weight=tree['w'], gen=st)

        def emit_list(base, lst):
            chunks = [lst[i:i + CH] for i in range(0, len(lst), CH)]
            for ci, ch in enumerate(chunks):
                o.write('noncomputable def %s_%d : List ℕ := [\n  %s]\n\n' % (base, ci, ',\n  '.join(str(v) for v in ch)))
            nest = '%s_%d' % (base, len(chunks) - 1)
            for ci in range(len(chunks) - 2, -1, -1): nest = '%s_%d ++ (%s)' % (base, ci, nest)
            o.write('noncomputable def %s : List ℕ := %s\n\n' % (base, nest))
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
        # radial regions in chunks of at most RC boxes (simp/rcases on long literal lists exceeds the recursion depth)
        RC = 40
        rch = [list(range(i, min(nrad, i + RC))) for i in range(0, nrad, RC)]
        for ci, js in enumerate(rch):
            o.write('def %s_rads%d : List Box8 := [%s]\n\n' % (nm, ci, ', '.join('%s_rB%d' % (nm, j) for j in js)))
            o.write('theorem %s_rads%d_good : ∀ R ∈ %s_rads%d, Good Ln Ld LocGoal R := by\n  intro R hR\n'
                    '  simp only [%s_rads%d, List.mem_cons, List.not_mem_nil, or_false] at hR\n  rcases hR with %s\n'
                    % (nm, ci, nm, ci, nm, ci, ' | '.join(['rfl'] * len(js))))
            for j in js: o.write('  · exact %s_rad%d LocGoal\n' % (nm, j))
            o.write('\n')
        if rch:
            nest = '%s_rads%d' % (nm, len(rch) - 1)
            for ci in range(len(rch) - 2, -1, -1): nest = '%s_rads%d ++ (%s)' % (nm, ci, nest)
        else:
            nest = '[]'
        o.write('def %s_rads : List Box8 := %s\n\n' % (nm, nest))
        o.write('def %s_base : List Box8 := %s_rads ++ accs\n\n' % (nm, nm))
        o.write('theorem %s_base_good : ∀ R ∈ %s_base, Good Ln Ld LocGoal R := by\n  intro R hR\n'
                '  simp only [%s_base, %s_rads, List.mem_append] at hR\n' % (nm, nm, nm, nm))
        if rch:
            o.write('  rcases hR with (%s) | hR\n' % ' | '.join('h%d' % ci for ci in range(len(rch))))
            for ci in range(len(rch)): o.write('  · exact %s_rads%d_good R h%d\n' % (nm, ci, ci))
        else:
            o.write('  simp at hR\n')
        o.write('  · simp only [accs, List.mem_cons, List.not_mem_nil, or_false] at hR\n    rcases hR with rfl | rfl\n'
                '    · exact acc0_good\n    · exact acc1_good\n\n')
        if single is not None:
            emit_list('%s_ins' % nm, single)
            o.write('set_option maxHeartbeats 0 in\ntheorem %s_ok : runP3 %s %s_base %s_ins [%s_root] = true := by\n  decide +kernel\n\n'
                    % (nm, PARGS, nm, nm, nm))
            o.write('theorem %s_good : Good Ln Ld LocGoal %s_root :=\n'
                    '  runP3_sound Ln Ld (by decide) LocGoal %s_base %s_base_good _ _ %s_ok\n\n' % (nm, nm, nm, nm, nm))
        else:
            for k, (B, lst) in enumerate(segs):
                o.write('def %s_R%d : Box8 := %s\n\n' % (nm, k, rbox(B)))
                emit_list('%s_S%d' % (nm, k), lst)
                o.write('set_option maxHeartbeats 0 in\ntheorem %s_S%d_ok : runP3 %s %s_base %s_S%d [%s_R%d] = true := by\n  decide +kernel\n\n'
                        % (nm, k, PARGS, nm, nm, k, nm, k))
            SCK = 40
            sch = [list(range(i, min(len(segs), i + SCK))) for i in range(0, len(segs), SCK)]
            for ci, ks in enumerate(sch):
                o.write('def %s_segs%d : List Box8 := [%s]\n\n' % (nm, ci, ', '.join('%s_R%d' % (nm, k) for k in ks)))
                o.write('theorem %s_segs%d_good : ∀ R ∈ %s_segs%d, Good Ln Ld LocGoal R := by\n  intro R hR\n'
                        '  simp only [%s_segs%d, List.mem_cons, List.not_mem_nil, or_false] at hR\n  rcases hR with %s\n'
                        % (nm, ci, nm, ci, nm, ci, ' | '.join(['rfl'] * len(ks))))
                for k in ks:
                    o.write('  · exact runP3_sound Ln Ld (by decide) LocGoal %s_base %s_base_good _ _ %s_S%d_ok\n' % (nm, nm, nm, k))
                o.write('\n')
            nest = '%s_segs%d' % (nm, len(sch) - 1)
            for ci in range(len(sch) - 2, -1, -1): nest = '%s_segs%d ++ (%s)' % (nm, ci, nest)
            o.write('def %s_segs : List Box8 := %s\n\n' % (nm, nest))
            o.write('def %s_regs : List Box8 := %s_base ++ %s_segs\n\n' % (nm, nm, nm))
            emit_list('%s_skel' % nm, sk)
            o.write('set_option maxHeartbeats 0 in\ntheorem %s_skel_ok : runP3 %s %s_regs %s_skel [%s_root] = true := by\n  decide +kernel\n\n'
                    % (nm, PARGS, nm, nm, nm))
            o.write('/-- Frontier box %d is good for the localization goal. -/\n'
                    'theorem %s_good : Good Ln Ld LocGoal %s_root := by\n'
                    '  apply runP3_sound Ln Ld (by decide) LocGoal %s_regs _ _ _ %s_skel_ok\n'
                    '  intro R hR\n  rw [%s_regs, List.mem_append] at hR\n  rcases hR with hR | hR\n'
                    '  · exact %s_base_good R hR\n'
                    '  · simp only [%s_segs, List.mem_append] at hR\n'
                    % (fid, nm, nm, nm, nm, nm, nm, nm))
            if len(sch) == 1:
                o.write('    exact %s_segs0_good R hR\n\n' % nm)
            else:
                o.write('    rcases hR with %s\n' % ' | '.join('h%d' % ci for ci in range(len(sch))))
                for ci in range(len(sch)): o.write('    · exact %s_segs%d_good R h%d\n' % (nm, ci, ci))
                o.write('\n')
    (n1, f1), (n2, f2) = names[ids[0]], names[ids[1]]
    o.write('/-- **Reduction to pure exclusion.**  If every frontier box other than the two acceptance subtrees (%d and %d)\n'
            'contains no anchor-labeled covering of radius at most `L` (it is good for every goal), then P8-NONATT holds. -/\n'
            'theorem nonatt_of_rest (h : ∀ B ∈ frontier, B ≠ %s_root → B ≠ %s_root →\n'
            '    ∀ Goal : (Fin 8 → P8X.RealPoint) → Prop, Good Ln Ld Goal B) : PC.P8_NONATT := by\n'
            '  apply nonatt_of_frontier\n  intro B hB\n'
            '  by_cases h1 : B = %s_root\n  · rw [h1]; exact %s_good\n'
            '  by_cases h2 : B = %s_root\n  · rw [h2]; exact %s_good\n'
            '  exact h B hB h1 h2 LocGoal\n\nend P8A\n' % (f1, f2, n1, n2, n1, n1, n2, n2))
    o.write(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'parts', 'footer_assembly.lean.part')).read())
    o.write('#check @P8A.%s_good\n#check @P8A.%s_good\n#check @P8A.%s_mem\n#check @P8A.%s_mem\n#check @P8A.nonatt_of_rest\n' % (n1, n2, n1, n2))
json.dump(stats, open(outf + '.stats.json', 'w'), indent=1)
print('subtrees', len(stats), 'nodes', sum(s['nodes'] for s in stats.values()), 'instructions',
      sum(s['instructions'] for s in stats.values()), 'radial', sum(s['radial'] for s in stats.values()))
print('written', outf, os.path.getsize(outf), 'bytes')
