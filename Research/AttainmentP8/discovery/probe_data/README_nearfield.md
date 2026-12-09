# Near-field probe data (2026-11-30) — untrusted float evidence, not part of any proof

| File | Producer | Status / content |
|---|---|---|
| `nearfield.json` | `nearfield8.py` | K_H at x0 (26.17), H-eigenvalues, per-contact third-derivative Frobenius norms (sampled), exact-phi directional test. |
| `nearfield_cubes.json` | `nearfield8b.py` | Sampled sup of K_H and of the H-normalized Frobenius norm over sup-cubes 0.005-0.05; witness margins. |
| `nf3_Kk_0.05.json` | `nf3.py` | Sampled per-contact Euclidean third-derivative operator norms over the 0.05 sup-cube (used by the radial LP leaf). |
| `nf2_shell_*.txt` | `nf2.py` (box-centred second-order leaf) | PARTIAL, stopped: the leaf certifies only small boxes (see REPORT §10.2). |
| `nfshell_0.02.txt`, `nfshell_0.04.txt` | `nfshell.py` (KKT radial + linear leaf, DFS) | PARTIAL, stopped after ~1e5 nodes; DFS volume fractions are not a progress measure. |
| `hybrid_loc_ha0.01.txt`, `hybrid_loc_nfr.txt` | `hybrid8.py` full localization (older settings) | STOPPED before completion (header only); superseded by the Knuth estimates. |
| `knuth_calib_L0.258.txt`, `knuth_hyb_none_ha0.0025_a0.02_look_b0.5.json` | `knuth8.py` (`noacc`, L = 0.258) | Calibration on the known gap-0.0023 tree (actual 123,137 nodes). |
| `knuth_hyb_nfr*.txt/json` | `knuth8.py` | Full-localization tree-size estimates (variants: bias, rlp, cut, kh). |
| `knuth_shell_*` | `knuth8.py` | Near-field shell tree-size estimates. |
| `hybrid_shell0.05_rlp_cut.txt`, `hybrid_subtrees_*_shell0.05.json` | `hybrid8.py ... shell=0.05` | Exhaustive near-field shell run (robust box -> 0.05 cube). |
| `hybrid_shell0.05_finish.txt` | `finish_subtrees.py` | The two time-limited shell subtrees (87, 177) run to completion: 11,155 and 14,099 nodes. |
| `hybrid_fullloc_rlp_cut_t180.txt`, `hybrid_subtrees_0.2603001058865249_ha0.0025_nfr.json` | `hybrid8.py ... loc nfr rlp nfcut=0.02 tlim=180` | Time-limited full localization: 446/588 subtrees closed (50,344 nodes); 142 capped (160,892 nodes processed, 1,798 open). |

# Far-field count data (2026-12-01, stage N01-e) — untrusted float evidence, not part of any proof

Engine: `discovery/loc8.cpp` (C++ port of the `hybrid8.py` localization node test; constants from `loc8_export.py`),
cross-checked by `discovery/loc8_check.py`; experimental split rules in `discovery/loc8x.cpp`; summaries by
`loc8_summary.py`, deep-node analysis by `loc8_deep.py`.

| File | Producer | Status / content |
|---|---|---|
| `loc8_consts.txt` | `loc8_export.py` | Constants shared by both engines (R_MS, MS, anchors, 2 acceptance boxes, KKT data, K constants). |
| `loc8_check_trees.txt` | `loc8_check.py trees 40 400 9` | 40 subtrees, identical node counts Python vs C++ (anchor-free engine). |
| `loc8_full_look6.txt`, `loc8_full_look6.jsonl` | `loc8 run ... 8 10 0 14400 look nfcut=0.02` | Anchor-free engine: 4,940,494 nodes; 728/730 subtrees closed; 2 subtrees (321, 338) hit the depth guard 400 at a mislabeled exact MS copy (see REPORT §12). |
| `loc8_dump321_trim.txt`, `loc8_sub321.jsonl` | `loc8x sub ... dump=60` (trimmed: all nodes at depth >= 390 plus every 50th line) | Deep descent of subtree 321 (anchor-free): converges to the transposed MS image, covrad − R_MS = 1.2e-9. |
| `loc8_full_look6_anch.txt`, `loc8_full_look6_anch.jsonl` | `loc8 run ... 6 10 0 14400 look nfcut=0.02 anch` | **Exhaustive count with the anchor constraint: 3,507,469 nodes, all 696 subtrees closed.** |
| `loc8_bench_*.jsonl`, `loc8_bench_boxes.txt` | `loc8x sub` on 9 heavy roots | Split-rule benchmarks (REPORT §12.4); `loc8_bench_look16.jsonl` is partial (stopped). |
| `loc8_dump308.txt`, `loc8_sub308.jsonl`, `loc8_anch_box*.txt` | `loc8x sub ... dump=38` + `loc8_deep.py` | Deep nodes of the heavy far-field subtree 308: all within 0.05 of census competitors. |

# Rigorous-mode count data (2026-12-01, stage N01-f) — untrusted C++, sound-by-design exclusions; not a proof

Engine: `discovery/loc8r.cpp` (build `g++ -O2 -march=native -std=c++17 -pthread -o loc8r loc8r.cpp`); constants
`loc8_consts_lean.txt` (`loc8_export.py lean`: acceptance boxes = exact Lean `P8R.msBox` images, rounded inward).

| File | Producer | Content |
|---|---|---|
| `loc8_consts_lean.txt` | `loc8_export.py lean` | As `loc8_consts.txt` but with the Lean acceptance boxes. |
| `loc8r_q4_cube{0.010,0.020,0.050}_sub8.txt` | `loc8r … subdiv=8` | Certified entrywise sup of |D^4 g_k| over the cubes, 8^n grid in original coordinates (hex floats). |
| `loc8r_q4redv_cube{0.010,0.020,0.050}_sub16.txt` | `loc8r … subr=16 redvert` | Same, image-exact reduced-coordinate cells (vertex form). Q* = entrywise minimum of the two. |
| `loc8r_validation.txt` | `loc8r jettest`, `loc8r q4test` | Interval-jet enclosure tests and Q* versus sampled fourth derivatives (0 violations). |
| `loc8r_nf_roots.txt`, `loc8r_nf_rig.jsonl`, `loc8r_nf_rig.err` | `loc8r sub … verify=0.05` | 14 near-field roots: rigorous 60,312 nodes vs float 60,082; 0 violations in 14,699 checks. |
| `loc8r_full.txt`, `loc8r_full.jsonl`, `loc8r_full.err` | `loc8r run … 6 10 0 14400 look16 wfrac=0.1 nfcut=0.02 anch subdiv=8 subr=16 redvert verify=0.002 vk=8` | **Full rigorous count: 2,159,681 nodes, all 632 subtrees closed; 0 violations in 22,855 sampled checks.** |

# Radial-leaf formalization data (2026-12-01, stage N02-b) — untrusted discovery tools

| File | Producer | Content |
|---|---|---|
| `loc8r_nf_kkt.jsonl`, `loc8r_nf_kkt.err` | `loc8r sub … loc8r_nf_roots.txt 8 0 1800 look16 wfrac=0.1 nfcut=0.02 anch subdiv=8 subr=16 redvert norlp` | The 14 near-field roots with radial leaves restricted to the KKT multipliers (`norlp`): 60,314 nodes (60,312 with per-box LP multipliers), 2,195 radial leaves, all by the H-relative variant with the global constant K0 = 28.574. |
| `loc8r_nf_qdump.txt` | same run with `qdump=FILE` (new option of `loc8r.cpp`) | Every successful radial test (5,823, including look-ahead evaluations): acceptance image, candidate, variant, MS-frame box (lo, hi), multipliers. |

Exploration scripts: `nfpoly.py` (float prototype of the polynomial-witness bound; quartic coupling rules) and
`nfgen.py` (exact-rational prototype of the Lean certificate; 5,745 / 5,823 dumped boxes pass at cube 0.02, the rest
lie marginally outside the cube because x0 is rounded to 2^-40, fixed by the cube 0.0201 used in Lean).
The Lean certificate itself is produced by `generators/radgen.py`.
