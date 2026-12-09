# Generators (untrusted; every output is re-checked exactly and then by Lean's kernel)

These are my own scripts, written in this project; they are not handoff code.

| Script | Purpose |
|---|---|
| `../parts/build_p8loc.py` | Builds `P8Loc.lean` (p = 8 checker + soundness) from `../../NonAttainmentP6/P6Loc.lean`. Usage: `python3 -I build_p8loc.py ../../NonAttainmentP6/P6Loc.lean ../P8Loc.lean` (run from `parts/`). |
| `gen8.py` | Exact certificate generator for P8Loc. Option `GEN8_ACC=acc.json` (2026-12-03): exact acceptance boxes as regions, radial attempts also at unguided and acceptance nodes, and splitting off thin slivers at acceptance boundaries (off by default, so earlier pilots regenerate unchanged). Option `GEN8_OUTDIR=DIR` (one pickle per subtree, 2026-12-04). Options `GEN8_LOOK=1` (exact lookahead split at fallback nodes: try every coordinate of width ≥ 10% of the widest, run the exact test on both halves, keep the best) and `GEN8_RETRY=1` (aggressive exact retry where the C++ engine closed a node; did not help, kept for reference), both off by default. It replays the split trace of the C++ engine `discovery/loc8r` (`trace=FILE`) and closes nodes with exactly verified instructions (witness, contraction, anchor contraction, anchor exclusion, empty, Lagrangian leaf). Usage: `python3 -I gen8.py consts_lean.txt trace.txt roots.jsonl ids nproc out.pkl`. Option: `GEN8_SIGF` (contraction significance, default 0.02). |
| `emit8.py` | Exact re-check, packing, segmentation (≤ 8,000 weighted instructions per segment) and emission of a self-contained Lean file (P8Loc inlined). Usage: `python3 -I emit8.py gen.pkl ../P8Loc.lean out.lean [8000] [ids]`. |
| `radgen.py` | Near-field certificate for `P8Rad.lean`: x0, KKT weights, ten Taylor-3 polynomial witnesses, aggregated forms, LDLᵀ and spectral certificates; per-box data (κ, d*, P) for `NF.radOK`; exact Python mirrors of every Lean check (`check_global`, `rad_ok`) and of the tree-to-MS-frame map (`ms_box`). Usage: `python3 -I radgen.py CONSTS out_prefix [boxes.txt [n]]` (writes `out_prefix.pkl`, `out_prefix.data.lean`). |
| `emit_near.py` | Like `emit8.py`, with radial leaves: each radial leaf becomes a region (instruction `R`) with its own `decide +kernel` check of `nf.radOK` on the mapped box and `Good` via `P8N.rad_good`. Writes a self-contained file (P8Loc + P8Rad + `parts/p8near_bridge.lean` + certificate). Usage: `python3 -I emit_near.py CONSTS rad.pkl gen.pkl ../P8Loc.lean ../P8Rad.lean ../parts/p8near_bridge.lean out.lean [8000] [ids]`. |
| `genskel.py` | Formal assembly (2026-12-03): exact certificate of the root-to-frontier skeleton. Replays the pre-order frontier trace of the C++ engine (`discovery/loc8r front CONSTS 10 FILE …`) with gen8's exact node test; every frontier leaf becomes a region instruction. The regions (`front`) are the exact boxes reached at the leaves (the C++ boxes are contracted with TAU < Ln/Ld and can be a few 2⁻³⁰ too tight). Usage: `python3 -I genskel.py CONSTS FRONT_FILE out.pkl`. |
| `emit_skel.py` | Exact re-check (stack-machine mirror of `P8X.runG`, `P8A.rootOK`, anchor separation, `P8A.accOK`, pack/decode round trip) and emission of `../parts/assembly_data.lean.part` (root box, 632 frontier boxes, packed skeleton, two acceptance boxes with symmetry and relabeling). Usage: `python3 -I emit_skel.py CONSTS skel.pkl ../parts/assembly_data.lean.part`. |
| `emit_acc.py` | Acceptance pilot: P8Assembly (without footer) + P8Rad + bridge + near-field certificate + certificates of the two frontier subtrees containing the acceptance boxes (regions: radial leaves, `accBox0/1`, segments) + `P8A.nonatt_of_rest`. Usage: `python3 -I emit_acc.py CONSTS rad.pkl gen.pkl skel.pkl ../P8Assembly.lean ../P8Rad.lean ../parts/p8near_bridge.lean out.lean [8000]`. |
| `emit_comp.py` | Compact second pilot (2026-12-03): single-side contraction (tag 9) and anchor-contraction (tag 10) instructions, hexadecimal literals, exact mirror of `P8X.runC` (decoder `decK`), certificates whose roots are frontier boxes (`fK_root_eq`, `fK_good`, `pilot_good`). Writes P8Assembly (without footer) + `parts/P8LocC.lean.part` + P8Rad + bridge + near-field certificate + certificates. Usage: `python3 -I emit_comp.py CONSTS rad.pkl gen.pkl skel.pkl ../P8Assembly.lean ../parts/P8LocC.lean.part ../P8Rad.lean ../parts/p8near_bridge.lean out.lean [8000]`. |
| `emit_full.py` | Full program (2026-12-04): writes the module library `../cert/P8Cert` (`Base`, batch modules `B<n>`, split chains `S<K>R<r>`/`S<K>B`/`S<K>P<p>`/`S<K>`, `Final` with `P8A.p8_nonatt`) and a build plan (imports, size, estimated kernel time); every instruction re-checked exactly. Usage: `python3 -I emit_full.py CONSTS radial/nf.pkl assembly/skel.pkl ../cert --acc accpilot --sub pilot2/gen.pkl --subdir full/gen [--no-base] --plan full/plan.json` (options `--only`, `--force-split`, `--budget-sec`, `--budget-bytes`, `--no-final`). |
| `certlib.py` | Helpers of `emit_full.py` (exact re-check, compact packing, mirror of `P8X.runC`), copied verbatim from `emit_comp.py` (plus acceptance regions). |
| `build_cert.py` | Builds the modules of a plan with at most N concurrent `lake build <module>:olean` processes, each started after its imports; a module counts as built only with exit 0 and no warning/error line. Usage: `python3 -I build_cert.py full/plan.json full/buildlogs 8`. |

## Lean pilot (2026-12-01)

`pilot/roots.jsonl`, `pilot/roots.txt`
: 16 subtree roots of the rigorous-mode tree (`discovery/probe_data/loc8r_full.jsonl`), without radial leaves or acceptance, 4 per band of sup-distance to MS.

`pilot/trace.txt`, `pilot/sub.jsonl`
: C++ re-solve with traces (`loc8r sub … trace=…`): 18,344 nodes.

`pilot/gen_all.pkl`, `pilot/gen_all.log`
: Exact certificates: 19,620 nodes, 312,371 instructions.

Contraction-threshold experiment (5% and 10% of the width, subtrees 4, 5 and 12)
: results recorded in PROGRESS.md (pickles not kept).

`pilot/P8Pilot.stats.json`
: Per-subtree counts.

The emitted file is `../P8Pilot.lean`. Rebuild it with:

```
python3 -I emit8.py pilot/gen_all.pkl ../P8Loc.lean ../P8Pilot.lean 8000
```

## Near-field pilot (2026-12-01, stage N02-b)

`radial/nf.pkl`, `radial/nf.data.lean`
: The near-field certificate (exact data; `nf.data.lean` also contains 5 sample MS-frame boxes from
  `discovery/probe_data/loc8r_nf_qdump.txt`). Rebuild: `python3 -I radgen.py ../discovery/probe_data/loc8_consts_lean.txt radial/nf <qdump> 5`.

`nearpilot/roots.jsonl`, `nearpilot/roots.txt`
: Subtrees 224, 624, 199, 629 of the rigorous run (`discovery/probe_data/loc8r_full.jsonl`): the smallest ones with
  radial leaves and without acceptance.

`nearpilot/trace.txt`, `nearpilot/sub.jsonl`
: C++ re-solve with traces and KKT-only radial leaves (`loc8r sub … norlp trace=…`): 3,550 nodes, 91 radial leaves,
  identical to the full run.

`nearpilot/gen.pkl`, `nearpilot/P8NearPilot.stats.json`
: Exact certificates (`GEN8_RAD=radial/nf.pkl python3 -I gen8.py … 0,1,2,3 4 nearpilot/gen.pkl`): 3,840 nodes,
  27,467 instructions, 91 radial leaves (all certified), 34 fallback splits.

The emitted file is `../P8NearPilot.lean`:

```
python3 -I emit_near.py ../discovery/probe_data/loc8_consts_lean.txt radial/nf.pkl nearpilot/gen.pkl ../P8Loc.lean ../P8Rad.lean ../parts/p8near_bridge.lean ../P8NearPilot.lean 8000
```

## Formal assembly (2026-12-03, stage N03)

`../discovery/probe_data/loc8r_front.txt`
: `loc8r front probe_data/loc8_consts_lean.txt 10 … anch wfrac=0.1 nfcut=0.02 subdiv=8 subr=16 redvert`: root box,
  pre-order trace of the 837 pre-nodes (734 splits, 56 witnesses, 35 contractions to empty, 12 anchor exclusions) and the
  632 frontier boxes (identical to the subtree roots of `loc8r_full.jsonl`).

`assembly/skel.pkl`
: Exact skeleton (`genskel.py`): 5,980 instructions (739 splits, 4,212 contractions, 289 anchor contractions,
  59 empty, 46 witnesses, 3 anchor exclusions, 632 regions; 3 pre-nodes closed by unguided exact fallback).
  Only 13 of the 632 exact frontier boxes lie inside `int_box` of the C++ boxes, so the pilot certificates
  (whose roots are `int_box` of the C++ boxes) do not discharge frontier boxes directly.

Emitted data: `../parts/assembly_data.lean.part`; Lean file `../P8Assembly.lean`
(`python3 ../parts/build_assembly.py --out ../P8Assembly.lean --footer footer_assembly.lean.part Assembly.lean.part assembly_data.lean.part AssemblyMain.lean.part`, run from `parts/`).

`accpilot/`
: Acceptance pilot: `roots.jsonl`/`roots.txt` (exact frontier boxes 628 and 227 as exact doubles), `acc.json` (exact
  acceptance boxes), `trace.txt`/`sub.jsonl` (`loc8r sub … norlp trace=…`: 2,015 + 6,625 nodes, 472 radial leaves,
  2 acceptance leaves), `gen.pkl`/`gen.log` (`GEN8_RAD=radial/nf.pkl GEN8_ACC=accpilot/acc.json gen8.py …`).

## Size reduction and second pilot (2026-12-03, stage N04)

`pilot2/`
: The 20 subtrees of the first two pilots (frontier indices 177, 86, 126, 459, 261, 83, 79, 75, 2, 410, 473, 48, 159, 170,
  165, 262, 224, 624, 199, 629) from their EXACT frontier boxes: `roots.jsonl`/`roots.txt`, C++ traces `trace.txt`/`sub.jsonl`
  (`loc8r sub … norlp trace=…`: 24,378 nodes, 76 radial leaves), `traceT.txt`/`subT.jsonl` (same with the C++ exclusion
  threshold raised to the Lean one, `../discovery/probe_data/loc8_consts_leanT.txt`: identical tree), exact certificates
  `gen.pkl`/`gen.log` (`GEN8_RAD=radial/nf.pkl GEN8_LOOK=1 gen8.py …`: 22,146 nodes; without `GEN8_LOOK` 60,086 nodes),
  `P8CompPilot.stats.json` (per-subtree sizes, compact conversions, old-format byte counts for the same instructions).

Emitted file `../P8CompPilot.lean`:

```
python3 -I emit_comp.py ../discovery/probe_data/loc8_consts_lean.txt radial/nf.pkl pilot2/gen.pkl assembly/skel.pkl ../P8Assembly.lean ../parts/P8LocC.lean.part ../P8Rad.lean ../parts/p8near_bridge.lean ../P8CompPilot.lean 8000
```

`../P8LocC.lean` is `../P8Loc.lean` (title line changed) followed by `../parts/P8LocC.lean.part` and two `#check` lines.

## Full program (2026-12-04, stage N05): P8-NONATT

`full/`
: `roots.jsonl`/`roots.txt` (the 610 remaining frontier boxes, exact doubles, largest first), C++ traces `trace.txt`/`sub.jsonl`
  (`loc8r sub … norlp trace=…`: 2,141,816 nodes), exact certificates `gen/<sid>.pkl` (+ `gen/roots.jsonl`) and `gen.log`
  (`GEN8_RAD=radial/nf.pkl GEN8_LOOK=1 GEN8_OUTDIR=full/gen gen8.py …`: 2,211,544 nodes), `emit.log`, `plan.json` (modules, imports,
  estimates, per-subtree statistics), `buildlogs/` (one log per module, `status.json`), `build.log`, `lake_build_P8Cert.log`.

Module library `../cert/P8Cert/` (git-ignored; hashes in `../deliverables/p8cert_manifest.sha256`). Rebuild:

```
python3 -I emit_full.py ../discovery/probe_data/loc8_consts_lean.txt radial/nf.pkl assembly/skel.pkl ../cert --acc accpilot --sub pilot2/gen.pkl --subdir full/gen --plan full/plan.json
python3 -I build_cert.py full/plan.json full/buildlogs 8      # after `lake build P8Cert.Base:olean`
```
