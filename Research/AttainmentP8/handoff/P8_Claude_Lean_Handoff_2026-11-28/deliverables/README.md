# Outputs to place here during the actual proof-development run

This folder is intentionally empty except for this specification. It contains no proof or witness now.

For any claimed solution produce:

1. `proof_map.md`: theorem-to-mathematics map, including exact main theorem statement and hypotheses.
2. `source_manifest.sha256`: all relevant Lean source files and imported custom proof-dependency closure.
3. `lean_environment.txt`: Lean/Mathlib versions, project revision and build commands.
4. `compile_*.log`: successful compile logs, exit code 0, correlated with the manifest hashes.
5. `axiom_inventory.txt`: transitive axiom list for all main theorems and checkers.
6. `p8_certificate.json`: complete exact R/centers/finite witness/edges/weights/certificates, or an explicitly described proof alternative.
7. `p8_continuous_cover.*`: exact polygonal partition and verified branch data.
8. `p8_hypergraph.*`: finite obstruction edge list and Lean-checked noncolorability proof object.
9. `limitations_and_status.md`: precise classification, conditional assumptions and gaps.
10. `referee_handoff.zip`: complete package including the exact sources and evidence, not just a successful terminal transcript.

If p=8 non-attainment is established instead, deliver the universal strict-inequality source and global-localization/perturbation certificates. If the candidate radius is disproved, provide the *better certified continuous covering* and label `CANDIDATE_RADIUS_DISPROVED` without mislabelling finite attainment.
