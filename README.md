# Area p-Center Problem: Exact Global Optimality for p = 8

## Obtaining the repository

Clone the repository using Git, then follow the
independent verification instructions below.

```bash
git clone https://github.com/csuf-dr-k/area-p-center-exact-optimality-p8.git
cd area-p-center-exact-optimality-p8
```

Git, Elan and internet access for obtaining the pinned
Lean and Mathlib dependencies are required.

Lean-verified exact global optimality and finite non-attainment
for the continuous 8-center problem on the closed unit square.

## Mathematical results

Let Q = [0,1]^2 and let rho_p(S) denote the optimal Euclidean
p-center radius for a demand set S contained in Q.

This repository establishes the following results:

1. **Exact global optimality.** The minimum radius of eight
   congruent closed disks covering Q is

       R8 = 0.26030010588652494367050864655163060377584407...

   The lower bound holds for arbitrary center locations in the
   plane. An optimal covering with centers in Q exists.

2. **Finite non-attainment.** For every finite subset V of Q,

       rho_8(V) < rho_8(Q).

   This holds for arbitrary finite cardinalities and real-valued
   demand coordinates, including the empty demand set.

3. **Exact algebraic characterization.** R8 equals the optimum
   of the Melissen-Schuur family and is the unique root of the
   degree-28 literature polynomial in the isolating interval

       [6507502647/25000000000, 2603001059/10000000000].

   The identification is established formally, not merely by
   numerical agreement.

Global uniqueness of the optimal facility configuration is
not claimed.

## Principal Lean theorems

| Declaration | Mathematical content |
|---|---|
| `P8E.main` | Exact global optimality |
| `P8E.full` | Global optimality and algebraic characterization |
| `P8E.headline` | Optimality stated using the unique system root |
| `P8E.L` | Unrestricted global lower bound |
| `P8E.U` | Constructive upper bound |
| `P8E.C0` | Existence and uniqueness of the isolated system root |
| `P8E.bridge` | Degree-28 polynomial identification |
| `P8E.N2` | Unconditional finite non-attainment |
| `P8A.p8_nonatt` | Original unconditional non-attainment theorem |
| `P8A.frontier_good` | Complete localization certificate |

The final exact optimality proof is in
[Research/ExactOptimalityP8/P8EMain.lean](Research/ExactOptimalityP8/P8EMain.lean).

The original non-attainment theorem and localization certificate
are assembled in
[Research/AttainmentP8/cert/P8Cert/Final.lean](Research/AttainmentP8/cert/P8Cert/Final.lean).

## Formal verification status

The original research environment successfully compiled all
277 certificate modules and the final exact optimality proof.

Strict verification and axiom audits passed for `P8E.main`,
`P8E.full`, `P8E.headline`, `P8E.bridge`, `P8E.L`,
`P8E.N2` and `P8A.p8_nonatt`.

The principal theorems depend only on the standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

The certificate generators and numerical discovery programs
are untrusted. Their mathematical certificates are checked
by the Lean kernel using formally proved soundness results.

The original journal status is PROVED_PENDING_RESEARCH_REVIEW.
Independent human research review is not claimed.

## Proof methodology

The proof combines:

- Exact rational interval arithmetic and a contraction argument
  for the isolated polynomial-system root.
- A constructive optimal covering.
- A positive-weight stress identity and exact near-field bounds.
- Global localization by certified branch-and-bound.
- A rigorous finite-demand perturbation argument.
- Exact polynomial identities and interval checks connecting
  the optimum to the degree-28 literature polynomial.

The localization certificate contains:

| Quantity | Value |
|---|---:|
| Frontier regions | 632 |
| Exclusion regions | 630 |
| Acceptance subtrees | 2 |
| Exact branch-and-bound nodes | 2,242,850 |
| Certificate instructions | 31,338,065 |
| Radial leaves | 1,226 |
| Lean certificate modules | 277 |
| Generated Lean certificate size | Approximately 995 MB |

## Repository organization

The two original research directories are preserved to minimize
changes to dependencies and relative paths.

- `Research/ExactOptimalityP8/`: exact global optimality,
  polynomial bridge, source components, generators and audits.
- `Research/AttainmentP8/`: finite non-attainment, localization,
  complete certificate library, generators and computational data.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`:
  standalone Lean dependency configuration.

Detailed research reports:

- [Exact global optimality report](Research/ExactOptimalityP8/REPORT.md)
- [Non-attainment report](Research/AttainmentP8/REPORT.md)

The earlier non-attainment report is preserved as a historical
record. Its statements concerning unresolved exact global
optimality and polynomial identification are superseded by
the later exact optimality report.

## Rechecking the formal proof

### Environment

- Lean: v4.37.0-rc1
- Mathlib: v4.37.0-rc1
- Mathlib commit: 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
- Lean package manager: Lake
- Recommended platform: Linux with substantial RAM and disk space.

With Elan installed, execute from the repository root:

```bash
lake exe cache get
lake build P8Cert.Final
lake env lean Research/ExactOptimalityP8/P8EMain.lean
```

The generated Lean certificate sources are included in full.
The Python generators and pickle files are not required for
this formal verification route.

### Computational requirements

The original certificate build used eight concurrent Lake
processes and required approximately 4.6 hours of wall time
and 36.6 hours of cumulative module build time.

The final exact optimality file required approximately
85 seconds and 9 GB of RAM once the certificate library
was available.

Actual requirements depend on hardware and build parallelism.
The standalone configuration preserves the original dependency versions and passed the reported clean-room build of the baseline commit.


### Independent theorem and axiom inspection

For compilation and axiom inspection in one run,
use the following in place of the final
`lake env lean` command above.
The earlier certificate build, if required, must
already have completed.

The commands use a temporary Lean file and leave the
original verified source unchanged.

```bash
(
    set -e
    AUDIT=$(mktemp --suffix=.lean AuditXXXXXX)
    trap 'rm -f "$AUDIT"' EXIT
    cat Research/ExactOptimalityP8/P8EMain.lean > "$AUDIT"

    cat >> "$AUDIT" <<'LEAN'

#check P8E.full
#check P8E.N2

#print axioms P8E.main
#print axioms P8E.full
#print axioms P8E.headline
#print axioms P8E.bridge
#print axioms P8E.L
#print axioms P8E.N2
#print axioms P8A.p8_nonatt
LEAN

    lake env lean "$AUDIT"
)
```

The expected axiom dependencies for the principal theorems are:

```text
[propext, Classical.choice, Quot.sound]
```

No additional axioms or admitted proof obligations are expected.
In particular, an occurrence of `sorryAx` in the principal theorem
dependencies must not be accepted as a successful verification.

The `#check` commands display the formal mathematical statements.
The `#print axioms` commands report their transitive axiom
dependencies.

An ordinary compilation may produce no output when successful.
Check the process exit status and review any errors or warnings.
The axiom audit provides an additional independent check of the
assumptions underlying the stated results.


## Source integrity

Execute from the repository root:

```bash
(
    cd Research/ExactOptimalityP8
    sha256sum --quiet -c deliverables/source_manifest.sha256
)

(
    cd Research/AttainmentP8
    sha256sum --quiet -c deliverables/source_manifest.sha256
)

(
    cd Research/AttainmentP8/cert
    sha256sum --quiet -c ../deliverables/p8cert_manifest.sha256
)
```

All three active manifests passed following publication
curation. The active supporting-source manifests contain
27 and 216 entries, respectively. All 277 original
certificate-module hashes remain unchanged.

The final exact optimality proof has SHA-256:

    d8a23af328166e7c025a7b3aac55697477db2662cf891a11715ed1c4f17860ba

## Computational certificate regeneration

The repository also preserves the computational data used
by the final localization certificate emission pipeline:

- 610 final regional pickle files.
- 20 previously generated pilot regions.
- Two acceptance subtrees.
- The exact assembly skeleton.
- Near-field certificate data.
- Generator scripts, traces, plans and final build records.

Two oversized pickle files are stored in losslessly compressed
form to accommodate ordinary GitHub file size limits.

Restore them without removing the compressed originals:

```bash
(
    set -e
    cd Research/AttainmentP8

    for ID in 0 1; do
        FILE="generators/full/gen/$ID.pkl"
        gzip -dc "$FILE.gz" > "$FILE"
    done

    sha256sum --quiet -c deliverables/regeneration_data.sha256
)
```

The regeneration manifest contains 614 original data hashes.
Both compressed files were independently verified against
their original uncompressed SHA-256 hashes.

The restored oversized files are excluded by `.gitignore`.

The historical generation pipeline is documented in Section
24.6 of the non-attainment report and in the generator
documentation. Generator scripts may contain references
to the original research workspace or earlier projects.
End-to-end certificate regeneration in the standalone
repository has not yet been independently tested.

Python pickle files must only be deserialized when their
provenance is trusted.

## Research provenance

- Exact optimality source commit: `15411b2`.
- Non-attainment source commit: `d022790`.
- Non-attainment formal checkpoint: S0015.
- Exact optimality formal checkpoint: S0006.
- Non-attainment proof completed: December 4, 2026.
- Exact optimality report: December 6, 2026.

The verified mathematical sources have been preserved
without modification.

Operational journals, obsolete proof stages, failed verification
records, third-party publications, historical ZIP archives,
compiled executables and build caches are excluded from this
publication snapshot.

## Research provenance contact

Pawel Kalczynski, California State University-Fullerton

## Publication scope and independent reproducibility

This repository is a curated academic reproducibility supplement,
not a complete chronological archive of the research process.

The authoritative mathematical sources and their required Lean
certificate modules have been preserved without modification.

The original research repositories and their historical Git
commits are maintained separately and privately.

Independent formal verification requires only Lean, Mathlib,
Lake, and the supplied Lean source files. Python, commercial
optimization solvers, AI systems, and custom verification
scripts are not required.

The optional computational generators and data are retained
for transparency and potential certificate regeneration.
Their complete standalone regeneration has not been tested.
Some retain paths and assumptions from the original environment.

Historical research reports and generator documentation may
refer to omitted intermediate files or original execution
logs. Such references do not imply additional requirements
for formal verification.

The original successful compilation and axiom-audit records
are supplied under the verification directories.

The baseline repository passed the reported clean-room compilation from a downloaded GitHub archive. Independent human mathematical review remains separate.

## Literature

See [REFERENCES.md](REFERENCES.md) for DOI links and
institutional publication records.

## Publication source integrity

From the repository root:

```bash
sha256sum -c provenance/authoritative_proofs.sha256
```

The original source repository commit is recorded in
[provenance/original_repository.txt](provenance/original_repository.txt).

Where available, the original unfiltered source manifests
are retained under provenance/ for historical comparison.
They may list intentionally omitted development materials.
The active source manifests cover the retained source files.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
