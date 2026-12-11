# The complete quadrilateral in Lean 4: Miquel point, Steiner circle, Simson line, Steiner's parallel

For four lines in general position: the four circumcircles pass through an explicit common point M (the Miquel point); the four circumcentres and M are concyclic (Steiner/Miquel circle); the feet of the perpendiculars from M to the four lines are collinear (the Simson line of the quadrilateral); and that line is parallel to the line of the four orthocentres (Steiner), with no extra hypothesis. With bridges to Mathlib.

This repository is one of two Lean 4 developments accompanying the paper *The complete quadrilateral in
Lean 4: Newton–Gauss, Bodenmiller, the Miquel point, the Steiner circle and the Simson line* (J. Bald,
2026). The two developments share one file of definitions (`QuadMiquel/Basic.lean`, identical up to its
namespace). The paper states each theorem in prose with every hypothesis and reports the verification
summarised below.

**Status:** all statements proved, no `sorry`. `gate.sh` checks **112** named declarations (104 original + 8 Steiner 16-center theorems).

## Main statements

| Lean name | File:line | Statement |
|---|---|---|
| `QuadMiquel.miquel` | `QuadMiquel/Miquel.lean:162` | the four circumcircles pass through M |
| `QuadMiquel.miquelPt_unique` | `QuadMiquel/Bridge.lean:496` | M is the only point on the circumcircles of T₄, T₃, T₁ |
| `QuadMiquel.steiner_circle` | `QuadMiquel/Miquel.lean:200` | the four circumcentres and M are cospherical |
| `QuadMiquel.simson` | `QuadMiquel/Simson.lean:155` | the four feet from M are collinear |
| `QuadMiquel.steiner_parallel_line` | `QuadMiquel/Parallel.lean:241` | Simson line ∥ affine span of the four orthocentres (Mathlib `AffineSubspace.Parallel`), general position only |
| `QuadMiquel.ortho34_eq_iff` | `QuadMiquel/Bridge.lean:577` | H₃ = H₄ ⇔ L₁ ⟂ L₂ |
| `QuadMiquel.circ_eq_circumcenter` | `QuadMiquel/Bridge.lean:94` | local circumcentre = Mathlib `circumcenter` |
| `QuadMiquel.foot_eq_orthogonalProjection` | `QuadMiquel/Bridge.lean:129` | local foot = Mathlib orthogonal projection |

Every theorem assumes only that the four lines are in general position (`GenPos`: nonzero directions,
no two parallel, no three concurrent). Read the Lean statement for the exact form.

## Extension: Steiner's 16-center theorem

`QuadMiquel/Steiner16Algebra.lean` and `QuadMiquel/Steiner16.lean` formalize Steiner's 16-center theorem for the 16 tritangent centers (4 incenters and 12 excenters) of the four triangles of a complete quadrilateral (`UnitQuad`):

| Lean name | File | Statement |
|---|---|---|
| `QuadMiquel.tritangentCenter_equidist` | `QuadMiquel/Steiner16.lean` | Each tritangent center has equal signed distance `s k * r` to the 3 sidelines of its triangle |
| `QuadMiquel.tritangentCenter_mem_steiner16Circle` | `QuadMiquel/Steiner16.lean` | Every tritangent center lies on its corresponding Steiner 16-point circle |
| `QuadMiquel.steiner16_cospherical` | `QuadMiquel/Steiner16.lean` | The 4 tritangent centers for each sign tuple are cospherical (8 four-point circles) |
| `QuadMiquel.tritangentCenter_on_two_families` | `QuadMiquel/Steiner16.lean` | Each tritangent center lies on one circle from family A (`∏ s = 1`) and one from family B (`∏ s = -1`) |
| `QuadMiquel.steiner16_orthogonal` | `QuadMiquel/Steiner16.lean` | Every circle in family A is orthogonal to every circle in family B |
| `QuadMiquel.steiner16_axes_perp` | `QuadMiquel/Steiner16.lean` | Center-to-center vectors in family A and family B are perpendicular |
| `QuadMiquel.steiner16_familyA_collinear` | `QuadMiquel/Steiner16.lean` | Centers of family A are collinear (radical axis of family B) |
| `QuadMiquel.steiner16_familyB_collinear` | `QuadMiquel/Steiner16.lean` | Centers of family B are collinear (radical axis of family A) |

## Layers 14 and 15

`QuadMiquel/L14Miquel.lean` (Layer 14) restates the main theorems using only Mathlib definitions, without this repository's own definitions, proves the restatements from the library, and gives explicit configurations showing that the hypotheses can be satisfied (33 declarations). `QuadMiquel/L15Classical.lean` (Layer 15, namespace `QuadMiquel.Classical`) reproduces verbatim classical definitions and statements of E5–E8 (Miquel point, Steiner circle, Simson line, Steiner parallel) that another AI model wrote from textbook statements without seeing this code; its `cov_*` theorems prove each of them from this development (9 declarations, including the two construction obligations). None of the writer's statements turned out to be false. `cov_E7_b` is a new proof that the feet of the perpendiculars from an arbitrary point are not all equal; `cov_E8_a` uses Mathlib's `AffineSubspace.Parallel`, which allows the two lines to coincide. All of these declarations are in the gate's `REQUIRED` list.

## Verification

`./gate.sh` builds the library and runs `#print axioms` on the 112 declarations in its `REQUIRED`
list. It fails if a source file contains `sorry`, `admit`, `native_decide`, `axiom`, `#eval`, `run_cmd`,
`set_option`, a macro or syntax extension; if the build fails; or if any listed declaration depends on
anything other than `propext`, `Classical.choice` and `Quot.sound`.

Expected output: `PASS (112 declarations, standard axioms only)`. Checked on x86-64 Linux and arm64
macOS at the pinned Mathlib revision.

`bash tests/tamper.sh` plants defects in scratch copies (ax2line, evalfake, falsehyp, macro, sorry, wrap) and checks that the gate
rejects each one.

The paper also reports a statement-level battery (conclusion mutations, contradiction probe,
satisfiability witnesses, hypothesis ablation, unused-variable linter), a blind re-formalisation of
the statements from the paper's prose with a Lean equivalence check, an independent numerical re-check,
and a prior-art search. Those results, and their limits, are in the paper's Verification section.

## Build

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # if Lean is not installed
lake exe cache get
lake build
./gate.sh
bash tests/tamper.sh
```

Toolchain: Lean `v4.33.1`, Mathlib (revision pinned in `lake-manifest.json`). `gate.sh` never fetches:
run `lake exe cache get` first.

## Note on how this was produced

The formal proofs and documentation were developed with the help of large-language-model AI
assistants. The author directed the work, reviewed the statements, and is responsible for the result.
The Lean kernel checks every proof.

## License

Code: Apache License 2.0 (see `LICENSE`). Documentation: CC BY 4.0.
