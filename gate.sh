#!/bin/bash
# Gate for the QuadMiquel Lean formalisation. Passes only if all of these hold:
#  * the sources contain no `sorry`, `admit`, `native_decide`, `axiom`, `#eval`, `run_cmd`,
#    `initialize`, `IO`, `set_option`, or syntax-extension commands (which could redefine
#    `#print axioms`);
#  * the library builds without errors;
#  * the gate itself generates the `#print axioms` report for each REQUIRED theorem;
#  * each REQUIRED theorem uses only Lean's standard axioms (propext, Classical.choice, Quot.sound).
# SCAFFOLD=1 skips the forbidden-token check and also tolerates `sorryAx`, so a partially
# finished development can be checked while it still contains `sorry`.
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")" || exit 1
NS="QuadMiquel"
LIB="QuadMiquel"
REQUIRED="QuadMiquel.miquel QuadMiquel.miquel_norm QuadMiquel.steiner_circle QuadMiquel.steiner_circle_dist QuadMiquel.simson QuadMiquel.simson_cr QuadMiquel.steiner_parallel QuadMiquel.miquelPt_frame QuadMiquel.circ_frame QuadMiquel.feet_frame QuadMiquel.frame QuadMiquel.meet_mem_left QuadMiquel.meet_mem_right QuadMiquel.foot_eq QuadMiquel.miquel_den QuadMiquel.miq1 QuadMiquel.miq2 QuadMiquel.miq3 QuadMiquel.miq4 QuadMiquel.stein1 QuadMiquel.stein2 QuadMiquel.stein3 QuadMiquel.steinM QuadMiquel.simF2 QuadMiquel.simF3 QuadMiquel.simF4 QuadMiquel.par34 QuadMiquel.circC_T1 QuadMiquel.circC_T2 QuadMiquel.circC_T3 QuadMiquel.circC_T4 QuadMiquel.solve_A34 QuadMiquel.carrier_eq_line QuadMiquel.meet_eq_iff QuadMiquel.circ_eq_circumcenter QuadMiquel.ortho_eq_orthocenter QuadMiquel.foot_eq_orthogonalProjection QuadMiquel.genPos_vertices_ne QuadMiquel.genPos_triangles QuadMiquel.genPos_iff QuadMiquel.miquelPt_ne_vertices QuadMiquel.A12_not_on_circ QuadMiquel.A12_not_mem_centres QuadMiquel.miquelPt_spec QuadMiquel.miquelPt_unique QuadMiquel.simson_feet_ne QuadMiquel.ortho34_eq_iff QuadMiquel.steiner_parallel_affine QuadMiquel.foot_mem QuadMiquel.foot_perp QuadMiquel.mem_line_iff QuadMiquel.steiner_parallel_all QuadMiquel.orthocentres_not_all_eq' QuadMiquel.ortho12_ne_of_eq34 QuadMiquel.steiner_parallel_line QuadMiquel.orthocentres_collinear' QuadMiquel.ortho_frame QuadMiquel.dH14 QuadMiquel.dH24 QuadMiquel.par14 QuadMiquel.par24 QuadMiquel.parallel_of_real_mul QuadMiquel.l14b_carrier QuadMiquel.l14b_mem QuadMiquel.l14b_mem_iff QuadMiquel.l14b_genPos QuadMiquel.l14b_meet QuadMiquel.l14b_setup QuadMiquel.l14b_tri QuadMiquel.l14b_orthocenter QuadMiquel.l14b_circumcenter QuadMiquel.l14b_mem_circumsphere QuadMiquel.l14b_setupT QuadMiquel.l14b_miquel QuadMiquel.l14b_miquel_mem QuadMiquel.l14b_parallel_iff QuadMiquel.l14b_noconc QuadMiquel.l14b_foot QuadMiquel.l14_triangles_exist QuadMiquel.l14_miquel QuadMiquel.l14_steiner_circle QuadMiquel.l14_simson QuadMiquel.l14_steiner_parallel_line QuadMiquel.l14wbA_base QuadMiquel.l14wbA_master QuadMiquel.l14w_miquel QuadMiquel.l14w_steiner_circle QuadMiquel.l14w_simson QuadMiquel.l14w_steiner_parallel_line QuadMiquel.l14wbP_base QuadMiquel.l14wbP_master QuadMiquel.l14w_miquel_perp QuadMiquel.l14w_steiner_circle_perp QuadMiquel.l14w_simson_perp QuadMiquel.l14w_steiner_parallel_line_perp QuadMiquel.Classical.Configuration.vertex_exists_unique QuadMiquel.Classical.Configuration.triangle_independent QuadMiquel.Classical.cov_E5_a QuadMiquel.Classical.cov_E5_a_unique QuadMiquel.Classical.cov_E6_a QuadMiquel.Classical.cov_E7_a QuadMiquel.Classical.cov_E7_b_part QuadMiquel.Classical.cov_E7_b QuadMiquel.Classical.cov_E8_a QuadMiquel.tritangentCenter_equidist QuadMiquel.tritangentCenter_mem_steiner16Circle QuadMiquel.steiner16_cospherical QuadMiquel.tritangentCenter_on_two_families QuadMiquel.steiner16_orthogonal QuadMiquel.steiner16_axes_perp QuadMiquel.steiner16_familyA_collinear QuadMiquel.steiner16_familyB_collinear"
SOURCES="QuadMiquel/*.lean QuadMiquel.lean"
[ -e .lake/packages/mathlib ] || { echo "FAIL: Mathlib packages missing (run setup by hand)"; exit 1; }
if [ "${SCAFFOLD:-0}" != "1" ]; then
  if grep -nE "\bsorry\b|\badmit\b|native_decide|\baxiom\b|#eval|\brun_cmd\b|\binitialize\b|\bIO\b|\bdebug\.|\bmacro|\belab|\bsyntax\b|\bnotation\b|\binfix|\bprefix\b|\bpostfix\b|import Lean|open Lean|\bset_option\b" $SOURCES; then
    echo "FAIL: forbidden token"; exit 1; fi
fi
build=$(lake build $LIB 2>&1); bstatus=$?
printf '%s\n' "$build" | tail -3
[ "$bstatus" -eq 0 ] || { printf '%s\n' "$build"; echo "FAIL: build"; exit 1; }
root=$(lake env lean "$LIB.lean" 2>&1) || { printf '%s\n' "$root"; echo "FAIL: build (root file)"; exit 1; }
chk=".gatecheck_$$.lean"
trap 'rm -f "$chk"' EXIT
{ echo "import $LIB"; for t in $REQUIRED; do echo "#print axioms $t"; done; } > "$chk"
out=$(lake env lean "$chk" 2>&1); status=$?
printf '%s\n' "$out"
[ "$status" -eq 0 ] || { echo "FAIL: axiom report"; exit 1; }
echo "$out" | grep -qE "(^|:)[[:space:]]*error" && { echo "FAIL: Lean reported an error"; exit 1; }
flat=$(printf '%s\n' "$out" | awk '/^'"'"'/{if(buf!="")print buf; buf=$0; next} {buf=buf" "$0} END{if(buf!="")print buf}')
reports=$(printf '%s\n' "$flat" | grep -E "depends on axioms|does not depend on any axioms")
n=0
for t in $REQUIRED; do
  te=$(printf '%s' "$t" | sed 's/[.]/\\./g')
  c=$(printf '%s\n' "$reports" | grep -cE "^'$te' (depends on axioms|does not depend)")
  [ "$c" -eq 1 ] || { echo "FAIL: expected one axiom report for $t, found $c"; exit 1; }
  n=$((n+1))
done
[ "$(printf '%s\n' "$reports" | grep -c .)" -eq "$n" ] || { echo "FAIL: unexpected extra reports"; exit 1; }
printf '%s\n' "$reports" | grep "depends on axioms" | grep -qv '\]' && { echo "FAIL: unterminated axiom list"; exit 1; }
if [ "${SCAFFOLD:-0}" = "1" ]; then ALLOW='^(propext|Classical\.choice|Quot\.sound|sorryAx)$'; else ALLOW='^(propext|Classical\.choice|Quot\.sound)$'; fi
bad=$(printf '%s\n' "$reports" | grep "depends on axioms" | sed 's/.*depends on axioms: *\[//; s/\].*//' \
      | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' | sort -u | grep -vE "$ALLOW")
[ -n "$bad" ] && { echo "FAIL: nonstandard axioms: $bad"; exit 1; }
echo "PASS ($n declarations, standard axioms only)"
