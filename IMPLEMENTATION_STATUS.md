# Formalization status

Formal implementation began on 7 September 2026. The original handoff is
preserved in Git commit `fcc72de`. The source of mathematical obligations is
still `blueprint/proofs/detailed_proofs.tex` and its selected `ready-route.json`.

The original definitions have moved, unchanged, to `HotSpots/Definitions.lean`.
`Showcase.lean` imports the support library and retains the exact original
theorem type. **Its final proof is still the original `sorry`.**

## First implemented foundation

The support library contains actual proofs of:

- Compact-test L² integrability, linearity and a.e. invariance of weak pairs,
  and weak-gradient uniqueness on arbitrary open sets.
- Continuous compact-test functionals on the existing L² Hilbert product;
  the weak graph as their closed-kernel intersection; completeness; coordinate
  contractions; injectivity of the scalar coordinate on open sets; and maps
  in both directions between graph elements and original weak pairs.
- The classical/weak gradient identity for C¹ functions with L² data, smooth
  compact-test admissibility, and constant-test admissibility at finite volume.
- The actual unweighted variational resolvent, constructed from the adjoint
  of the scalar inclusion: its unique variational solution, contraction,
  positivity as a quadratic form, self-adjointness, and injectivity. Compact
  tests separate L² functions, which also proves that the inclusion has dense
  range. Form eigenfunctions satisfy the corresponding resolvent equation.
- Exact equivalences for all three original eigenfunction predicates:
  eigenfunctions, first positive eigenfunctions, and a.e. simple first
  eigenfunctions. These retain all original H¹ tests and ambient representatives.
- Nonnegativity of weak eigenvalues, zero mean at a nonzero eigenvalue on
  finite-volume sets, and orthogonality at distinct eigenvalues.

The 14 earlier statement-audit lemmas were migrated without changing their
names into `HotSpots/Foundations/Basic.lean`. The support library never imports
`Showcase`; there is no cycle through the unfinished main theorem.

These are supporting results, not 204 completed route units. In particular,
`resolvent_compact_of_inclusion` is explicitly conditional: compact inclusion
has **not** been established. Quadratic-form positivity does not assert
preservation of pointwise nonnegativity by heat or resolvents.

## Remote verification

The first checkpoint has 56 new theorem/lemma declarations and the 14 migrated
lemmas. The support axiom audit passed for all 169 public and private support
declarations, including definitions and generated declarations. The combined
build passed with only the expected warning for the unchanged main placeholder.

All Lean compilation runs via `ssh lukas@lemma.farm`, in `/home/lukas/HotSpots`,
using `/home/lukas/.elan/bin/lake`, Lean 4.33.0, and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Dependencies are never updated by the
sync script. The remote project uses its existing shared package cache.

From this local checkout:

```sh
python3 verification/formalization/check_foundations.py
```

This checks the original definitions and target against the preserved
handoff, syncs implementation sources, builds `HotSpots` and `Showcase`, then
runs the support axiom audit and the current statement audit remotely.
`CheckFoundations.lean` examines every public and private HotSpots support
declaration and rejects any axiom except `propext`, `Classical.choice`, and
`Quot.sound`. It rejects `sorryAx` and kernel-external computation axioms.
The separate main audit still reports its unfinished dependency.

Saved outputs and source hashes are in `verification/formalization/`.
`checked-state.json` describes the last successful complete verification run;
compare its hashes after further edits. Historical audit logs and package
manifests describe the original delivery and have not been rewritten.

For one implementation target or one audit file:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.NeumannResolvent
python3 verification/remote_check.py lean verification/formalization/CheckFoundations.lean
```

## Next dependency checkpoints

1. Add the bounded-positive-weight version of the same weak graph and form.
   Keep the distributional derivative identity unweighted and prove the
   measure/representative equivalences explicitly. The present unweighted
   graph remains the exact final-target interface.
2. Establish convex-domain smooth density and compact inclusion. Only then
   instantiate compact self-adjoint spectral theory for the actual domains.
3. Develop the ordered spectral and energy identities, then interval traces
   and mixed forms, following the selected route. Defer heat regularity,
   weighted core/wings, and barrel limits until these prerequisites compile.

Compile and audit each completed dependency slice. A desired spectral or heat
record must not replace construction of its witness. Keep new mathematical
gaps and conditional results explicit; preserve the original final target.
