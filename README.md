# Hot spots formalization

The goal is to prove both conclusions of `HotSpots.main` in `Showcase.lean`,
under the original definitions and pinned Lean/Mathlib versions.
The theorem is still unfinished. The unweighted and weighted Sobolev graphs,
variational resolvents, smooth density, Poincaré estimates, compact inclusion,
ordered Neumann spectra, spectral heat flow, and the simple interval spectra
with a positive normalized mixed ground state are implemented in `HotSpots`. Current checked coverage is 24 of 204 selected
proof units (11.8%).

Read [IMPLEMENTATION_STATUS.md](IMPLEMENTATION_STATUS.md) for the current
implemented scope, verification commands, and next dependency checkpoints.
[START_HERE.md](START_HERE.md) is the original mathematical handoff; its
preparation assessments are separate from the new compiled evidence.

All Lean compilation happens remotely in `/home/lukas/HotSpots` through
`ssh lukas@lemma.farm`. To sync the local implementation, build, check the
unchanged target, and audit the support library's axioms:

```sh
python3 verification/formalization/check_foundations.py
```

The percentage counts manually matched complete route units, not effort or
helper declarations. After a remote audit, report it with:

```sh
python3 verification/formalization/progress.py
```

The new verification records are under `verification/formalization/`.
The original handoff is preserved in Git commit `fcc72de`; historical
package manifests and audit logs remain unchanged.
