# Hot spots theorem showcase

`Showcase.lean` gives the statement of Theorem 1.1 (`thm:main`) in
`convex_hot_spots_sqrt_e.tex`, including both the existence assertion and
the limit of the supremal ratios. It imports only Mathlib and includes all
problem-specific definitions. Its sole theorem has the requested `sorry` proof.

The definitions use the standard distributional gradient for H¹(K) and the
Neumann identity tested against all of H¹(K). Simplicity is equality up to
scalar multiplication almost everywhere on K. The ratio uses signed maxima
on the closure and boundary. The supremum includes eigenvalues of arbitrary
multiplicity; simplicity is required only for the constructed examples.

Functions are represented on the ambient Euclidean space, with continuity
required only on the closure of K. Values outside that closure do not affect
the statement. Maxima are expressed using `sSup` of the image; compactness
and continuity make these the maxima in the paper. `C_cvx` likewise uses the
real supremum, with the usual finite-dimensional boundedness of the hot spots
ratios understood when relating it to the paper's notation.

Compilation was performed over SSH in `/home/lukas/HotSpots` on
`lukas@lemma.farm`, using Lean **4.33.0** and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`.
The server reuses the cached packages from `/home/lukas/8Log/.lake/packages`;
its Mathlib checkout resolves to
`/home/lukas/TsirelsonNew/.lake/packages/mathlib`.

To repeat the check on the server:

```sh
ssh lukas@lemma.farm 'cd /home/lukas/HotSpots && /home/lukas/.elan/bin/lake env lean Showcase.lean'
```

The check succeeds with only the expected `declaration uses sorry` warning.
This verifies that the statement and definitions typecheck; the mathematical
theorem remains unproved. The paper has not been modified.
