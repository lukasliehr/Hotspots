Continue the HotSpots investigation using the saved audit in:

- `/Users/lukasliehr/Desktop/HotSpots/verification/tex-proof-audit/findings.md`
- `/Users/lukasliehr/Desktop/HotSpots/verification/tex-proof-audit/dependency-ledger.csv`
- `/Users/lukasliehr/Desktop/HotSpots/verification/tex-proof-audit/lean-decomposition.md`
- `/Users/lukasliehr/Desktop/HotSpots/verification/tex-proof-audit/mathlib-availability.log`

The source paper is `/Users/lukasliehr/Desktop/HotSpots/convex_hot_spots_sqrt_e.tex`; the statement file is `/Users/lukasliehr/Desktop/HotSpots/Showcase.lean`. The latter matches the intended main mathematical statement according to the earlier correspondence audit, but its theorem ends in `sorry`. The 14 lemmas in `verification/StatementAudit.lean` prove supporting facts only, not the main result or the PDE foundations.

My constraint remains: **I do not want to build additional mathematical infrastructure.** Local lemmas about this construction are acceptable; developing general Sobolev boundary theory, Neumann operators and semigroups, or reflected stochastic calculus is not. Do not hide such development inside a large lemma. Do not replace missing theory by axioms, `sorry`, opaque assertions, or assumptions asserting the desired convergence results and present the resulting conditional theorem as the original theorem.

The completed audit found:

1. The TEX is not mathematically self-contained. It imports the general-domain hot-spots upper bound and expressly leaves major analytic foundations unproved at lines 1819–1828. Its three-stage lower-bound construction remains a research draft, not a verified theorem.
2. The high-level organization is useful, but many theorem-sized steps are paragraphs rather than precise interfaces. The saved decomposition identifies the missing statements and quantifier requirements.
3. Mathlib was checked at the project's pinned commit `db584cd6d46c92f209a44c0f1c829460d327499d` with Lean 4.33.0: 8,311 source files searched and 28 positive API checks compiled successfully. A source-only check of upstream `80cbd0498ab39e21d24d6730b3f932cec672a702` (6 September 2026) searched 8,488 files. Both lack the necessary ready-made Neumann domain PDE/heat theory and reflected Itô calculus. Do not assume upgrading Mathlib fixes this.
4. Useful existing support includes Fourier-based whole-space Sobolev theory, a differential Laplacian, compact-operator spectral results, Gaussian/MGF/Chernoff/Hoeffding tools, Brownian predicates and deterministic-time shift results, discrete-time martingale inequalities, ordinary ODE theory, a box divergence theorem, and smooth function approximation. Their actual hypotheses matter. They do not supply the paper's complete analytic prerequisites.
5. There is a concrete barrel-theorem hypothesis problem: at line 1452 V is only assumed convex, but the proof uses V bounded and a bounded gradient. On D=(0,1), V(x)=−log x makes the displayed radius negative near 0 for every finite p. This disproves that construction inference from convexity alone; it is not a counterexample to the full theorem. The fixed finite potentials used in the construction appear to satisfy suitable stronger regularity hypotheses. There is also the minor `orm`/`\norm` typo at line 394.

Proceed with mathematical review and feasibility assessment before any full Lean implementation. First read the saved evidence; do not repeat broad searches unless a revision changed or a specific plausible theorem could close a gap. Verify any proposed replacement result against its exact source and hypotheses. Distinguish: a false assertion, a missing hypothesis, an unproved standard input, a compressed but potentially valid argument, and an unavailable Mathlib theorem.

For any proposed continuation, explain which of the following it accomplishes: repairing or independently checking the TEX; proving a limited elementary component with current Mathlib; or finding a substantially different argument that actually avoids the unavailable foundations. Preserve the original main result, signed maxima, simplicity requirement for examples, unrestricted multiplicity in the supremum, and every-sufficiently-large-dimension quantifiers. Keep the iterated parameter order and the distinction between ordinary and weighted heat.

Do not promise a complete Mathlib-only formalization of the present proof unless the identified blockers have actually been resolved without violating my constraint. Record new conclusions, exact source references, and any remaining obstacles in the audit folder so later work can continue from them. The original TEX, Lean statement, and dependency files were unchanged by the audit; check their hashes in `audit-metadata.json` before relying on old line references.
