Refactored TEX validation (7 September 2026)

Source: ../../convex_hot_spots_sqrt_e_refactored.tex
PDF: ../../output/pdf/convex_hot_spots_sqrt_e_refactored.pdf

- 92 numbered nodes with stable labels and proof-status metadata.
- 93 labels total, including the ratio equation; no duplicates or unresolved references.
- Recorded dependency graph is acyclic. This is a structural check, not a mathematical proof of dependency completeness.
- latexmk compiled the source to 31 pages; the final log has no LaTeX warnings or overfull boxes.
- Rendered pages were visually reviewed; the final title/contents and module table were rechecked after layout edits.
- Original TEX and Showcase.lean hashes match the preceding audit. No Lean code was written or modified.
- 8 analytic input nodes, 14 verification-pending nodes, and 1 external theorem node remain explicit. The 55 C nodes contain local arguments conditional on their dependencies, not formal proofs.

The file is a refactored research proof specification for a future blueprint. Neither successful compilation nor this structural validation certifies the proposed main mathematical result. See the source's status legend and verification obligations.

Rebuild from the project directory:
    latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=verification/tex-refactor-build convex_hot_spots_sqrt_e_refactored.tex

The JSON file structural-check.json records the final source hash, nodes, statuses, dependencies, topological order, and original-source hashes.
