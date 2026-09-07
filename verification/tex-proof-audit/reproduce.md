The audit does not require any changes to the mathematical source files or project dependencies.

To reproduce the pinned-source search from the HotSpots folder, using the same SSH environment documented by the project:

```sh
ssh lukas@lemma.farm 'cd /home/lukas/HotSpots && python3 -' < verification/tex-proof-audit/mathlib_scan.py > verification/tex-proof-audit/mathlib-search-evidence.json
```

The script records the actual Mathlib revision and Lean version. Confirm that the revision agrees with `audit-metadata.json` before treating the output as the same audit. All matches are saved, including irrelevant matches. The script is read-only on the remote machine.

To reproduce the 28 positive API checks:

```sh
ssh lukas@lemma.farm 'cd /home/lukas/HotSpots && /home/lukas/.elan/bin/lake env lean --stdin' < verification/tex-proof-audit/MathlibAvailability.lean
```

The expected exit status is zero. These are declaration/type checks, not proofs of the main result or of missing APIs. The saved `mathlib-availability.log` includes the full types and the recorded exit status.

To repeat the source scan at the exact saved upstream revision:

```sh
python3 verification/tex-proof-audit/scan_upstream.py
```

This reads `upstream-head.json`, downloads the source archive for that exact commit into memory, and writes `upstream-search-evidence.json`. It installs nothing and does not update the project's Mathlib. The recorded commit remains a fixed snapshot even if upstream master has moved.

The source searches are evidence for the feasibility review, not a mechanically certified proof of nonexistence of any possible formulation. In particular, names such as Sobolev, Brownian, spectral theorem, divergence theorem, and maximum principle need inspection of their actual types and assumptions. The report and availability log document those distinctions.

`audit-metadata.json` records the SHA-256 hashes of the original TEX, original Lean statement, manifest, and toolchain. Source-line references in the reports refer to those versions. The earlier statement audit and its 14 supporting lemmas are a separate check; this audit introduces no new mathematical infrastructure.
