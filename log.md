# Research and verification log

## Scope
PC-6847's registered target is the least symmetric Choi weight of a one-work-qubit dilation of the antisymmetric qutrit Werner–Holevo channel. The supplied task package was inspected; its original gated files are not redistributed.

## Mathematical development
- Finite-dimensional numerical polar-decomposition searches suggested an attained threshold (3-2 sqrt(2))/6. Numerical results are not used as proof.
- The rectangular skew-block Gram identity and a rank-m kernel projector reduce the uniform estimate to a dual quadratic form.
- A weighted square completion and a scalar rational tangent certificate close the bound for nonuniform as well as uniform bath marginals.
- An explicit 6-by-3 isometry attains the bound at m=1.
- The seven Lean modules formalize these statements, culminating in the original registered theorem without additional hypotheses.

## Verification
- Lean 4.35.0; Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Earlier CI runs exposed typeclass scope, real/complex coercion, sum-reindexing, and syntax errors. These were corrected iteratively; the public commit and Actions history records the failed attempts.
- Run 26: DualProjection compiled, with a remaining spectral inverse simplification.
- Run 28: all six auxiliary modules compiled; FinalProof had a parsing error.
- Run 29, commit 7505862c4aaf36a248ddea1bd2bb431f65a84663: all seven modules built; standalone Solution.lean compiled; the same-version Lake comparator replay against the registered definitions and statement accepted the solution.
- Both uniform_symmetric_bound and wernerHolevoOneBitMinimum depend only on propext, Classical.choice, Quot.sound.
- The verified standalone file is now at submission/Solution.lean; check_output.txt contains the actual successful comparator transcript.

Run: https://github.com/youn34756-ship-it/PC-006847/actions/runs/48380493736

The official gated Python wrapper and its PhysLean container have not been executed here. The comparator replay was performed in an independent Mathlib project. No official wrapper JSON verdict or maintainer acceptance is claimed.

## Reproduction
Use the original PC-006847 package, copy submission/Solution.lean into its submission directory, and follow its tests/README.md. For the independent environment, use the public CI workflow and pinned lake-manifest.json; run lake build and inspect the standalone comparator artifact.

The proof covers the registered qutrit problem, not a classification of every finite-dimensional unital channel.
