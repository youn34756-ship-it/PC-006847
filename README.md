# PC-006847 — exact one-work-qubit threshold

For the registered qutrit Werner–Holevo milestone, the attained minimum symmetric weight is

`p* = (3 - 2 sqrt(2))/6`.

The proof is uniform over all positive finite bath dimensions and gives an explicit witness with bath dimension one.

## Verification

- [Standalone submission/Solution.lean](submission/Solution.lean), generated verbatim from the seven proof modules at commit `7505862c4aaf36a248ddea1bd2bb431f65a84663`.
- [Successful Lean 4.35.0 and Lake comparator run #29](https://github.com/youn34756-ship-it/PC-006847/actions/runs/48380493736).
- [Verified solution and log artifact](https://github.com/youn34756-ship-it/PC-006847/actions/runs/48380493736/artifacts/16324411130).
- [Comparator log](https://github.com/youn34756-ship-it/PC-006847/actions/runs/48380493736/artifacts/16322254630).

The unconditional theorem `wernerHolevoOneBitMinimum` compiles and depends only on `propext`, `Classical.choice`, and `Quot.sound`. The same-version Lake comparator, run with the registered statement and permitted axioms, reported "Lean default kernel accepts the solution" and "Your solution is okay!"

This is a successful independent replay of the registered checker method, not an acceptance decision by the Physics Commons maintainers. It proves the registered Werner–Holevo milestone, not a classification of arbitrary unital channels. The original benchmark archive is not redistributed.

[Physics Commons PC-6847](https://openrsi.foundation/openrsi-physics/#commons/p/PC-6847).

## Submission materials

- [submission/Solution.lean](submission/Solution.lean): exactly the standalone proof verified in run 29.
- [check_output.txt](check_output.txt): actual comparator transcript (independent replay, not a Python-wrapper JSON verdict).
- [PROOF.md](PROOF.md): mathematical proof outline and source context.
- [log.md](log.md): research and reproduction log.
- [trace/verification.md](trace/verification.md): reconstructed redacted verification record, not a full raw AI trajectory.

To run the official wrapper, obtain the original gated PC-006847 package and follow its tests/README.md with the verified submission/ directory. The gated archive is not redistributed here.
