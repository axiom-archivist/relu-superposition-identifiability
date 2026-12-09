# Summary

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License

Package: `relu-superposition-identifiability` — a Palomar Registry
v0.4, Lean 4.35.0 / Mathlib v4.35.0 formalization (module system)
of a four-theorem identifiability phase transition for the tied
ReLU autoencoder `f_{W,b}(x) = ReLU(WᵀWx + b)` over unit-column
frames, addressing `MAIS-O3` (Lionel Levine, arXiv:2609.15289,
2026-09-14) in the noiseless setting stated in `README.md`.

Compared theorems (all in `ReluIdentifiability.Challenge`, proved
in `ReluIdentifiability.Solution`):

1. `one_sparse_positive_part_blindness` — one-sparse behaviour with
   nonpositive bias depends only on the positive part of the Gram
   matrix.
2. `one_sparse_zero_bias_nonidentifiable` — two unit-column frames
   in `ℝ²` reproduce every nonnegative one-sparse input at zero
   bias yet are not signed-orthogonal equivalent
   (off-diagonal Gram invariants `998/625` vs `1250/625`).
3. `binary_all_sparsity_active_nonidentifiable` — at bias
   `(-3/4, -3/4, -3/4)`, two non-equivalent unit-column frames agree
   on all binary inputs in `{0,1}³` while the first frame is
   strictly active on each one-sparse unit input (value `1/4`);
   off-diagonal Gram invariants `998/625` vs `45222/28561`.
4. `two_sparse_continuous_active_gram_identifiability` — for biases
   `> -1`, agreement on all nonnegative two-sparse inputs forces
   equal biases and equal Gram matrices in every dimension.

Out of scope (not formalized, not claimed): the noisy/stochastic
`MAIS-O3` estimation problem `y = Φx + ξ` with `ℓ¹` penalty, sample
size and support correlations, non-unit column norms, and deriving
`O(d)` equivalence from Gram equality.

Verification: dual independent exact rational verifiers
(`verifiers/verify_identifiability.cpp`, C++17 `-Wall -Wextra
-Werror`, 64-bit integer arithmetic; and
`verifiers/verify_identifiability_py.py`, `fractions.Fraction`),
both `--audit` with `drift=0` including negative mutation controls;
`lake build`; real `leanprover/comparator` via `comparator.json`
(permitted axioms `propext`, `Quot.sound`, `Classical.choice`);
and `lake env lean --trust=0` replay of `Solution.lean`
(zero `sorry`, zero `native_decide`).
