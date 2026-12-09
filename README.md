# Active-Neuron ReLU Superposition Identifiability Phase Transition

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) with Mathlib v4.35.0.

## Source problem and exact scope

This package addresses Open Problem `MAIS-O3` (The geometry and
identifiability of superposition) in Lionel Levine, "Math for AI
Safety: An invitation for mathematicians", arXiv:2609.15289
(September 14, 2026), stated there as follows: activations have the
form `y = Φx + ξ`, where the columns `v₁, …, vₘ` of `Φ` are unit
feature directions, `ξ` is noise, and the sparse codes `x` have
correlated supports; the dictionary is estimated sparse-autoencoder
style by minimizing reconstruction error plus an `ℓ¹` penalty on the
codes over dictionaries with unit-norm columns; and the question is
to determine, in terms of the coherence
`μ = max_{i≠j} |⟨vᵢ, vⱼ⟩|`, the sparsity, the sample size, and the
support correlations, when every minimizer recovers the true
directions up to permutation and scaling, and when it instead merges
co-occurring directions into one.

The model formalized here is the noiseless tied ReLU toy model of
Elhage et al. (2022), *Toy Models of Superposition*:
`f_{W,b}(x) = ReLU(W^T W x + b)`, written in coordinates as
`(reluAutoencoder W b x) i = relu((∑ⱼ vecDot (W i) (W j) * x j) + b i)`
for unit-column frames `W : Fin m → Fin d → ℝ`.

Scope boundary, stated once and applied throughout: the noise `ξ`,
stochastic observations, the `ℓ¹`-penalized estimation problem,
sample size and support correlations, arbitrary non-unit column
norms, and the standard linear-algebra deduction of `O(d)`
equivalence from Gram equality are **not** formalized and are outside
the compared Lean types. No claim is made here to resolve `MAIS-O3`
as stated above. The compared content is exactly the four theorems
below: a phase transition inside the noiseless tied ReLU model
between one-sparse (and binary-input) blindness and two-sparse
continuous active recovery of the bias and the full Gram matrix.

## Definitions

From `ReluIdentifiability/Challenge.lean` (pure data):

- `vecDot u v = ∑ t, u t * v t`
- `IsUnitColumns W ↔ ∀ j, vecDot (W j) (W j) = 1`
- `relu z = max 0 z`
- `reluAutoencoder W b x = fun i => relu ((∑ j, vecDot (W i) (W j) * x j) + b i)`
- `oneSparse j c = fun k => if k = j then c else 0`
- `twoSparse i j a c = fun k => (if k = i then a else 0) + (if k = j then c else 0)`
- `IsOrthogonalMatrix Q ↔ ∀ a b, (∑ r, Q r a * Q r b) = if a = b then 1 else 0`
- `FramesSignedOrthEquiv W1 W2`: there exist an orthogonal `Q`, a
  bijection `π`, and signs `σ j ∈ {1, -1}` with
  `W2 j r = σ j * ∑ c, Q r c * W1 (π j) c` for all `j, r`.

## Compared theorems

The types below are exactly the types declared in `Challenge.lean`
and proved in `Solution.lean`, listed in `comparator.json`.

1. `ReluIdentifiability.one_sparse_positive_part_blindness`

   For all `d m`, unit-column `W1 W2 : Fin m → Fin d → ℝ`, bias `b`
   with `∀ i, b i ≤ 0`, if
   `∀ i j, max 0 (vecDot (W1 i) (W1 j)) = max 0 (vecDot (W2 i) (W2 j))`,
   then for all `j c` with `0 ≤ c`,
   `reluAutoencoder W1 b (oneSparse j c) = reluAutoencoder W2 b (oneSparse j c)`.

2. `ReluIdentifiability.one_sparse_zero_bias_nonidentifiable`

   There exist `W1 W2 : Fin 3 → Fin 2 → ℝ` with `IsUnitColumns W1`,
   `IsUnitColumns W2`, both satisfying
   `∀ j c, 0 ≤ c → reluAutoencoder Wi (fun _ => 0) (oneSparse j c) = oneSparse j c`,
   and `¬ FramesSignedOrthEquiv W1 W2`.

3. `ReluIdentifiability.binary_all_sparsity_active_nonidentifiable`

   There exist `W1 W2 : Fin 3 → Fin 2 → ℝ` and `b : Fin 3 → ℝ` with
   `IsUnitColumns W1`, `IsUnitColumns W2`,
   `∀ j, 0 < reluAutoencoder W1 b (oneSparse j 1) j`,
   agreement on every binary input
   (`∀ x, (∀ k, x k = 0 ∨ x k = 1) → reluAutoencoder W1 b x = reluAutoencoder W2 b x`),
   and `¬ FramesSignedOrthEquiv W1 W2`.

4. `ReluIdentifiability.two_sparse_continuous_active_gram_identifiability`

   For all `d m`, `W1 W2 : Fin m → Fin d → ℝ`, `b1 b2 : Fin m → ℝ`
   with `IsUnitColumns W1`, `IsUnitColumns W2`, `∀ i, -1 < b1 i`,
   `∀ i, -1 < b2 i`, and agreement on all nonnegative two-sparse
   inputs, the conclusion is `b1 = b2` and
   `∀ i j, vecDot (W1 i) (W1 j) = vecDot (W2 i) (W2 j)`.

## Exact rational witnesses

Rows are the feature vectors `W j ∈ ℝ²`, in order `j = 0, 1, 2`.

- `W1`: `(1, 0)`, `(-3/5, 4/5)`, `(-3/5, -4/5)`.
  Gram matrix `[[1, -3/5, -3/5], [-3/5, 1, -7/25], [-3/5, -7/25, 1]]`;
  off-diagonal Gram Frobenius invariant
  `∑_{i≠j} ⟨wᵢ,wⱼ⟩² = 998/625`.
- `W2`: `(1, 0)`, `(0, 1)`, `(-1, 0)`.
  Gram matrix `[[1, 0, -1], [0, 1, 0], [-1, 0, 1]]`;
  off-diagonal invariant `1250/625`.
- `W3`: `(-12/13, -5/13)`, `(0, 1)`, `(12/13, -5/13)`.
  Gram matrix `[[1, -5/13, -119/169], [-5/13, 1, -5/13], [-119/169, -5/13, 1]]`;
  off-diagonal invariant `45222/28561`.

In particular `998/625 ≠ 1250/625` and `998/625 ≠ 45222/28561`.
For theorem 3 the common bias is `b = (-3/4, -3/4, -3/4)`, and the
active value on a one-sparse unit input is
`reluAutoencoder W1 b (oneSparse j 1) j = 1/4 > 0`.

## Verification

Independent exact verifiers (no shared code, zero floating point):

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror \
  verifiers/verify_identifiability.cpp -o /tmp/verify_identifiability
/tmp/verify_identifiability --audit   # AUDIT PASS drift=0
python3 verifiers/verify_identifiability_py.py --audit  # AUDIT PASS drift=0
```

Lean checks:

```sh
lake build ReluIdentifiability.Challenge ReluIdentifiability.Solution ReluIdentifiability
lake env lean --trust=0 ReluIdentifiability/Solution.lean
lake env comparator comparator.json
```

`Solution.lean` contains no `sorry`, no `native_decide`, and no
custom axioms; its axioms are within
`["propext", "Quot.sound", "Classical.choice"]`.
