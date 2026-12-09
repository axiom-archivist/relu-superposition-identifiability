module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace ReluIdentifiability

def vecDot {d : Nat} (u v : Fin d → ℝ) : ℝ :=
  ∑ t : Fin d, u t * v t

def IsUnitColumns {d m : Nat} (W : Fin m → Fin d → ℝ) : Prop :=
  ∀ j : Fin m, vecDot (W j) (W j) = 1

def relu (z : ℝ) : ℝ :=
  max 0 z

def reluAutoencoder {d m : Nat} (W : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => relu ((∑ j : Fin m, vecDot (W i) (W j) * x j) + b i)

def oneSparse {m : Nat} (j : Fin m) (c : ℝ) : Fin m → ℝ :=
  fun k => if k = j then c else 0

def twoSparse {m : Nat} (i j : Fin m) (a c : ℝ) : Fin m → ℝ :=
  fun k => (if k = i then a else 0) + (if k = j then c else 0)

def IsOrthogonalMatrix {d : Nat} (Q : Fin d → Fin d → ℝ) : Prop :=
  ∀ a b : Fin d, (∑ r : Fin d, Q r a * Q r b) = if a = b then 1 else 0

def FramesSignedOrthEquiv {d m : Nat} (W1 W2 : Fin m → Fin d → ℝ) : Prop :=
  ∃ (Q : Fin d → Fin d → ℝ) (π : Fin m → Fin m) (σ : Fin m → ℝ),
    IsOrthogonalMatrix Q ∧ Function.Bijective π ∧
    (∀ j, σ j = 1 ∨ σ j = -1) ∧
    ∀ j r, W2 j r = σ j * ∑ c : Fin d, Q r c * W1 (π j) c

theorem one_sparse_positive_part_blindness {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb : ∀ i, b i ≤ 0)
    (hpos : ∀ i j, max 0 (vecDot (W1 i) (W1 j)) =
      max 0 (vecDot (W2 i) (W2 j)))
    (j : Fin m) (c : ℝ) (hc : 0 ≤ c) :
    reluAutoencoder W1 b (oneSparse j c) =
      reluAutoencoder W2 b (oneSparse j c) := by
  sorry

theorem one_sparse_zero_bias_nonidentifiable :
    ∃ W1 W2 : Fin 3 → Fin 2 → ℝ,
      IsUnitColumns W1 ∧ IsUnitColumns W2 ∧
      (∀ j c, 0 ≤ c →
        reluAutoencoder W1 (fun _ => 0) (oneSparse j c) = oneSparse j c) ∧
      (∀ j c, 0 ≤ c →
        reluAutoencoder W2 (fun _ => 0) (oneSparse j c) = oneSparse j c) ∧
      ¬ FramesSignedOrthEquiv W1 W2 := by
  sorry

theorem binary_all_sparsity_active_nonidentifiable :
    ∃ (W1 W2 : Fin 3 → Fin 2 → ℝ) (b : Fin 3 → ℝ),
      IsUnitColumns W1 ∧ IsUnitColumns W2 ∧
      (∀ j, 0 < reluAutoencoder W1 b (oneSparse j 1) j) ∧
      (∀ x : Fin 3 → ℝ, (∀ k, x k = 0 ∨ x k = 1) →
        reluAutoencoder W1 b x = reluAutoencoder W2 b x) ∧
      ¬ FramesSignedOrthEquiv W1 W2 := by
  sorry

theorem two_sparse_continuous_active_gram_identifiability {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b1 b2 : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb1 : ∀ i, -1 < b1 i) (hb2 : ∀ i, -1 < b2 i)
    (heq : ∀ i j a c, 0 ≤ a → 0 ≤ c →
      reluAutoencoder W1 b1 (twoSparse i j a c) =
        reluAutoencoder W2 b2 (twoSparse i j a c)) :
    b1 = b2 ∧ ∀ i j, vecDot (W1 i) (W1 j) = vecDot (W2 i) (W2 j) := by
  sorry

end ReluIdentifiability
