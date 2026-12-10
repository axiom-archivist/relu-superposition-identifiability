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

def FramesOrthEquiv {d m : Nat} (W1 W2 : Fin m → Fin d → ℝ) : Prop :=
  ∃ Q : Fin d → Fin d → ℝ,
    IsOrthogonalMatrix Q ∧ ∀ j r, W2 j r = ∑ c : Fin d, Q r c * W1 j c

def FramesSignedOrthEquiv {d m : Nat} (W1 W2 : Fin m → Fin d → ℝ) : Prop :=
  ∃ (Q : Fin d → Fin d → ℝ) (π : Fin m → Fin m) (σ : Fin m → ℝ),
    IsOrthogonalMatrix Q ∧ Function.Bijective π ∧
    (∀ j, σ j = 1 ∨ σ j = -1) ∧
    ∀ j r, W2 j r = σ j * ∑ c : Fin d, Q r c * W1 (π j) c

def IsBinaryInput {m : Nat} (x : Fin m → ℝ) : Prop :=
  ∀ k, x k = 0 ∨ x k = 1

noncomputable def binaryVisibilityMargin {d m : Nat} (W : Fin m → Fin d → ℝ)
    (b : Fin m → ℝ) (i j : Fin m) : ℝ :=
  1 + b i + vecDot (W i) (W j) +
    ∑ k : Fin m,
      if k ≠ i ∧ k ≠ j ∧ 0 < vecDot (W i) (W k) then vecDot (W i) (W k) else 0

theorem gram_eq_iff_orth_equiv {d m : Nat} (W1 W2 : Fin m → Fin d → ℝ) :
    (∀ i j, vecDot (W1 i) (W1 j) = vecDot (W2 i) (W2 j)) ↔
      FramesOrthEquiv W1 W2 := by
  sorry

theorem binary_visibility_gram_and_orth_identifiability {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b1 b2 : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb1 : ∀ i, -1 < b1 i) (hb2 : ∀ i, -1 < b2 i)
    (hbin : ∀ x, IsBinaryInput x →
      reluAutoencoder W1 b1 x = reluAutoencoder W2 b2 x) :
    b1 = b2 ∧
    (∀ i j, max 0 (vecDot (W1 i) (W1 j)) =
      max 0 (vecDot (W2 i) (W2 j))) ∧
    (∀ i j, i ≠ j →
      (0 < binaryVisibilityMargin W1 b1 i j ∨
        0 < binaryVisibilityMargin W1 b1 j i) →
      vecDot (W1 i) (W1 j) = vecDot (W2 i) (W2 j)) ∧
    ((∀ i j, i ≠ j →
      0 < binaryVisibilityMargin W1 b1 i j ∨
        0 < binaryVisibilityMargin W1 b1 j i) →
      FramesOrthEquiv W1 W2) := by
  sorry

theorem binary_invisibility_converse {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb : ∀ i, -1 < b i)
    (hinv : ∀ i j, vecDot (W1 i) (W1 j) ≠ vecDot (W2 i) (W2 j) →
      binaryVisibilityMargin W1 b i j ≤ 0 ∧
        binaryVisibilityMargin W2 b i j ≤ 0) :
    ∀ x, IsBinaryInput x →
      reluAutoencoder W1 b x = reluAutoencoder W2 b x := by
  sorry

theorem binary_continuum_active_nonidentifiable :
    ∃ (W : ℝ → Fin 3 → Fin 2 → ℝ) (b : Fin 3 → ℝ),
      (∀ t, 1 / 2 ≤ t → t ≤ 3 / 5 → IsUnitColumns (W t)) ∧
      (∀ t, 1 / 2 ≤ t → t ≤ 3 / 5 →
        ∀ j, 0 < reluAutoencoder (W t) b (oneSparse j 1) j) ∧
      (∀ t1 t2, 1 / 2 ≤ t1 → t1 ≤ 3 / 5 → 1 / 2 ≤ t2 → t2 ≤ 3 / 5 →
        ∀ x, IsBinaryInput x →
          reluAutoencoder (W t1) b x = reluAutoencoder (W t2) b x) ∧
      (∀ t1 t2, 1 / 2 ≤ t1 → t1 ≤ 3 / 5 → 1 / 2 ≤ t2 → t2 ≤ 3 / 5 →
        t1 ≠ t2 → ¬ FramesSignedOrthEquiv (W t1) (W t2)) := by
  sorry

theorem binary_sparsity_hierarchy_separation :
    ∃ (WA WB : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ),
      IsUnitColumns WA ∧ IsUnitColumns WB ∧ (∀ i, -1 < b i) ∧
      (∀ x : Fin 3 → ℝ, IsBinaryInput x → (∑ k : Fin 3, x k) ≤ 2 →
        reluAutoencoder WA b x = reluAutoencoder WB b x) ∧
      ¬ FramesSignedOrthEquiv WA WB ∧
      (∀ (W' : Fin 3 → Fin 3 → ℝ) (b' : Fin 3 → ℝ),
        IsUnitColumns W' → (∀ i, -1 < b' i) →
        (∀ x, IsBinaryInput x →
          reluAutoencoder WA b x = reluAutoencoder W' b' x) →
        b' = b ∧ FramesOrthEquiv WA W') := by
  sorry

theorem two_sparse_unit_cube_orth_identifiability {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b1 b2 : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb1 : ∀ i, -1 < b1 i) (hb2 : ∀ i, -1 < b2 i)
    (heq : ∀ i j a c, 0 ≤ a → a ≤ 1 → 0 ≤ c → c ≤ 1 →
      reluAutoencoder W1 b1 (twoSparse i j a c) =
        reluAutoencoder W2 b2 (twoSparse i j a c)) :
    b1 = b2 ∧ FramesOrthEquiv W1 W2 := by
  sorry

end ReluIdentifiability
