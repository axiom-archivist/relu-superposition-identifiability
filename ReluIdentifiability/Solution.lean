module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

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

theorem relu_of_nonpos {z : ℝ} (h : z ≤ 0) : relu z = 0 :=
  max_eq_left h

theorem relu_of_nonneg {z : ℝ} (h : 0 ≤ z) : relu z = z :=
  max_eq_right h

theorem sum_mul_oneSparse {m : Nat} (G : Fin m → Fin m → ℝ) (i j : Fin m)
    (c : ℝ) :
    (∑ k : Fin m, G i k * oneSparse j c k) = G i j * c := by
  have h : ∀ k : Fin m, G i k * oneSparse j c k =
      if k = j then G i k * c else 0 := by
    intro k
    by_cases hk : k = j <;> simp [oneSparse, hk]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_ite_eq']
  simp

theorem sum_mul_twoSparse {m : Nat} (G : Fin m → Fin m → ℝ) (i p q : Fin m)
    (a c : ℝ) :
    (∑ k : Fin m, G i k * twoSparse p q a c k) = G i p * a + G i q * c := by
  have h : ∀ k : Fin m, G i k * twoSparse p q a c k =
      (if k = p then G i k * a else 0) + (if k = q then G i k * c else 0) := by
    intro k
    by_cases hp : k = p <;> by_cases hq : k = q <;>
      simp [twoSparse, hp, hq, mul_add]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem reluAutoencoder_oneSparse_apply {d m : Nat}
    (W : Fin m → Fin d → ℝ) (b : Fin m → ℝ) (j i : Fin m) (c : ℝ) :
    reluAutoencoder W b (oneSparse j c) i =
      relu (vecDot (W i) (W j) * c + b i) := by
  show relu ((∑ k : Fin m, vecDot (W i) (W k) * oneSparse j c k) + b i) = _
  rw [sum_mul_oneSparse (fun i k => vecDot (W i) (W k)) i j c]

theorem reluAutoencoder_twoSparse_apply {d m : Nat}
    (W : Fin m → Fin d → ℝ) (b : Fin m → ℝ) (p q i : Fin m) (a c : ℝ) :
    reluAutoencoder W b (twoSparse p q a c) i =
      relu (vecDot (W i) (W p) * a + vecDot (W i) (W q) * c + b i) := by
  show relu ((∑ k : Fin m, vecDot (W i) (W k) * twoSparse p q a c k) + b i) = _
  rw [sum_mul_twoSparse (fun i k => vecDot (W i) (W k)) i p q a c]

theorem vecDot_add_sq {d : Nat} (u v : Fin d → ℝ) :
    (∑ t : Fin d, (u t + v t) ^ 2) =
      vecDot u u + 2 * vecDot u v + vecDot v v := by
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin d)),
      (u t + v t) ^ 2 = u t * u t + 2 * (u t * v t) + v t * v t := by
    intro t _
    ring
  calc (∑ t : Fin d, (u t + v t) ^ 2)
      = ∑ t : Fin d, (u t * u t + 2 * (u t * v t) + v t * v t) :=
        Finset.sum_congr rfl hterm
    _ = (∑ t : Fin d, u t * u t) + (∑ t : Fin d, 2 * (u t * v t)) +
          (∑ t : Fin d, v t * v t) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = vecDot u u + 2 * vecDot u v + vecDot v v := by
        unfold vecDot
        rw [← Finset.mul_sum]

theorem vecDot_sub_sq {d : Nat} (u v : Fin d → ℝ) :
    (∑ t : Fin d, (u t - v t) ^ 2) =
      vecDot u u - 2 * vecDot u v + vecDot v v := by
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin d)),
      (u t - v t) ^ 2 = u t * u t - 2 * (u t * v t) + v t * v t := by
    intro t _
    ring
  calc (∑ t : Fin d, (u t - v t) ^ 2)
      = ∑ t : Fin d, (u t * u t - 2 * (u t * v t) + v t * v t) :=
        Finset.sum_congr rfl hterm
    _ = (∑ t : Fin d, u t * u t) - (∑ t : Fin d, 2 * (u t * v t)) +
          (∑ t : Fin d, v t * v t) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = vecDot u u - 2 * vecDot u v + vecDot v v := by
        unfold vecDot
        rw [← Finset.mul_sum]

theorem neg_one_le_vecDot_of_unit {d : Nat} {u v : Fin d → ℝ}
    (hu : vecDot u u = 1) (hv : vecDot v v = 1) :
    -1 ≤ vecDot u v := by
  have hnonneg : 0 ≤ ∑ t : Fin d, (u t + v t) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  rw [vecDot_add_sq, hu, hv] at hnonneg
  linarith

theorem vecDot_le_one_of_unit {d : Nat} {u v : Fin d → ℝ}
    (hu : vecDot u u = 1) (hv : vecDot v v = 1) :
    vecDot u v ≤ 1 := by
  have hnonneg : 0 ≤ ∑ t : Fin d, (u t - v t) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  rw [vecDot_sub_sq, hu, hv] at hnonneg
  linarith

theorem reluAutoencoder_oneSparse_of_offdiag_nonpos {d m : Nat}
    (W : Fin m → Fin d → ℝ) (hU : IsUnitColumns W)
    (hoff : ∀ i j : Fin m, i ≠ j → vecDot (W i) (W j) ≤ 0) :
    ∀ j c, 0 ≤ c →
      reluAutoencoder W (fun _ => 0) (oneSparse j c) = oneSparse j c := by
  intro j c hc
  funext i
  rw [reluAutoencoder_oneSparse_apply]
  by_cases hij : i = j
  · subst hij
    rw [hU i]
    simp only [one_mul, add_zero]
    rw [relu_of_nonneg hc]
    simp [oneSparse]
  · have hpre : vecDot (W i) (W j) * c + (fun _ => (0 : ℝ)) i ≤ 0 := by
      simp only []
      have hmul := mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) hc
      simpa using hmul
    rw [relu_of_nonpos hpre]
    simp [oneSparse, hij]

def gramFrobSq {d m : Nat} (W : Fin m → Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (vecDot (W i) (W j)) ^ 2

theorem gramFrobSq_eq_of_framesSignedOrthEquiv {d m : Nat}
    {W1 W2 : Fin m → Fin d → ℝ} (h : FramesSignedOrthEquiv W1 W2) :
    gramFrobSq W1 = gramFrobSq W2 := by
  obtain ⟨Q, π, σ, hQ, hπ, hσ, hW⟩ := h
  have hdot : ∀ i j : Fin m, vecDot (W2 i) (W2 j) =
      (σ i * σ j) * vecDot (W1 (π i)) (W1 (π j)) := by
    intro i j
    have step1 : vecDot (W2 i) (W2 j) = (σ i * σ j) *
        ∑ r : Fin d, (∑ c : Fin d, Q r c * W1 (π i) c) *
          (∑ e : Fin d, Q r e * W1 (π j) e) := by
      unfold vecDot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [hW i r, hW j r]
      ring
    rw [step1]
    congr 1
    calc (∑ r : Fin d, (∑ c : Fin d, Q r c * W1 (π i) c) *
            (∑ e : Fin d, Q r e * W1 (π j) e))
        = ∑ r : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            (Q r c * W1 (π i) c) * (Q r e * W1 (π j) e) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_mul_sum _ _ _ _
      _ = ∑ c : Fin d, ∑ r : Fin d, ∑ e : Fin d,
            (Q r c * W1 (π i) c) * (Q r e * W1 (π j) e) :=
          Finset.sum_comm
      _ = ∑ c : Fin d, ∑ e : Fin d, ∑ r : Fin d,
            (Q r c * W1 (π i) c) * (Q r e * W1 (π j) e) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c : Fin d, ∑ e : Fin d,
            (W1 (π i) c * W1 (π j) e) * (∑ r : Fin d, Q r c * Q r e) := by
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring
      _ = ∑ c : Fin d, W1 (π i) c * W1 (π j) c := by
          apply Finset.sum_congr rfl
          intro c _
          have hterm : ∀ e : Fin d,
              (W1 (π i) c * W1 (π j) e) * (∑ r : Fin d, Q r c * Q r e) =
                if e = c then W1 (π i) c * W1 (π j) e else 0 := by
            intro e
            rw [hQ c e]
            by_cases he : e = c
            · subst he
              simp
            · have hne : c ≠ e := fun hc => he hc.symm
              simp [he, hne]
          rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_ite_eq']
          simp
      _ = vecDot (W1 (π i)) (W1 (π j)) := rfl
  have hσsq : ∀ j : Fin m, (σ j) ^ 2 = 1 := by
    intro j
    rcases hσ j with hj | hj <;> rw [hj] <;> norm_num
  have hsq : ∀ i j : Fin m, (vecDot (W2 i) (W2 j)) ^ 2 =
      (vecDot (W1 (π i)) (W1 (π j))) ^ 2 := by
    intro i j
    rw [hdot i j]
    calc ((σ i * σ j) * vecDot (W1 (π i)) (W1 (π j))) ^ 2
        = ((σ i) ^ 2 * (σ j) ^ 2) * (vecDot (W1 (π i)) (W1 (π j))) ^ 2 := by
          ring
      _ = (vecDot (W1 (π i)) (W1 (π j))) ^ 2 := by
          rw [hσsq i, hσsq j]
          ring
  have hreindex : (∑ i : Fin m, ∑ j : Fin m,
        (vecDot (W1 (π i)) (W1 (π j))) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m, (vecDot (W1 i) (W1 j)) ^ 2 := by
    apply Fintype.sum_bijective π hπ
    intro i
    apply Fintype.sum_bijective π hπ
    intro j
    rfl
  unfold gramFrobSq
  rw [← hreindex]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (hsq i j).symm

noncomputable def witnessW1 : Fin 3 → Fin 2 → ℝ := fun j r =>
  if j = 0 then (if r = 0 then 1 else 0)
  else if j = 1 then (if r = 0 then -3 / 5 else 4 / 5)
  else (if r = 0 then -3 / 5 else -4 / 5)

def witnessW2 : Fin 3 → Fin 2 → ℝ := fun j r =>
  if j = 0 then (if r = 0 then 1 else 0)
  else if j = 1 then (if r = 0 then 0 else 1)
  else (if r = 0 then -1 else 0)

noncomputable def witnessW3 : Fin 3 → Fin 2 → ℝ := fun j r =>
  if j = 0 then (if r = 0 then -12 / 13 else -5 / 13)
  else if j = 1 then (if r = 0 then 0 else 1)
  else (if r = 0 then 12 / 13 else -5 / 13)

theorem witnessW1_unit : IsUnitColumns witnessW1 := by
  intro j
  fin_cases j <;> norm_num [witnessW1, vecDot, Fin.sum_univ_two]

theorem witnessW2_unit : IsUnitColumns witnessW2 := by
  intro j
  fin_cases j <;> norm_num [witnessW2, vecDot, Fin.sum_univ_two]

theorem witnessW3_unit : IsUnitColumns witnessW3 := by
  intro j
  fin_cases j <;> norm_num [witnessW3, vecDot, Fin.sum_univ_two]

theorem witnessW1_offdiag_nonpos :
    ∀ i j : Fin 3, i ≠ j → vecDot (witnessW1 i) (witnessW1 j) ≤ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    (try norm_num [witnessW1, vecDot, Fin.sum_univ_two] at hij) <;>
    norm_num [witnessW1, vecDot, Fin.sum_univ_two]

theorem witnessW2_offdiag_nonpos :
    ∀ i j : Fin 3, i ≠ j → vecDot (witnessW2 i) (witnessW2 j) ≤ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    (try norm_num [witnessW2, vecDot, Fin.sum_univ_two] at hij) <;>
    norm_num [witnessW2, vecDot, Fin.sum_univ_two]

theorem gramFrobSq_witnessW1 : gramFrobSq witnessW1 = 2873 / 625 := by
  norm_num [gramFrobSq, witnessW1, vecDot, Fin.sum_univ_three, Fin.sum_univ_two]

theorem gramFrobSq_witnessW2 : gramFrobSq witnessW2 = 5 := by
  norm_num [gramFrobSq, witnessW2, vecDot, Fin.sum_univ_three, Fin.sum_univ_two]

theorem gramFrobSq_witnessW3 : gramFrobSq witnessW3 = 130905 / 28561 := by
  norm_num [gramFrobSq, witnessW3, vecDot, Fin.sum_univ_three, Fin.sum_univ_two]

theorem one_sparse_positive_part_blindness {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb : ∀ i, b i ≤ 0)
    (hpos : ∀ i j, max 0 (vecDot (W1 i) (W1 j)) =
      max 0 (vecDot (W2 i) (W2 j)))
    (j : Fin m) (c : ℝ) (hc : 0 ≤ c) :
    reluAutoencoder W1 b (oneSparse j c) =
      reluAutoencoder W2 b (oneSparse j c) := by
  funext i
  rw [reluAutoencoder_oneSparse_apply, reluAutoencoder_oneSparse_apply]
  have hp := hpos i j
  by_cases hx : vecDot (W1 i) (W1 j) ≤ 0
  · have hx0 : max 0 (vecDot (W1 i) (W1 j)) = 0 := max_eq_left hx
    rw [hx0] at hp
    have hy : vecDot (W2 i) (W2 j) ≤ 0 := by
      have hle := le_max_right (0 : ℝ) (vecDot (W2 i) (W2 j))
      linarith
    rw [relu_of_nonpos (by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hx hc
      linarith [hb i]),
      relu_of_nonpos (by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hy hc
      linarith [hb i])]
  · have hxpos : 0 < vecDot (W1 i) (W1 j) := not_le.mp hx
    have hx0 : max 0 (vecDot (W1 i) (W1 j)) = vecDot (W1 i) (W1 j) :=
      max_eq_right hxpos.le
    rw [hx0] at hp
    have hypos : 0 < vecDot (W2 i) (W2 j) := by
      by_cases hy : vecDot (W2 i) (W2 j) ≤ 0
      · have hy0 : max 0 (vecDot (W2 i) (W2 j)) = 0 := max_eq_left hy
        linarith
      · exact not_le.mp hy
    have hy0 : max 0 (vecDot (W2 i) (W2 j)) = vecDot (W2 i) (W2 j) :=
      max_eq_right hypos.le
    rw [hy0] at hp
    rw [hp]

theorem one_sparse_zero_bias_nonidentifiable :
    ∃ W1 W2 : Fin 3 → Fin 2 → ℝ,
      IsUnitColumns W1 ∧ IsUnitColumns W2 ∧
      (∀ j c, 0 ≤ c →
        reluAutoencoder W1 (fun _ => 0) (oneSparse j c) = oneSparse j c) ∧
      (∀ j c, 0 ≤ c →
        reluAutoencoder W2 (fun _ => 0) (oneSparse j c) = oneSparse j c) ∧
      ¬ FramesSignedOrthEquiv W1 W2 := by
  refine ⟨witnessW1, witnessW2, witnessW1_unit, witnessW2_unit,
    reluAutoencoder_oneSparse_of_offdiag_nonpos witnessW1 witnessW1_unit
      witnessW1_offdiag_nonpos,
    reluAutoencoder_oneSparse_of_offdiag_nonpos witnessW2 witnessW2_unit
      witnessW2_offdiag_nonpos, ?_⟩
  intro hequiv
  have hinv := gramFrobSq_eq_of_framesSignedOrthEquiv hequiv
  rw [gramFrobSq_witnessW1, gramFrobSq_witnessW2] at hinv
  norm_num at hinv

theorem binary_all_sparsity_active_nonidentifiable :
    ∃ (W1 W2 : Fin 3 → Fin 2 → ℝ) (b : Fin 3 → ℝ),
      IsUnitColumns W1 ∧ IsUnitColumns W2 ∧
      (∀ j, 0 < reluAutoencoder W1 b (oneSparse j 1) j) ∧
      (∀ x : Fin 3 → ℝ, (∀ k, x k = 0 ∨ x k = 1) →
        reluAutoencoder W1 b x = reluAutoencoder W2 b x) ∧
      ¬ FramesSignedOrthEquiv W1 W2 := by
  refine ⟨witnessW1, witnessW3, fun _ => -3 / 4, witnessW1_unit,
    witnessW3_unit, ?_, ?_, ?_⟩
  · intro j
    rw [reluAutoencoder_oneSparse_apply, witnessW1_unit j]
    norm_num [relu]
  · intro x hx
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
      rcases hx2 with hx2 | hx2 <;>
      · funext i
        fin_cases i <;>
          simp [reluAutoencoder, vecDot, Fin.sum_univ_three, Fin.sum_univ_two,
            witnessW1, witnessW3, relu, hx0, hx1, hx2] <;>
          norm_num [relu]
  · intro hequiv
    have hinv := gramFrobSq_eq_of_framesSignedOrthEquiv hequiv
    rw [gramFrobSq_witnessW1, gramFrobSq_witnessW3] at hinv
    norm_num at hinv

theorem two_sparse_continuous_active_gram_identifiability {d m : Nat}
    (W1 W2 : Fin m → Fin d → ℝ) (b1 b2 : Fin m → ℝ)
    (h1 : IsUnitColumns W1) (h2 : IsUnitColumns W2)
    (hb1 : ∀ i, -1 < b1 i) (hb2 : ∀ i, -1 < b2 i)
    (heq : ∀ i j a c, 0 ≤ a → 0 ≤ c →
      reluAutoencoder W1 b1 (twoSparse i j a c) =
        reluAutoencoder W2 b2 (twoSparse i j a c)) :
    b1 = b2 ∧ ∀ i j, vecDot (W1 i) (W1 j) = vecDot (W2 i) (W2 j) := by
  have hb_eq : ∀ i, b1 i = b2 i := by
    intro i
    have h := heq i i 1 0 zero_le_one le_rfl
    have hi := congrFun h i
    rw [reluAutoencoder_twoSparse_apply, reluAutoencoder_twoSparse_apply] at hi
    have e1 : vecDot (W1 i) (W1 i) * 1 + vecDot (W1 i) (W1 i) * 0 + b1 i =
        1 + b1 i := by
      rw [h1 i]
      ring
    have e2 : vecDot (W2 i) (W2 i) * 1 + vecDot (W2 i) (W2 i) * 0 + b2 i =
        1 + b2 i := by
      rw [h2 i]
      ring
    rw [e1, e2,
      relu_of_nonneg (show (0 : ℝ) ≤ 1 + b1 i by linarith [hb1 i]),
      relu_of_nonneg (show (0 : ℝ) ≤ 1 + b2 i by linarith [hb2 i])] at hi
    linarith
  constructor
  · funext i
    exact hb_eq i
  · intro i j
    by_cases hij : i = j
    · subst hij
      rw [h1 i, h2 i]
    · set t : ℝ := (1 + b1 i) / 2 with ht_def
      have ht_pos : 0 < t := by
        rw [ht_def]
        linarith [hb1 i]
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have ht2 : 1 + b1 i = 2 * t := by
        rw [ht_def]
        ring
      have h := heq i j 1 t zero_le_one ht_pos.le
      have hi := congrFun h i
      rw [reluAutoencoder_twoSparse_apply, reluAutoencoder_twoSparse_apply] at hi
      have e1 : vecDot (W1 i) (W1 i) * 1 + vecDot (W1 i) (W1 j) * t + b1 i =
          1 + b1 i + t * vecDot (W1 i) (W1 j) := by
        rw [h1 i]
        ring
      have e2 : vecDot (W2 i) (W2 i) * 1 + vecDot (W2 i) (W2 j) * t + b2 i =
          1 + b2 i + t * vecDot (W2 i) (W2 j) := by
        rw [h2 i]
        ring
      rw [e1, e2] at hi
      have hbound1 : -1 ≤ vecDot (W1 i) (W1 j) :=
        neg_one_le_vecDot_of_unit (h1 i) (h1 j)
      have hbound2 : -1 ≤ vecDot (W2 i) (W2 j) :=
        neg_one_le_vecDot_of_unit (h2 i) (h2 j)
      have hpos1 : 0 < 1 + b1 i + t * vecDot (W1 i) (W1 j) := by
        have hprod : 0 ≤ t * (vecDot (W1 i) (W1 j) + 1) :=
          mul_nonneg ht_pos.le (by linarith)
        linarith
      have hpos2 : 0 < 1 + b2 i + t * vecDot (W2 i) (W2 j) := by
        have hprod : 0 ≤ t * (vecDot (W2 i) (W2 j) + 1) :=
          mul_nonneg ht_pos.le (by linarith)
        have hb_i := hb_eq i
        linarith
      rw [relu_of_nonneg hpos1.le, relu_of_nonneg hpos2.le] at hi
      have hmul : t * vecDot (W1 i) (W1 j) = t * vecDot (W2 i) (W2 j) := by
        have hb_i := hb_eq i
        linarith
      exact mul_left_cancel₀ ht_ne hmul

end ReluIdentifiability
