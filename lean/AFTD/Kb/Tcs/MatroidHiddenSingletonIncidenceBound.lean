import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.C

/-!
# matroid_hidden_singleton_incidence_bound

Topic: algorithms   Node: 5560e31c6ee8

Provenance: helper lemma. Color-bin singleton counting step for the hidden-class coverage route to OP-1998.

For any partial coloring of n rows and any binning, twice the number of nonempty color-bin cells is at most n plus the number of singleton cells. In particular if the incidence count is at least (1/2+ε)n, at least 2εn rows are certified as singleton occurrences.
-/

def matroid_hidden_singleton_incidence_bound_cell {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) (x : Fin n) :
    Option (Fin k × Fin B) :=
  (g x).map fun c => (c, f x)

def matroid_hidden_singleton_incidence_bound_s_set {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => g x ≠ none ∧ ∀ y : Fin n, g y = g x → f y = f x → y = x

def matroid_hidden_singleton_incidence_bound_fib {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) (z : Fin k × Fin B) :
    Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => matroid_hidden_singleton_incidence_bound_cell g f x = some z

def matroid_hidden_singleton_incidence_bound_t_set {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) (z : Fin k × Fin B) :
    Finset (Fin n) :=
  (matroid_hidden_singleton_incidence_bound_s_set g f).filter fun x =>
    matroid_hidden_singleton_incidence_bound_cell g f x = some z

lemma matroid_hidden_singleton_incidence_bound_cell_eq_some {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B)
    (x : Fin n) (z : Fin k × Fin B) :
    matroid_hidden_singleton_incidence_bound_cell g f x = some z ↔ g x = some z.1 ∧ f x = z.2 := by
  dsimp [matroid_hidden_singleton_incidence_bound_cell]
  cases g x with
  | none => simp
  | some c => simp [Prod.ext_iff]

lemma matroid_hidden_singleton_incidence_bound_one_le_t_card {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B)
    (z : Fin k × Fin B) (h : (matroid_hidden_singleton_incidence_bound_fib g f z).card = 1) :
    1 ≤ (matroid_hidden_singleton_incidence_bound_t_set g f z).card := by
  rw [Finset.card_eq_one] at h
  rcases h with ⟨x, hx⟩
  have hx_fib : x ∈ matroid_hidden_singleton_incidence_bound_fib g f z := by
    rw [hx]; exact Finset.mem_singleton_self x
  have hx_cell : matroid_hidden_singleton_incidence_bound_cell g f x = some z := by
    have hx_fib' : x ∈ Finset.univ.filter fun x : Fin n =>
        matroid_hidden_singleton_incidence_bound_cell g f x = some z := hx_fib
    exact (Finset.mem_filter.mp hx_fib').2
  have hx_cell_pair :=
    (matroid_hidden_singleton_incidence_bound_cell_eq_some g f x z).mp hx_cell
  have hx_S : x ∈ matroid_hidden_singleton_incidence_bound_s_set g f := by
    dsimp [matroid_hidden_singleton_incidence_bound_s_set]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · rw [hx_cell_pair.1]; simp
    · intro y hy_g hy_f
      have hy_cell : matroid_hidden_singleton_incidence_bound_cell g f y = some z := by
        rw [matroid_hidden_singleton_incidence_bound_cell_eq_some]
        exact ⟨by rw [hy_g, hx_cell_pair.1], by rw [hy_f, hx_cell_pair.2]⟩
      have hy_fib : y ∈ matroid_hidden_singleton_incidence_bound_fib g f z := by
        show y ∈ Finset.univ.filter fun x : Fin n =>
          matroid_hidden_singleton_incidence_bound_cell g f x = some z
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hy_cell⟩
      rw [hx] at hy_fib
      exact Finset.mem_singleton.mp hy_fib
  have hx_T : x ∈ matroid_hidden_singleton_incidence_bound_t_set g f z := by
    dsimp [matroid_hidden_singleton_incidence_bound_t_set]
    rw [Finset.mem_filter]
    exact ⟨hx_S, hx_cell⟩
  exact Finset.card_pos.mpr ⟨x, hx_T⟩

lemma matroid_hidden_singleton_incidence_bound_pointwise {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) (z : Fin k × Fin B) :
    2 * (if 1 ≤ (matroid_hidden_singleton_incidence_bound_fib g f z).card then 1 else 0) ≤
      (matroid_hidden_singleton_incidence_bound_fib g f z).card +
      (matroid_hidden_singleton_incidence_bound_t_set g f z).card := by
  rcases eq_or_ne (matroid_hidden_singleton_incidence_bound_fib g f z).card 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (matroid_hidden_singleton_incidence_bound_fib g f z).card 1 with h1 | h1
  · have := matroid_hidden_singleton_incidence_bound_one_le_t_card g f z h1
    simp only [h1, le_refl, ↓reduceIte, mul_one]
    omega
  · have : (if 1 ≤ (matroid_hidden_singleton_incidence_bound_fib g f z).card then 1 else 0) = 1 := by
      rw [if_pos]; omega
    rw [this, mul_one]
    omega

lemma matroid_hidden_singleton_incidence_bound_sum_fib_le_n {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) :
    ∑ z : Fin k × Fin B, (matroid_hidden_singleton_incidence_bound_fib g f z).card ≤ n := by
  have h := @Finset.card_eq_sum_card_fiberwise (Fin n) (Option (Fin k × Fin B)) _
    (matroid_hidden_singleton_incidence_bound_cell g f) Finset.univ Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hmaps : Set.MapsTo (matroid_hidden_singleton_incidence_bound_cell g f)
      ↑(Finset.univ : Finset (Fin n)) ↑(Finset.univ : Finset (Option (Fin k × Fin B))) := by
    intro x _; exact Finset.mem_univ _
  have h2 := (h hmaps).symm
  rw [Fintype.sum_option] at h2
  dsimp [matroid_hidden_singleton_incidence_bound_fib]
  omega

lemma matroid_hidden_singleton_incidence_bound_sum_t_le_s {n k B : ℕ}
    (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) :
    ∑ z : Fin k × Fin B, (matroid_hidden_singleton_incidence_bound_t_set g f z).card ≤
      (matroid_hidden_singleton_incidence_bound_s_set g f).card := by
  have h := @Finset.card_eq_sum_card_fiberwise (Fin n) (Option (Fin k × Fin B)) _
    (matroid_hidden_singleton_incidence_bound_cell g f)
    (matroid_hidden_singleton_incidence_bound_s_set g f) Finset.univ
  have hmaps : Set.MapsTo (matroid_hidden_singleton_incidence_bound_cell g f)
      ↑(matroid_hidden_singleton_incidence_bound_s_set g f)
      ↑(Finset.univ : Finset (Option (Fin k × Fin B))) := by
    intro x _; exact Finset.mem_univ _
  have h2 := (h hmaps).symm
  rw [Fintype.sum_option] at h2
  dsimp [matroid_hidden_singleton_incidence_bound_t_set]
  omega

theorem matroid_hidden_singleton_incidence_bound
    (n k B : ℕ) (g : Fin n → Option (Fin k)) (f : Fin n → Fin B) :
    2*(Finset.univ.filter fun z : Fin k × Fin B =>
      ∃ x : Fin n, g x=some z.1 ∧ f x=z.2).card ≤ n +
    (Finset.univ.filter fun x : Fin n => g x ≠ none ∧
      ∀ y : Fin n, g y=g x → f y=f x → y=x).card := by
  have h_sum_pointwise :
      ∑ z : Fin k × Fin B,
        2 * (if 1 ≤ (matroid_hidden_singleton_incidence_bound_fib g f z).card then 1 else 0) ≤
      (∑ z : Fin k × Fin B, (matroid_hidden_singleton_incidence_bound_fib g f z).card) +
        ∑ z : Fin k × Fin B, (matroid_hidden_singleton_incidence_bound_t_set g f z).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => matroid_hidden_singleton_incidence_bound_pointwise g f z
  have h_rhs :
      (∑ z : Fin k × Fin B, (matroid_hidden_singleton_incidence_bound_fib g f z).card) +
        ∑ z : Fin k × Fin B, (matroid_hidden_singleton_incidence_bound_t_set g f z).card ≤
      n + (matroid_hidden_singleton_incidence_bound_s_set g f).card := by
    have h1 := matroid_hidden_singleton_incidence_bound_sum_fib_le_n g f
    have h2 := matroid_hidden_singleton_incidence_bound_sum_t_le_s g f
    omega
  have h_lhs : 2 * (Finset.univ.filter fun z : Fin k × Fin B =>
      ∃ x : Fin n, g x=some z.1 ∧ f x=z.2).card =
      ∑ z : Fin k × Fin B,
        2 * (if 1 ≤ (matroid_hidden_singleton_incidence_bound_fib g f z).card then 1 else 0) := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hiff : (∃ x : Fin n, g x = some z.1 ∧ f x = z.2) ↔
        1 ≤ (matroid_hidden_singleton_incidence_bound_fib g f z).card := by
      rw [Nat.succ_le_iff, Finset.card_pos]
      dsimp [matroid_hidden_singleton_incidence_bound_fib]
      rw [Finset.filter_nonempty_iff]
      simp [matroid_hidden_singleton_incidence_bound_cell_eq_some]
    by_cases h : ∃ x : Fin n, g x = some z.1 ∧ f x = z.2
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  rw [h_lhs]
  exact le_trans h_sum_pointwise h_rhs
