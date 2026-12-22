import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# condorcet_opposition_of_level_shift

Topic: social_choice   Node: 44d5ffb139dd

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For n voters and m candidates give each candidate an active set of at least p voters. Level zero contains every voter for every candidate, and level D contains at most b for each. If every committee of at most k candidates has an outsider whose level j+1 includes each rival’s level j on the outsider’s active voters for all j below D, there is a strict election of these sizes where every such committee faces an outsider ranked above all its members by at least p minus b voters (natural subtraction).
-/

def condorcet_opposition_of_level_shift_score {n m : ℕ}
    (H : ℕ → Fin m → Finset (Fin n)) (D : ℕ) (v : Fin n) (x : Fin m) : ℕ :=
  ∑ j ∈ Finset.range D, if v ∈ H j x then 1 else 0

theorem condorcet_opposition_of_level_shift_score_lt {n m D : ℕ}
    {A : Fin m → Finset (Fin n)} {H : ℕ → Fin m → Finset (Fin n)}
    (h0 : ∀ x, H 0 x = Finset.univ)
    {x y : Fin m} {v : Fin n}
    (hvx : v ∈ A x) (hvHD : v ∉ H D x)
    (h_shift : ∀ j < D, A x ∩ H j y ⊆ H (j+1) x) :
    condorcet_opposition_of_level_shift_score H D v y <
      condorcet_opposition_of_level_shift_score H D v x := by
  cases D with
  | zero =>
    exfalso
    apply hvHD
    rw [h0]
    exact Finset.mem_univ v
  | succ d =>
    unfold condorcet_opposition_of_level_shift_score
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ']
    have hy_last : (if v ∈ H d y then 1 else 0) = 0 := by
      split_ifs with h_in
      · exfalso
        apply hvHD
        have hmem : v ∈ A x ∩ H d y := Finset.mem_inter.mpr ⟨hvx, h_in⟩
        exact h_shift d (Nat.lt_succ_self d) hmem
      · rfl
    have hx_zero : (if v ∈ H 0 x then 1 else 0) = 1 := by
      have : v ∈ H 0 x := by rw [h0]; exact Finset.mem_univ v
      simp [this]
    rw [hy_last, add_zero, hx_zero]
    have h_le : (∑ x_1 ∈ Finset.range d, if v ∈ H x_1 y then 1 else 0) ≤
        ∑ k ∈ Finset.range d, if v ∈ H (k + 1) x then 1 else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_range] at hk
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        apply h2
        have hmem : v ∈ A x ∩ H k y := Finset.mem_inter.mpr ⟨hvx, h1⟩
        exact h_shift k (Nat.lt_succ_of_lt hk) hmem
      · exact Nat.zero_le 1
      · rfl
    omega

def condorcet_opposition_of_level_shift_perm_of_score {m : ℕ} (f : Fin m → ℕ) : Equiv.Perm (Fin m) :=
  (Tuple.sort (fun c => OrderDual.toDual (f c))).symm

theorem condorcet_opposition_of_level_shift_perm_of_score_lt {m : ℕ}
    (f : Fin m → ℕ) (x y : Fin m) (h : f y < f x) :
    condorcet_opposition_of_level_shift_perm_of_score f x <
      condorcet_opposition_of_level_shift_perm_of_score f y := by
  have h_mono := Tuple.monotone_sort (fun c => OrderDual.toDual (f c))
  by_contra! hle
  have h2 := h_mono hle
  dsimp only [Function.comp_def, condorcet_opposition_of_level_shift_perm_of_score] at h2
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact h.not_ge (OrderDual.toDual_le_toDual.mp h2)

theorem condorcet_opposition_of_level_shift
    {n m k D p b : ℕ} (A : Fin m → Finset (Fin n)) (H : ℕ → Fin m → Finset (Fin n))
    (h0 : ∀ x, H 0 x = Finset.univ)
    (hp : ∀ x, p ≤ (A x).card) (hb : ∀ x, (H D x).card ≤ b)
    (h : ∀ S : Finset (Fin m), S.card ≤ k → ∃ x, x ∉ S ∧
      ∀ y ∈ S, ∀ j < D, A x ∩ H j y ⊆ H (j+1) x) :
    ∃ P : Fin n → Equiv.Perm (Fin m), ∀ S : Finset (Fin m), S.card ≤ k →
      ∃ x, x ∉ S ∧ p - b ≤ (Finset.univ.filter fun v => ∀ y ∈ S, P v x < P v y).card := by
  let P : Fin n → Equiv.Perm (Fin m) :=
    fun v => condorcet_opposition_of_level_shift_perm_of_score
      (condorcet_opposition_of_level_shift_score H D v)
  use P
  intro S hS
  obtain ⟨x, hx_not_mem, hx_shift⟩ := h S hS
  refine ⟨x, hx_not_mem, ?_⟩
  have h_sub : (A x \ H D x) ⊆
      Finset.univ.filter fun v => ∀ y ∈ S, P v x < P v y := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, fun y hy => ?_⟩
    apply condorcet_opposition_of_level_shift_perm_of_score_lt
    exact condorcet_opposition_of_level_shift_score_lt h0 hv.1 hv.2 (hx_shift y hy)
  have h_card := Finset.card_le_card h_sub
  have h_sdiff := Finset.le_card_sdiff (H D x) (A x)
  have h_p_b : p - b ≤ (A x).card - (H D x).card := tsub_le_tsub (hp x) (hb x)
  omega
