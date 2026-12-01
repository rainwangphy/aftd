import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.G

/-!
# matroid_hidden_balanced_single_exclusion_fixed_lower

Topic: algorithms   Node: ac703dd85693

Provenance: helper lemma. Balanced supplied-anchor hidden-class model for OP-1998 (arXiv:2611.23624).

For k≥2 colors each appearing d≥1 times among n=kd anchored rows, any fixed raw-query list that separates every balanced input from all its one-row deletions and excludes at most one row per query needs at least n·ceil(k/2) queries. This matches the fixed pair-of-anchors construction, even when only balanced positives are required.
-/

lemma matroid_hidden_balanced_single_exclusion_fixed_lower_sep_properties {k d q : ℕ}
    (A : Fin q → Finset (Fin k)) (S : Fin q → Finset (Fin (k*d)))
    (hsize : ∀ i, (S i).card ≤ 1)
    (g : Fin (k*d) → Fin k) (x : Fin (k*d)) (i : Fin q)
    (h1 : ((A i).filter fun c => ∀ y, g y=c → y ∉ S i).card ≤ 1)
    (h2 : 2 ≤ ((A i).filter fun c => ∀ y, y ≠ x → g y=c → y ∉ S i).card) :
    x ∈ S i ∧ g x ∈ A i ∧ (A i).card ≤ 2 := by
  have hx : x ∈ S i := by
    by_contra hx
    have heq : ((A i).filter fun c => ∀ y, g y=c → y ∉ S i) =
               ((A i).filter fun c => ∀ y, y ≠ x → g y=c → y ∉ S i) := by
      ext c
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro hc
      constructor
      · intro h y hy hgy
        exact h y hgy
      · intro h y hgy
        by_cases hyx : y = x
        · subst hyx; exact hx
        · exact h y hyx hgy
    rw [heq] at h1
    omega
  have hS_eq : ∀ y, y ∈ S i ↔ y = x := by
    intro y
    constructor
    · intro hy
      by_contra hyx
      have : 2 ≤ (S i).card := by
        have hsub : {x, y} ⊆ S i := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard : ({x, y} : Finset (Fin (k*d))).card = 2 := by
          rw [Finset.card_pair (Ne.symm hyx)]
        rw [← hcard]
        exact Finset.card_le_card hsub
      have := hsize i
      omega
    · rintro rfl; exact hx
  have hC2 : ((A i).filter fun c => ∀ y, y ≠ x → g y=c → y ∉ S i) = A i := by
    ext c
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hc y hy hgy hyS
    have := (hS_eq y).mp hyS
    contradiction
  have hC1 : ((A i).filter fun c => ∀ y, g y=c → y ∉ S i) = (A i).erase (g x) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hc, h⟩
      refine ⟨?_, hc⟩
      rintro rfl
      exact h x rfl hx
    · intro ⟨hne, hc⟩
      refine ⟨hc, ?_⟩
      intro y hgy hyS
      have hyx := (hS_eq y).mp hyS
      subst hyx
      exact hne hgy.symm
  rw [hC2] at h2
  rw [hC1] at h1
  refine ⟨hx, ?_, ?_⟩
  · by_contra hgx
    have : (A i).erase (g x) = A i := Finset.erase_eq_self.mpr hgx
    rw [this] at h1
    omega
  · have h_erase := Finset.card_erase_add_one (by_contra (fun h_not => by
      have : (A i).erase (g x) = A i := Finset.erase_eq_self.mpr h_not
      rw [this] at h1; omega))
    omega

lemma matroid_hidden_balanced_single_exclusion_fixed_lower_exists_balanced_color (k d : ℕ)
    (x : Fin (k * d)) (c : Fin k) :
    ∃ g : Fin (k * d) → Fin k,
      (∀ c', (Finset.univ.filter fun y => g y = c').card = d) ∧ g x = c := by
  set g₀ : Fin (k * d) → Fin k := fun y => (finProdFinEquiv.symm y).1
  have hg₀ : ∀ c', (Finset.univ.filter fun y => g₀ y = c').card = d := by
    intro c'
    set e : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
    have h_bij : (Finset.univ.filter fun y : Fin (k * d) => (e.symm y).1 = c') =
        Finset.map e.toEmbedding (Finset.univ.filter fun p : Fin k × Fin d => p.1 = c') := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hy
        refine ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨p, hp, rfl⟩
        rw [e.symm_apply_apply]
        exact hp
    have h_target : (Finset.univ.filter fun y => g₀ y = c') =
        (Finset.univ.filter fun y : Fin (k * d) => (e.symm y).1 = c') := rfl
    rw [h_target, h_bij, Finset.card_map]
    have h_prod : (Finset.univ.filter fun p : Fin k × Fin d => p.1 = c') =
        {c'} ×ˢ (Finset.univ : Finset (Fin d)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [h_prod, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]
  set π : Equiv.Perm (Fin k) := Equiv.swap (g₀ x) c
  set g : Fin (k * d) → Fin k := fun y => π (g₀ y)
  refine ⟨g, ?_, ?_⟩
  · intro c'
    have heq : (Finset.univ.filter fun y => g y = c') =
        (Finset.univ.filter fun y => g₀ y = π.symm c') := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact π.eq_symm_apply.symm
    rw [heq]
    exact hg₀ (π.symm c')
  · dsimp [g, π]
    exact Equiv.swap_apply_left (g₀ x) c

lemma matroid_hidden_balanced_single_exclusion_fixed_lower_double_count_S {n q : ℕ}
    (S : Fin q → Finset (Fin n)) :
    ∑ x : Fin n, (Finset.univ.filter fun i : Fin q => x ∈ S i).card =
    ∑ i : Fin q, (S i).card := by
  have h1 (x : Fin n) : (Finset.univ.filter fun i : Fin q => x ∈ S i).card =
      ∑ i : Fin q, if x ∈ S i then 1 else 0 := by
    have h := Finset.sum_boole (R := ℕ) (fun i => x ∈ S i) (Finset.univ : Finset (Fin q))
    exact h.symm
  have h2 (i : Fin q) : (S i).card = ∑ x : Fin n, if x ∈ S i then 1 else 0 := by
    have h := Finset.sum_boole (R := ℕ) (fun x => x ∈ S i) (Finset.univ : Finset (Fin n))
    have hfilt : (Finset.univ.filter fun x => x ∈ S i) = S i := by
      ext x; simp
    rw [hfilt] at h
    exact h.symm
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma matroid_hidden_balanced_single_exclusion_fixed_lower_Q_x {k d q : ℕ}
    (A : Fin q → Finset (Fin k)) (S : Fin q → Finset (Fin (k*d)))
    (x : Fin (k * d))
    (h_cover : ∀ c : Fin k, ∃ i : Fin q, x ∈ S i ∧ c ∈ A i ∧ (A i).card ≤ 2) :
    (k + 1) / 2 ≤ (Finset.univ.filter fun i : Fin q => x ∈ S i).card := by
  set Q' := (Finset.univ : Finset (Fin q)).filter fun i => x ∈ S i ∧ (A i).card ≤ 2
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ Q'.biUnion A := by
    intro c _
    obtain ⟨i, hx, hc, hcard⟩ := h_cover c
    rw [Finset.mem_biUnion]
    refine ⟨i, ?_, hc⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hx, hcard⟩
  have hcard_univ : (Finset.univ : Finset (Fin k)).card = k := Fintype.card_fin k
  have hk_le : k ≤ 2 * Q'.card := by
    calc k = (Finset.univ : Finset (Fin k)).card := hcard_univ.symm
    _ ≤ (Q'.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Q', (A i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Q', 2 := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.2)
    _ = 2 * Q'.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ'_le : Q'.card ≤ (Finset.univ.filter fun i : Fin q => x ∈ S i).card := by
    apply Finset.card_le_card
    intro i hi
    have := Finset.mem_filter.mp hi
    rw [Finset.mem_filter]
    exact ⟨this.1, this.2.1⟩
  omega

theorem matroid_hidden_balanced_single_exclusion_fixed_lower
    (k d q : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (A : Fin q → Finset (Fin k)) (S : Fin q → Finset (Fin (k*d)))
    (hsize : ∀ i, (S i).card ≤ 1)
    (sep : ∀ g : Fin (k*d) → Fin k,
      (∀ c, (Finset.univ.filter fun x => g x=c).card=d) →
      ∀ x, ∃ i : Fin q,
        ((A i).filter fun c => ∀ y, g y=c → y ∉ S i).card ≤ 1 ∧
        2 ≤ ((A i).filter fun c => ∀ y, y ≠ x → g y=c → y ∉ S i).card) :
    (k*d)*((k+1)/2) ≤ q := by
  have _ := hk
  have _ := hd
  have h_cover (x : Fin (k * d)) (c : Fin k) :
      ∃ i : Fin q, x ∈ S i ∧ c ∈ A i ∧ (A i).card ≤ 2 := by
    obtain ⟨g, hg_bal, hgx⟩ := matroid_hidden_balanced_single_exclusion_fixed_lower_exists_balanced_color k d x c
    obtain ⟨i, hi1, hi2⟩ := sep g hg_bal x
    have hprop := matroid_hidden_balanced_single_exclusion_fixed_lower_sep_properties A S hsize g x i hi1 hi2
    refine ⟨i, hprop.1, ?_, hprop.2.2⟩
    rw [← hgx]
    exact hprop.2.1
  have hdeg (x : Fin (k * d)) :
      (k + 1) / 2 ≤ (Finset.univ.filter fun i : Fin q => x ∈ S i).card :=
    matroid_hidden_balanced_single_exclusion_fixed_lower_Q_x A S x (h_cover x)
  have hsum : ∑ x : Fin (k * d), (k + 1) / 2 ≤
      ∑ x : Fin (k * d), (Finset.univ.filter fun i : Fin q => x ∈ S i).card :=
    Finset.sum_le_sum (fun x _ => hdeg x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [matroid_hidden_balanced_single_exclusion_fixed_lower_double_count_S] at hsum
  have hq_le : ∑ i : Fin q, (S i).card ≤ q := by
    calc ∑ i : Fin q, (S i).card
      _ ≤ ∑ i : Fin q, 1 := Finset.sum_le_sum (fun i _ => hsize i)
      _ = q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega
