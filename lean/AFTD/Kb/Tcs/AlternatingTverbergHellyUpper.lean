import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousPullback

/-!
# alternating_tverberg_helly_upper

Topic: combinatorics   Node: 8602fb83ffb3

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

If m = d+1 ≤ r and n > 0 guarantees tolerance t for m colors, then n+⌈n/m⌉(r−m) guarantees it for r colors.
-/

set_option maxHeartbeats 1600000

private lemma alternating_tverberg_helly_upper_orderEmb_val_le {m r : ℕ} (s : Fin m ↪o Fin r) (a : Fin m) :
    (s a).val ≤ r - m + a.val := by
  have hmr : m ≤ r := by
    have := Fintype.card_le_of_injective s s.injective
    simpa using this
  have : ∀ k (hk : k ≤ m), ∀ (a : Fin m), m - 1 - a.val ≤ k → (s a).val ≤ r - m + a.val := by
    intro k
    induction' k with k ih
    · intro _ a ha
      have : a.val = m - 1 := by omega
      have hr : (s a).val < r := (s a).isLt
      omega
    · intro hk a ha
      by_cases h : m - 1 - a.val ≤ k
      · exact ih (by omega) a h
      · have heq : m - 1 - a.val = k + 1 := by omega
        have hlt : a.val + 1 < m := by omega
        let a' : Fin m := ⟨a.val + 1, hlt⟩
        have ha'val : a'.val = a.val + 1 := rfl
        have ha' : m - 1 - a'.val ≤ k := by omega
        have hrec := ih (by omega) a' ha'
        have hs : (s a).val < (s a').val := by
          have : a < a' := by
            show a.val < a'.val
            omega
          exact s.lt_iff_lt.mpr this
        omega
  exact this (m - 1 - a.val) (by omega) a (le_refl _)

private lemma alternating_tverberg_helly_upper_orderEmb_index_lt {m r n : ℕ} (hm : 0 < m) (hr : m ≤ r) (hn : 0 < n)
    (s : Fin m ↪o Fin r) (k : ℕ) (hk : k < n) :
    (k / m) * r + (s ⟨k % m, Nat.mod_lt _ hm⟩).val < n + ((n - 1) / m + 1) * (r - m) := by
  have h_le := alternating_tverberg_helly_upper_orderEmb_val_le s ⟨k % m, Nat.mod_lt _ hm⟩
  dsimp only at h_le
  have hr_eq : r = m + (r - m) := by omega
  have h1 : (k / m) * r = m * (k / m) + (k / m) * (r - m) := by
    conv_lhs => rw [hr_eq]
    rw [Nat.mul_add, Nat.mul_comm (k / m) m]
  have h2 : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have h_k_le : k ≤ n - 1 := by omega
  have h_div_le : k / m ≤ (n - 1) / m := Nat.div_le_div_right h_k_le
  have h_mul_le : (k / m) * (r - m) ≤ ((n - 1) / m) * (r - m) := Nat.mul_le_mul_right _ h_div_le
  have h3 : ((n - 1) / m + 1) * (r - m) = ((n - 1) / m) * (r - m) + (r - m) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private lemma alternating_tverberg_helly_upper_orderEmb_index_mono {m r : ℕ} (hm : 0 < m)
    (s : Fin m ↪o Fin r) (k₁ k₂ : ℕ) (h : k₁ < k₂) :
    (k₁ / m) * r + (s ⟨k₁ % m, Nat.mod_lt _ hm⟩).val <
    (k₂ / m) * r + (s ⟨k₂ % m, Nat.mod_lt _ hm⟩).val := by
  have hs1 : (s ⟨k₁ % m, Nat.mod_lt _ hm⟩).val < r := (s _).isLt
  by_cases hdiv : k₁ / m = k₂ / m
  · have h1 := Nat.div_add_mod k₁ m
    have h2 := Nat.div_add_mod k₂ m
    rw [hdiv] at h1
    have hmod_nat : k₁ % m < k₂ % m := by omega
    have hmod : (⟨k₁ % m, Nat.mod_lt _ hm⟩ : Fin m) < ⟨k₂ % m, Nat.mod_lt _ hm⟩ := hmod_nat
    have hs_lt : (s ⟨k₁ % m, Nat.mod_lt _ hm⟩).val < (s ⟨k₂ % m, Nat.mod_lt _ hm⟩).val :=
      s.lt_iff_lt.mpr hmod
    rw [hdiv]
    omega
  · have : k₁ / m ≤ k₂ / m := Nat.div_le_div_right (le_of_lt h)
    have hdiv_lt : k₁ / m + 1 ≤ k₂ / m := by omega
    have h1 : (k₁ / m + 1) * r ≤ (k₂ / m) * r := Nat.mul_le_mul_right r hdiv_lt
    have h2 : (k₁ / m) * r + r = (k₁ / m + 1) * r := by ring
    omega

/-- If m = d+1 ≤ r and n > 0 guarantees tolerance t for m colors, then n+⌈n/m⌉(r−m) guarantees it for r colors. -/
theorem alternating_tverberg_helly_upper {d r m t n : ℕ} (hd : m = d+1)
    (hr : m ≤ r) (hn : 0 < n) (h : alternating_tverberg_tolerant d m t n) :
    alternating_tverberg_tolerant d r t (n+((n-1)/m+1)*(r-m)) := by
  have hm : 0 < m := by omega
  set N := n + ((n - 1) / m + 1) * (r - m)
  intro p hp Y hY
  let F : Fin r → Set (Fin d → ℝ) := fun i =>
    convexHull ℝ (p '' { j : Fin N | j.val % r = i.val ∧ j ∉ Y })
  have h_helly : (⋂ i ∈ (Finset.univ : Finset (Fin r)), F i).Nonempty := by
    apply @Convex.helly_theorem (ι := Fin r) (𝕜 := ℝ) (E := Fin d → ℝ)
    · simp
      omega
    · intro i _
      exact convex_convexHull ℝ _
    · intro I _ hI
      have hI_m : I.card = m := by
        simp at hI
        omega
      let s : Fin m ↪o Fin r := I.orderEmbOfFin hI_m
      have h_sub : (⋂ a : Fin m, F (s a)).Nonempty := by
        let g_fn : Fin n → Fin N := fun k =>
          ⟨(k.val / m) * r + (s ⟨k.val % m, Nat.mod_lt _ hm⟩).val,
           alternating_tverberg_helly_upper_orderEmb_index_lt hm hr hn s k.val k.isLt⟩
        have hg_mono : StrictMono g_fn := by
          intro k₁ k₂ hlt
          exact alternating_tverberg_helly_upper_orderEmb_index_mono hm s k₁.val k₂.val hlt
        let g : Fin n ↪o Fin N := OrderEmbedding.ofStrictMono g_fn hg_mono
        let q : Fin n → Fin d → ℝ := p ∘ g
        have hq : is_order_type_homogeneous d n q :=
          is_order_type_homogeneous_pullback d N n p hp g
        let Z : Finset (Fin n) := Finset.univ.filter (fun k => g k ∈ Y)
        have hZ : Z.card ≤ t := by
          apply le_trans _ hY
          exact Finset.card_le_card_of_injOn g (fun _ hj => (Finset.mem_filter.mp hj).2) g.injective.injOn
        obtain ⟨x, hx⟩ := h q hq Z hZ
        rw [Set.mem_iInter] at hx
        refine ⟨x, Set.mem_iInter.mpr fun a => ?_⟩
        have hxa := hx a
        refine convexHull_mono ?_ hxa
        rintro _ ⟨k, ⟨hk_mod, hk_notZ⟩, rfl⟩
        refine ⟨g k, ⟨?_, ?_⟩, rfl⟩
        · dsimp [g, OrderEmbedding.ofStrictMono, g_fn]
          have hs_lt : (s ⟨k.val % m, Nat.mod_lt _ hm⟩).val < r := (s _).isLt
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_lt]
          have ha : (⟨k.val % m, Nat.mod_lt _ hm⟩ : Fin m) = a := Fin.ext hk_mod
          rw [ha]
        · intro h_inY
          exact hk_notZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_inY⟩)
      obtain ⟨x, hx⟩ := h_sub
      rw [Set.mem_iInter] at hx
      refine ⟨x, ?_⟩
      rw [Set.mem_iInter₂]
      intro i hi
      have hrange : (I : Set (Fin r)) = Set.range s := (Finset.range_orderEmbOfFin I hI_m).symm
      have hi_mem : i ∈ Set.range s := by
        rw [← hrange]
        exact hi
      obtain ⟨a, rfl⟩ := hi_mem
      exact hx a
  have h_eq : (⋂ i ∈ (Finset.univ : Finset (Fin r)), F i) = (⋂ i : Fin r, F i) := by
    ext x
    simp
  rwa [h_eq] at h_helly
