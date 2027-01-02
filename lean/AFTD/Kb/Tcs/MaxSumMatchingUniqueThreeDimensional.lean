import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSumMatchingVertexPrices
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# max_sum_matching_unique_three_dimensional

Topic: combinatorics   Node: 420a9dde9985

Provenance: original. Related work: The second question in arXiv:2108.09795, Section 9.3 Problem 21, also arXiv:2506.13451 Open Problem 32 and arXiv:2612.49330 Section 1.1. The latter proves the normed plane case and reports the full maximum norm case. The strict three-dimensional example uses experiments 102427 and 102432.

There exists a finite-dimensional real normed vector space E of dimension exactly three with an injective map p from Fin 3 times Bool to E. Pair the false and true labels with each common first index. For every permutation of the six labels the sum of lengths of the three permuted pairs is at most the original sum, and strictly smaller whenever some permuted pair has endpoints with different first indices. No point of E is within half of every original pair length of that pair's midpoint.
-/

theorem max_sum_matching_unique_three_dimensional :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E), Module.finrank ℝ E = 3 ∧
      ∃ p : Fin 3 × Bool → E, Function.Injective p ∧
        (∀ σ : Equiv.Perm (Fin 3 × Bool),
          (∑ i : Fin 3, ‖p (σ (i,false)) - p (σ (i,true))‖) ≤
            (∑ i : Fin 3, ‖p (i,false) - p (i,true)‖) ∧
          ((∃ i, (σ (i,false)).1 ≠ (σ (i,true)).1) →
            (∑ i : Fin 3, ‖p (σ (i,false)) - p (σ (i,true))‖) <
              ∑ i : Fin 3, ‖p (i,false) - p (i,true)‖)) ∧
        ¬ ∃ z : E, ∀ i : Fin 3, ‖z - (1 / 2 : ℝ) • (p (i,false) + p (i,true))‖ ≤
          ‖p (i,false) - p (i,true)‖ / 2 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun x => ![14*x 0,14*x 1,-14*(x 0+x 1),7*(x 2+x 0+2*x 1),
          9*x 2+x 0,9*x 2-x 0]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  have inj : Function.Injective L := by
    intro x y e
    have a := congrFun e 0
    have b := congrFun e 1
    have c := congrFun e 4
    simp [L] at a b c
    ext i
    fin_cases i <;> simp <;> linarith
  let E := L.range
  refine ⟨↥E,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]
  let t : Fin 3 × Bool → Fin 3 → ℤ := fun a =>
    if a.2 then ![![44,-9,60],![-18,13,31],![-16,-11,31]] a.1
    else ![![44,-35,-60],![-16,27,-31],![-18,5,-31]] a.1
  let v : Fin 3 × Bool → Fin 6 → ℤ := fun a =>
    let x := t a
    ![14*x 0,14*x 1,-14*(x 0+x 1),7*(x 2+x 0+2*x 1),9*x 2+x 0,9*x 2-x 0]
  let R : Fin 3 → ℤ := ![602,280,280]
  let r : Fin 3 → ℝ := fun i => (R i : ℝ)
  let p : Fin 3 × Bool → ↥E := fun a =>
    ⟨L (fun k => (t a k : ℝ)),_,rfl⟩
  have coord (a) (k) : (p a).val k = (v a k : ℝ) := by
    fin_cases k <;> simp [p,L,v]
  have sep : ∀ a b, a ≠ b → ∃ k, v a k ≠ v b k := by
    unfold v t
    decide
  have estimate : ∀ a b k, |v a k - v b k| ≤
      R a.1 + R b.1 - (if a.1 = b.1 then 0 else 1) := by
    unfold R v t
    decide
  have attained : ∀ i, ∃ k, |v (i,false) k - v (i,true) k| = 2 * R i := by
    unfold R v t
    decide
  have high : ∀ i : Fin 3, 2 * R i + (if i = 0 then 28 else 0) ≤
      v (i,false) (i.castLE (by decide : 3 ≤ 6)) + v (i,true) (i.castLE (by decide : 3 ≤ 6)) := by
    unfold R v t
    decide
  have bound (a b) : ‖p a - p b‖ ≤ r a.1 + r b.1 - (if a.1 = b.1 then 0 else 1) := by
    have lo : ∀ i, 280 ≤ R i := by unfold R; decide
    have lo' (i) : 280 ≤ r i := by dsimp [r]; exact_mod_cast lo i
    rw [Submodule.coe_norm]
    apply (pi_norm_le_iff_of_nonneg (by split <;> linarith [lo' a.1,lo' b.1])).mpr
    intro k
    change ‖(p a).val k - (p b).val k‖ ≤ _
    rw [coord,coord,Real.norm_eq_abs]
    dsimp only [r]
    exact_mod_cast estimate a b k
  have len (i) : ‖p (i,false) - p (i,true)‖ = 2 * r i := by
    apply le_antisymm
    · simpa [two_mul] using bound (i,false) (i,true)
    obtain ⟨k,hk⟩ := attained i
    rw [Submodule.coe_norm]
    refine le_trans ?_ (norm_le_pi_norm _ k)
    change 2 * (R i : ℝ) ≤ ‖(p (i,false)).val k - (p (i,true)).val k‖
    rw [coord,coord,Real.norm_eq_abs]
    exact_mod_cast hk.ge
  refine ⟨p,?_,max_sum_matching_vertex_prices _ _ p r len ?_ ?_,?_⟩
  · intro a b eq
    by_contra ne
    obtain ⟨k,hk⟩ := sep a b ne
    have h := congrArg (fun z : ↥E => z.val k) eq
    change (p a).val k = (p b).val k at h
    rw [coord,coord] at h
    exact hk (by exact_mod_cast h)
  · intro a b
    exact (bound a b).trans (sub_le_self _ (by split <;> norm_num))
  · intro a b ne
    have h := bound a b
    rw [if_neg ne] at h
    linarith
  · rintro ⟨z,hz⟩
    have h (i : Fin 3) : (if i = 0 then 14 else 0 : ℝ) ≤ z.val (i.castLE (by decide : 3 ≤ 6)) := by
      let k := i.castLE (by decide : 3 ≤ 6)
      have big : 2 * r i + (if i = 0 then 28 else 0) ≤
          (v (i,false) k : ℝ) + v (i,true) k := by
        dsimp only [r,k]
        exact_mod_cast high i
      have b := hz i
      rw [len,Submodule.coe_norm] at b
      have a := (norm_le_pi_norm _ k).trans b
      change ‖z.val k - (1/2 : ℝ) * ((p (i,false)).val k + (p (i,true)).val k)‖ ≤ _ at a
      rw [Real.norm_eq_abs,coord,coord] at a
      change _ ≤ z.val k
      split_ifs at big ⊢ <;> linarith [(abs_le.mp a).1]
    have s : z.val 0 + z.val 1 + z.val 2 = 0 := by
      obtain ⟨x,hx⟩ := z.property
      rw [← hx]
      simp [L]
      ring
    have a : (14:ℝ) ≤ z.val 0 := h 0
    have b : (0:ℝ) ≤ z.val 1 := h 1
    have c : (0:ℝ) ≤ z.val 2 := h 2
    linarith
