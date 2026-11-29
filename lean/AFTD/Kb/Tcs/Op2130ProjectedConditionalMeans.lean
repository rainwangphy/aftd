import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130CoinProjectionFiberCard
import AFTD.Kb.Tcs.Op2130CoinProjectionMean
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op2130_projected_conditional_means

Topic: online_algorithms   Node: 6249a68beefb

Provenance: helper lemma. OP-2130, dummy-coin projection

After a fixed prefix, the full fair-coin conditional means immediately before and after a selected coin agree with the corresponding conditional means for the ordered selected-coin tape, when the outcome depends only on those selected coins.
-/

theorem pcm_card_agree {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    (c : ι → Bool) :
    (Finset.univ.filter fun h : ι → Bool => ∀ i, P i → h i = c i).card =
      2 ^ (Finset.univ.filter fun i => ¬ P i).card := by
  classical
  let e : {h : ι → Bool // ∀ i, P i → h i = c i} ≃ ({i // ¬ P i} → Bool) :=
    { toFun := fun h i => h.1 i.1
      invFun := fun h' => ⟨fun i => if hi : P i then c i else h' ⟨i, hi⟩, fun i hi => by simp [hi]⟩
      left_inv := fun h => by
        apply Subtype.ext; funext i
        by_cases hi : P i
        · simp [hi, h.2 i hi]
        · simp [hi]
      right_inv := fun h' => by funext i; simp [i.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype]

/-- general form: at a time `t ≥ t0` splitting the selected indices at `k` -/
theorem pcm_general (T m t0 : ℕ) (idx : Fin m → Fin T) (hinc : StrictMono idx)
    (hafter : ∀ i, t0 ≤ (idx i).val) (f : (Fin T → Bool) → ℝ) (g : (Fin m → Bool) → ℝ)
    (r : Fin T → Bool)
    (hproj : ∀ s : Fin T → Bool, (∀ i : Fin T, i.val < t0 → s i = r i) → f s = g (fun i => s (idx i)))
    (t k : ℕ) (ht0 : t0 ≤ t) (htT : t ≤ T) (hkm : k ≤ m)
    (htk : ∀ j : Fin m, (idx j).val < t ↔ j.val < k) :
    (∑ b : Fin T → Bool, if ∀ i : Fin T, i.val < t → b i = r i then f b else 0) / (2 : ℝ) ^ (T-t) =
      (∑ b : Fin m → Bool, if ∀ i : Fin m, i.val < k → b i = r (idx i) then g b else 0) /
        (2 : ℝ) ^ (m-k) := by
  classical
  have hinj : Function.Injective idx := hinc.injective
  -- split the tape into the selected coordinates and the rest
  let C := {i : Fin T // i ∉ Set.range idx}
  let e : (Fin T → Bool) ≃ (Fin m → Bool) × (C → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range idx) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective idx hinj).symm (Equiv.refl Bool))
        (Equiv.refl _))
  have he1 : ∀ b j, (e b).1 j = b (idx j) := by
    intro b j; rfl
  have he2 : ∀ b (i : C), (e b).2 i = b i.1 := by
    intro b i; rfl
  let ca : (Fin m → Bool) → Prop := fun a => ∀ i : Fin m, i.val < k → a i = r (idx i)
  let ch : (C → Bool) → Prop := fun h => ∀ i : C, i.1.val < t → h i = r i.1
  have hsum : (∑ b : Fin T → Bool, if ∀ i : Fin T, i.val < t → b i = r i then f b else 0) =
      ∑ p : (Fin m → Bool) × (C → Bool), if ca p.1 ∧ ch p.2 then g p.1 else 0 := by
    refine Fintype.sum_equiv e _ _ (fun b => ?_)
    have hc : (∀ i : Fin T, i.val < t → b i = r i) ↔ (ca (e b).1 ∧ ch (e b).2) := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun i hi => ?_⟩
        · rw [he1]; exact h _ ((htk j).2 hj)
        · rw [he2]; exact h _ hi
      · rintro ⟨h1, h2⟩ i hi
        by_cases hr : i ∈ Set.range idx
        · obtain ⟨j, rfl⟩ := hr
          have := h1 j ((htk j).1 hi)
          rw [he1] at this; exact this
        · have := h2 ⟨i, hr⟩ hi
          rw [he2] at this; exact this
    by_cases h : ∀ i : Fin T, i.val < t → b i = r i
    · rw [if_pos h, if_pos (hc.1 h)]
      rw [hproj b (fun i hi => h i (by omega))]
      congr 1
    · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin m → Bool, (∑ h : C → Bool, if ca a ∧ ch h then g a else 0) =
      if ca a then g a * ((Finset.univ.filter fun h : C → Bool => ch h).card : ℝ) else 0 := by
    intro a
    by_cases ha : ca a
    · simp only [ha, true_and, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp [ha]
  simp only [hinner]
  have hcard := pcm_card_agree (ι := C) (fun i => i.1.val < t) (fun i => r i.1)
  -- the number of free coordinates
  set N := (Finset.univ.filter fun i : C => ¬ i.1.val < t).card with hN
  have hNeq : N + (m - k) = T - t := by
    have h1 : (Finset.univ.filter fun i : Fin T => t ≤ i.val).card = T - t := by
      have : (Finset.univ.filter fun i : Fin T => t ≤ i.val) =
          (Finset.Ico t T).attachFin (fun x hx => (Finset.mem_Ico.mp hx).2) := by
        ext i; simp [Finset.mem_attachFin, Finset.mem_Ico, i.2]
      rw [this, Finset.card_attachFin, Nat.card_Ico]
    have h2 : (Finset.univ.filter fun i : Fin T => i ∈ Set.range idx ∧ t ≤ i.val).card = m - k := by
      have : (Finset.univ.filter fun i : Fin T => i ∈ Set.range idx ∧ t ≤ i.val) =
          (Finset.univ.filter fun j : Fin m => k ≤ j.val).map ⟨idx, hinj⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Set.mem_range]
        constructor
        · rintro ⟨⟨j, rfl⟩, hj⟩
          exact ⟨j, by have := (htk j).not; push Not at this; exact this.1 hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, rfl⟩, by have := (htk j).not; push Not at this; exact this.2 hj⟩
      rw [this, Finset.card_map]
      have : (Finset.univ.filter fun j : Fin m => k ≤ j.val) =
          (Finset.Ico k m).attachFin (fun x hx => (Finset.mem_Ico.mp hx).2) := by
        ext j; simp [Finset.mem_attachFin, Finset.mem_Ico, j.2]
      rw [this, Finset.card_attachFin, Nat.card_Ico]
    have h3 : N = (Finset.univ.filter fun i : Fin T => i ∉ Set.range idx ∧ t ≤ i.val).card := by
      rw [hN]
      apply Finset.card_bij (fun i _ => i.1)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
        exact ⟨i.2, hi⟩
      · intro i _ j _ h; exact Subtype.ext h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩
    rw [h3, ← h1, ← h2]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1.1 h2.1
  rw [hcard]
  have hpow : (2:ℝ) ^ (T - t) = 2 ^ N * 2 ^ (m - k) := by rw [← pow_add, hNeq]
  rw [hpow]
  have h2N : (0:ℝ) < 2 ^ N := by positivity
  have h2k : (0:ℝ) < 2 ^ (m - k) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  push_cast
  split_ifs <;> ring

theorem op2130_projected_conditional_means (T m t0 : ℕ) (ht0 : t0 ≤ T) (idx : Fin m → Fin T) (hinc : StrictMono idx) (hafter : ∀ i, t0 ≤ (idx i).val) (f : (Fin T → Bool) → ℝ) (g : (Fin m → Bool) → ℝ) (r : Fin T → Bool) (hproj : ∀ s : Fin T → Bool, (∀ i : Fin T, i.val < t0 → s i = r i) → f s = g (fun i => s (idx i))) (j : Fin m) : let Q : ℕ → (Fin T → Bool) → ℝ := fun t a => (∑ b : Fin T → Bool, if ∀ i : Fin T, i.val < t → b i = a i then f b else 0) / (2 : ℝ) ^ (T-t); let R : ℕ → (Fin m → Bool) → ℝ := fun t a => (∑ b : Fin m → Bool, if ∀ i : Fin m, i.val < t → b i = a i then g b else 0) / (2 : ℝ) ^ (m-t); Q (idx j).val r = R j.val (fun i => r (idx i)) ∧ Q ((idx j).val+1) r = R (j.val+1) (fun i => r (idx i)) := by
  intro Q R
  constructor
  · exact pcm_general T m t0 idx hinc hafter f g r hproj (idx j).val j.val (hafter j)
      (idx j).2.le j.2.le (fun j' => ⟨fun h => hinc.lt_iff_lt.mp h, fun h => hinc.lt_iff_lt.mpr h⟩)
  · exact pcm_general T m t0 idx hinc hafter f g r hproj ((idx j).val+1) (j.val+1)
      (by have := hafter j; omega) (idx j).2 j.2 (fun j' => by
        constructor
        · intro h
          have : idx j' ≤ idx j := Fin.le_def.mpr (by omega)
          have := hinc.le_iff_le.mp this
          exact Nat.lt_succ_of_le (Fin.le_def.mp this)
        · intro h
          have : j' ≤ j := Fin.le_def.mpr (by omega)
          have := hinc.le_iff_le.mpr this
          exact Nat.lt_succ_of_le (Fin.le_def.mp this))
