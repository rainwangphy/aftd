import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# perm_opposite_order_partition

Topic: combinatorics   Node: 2fe2d56ae09d

Provenance: formalization of a published result. Source: arXiv:2612.40620 Lemma 2.1

Let α, β be permutations of Fin m, and let ℓ be the length of a longest common subsequence of α and β. Then Fin m can be partitioned into ℓ nonempty subsets W_0, ..., W_{ℓ-1} such that on each subset W_i, α and β have opposite orders (for any distinct x, y in W_i, x precedes y in α if and only if y precedes x in β).
-/

/-- Opposite-order partition of permutations from longest common subsequences. -/
theorem perm_opposite_order_partition {m : ℕ} (α β : Equiv.Perm (Fin m)) :
    ∃ W : Fin ((Finset.univ.powerset.filter (fun S =>
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (α.symm x < α.symm y ↔ β.symm x < β.symm y))).sup Finset.card) → Finset (Fin m),
      (∀ i, (W i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (Finset.univ.biUnion W = Finset.univ) ∧
      (∀ i, ∀ ⦃x⦄, x ∈ W i → ∀ ⦃y⦄, y ∈ W i → x ≠ y → (α.symm x < α.symm y ↔ β.symm y < β.symm x)) := by
  classical
  let P : Finset (Fin m) → Prop := fun S =>
    ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (α.symm x < α.symm y ↔ β.symm x < β.symm y)
  let R : Fin m → Fin m → Prop := fun x y =>
    α.symm x < α.symm y ∧ β.symm x < β.symm y
  let C : Finset (Fin m) → Fin m → Prop := fun S x =>
    x ∈ S ∧ P S ∧ ∀ ⦃y⦄, y ∈ S → y = x ∨ R y x
  let r : Fin m → ℕ := fun x => (Finset.univ.filter (fun S => C S x)).sup Finset.card
  let F : Finset (Finset (Fin m)) := Finset.univ.powerset.filter P
  have hP_empty : P ∅ := by simp [P]
  have hF_nonempty : F.Nonempty := ⟨∅, by simp [F, hP_empty]⟩
  set ℓ : ℕ := F.sup Finset.card with hℓ_def
  have hrpos : ∀ x, 1 ≤ r x := by
    intro x
    have hmem : ({x} : Finset (Fin m)) ∈ Finset.univ.filter (fun S => C S x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp, ?_, ?_⟩
      · simp [P]
      · intro y hy
        simp at hy
        subst hy
        exact Or.inl rfl
    have := Finset.le_sup (s := Finset.univ.filter (fun S => C S x)) (f := Finset.card) hmem
    simpa [r] using this
  have hrle : ∀ x, r x ≤ ℓ := by
    intro x
    apply Finset.sup_le
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hSP : P S := hS.2.1
    have hSF : S ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨by simp, hSP⟩
    have := Finset.le_sup (s := F) (f := Finset.card) hSF
    simpa [hℓ_def] using this
  have hrmono : ∀ {x y}, R x y → r x < r y := by
    intro x y hxy
    have hry0 : 0 < r y := lt_of_lt_of_le (by norm_num) (hrpos y)
    rw [Finset.sup_lt_iff hry0]
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨hxS, hPS, htop⟩
    have hyS : y ∉ S := by
      intro hyS
      rcases htop hyS with h_eq | hyx
      · subst y
        exact lt_irrefl _ hxy.1
      · exact lt_asymm hxy.1 hyx.1
    let T := insert y S
    have hCTy : C T y := by
      refine ⟨by simp [T], ?_, ?_⟩
      · intro a ha b hb
        rw [Finset.mem_insert] at ha hb
        rcases ha with hay | haS
        · subst a
          rcases hb with hby_eq | hbS
          · subst b
            simp
          · have hby : R b y := by
              rcases htop hbS with hb_eq | hbx
              · subst b
                exact hxy
              · exact ⟨lt_trans hbx.1 hxy.1, lt_trans hbx.2 hxy.2⟩
            exact iff_of_false (fun h => lt_asymm h hby.1) (fun h => lt_asymm h hby.2)
        · rcases hb with hby_eq | hbS
          · subst b
            have hay' : R a y := by
              rcases htop haS with ha_eq | hax
              · subst a
                exact hxy
              · exact ⟨lt_trans hax.1 hxy.1, lt_trans hax.2 hxy.2⟩
            exact iff_of_true hay'.1 hay'.2
          · exact hPS haS hbS
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with hzy | hzS
        · left
          exact hzy
        · rcases htop hzS with hzx_eq | hzx
          · right
            subst z
            exact hxy
          · exact Or.inr ⟨lt_trans hzx.1 hxy.1, lt_trans hzx.2 hxy.2⟩
    have hTmem : T ∈ Finset.univ.filter (fun S => C S y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hCTy
    have hTle : T.card ≤ r y := by
      simpa [r] using Finset.le_sup (s := Finset.univ.filter (fun S => C S y)) (f := Finset.card) hTmem
    have hcardT : T.card = S.card + 1 := by
      simpa [T] using Finset.card_insert_of_notMem (s := S) (a := y) hyS
    omega
  obtain ⟨S, hSF, hScard⟩ := Finset.exists_mem_eq_sup F hF_nonempty Finset.card
  have hSP : P S := (Finset.mem_filter.mp hSF).2
  have hS_card : S.card = ℓ := by
    calc S.card = F.sup Finset.card := hScard.symm
      _ = ℓ := hℓ_def.symm
  have hScmp : ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → R x y ∨ R y x := by
    intro x y hx hy hne
    have hxneα : α.symm x ≠ α.symm y := by
      intro h
      exact hne (α.symm.injective h)
    rcases lt_or_gt_of_ne hxneα with hlt | hgt
    · left
      exact ⟨hlt, (hSP hx hy).mp hlt⟩
    · right
      exact ⟨hgt, (hSP hy hx).mp hgt⟩
  have hr_inj_on_S : Set.InjOn r (S : Set (Fin m)) := by
    intro x hx y hy hxy
    by_contra hne
    rcases hScmp hx hy hne with hRxy | hRyx
    · have := hrmono hRxy
      omega
    · have := hrmono hRyx
      omega
  let T := S.image r
  have hT_card : T.card = ℓ := by
    calc T.card = S.card := by simpa [T] using Finset.card_image_of_injOn hr_inj_on_S
      _ = ℓ := hS_card
  have hT_sub : T ⊆ Finset.Icc 1 ℓ := by
    intro n hn
    simp only [T, Finset.mem_image] at hn
    rcases hn with ⟨x, hx, rfl⟩
    simp only [Finset.mem_Icc]
    exact ⟨hrpos x, hrle x⟩
  have hIcc_card : (Finset.Icc 1 ℓ).card = ℓ := by simp
  have hT_eq : T = Finset.Icc 1 ℓ := by
    apply Finset.eq_of_subset_of_card_le hT_sub
    rw [hIcc_card, hT_card]
  have hoccur : ∀ k, k ∈ Finset.Icc 1 ℓ → ∃ x, x ∈ S ∧ r x = k := by
    intro k hk
    have hkT : k ∈ T := by simpa [hT_eq] using hk
    simpa [T, Finset.mem_image] using hkT
  let W : Fin ℓ → Finset (Fin m) := fun i =>
    Finset.univ.filter (fun x => r x = i.val + 1)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i
    have hk : i.val + 1 ∈ Finset.Icc 1 ℓ := by
      simp only [Finset.mem_Icc]
      omega
    obtain ⟨x, hxS, hrx⟩ := hoccur (i.val + 1) hk
    exact ⟨x, by simp [W, hrx]⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    have hval : i.val = j.val := by omega
    exact hij (Fin.ext hval)
  · apply Finset.ext
    intro x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hxpos := hrpos x
      have hxle := hrle x
      let i : Fin ℓ := ⟨r x - 1, by omega⟩
      refine ⟨i, ?_⟩
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      change r x = (r x - 1) + 1
      omega
  · intro i x hxi y hyi hne
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hyi
    have hreq : r x = r y := by rw [hxi, hyi]
    have hnotRxy : ¬ R x y := by
      intro hR
      have := hrmono hR
      omega
    have hnotRyx : ¬ R y x := by
      intro hR
      have := hrmono hR
      omega
    have hxneα : α.symm x ≠ α.symm y := by
      intro h
      exact hne (α.symm.injective h)
    have hxneβ : β.symm x ≠ β.symm y := by
      intro h
      exact hne (β.symm.injective h)
    rcases lt_or_gt_of_ne hxneα with hαlt | hαgt
    · rcases lt_or_gt_of_ne hxneβ with hβlt | hβgt
      · exact False.elim (hnotRxy ⟨hαlt, hβlt⟩)
      · exact iff_of_true hαlt hβgt
    · rcases lt_or_gt_of_ne hxneβ with hβlt | hβgt
      · exact iff_of_false (fun h => lt_asymm hαgt h) (fun h => lt_asymm hβlt h)
      · exact False.elim (hnotRyx ⟨hαgt, hβgt⟩)
