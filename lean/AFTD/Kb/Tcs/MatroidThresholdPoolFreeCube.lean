import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidThresholdPoolSinglePointMask
import AFTD.Kb.Tcs.MatroidThresholdPoolPruning

/-!
# matroid_threshold_pool_free_cube

Topic: algorithms   Node: 8075452eecb2

Provenance: helper lemma. Two-batch deterministic independence queries for OP-1998, building on the valid single-basis removal in Section 3 of https://arxiv.org/abs/2611.23624.

Consider at most Cn pools on n points with positive C. Suppose D bounds every size whose harmonic number is at most 1+4C, T is at least tD+1, d equals 4CT, and twice t times the square of 1+dT is at most n. There exist disjoint K and U with |U|=t such that adding any subset of U to K changes none of the pool answers about whether a pool contains at most one selected point.
-/

private theorem neighbor_packing {α : Type*} [DecidableEq α] (near : α → Finset α)
    (hrefl : ∀ x, x ∈ near x) (hsymm : ∀ x y, x ∈ near y ↔ y ∈ near x)
    (b : ℕ) (hb : ∀ x, (near x).card ≤ b)
    (s : ℕ) (good : Finset α) (hg : s*(b*b) ≤ good.card) (hbpos : 0 < b) :
    ∃ U ⊆ good, U.card = s ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (near x) (near y) := by
  classical
  induction s generalizing good with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ s ih =>
    have hpos : 0 < good.card := (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hbpos hbpos)).trans_le hg
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    let bad := (near x).biUnion near
    have hbad : bad.card ≤ b*b :=
      (Finset.card_biUnion_le_card_mul (near x) near b (fun z _ => hb z)).trans
        (Nat.mul_le_mul_right b (hb x))
    have hdiff := Finset.card_le_card_sdiff_add_card (s := good) (t := bad)
    rw [Nat.succ_mul] at hg
    obtain ⟨U, hU, hc, hpair⟩ := ih (good \ bad) (by omega)
    have hxx : x ∈ bad := Finset.mem_biUnion.mpr ⟨x,hrefl _,hrefl _⟩
    have hxU : x ∉ U := fun h => (Finset.mem_sdiff.mp (hU h)).2 hxx
    have hdis (y : α) (hy : y ∈ U) : Disjoint (near x) (near y) := by
      apply Finset.disjoint_left.mpr
      intro z hzx hzy
      exact (Finset.mem_sdiff.mp (hU hy)).2 (Finset.mem_biUnion.mpr ⟨z,hzx,(hsymm _ _).mp hzy⟩)
    refine ⟨insert x U, Finset.insert_subset hx (hU.trans Finset.sdiff_subset),
      by simp [hxU,hc], ?_⟩
    intro a ha b hb hab
    by_cases hax : a = x
    · subst a
      exact hdis b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
    · have ha' := (Finset.mem_insert.mp ha).resolve_left hax
      by_cases hbx : b = x
      · subst b; exact (hdis _ ha').symm
      · exact hpair _ ha' _ ((Finset.mem_insert.mp hb).resolve_left hbx) hab

private theorem pool_light_count {n m : ℕ} (P : Fin m → Finset (Fin n))
    (V : Finset (Fin n)) (C : ℕ) :
    let w := fun x : Fin n => ∑ i ∈ Finset.univ.filter (fun i => x ∈ P i), ((P i).card : ℚ)⁻¹
    (4*C) * (V.filter (fun x => (4*C : ℚ) < w x)).card ≤ m := by
  classical
  intro w
  have hw0 (x : Fin n) : 0 ≤ w x := Finset.sum_nonneg (fun _ _ => by positivity)
  have htot : ∑ x, w x ≤ (m : ℚ) := by
    simp only [w, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin m, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        by_cases h : (P i).card = 0
        · simp [h]
        · rw [mul_inv_cancel₀ (by exact_mod_cast h)]
      _ = _ := by simp
  let heavy := V.filter (fun x => (4*C : ℚ) < w x)
  have hh : ∑ _x ∈ heavy, (4*C : ℚ) ≤ ∑ x ∈ heavy, w x :=
    Finset.sum_le_sum (fun x hx => ((Finset.mem_filter.mp hx).2 : (4*C : ℚ) < w x).le)
  have ha := (hh.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ heavy)
    (fun x _ _ => hw0 x))).trans htot
  simpa [heavy, mul_comm] using (show (4*C : ℕ) * heavy.card ≤ m by
    exact_mod_cast (by simpa [nsmul_eq_mul, mul_comm] using ha :
      (4*C : ℚ) * (heavy.card : ℚ) ≤ (m : ℚ)))


private theorem pool_color_cube {n m t D T : ℕ} (P : Fin m → Finset (Fin n))
    (V U : Finset (Fin n)) (W near : Fin n → Finset (Fin n))
    (hUV : U ⊆ V) (hU : U.card = t) (hT : t*D + 1 ≤ T)
    (hxW : ∀ x ∈ U, x ∈ W x) (hw : ∀ x ∈ U, (W x).card ≤ D)
    (hwnear : ∀ x ∈ U, W x ⊆ near x)
    (hstop : ∀ x ∈ U, ∀ i, x ∈ P i ∩ V → ((P i ∩ V) \ W x).card ≠ 1)
    (hpnear : ∀ x i, x ∈ P i ∩ V → (P i ∩ V).card ≤ T → P i ∩ V ⊆ near x)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (near x) (near y)) :
    ∃ K : Finset (Fin n), Disjoint K U ∧ ∀ Z ⊆ U, ∀ i,
      ((P i ∩ (K ∪ Z)).card ≤ 1 ↔ (P i ∩ K).card ≤ 1) := by
  classical
  let S := U.biUnion W
  let K := V \ S
  have hUS : U ⊆ S := fun x hx => Finset.mem_biUnion.mpr ⟨x,hx,hxW x hx⟩
  have hs : S.card ≤ t*D := hU ▸ Finset.card_biUnion_le_card_mul U W D hw
  refine ⟨K, Finset.disjoint_left.mpr (fun x hx hxU => (Finset.mem_sdiff.mp hx).2 (hUS hxU)), ?_⟩
  intro Z hZ i
  constructor
  · intro h; apply le_trans _ h
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hp,hk⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_inter.mpr ⟨hp,Finset.mem_union_left _ hk⟩
  intro hK
  let p := P i ∩ V
  have hout : p \ S ⊆ P i ∩ K := by
    intro z hz
    obtain ⟨hp,hs⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hp).2,hs⟩⟩
  have hc : (p \ S).card ≤ 1 := (Finset.card_le_card hout).trans hK
  have hpT : p.card ≤ T := by
    have := Finset.card_le_card_sdiff_add_card (s := p) (t := S)
    omega
  have hzp {z} (hz : z ∈ P i ∩ (K ∪ Z)) : z ∈ p := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hz
    refine Finset.mem_inter.mpr ⟨h₁, ?_⟩
    rcases Finset.mem_union.mp h₂ with hk | hz'
    · exact (Finset.mem_sdiff.mp hk).1
    · exact hUV (hZ hz')
  by_cases hmeet : (p ∩ U).Nonempty
  · obtain ⟨x,hx⟩ := hmeet
    obtain ⟨hxp,hxU⟩ := Finset.mem_inter.mp hx
    have hpN := hpnear x i hxp hpT
    have hcut : p \ W x ⊆ p \ S := by
      intro z hz
      obtain ⟨hzp,hzW⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzp, ?_⟩
      intro hzs
      obtain ⟨y,hy,hyz⟩ := Finset.mem_biUnion.mp hzs
      by_cases h : x = y
      · subst y; exact hzW hyz
      · exact Finset.disjoint_left.mp (hsep x hxU y hy h) (hpN hzp) (hwnear y hy hyz)
    have hzero : (p \ W x).card = 0 := by
      have := (Finset.card_le_card hcut).trans hc
      have := hstop x hxU i hxp
      change (p \ W x).card ≠ 1 at this
      omega
    have hsub : p ⊆ W x := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
    have hsingle : P i ∩ (K ∪ Z) ⊆ {x} := by
      intro z hz
      have hzp' := hzp hz
      have hzS : z ∈ S := Finset.mem_biUnion.mpr ⟨x,hxU,hsub hzp'⟩
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hk | hzu
      · exact ((Finset.mem_sdiff.mp hk).2 hzS).elim
      · by_contra hne
        have hne' : x ≠ z := fun h => hne (by simp [h])
        exact Finset.disjoint_left.mp (hsep x hxU z (hZ hzu) hne')
          (hpN hzp') (hwnear z (hZ hzu) (hxW z (hZ hzu)))
    simpa using Finset.card_le_card hsingle
  · apply le_trans _ hK
    apply Finset.card_le_card
    intro z hz
    refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hk | hzu
    · exact hk
    · exact (hmeet ⟨z, Finset.mem_inter.mpr ⟨hzp hz,hZ hzu⟩⟩).elim

theorem matroid_threshold_pool_free_cube {n m C t D T d : ℕ}
    (P : Fin m → Finset (Fin n)) (hC : 0 < C) (hm : m ≤ C*n)
    (hD : ∀ j, harmonic j ≤ (1+4*C : ℚ) → j ≤ D)
    (hT : t*D + 1 ≤ T) (hd : d = 4*C*T)
    (hn : 2*(t*((1+d*T)*(1+d*T))) ≤ n) :
    ∃ K U : Finset (Fin n), Disjoint K U ∧ U.card = t ∧ ∀ Z ⊆ U, ∀ i,
      ((P i ∩ (K ∪ Z)).card ≤ 1 ↔ (P i ∩ K).card ≤ 1) := by
  classical
  obtain ⟨V, hv, hprune⟩ := matroid_threshold_pool_pruning P T d
  let p := fun i => P i ∩ V
  let w := fun x : Fin n => ∑ i ∈ Finset.univ.filter (fun i => x ∈ p i), ((p i).card : ℚ)⁻¹
  let good := V.filter (fun x => w x ≤ 4*C)
  let heavy := V.filter (fun x => (4*C : ℚ) < w x)
  have hlight : 4*C*heavy.card ≤ m := pool_light_count p V C
  have hpart : V.card = good.card + heavy.card := by
    simpa [good, heavy] using (Finset.card_filter_add_card_filter_not (s := V)
      (p := fun x => w x ≤ 4*C)).symm
  have hrem : 4*(n-V.card) ≤ n := by
    have h := hv.trans (Nat.mul_le_mul_right T hm)
    rw [hd] at h
    have heq : 4*C*T*(n-V.card) = (C*T)*(4*(n-V.card)) := by ring
    have heq' : C*n*T = (C*T)*n := by ring
    rw [heq, heq'] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hC (by omega))
  have hheavy : 4*heavy.card ≤ n := by
    have h := hlight.trans hm
    rw [show 4*C*heavy.card = C*(4*heavy.card) by ring] at h
    exact Nat.le_of_mul_le_mul_left h hC
  have hgood : t*((1+d*T)*(1+d*T)) ≤ good.card := by omega
  let small (x : Fin n) := Finset.univ.filter (fun i => x ∈ p i ∧ (p i).card ≤ T)
  let near (x : Fin n) := insert x ((small x).biUnion p)
  have hr (x : Fin n) : x ∈ near x := Finset.mem_insert_self ..
  have hpN (x : Fin n) (i : Fin m) (hx : x ∈ p i) (ht : (p i).card ≤ T) :
      p i ⊆ near x := fun y hy => Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,ht⟩,hy⟩)
  have hsN {x y : Fin n} (hx : x ∈ near y) : y ∈ near x := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hr _
    · obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hyi,hT⟩ := (Finset.mem_filter.mp hi).2
      exact hpN x i hxi hT hyi
  have hcN (x : Fin n) : (near x).card ≤ 1+d*T := by
    have hh : (small x).card ≤ d := by
      by_cases hx : x ∈ V
      · exact hprune x hx
      · have he : small x = ∅ := by ext i; simp [small,p,hx]
        simp [he]
    have hsmall := Finset.card_biUnion_le_card_mul (small x) p T
      (fun i hi => ((Finset.mem_filter.mp hi).2).2)
    have hin := Finset.card_insert_le x ((small x).biUnion p)
    change (insert x ((small x).biUnion p)).card ≤ _
    have := hsmall.trans (Nat.mul_le_mul_right T hh)
    omega
  obtain ⟨U,hUg,hUt,hsep⟩ := neighbor_packing near hr (fun x y => ⟨hsN,hsN⟩)
    (1+d*T) hcN t good hgood (by omega)
  choose W hW using matroid_threshold_pool_single_point_mask p
  have hw (x) (hx : x ∈ U) : (W x).card ≤ D := by
    have hxw := (Finset.mem_filter.mp (hUg hx)).2
    exact hD _ ((hW x).2.1.trans (by dsimp [w] at hxw; linarith))
  have hWN (x) (hx : x ∈ U) : W x ⊆ near x := by
    intro y hy
    rcases (hW x).2.2.2 y hy with rfl | ⟨i,hxi,hyi,hsub⟩
    · exact hr _
    · have hT' : (p i).card ≤ T := by
        have := (Finset.card_le_card hsub).trans (hw x hx)
        have ht : 1 ≤ t := by have := Finset.card_pos.mpr ⟨x,hx⟩; omega
        have := Nat.le_mul_of_pos_left D ht
        omega
      exact hpN x i hxi hT' hyi
  obtain ⟨K,hdis,hmask⟩ := pool_color_cube P V U W near
    (hUg.trans (Finset.filter_subset _ _)) hUt hT (fun x _ => (hW x).1) hw hWN
    (fun x _ => (hW x).2.2.1) hpN hsep
  exact ⟨K,U,hdis,hUt,hmask⟩
