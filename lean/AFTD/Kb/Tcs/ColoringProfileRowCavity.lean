import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence

/-!
# coloring_profile_row_cavity

Topic: information   Node: 81aa58a9dc09

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For a finite covering family F with rows of size at most c and W normalized at the empty set satisfying the negative-activity recurrence, assume z > 0, g ≥ 1, cz g^(k−2) < 1 and g(1−(c−1)z g^(k−2)) ≥ 1, using natural subtraction in the exponent. If all letters in A occur in fewer than k rows then W(A)>0. For any row I, W(A) is at least W(A outside I) times one minus z times the sum over letters x in A ∩ I of g to the number of other rows containing x. If fewer than c letters of A lie in I then W(A outside I) ≤ g W(A).
-/

open Finset in
theorem coloring_profile_row_cavity
    {q c k : ℕ} {F : Finset (Finset (Fin q))} {z g : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card ≤ c) (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (hz : 0 < z) (hg : 1 ≤ g)
    (hfull : c*z*g^(k-2) < 1)
    (hmiss : 1 ≤ g*(1-((c : ℝ)-1)*z*g^(k-2)))
    (A : Finset (Fin q)) (hs : ∀ x ∈ A, (F.filter (fun I => x ∈ I)).card < k) :
    0 < W A ∧ ∀ I ∈ F,
      (1-z * ∑ x ∈ A ∩ I, g^((F.erase I).filter (fun J => x ∈ J)).card) * W (A \ I) ≤ W A ∧
      ((A ∩ I).card < c → W (A \ I) ≤ g * W A) := by
  have hg0 : 0 < g := by linarith
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hrow (I : Finset (Fin q)) (hi : I ∈ F) (hne : (A ∩ I).Nonempty) :
        0 < W A ∧
        (1-z * ∑ x ∈ A ∩ I, g^((F.erase I).filter (fun J => x ∈ J)).card) * W (A \ I) ≤ W A ∧
        ((A ∩ I).card < c → W (A \ I) ≤ g * W A) := by
      have hss : A \ I ⊂ A := by
        obtain ⟨x,hx⟩ := hne
        exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2⟩
      have sub (T) (hT : T ⊆ A \ I) :=
        ih T (Finset.ssubset_of_subset_of_ssubset hT hss) (fun y hy => hs y (hss.1 (hT hy)))
      have hp := (sub _ (Subset.refl _)).1
      let B (x : Fin q) := (F.erase I).filter (fun J => x ∈ J)
      have hB (x : Fin q) (hx : x ∈ A ∩ I) :
          F.filter (fun J => x ∈ J) = insert I (B x) := by
        ext J
        simp only [B,mem_filter,mem_erase,mem_insert]
        have hxi := (mem_inter.mp hx).2
        grind
      have hb (x) (hx : x ∈ A ∩ I) : (B x).card ≤ k-2 := by
        have ha := hs x (mem_inter.mp hx).1
        rw [hB x hx,card_insert_of_notMem (by simp [B])] at ha
        omega
      have hmany (x) (hx : x ∈ A ∩ I) (S : Finset (Finset (Fin q))) (hS : S ⊆ B x) :
          W ((A \ I) \ S.biUnion id) ≤ g^S.card * W (A \ I) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert J S hj ih =>
          have hjB := mem_filter.mp (hS (mem_insert_self J S))
          have hjF := (mem_erase.mp hjB.1).2
          let T := (A \ I) \ S.biUnion id
          have hcard : (T ∩ J).card < c := by
            have hlt : T ∩ J ⊂ J :=
              ⟨inter_subset_right, fun h => (mem_sdiff.mp
                (mem_sdiff.mp (mem_inter.mp (h hjB.2)).1).1).2 (mem_inter.mp hx).2⟩
            exact (card_lt_card hlt).trans_le (hsize _ hjF)
          have he : (A \ I) \ (insert J S).biUnion id = T \ J := by
            ext; simp [T]; tauto
          rw [he,card_insert_of_notMem hj,pow_succ',mul_assoc]
          exact ((sub T sdiff_subset).2 J hjF).2 hcard |>.trans
            (mul_le_mul_of_nonneg_left (ih ((subset_insert ..).trans hS)) hg0.le)
      let L := ∑ x ∈ A ∩ I, g^(B x).card
      have hsum : (∑ x ∈ A ∩ I, W (A \ (F.filter (fun J => x ∈ J)).biUnion id)) ≤
          L * W (A \ I) := by
        unfold L
        rw [sum_mul]
        apply sum_le_sum
        intro x hx
        have he : A \ (F.filter (fun J => x ∈ J)).biUnion id =
            (A \ I) \ (B x).biUnion id := by
          rw [hB x hx,biUnion_insert,id_eq]
          ext; simp; tauto
        rw [he]
        exact hmany x hx _ (Subset.refl _)
      have hlow : (1-z*L)*W (A \ I) ≤ W A := by
        linarith only [coloring_profile_row_recurrence recW A I hi,
          mul_le_mul_of_nonneg_left hsum hz.le]
      have hL : L ≤ (A ∩ I).card * g^(k-2) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun x hx => pow_le_pow_right₀ hg (hb x hx)
      have hbound (a : ℝ) (ha : ((A ∩ I).card : ℝ) ≤ a) :
          z * L ≤ a * z * g^(k-2) := by
        linarith only [mul_le_mul_of_nonneg_left
          (hL.trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hg0.le _))) hz.le]
      have hcard : ((A ∩ I).card : ℝ) ≤ c := by
        exact_mod_cast (card_le_card inter_subset_right).trans (hsize I hi)
      refine ⟨(mul_pos (sub_pos.mpr ((hbound _ hcard).trans_lt hfull)) hp).trans_le hlow,hlow,?_⟩
      intro hlt
      have hc : ((A ∩ I).card : ℝ) ≤ (c : ℝ)-1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast hlt
      have hfactor : 1 ≤ g * (1-z*L) :=
        hmiss.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hbound _ hc) _) hg0.le)
      linarith only [mul_le_mul_of_nonneg_right hfactor hp.le,mul_le_mul_of_nonneg_left hlow hg0.le]
    have hpos : 0 < W A := by
      rcases A.eq_empty_or_nonempty with ha | ⟨x,hx⟩
      · rw [ha,hem]; norm_num
      obtain ⟨I,hi,hxI⟩ := mem_biUnion.mp (show x ∈ F.biUnion id by rw [hcov]; exact mem_univ _)
      exact (hrow I hi ⟨x,mem_inter.mpr ⟨hx,hxI⟩⟩).1
    refine ⟨hpos,fun I hi => ?_⟩
    rcases (A ∩ I).eq_empty_or_nonempty with ha|ha
    · have he : A \ I = A := by
        ext x
        simp only [mem_sdiff]
        exact and_iff_left_of_imp fun hx hi => (notMem_empty x) (ha ▸ mem_inter.mpr ⟨hx,hi⟩)
      simp only [ha,he,sum_empty,mul_zero,sub_zero,one_mul,le_refl,true_and]
      exact fun _ => le_mul_of_one_le_left hpos.le hg
    exact (hrow I hi ha).2
