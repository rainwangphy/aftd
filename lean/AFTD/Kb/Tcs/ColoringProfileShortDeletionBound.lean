import AFTD.Prelude

/-!
# coloring_profile_short_deletion_bound

Topic: information   Node: 0b0528db429c

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let W be normalized to one at the empty set and satisfy the negative-activity deletion recurrence for a finite family of rows of size at most c. Suppose k,c are positive and 0 < z with 8kcz ≤ 1. If every symbol of A lies in at most k rows, W(A) is positive. For any subfamily B, multiply W of A outside the union of B by 1 − z times the number of symbols of A in each row of B (one factor per row) and by (1 − 8kcz·cz) per remaining row. The result is at most W(A), and equality forces every symbol of A meeting B to lie in just its one row there.
-/

namespace ColoringShort
open Finset

variable {q c k : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
  {W : Finset (Fin q) → ℝ}

lemma delete_many {A : Finset (Fin q)} (g : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (h : ∀ T ⊆ A, 0 < W T ∧ ∀ x ∈ T, g * W (T.erase x) ≤ W T)
    (N : Finset (Fin q)) :
    g ^ N.card * W (A \ N) ≤ W A := by
  induction N using Finset.induction_on with
  | empty => simp
  | @insert x N hx ih =>
    rw [card_insert_of_notMem hx, pow_succ, mul_assoc]
    have he : A \ insert x N = (A \ N).erase x := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [he]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨hp,hd⟩ := h _ sdiff_subset
    by_cases ht : x ∈ A \ N
    · exact hd x ht
    rw [erase_eq_of_notMem ht]
    exact mul_le_of_le_one_left hp.le hg'

lemma local_step (hsize : ∀ I ∈ F, I.card ≤ c)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (hz : 0 < z) (hz' : z < 1/4)
    (htiny : 8 * k * c * z ≤ 1)
    (A : Finset (Fin q))
    (hs : ∀ x ∈ A, (F.filter (fun I => x ∈ I)).card ≤ k) :
    0 < W A ∧ ∀ x ∈ A, (1 - (1 + 4 * k * c * z) * z) * W (A.erase x) ≤ W A := by
  let a : ℝ := k * c * z
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : a ≤ 1/8 := by unfold a; linarith
  let g := 1 - (1 + 4 * k * c * z) * z
  have hgg : 1 - 2*z ≤ g := by
    change 1 - 2*z ≤ 1 - (1 + 4 * k * c * z) * z
    unfold a at ht
    nlinarith [mul_le_mul_of_nonneg_right ht hz.le]
  have hg : 0 < g := by linarith
  have hgle : g ≤ 1 := sub_le_self _ (by positivity)
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hdel (x : Fin q) (hx : x ∈ A) : g * W (A.erase x) ≤ W A := by
      let T := A.erase x
      let N := (F.filter (fun I => x ∈ I)).biUnion id
      have hN : N.card ≤ k*c := by
        refine card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _I ∈ F.filter (fun I => x ∈ I), c :=
            sum_le_sum fun I hI => hsize I (mem_filter.mp hI).1
          _ ≤ k*c := by simpa using Nat.mul_le_mul_right c (hs x hx)
      have hT : T ⊂ A := erase_ssubset hx
      have hsub (U : Finset (Fin q)) (hU : U ⊆ T) :=
        ih U (Finset.ssubset_of_subset_of_ssubset hU hT) (fun y hy => hs y (hT.1 (hU hy)))
      have hd := delete_many (W := W) g hg hgle hsub N
      have low : 1 - 2*a ≤ g ^ N.card := by
        calc
          _ ≤ 1 + (N.card : ℝ) * (-(2*z)) := by
            have hN' : (N.card : ℝ) ≤ (k : ℝ)*c := by exact_mod_cast hN
            unfold a
            nlinarith [mul_le_mul_of_nonneg_right hN' hz.le]
          _ ≤ (1 + -(2*z)) ^ N.card := one_add_mul_le_pow (by linarith) _
          _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
      have hcomp : 1 ≤ (1+4*a) * g ^ N.card := by
        nlinarith [mul_le_mul_of_nonneg_left low (show 0 ≤ 1+4*a by positivity)]
      have hp := (hsub (T \ N) sdiff_subset).1
      have hw : W (T \ N) ≤ (1+4*a) * W T := by
        nlinarith only [mul_le_mul_of_nonneg_right hcomp hp.le,
          mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+4*a by positivity)]
      have e := recW T x (notMem_erase x A)
      change W (insert x (A.erase x)) = W T - z * W (T \ N) at e
      rw [insert_erase hx] at e
      change (1 - (1 + 4 * k * c * z) * z) * W T ≤ W A
      unfold a at hw
      linarith only [e, mul_le_mul_of_nonneg_left hw hz.le]
    refine ⟨?_, hdel⟩
    rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,hem]; norm_num
    exact lt_of_lt_of_le (mul_pos hg (ih _ (erase_ssubset hx)
      (fun y hy => hs y (mem_of_mem_erase hy))).1) (hdel x hx)

lemma isolated
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (A : Finset (Fin q)) (B : Finset (Finset (Fin q)))
    (hi : ∀ I ∈ B, ∀ x ∈ A, x ∈ I → F.filter (fun J => x ∈ J) = {I}) :
    W A = (∏ I ∈ B, (1 - ((A ∩ I).card : ℝ) * z)) * W (A \ B.biUnion id) := by
  have hrow (I : Finset (Fin q)) (T : Finset (Fin q))
      (h : ∀ x ∈ T, x ∈ I → F.filter (fun J => x ∈ J) = {I}) :
      W T = (1 - ((T ∩ I).card : ℝ) * z) * W (T \ I) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases (T ∩ I).eq_empty_or_nonempty with hx | ⟨x,hx⟩
      · have he : T \ I = T := by
          ext x
          simp only [mem_sdiff]
          exact and_iff_left_of_imp fun h₁ h₂ =>
            (notMem_empty x) (hx ▸ mem_inter.mpr ⟨h₁,h₂⟩)
        simp [he,hx]
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      have hw := recW (T.erase x) x (notMem_erase x T)
      rw [insert_erase h₁, h x h₁ h₂, singleton_biUnion, id_eq] at hw
      have he : T.erase x \ I = T \ I := by
        ext y
        simp only [mem_sdiff, mem_erase]
        grind
      have hc : (T.erase x ∩ I).card + 1 = (T ∩ I).card := by
        have : T.erase x ∩ I = (T ∩ I).erase x := by
          ext; simp
        rw [this, card_erase_add_one hx]
      have ht := ih (T.erase x) (erase_ssubset h₁) (fun y hy => h y (mem_of_mem_erase hy))
      rw [hw,ht,he,← hc]
      push_cast
      ring
  induction B using Finset.induction_on generalizing A with
  | empty => simp
  | @insert I B hI ih =>
    have hI' := hi I (mem_insert_self I B)
    have hi' (J) (hJ : J ∈ B) := hi J (mem_insert_of_mem hJ)
    have hs (J) (hJ : J ∈ B) : (A \ I) ∩ J = A ∩ J := by
      ext x
      simp only [mem_inter,mem_sdiff]
      refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun hxi => ?_⟩,h.2⟩⟩
      have he := (hI' x h.1 hxi).symm.trans (hi' J hJ x h.1 h.2)
      have : I = J := by simpa using he
      exact hI (this ▸ hJ)
    rw [hrow I A hI', ih (A \ I) (fun J hJ x hx => hi' J hJ x (mem_sdiff.mp hx).1),
      prod_insert hI, biUnion_insert, id_eq, mul_assoc]
    have he : (A \ I) \ B.biUnion id = A \ (I ∪ B.biUnion id) := by ext; simp; tauto
    rw [he]
    congr 2
    exact prod_congr rfl fun J hJ => by rw [hs J hJ]

end ColoringShort

namespace ColoringShort
open Finset

lemma two_factors {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    {f g : ι → ℝ} (hp : ∀ a ∈ s, 0 < f a) (hg : ∀ a ∈ s, f a ≤ g a)
    {r d : ℝ} (hd : 0 ≤ d)
    (h₁ : f i ≤ r * g i) (h₂ : f j ≤ d * g j) :
    ∏ a ∈ s, f a ≤ r * d * ∏ a ∈ s, g a := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  rw [← prod_erase_mul _ f hi, ← prod_erase_mul _ g hi,
      ← prod_erase_mul _ f hj', ← prod_erase_mul _ g hj']
  have hs : (s.erase i).erase j ⊆ s := (erase_subset ..).trans (erase_subset ..)
  have hprod := prod_le_prod (s := (s.erase i).erase j)
    (fun a ha => (hp a (hs ha)).le) (fun a ha => hg a (hs ha))
  have hpos : 0 ≤ ∏ a ∈ (s.erase i).erase j, g a :=
    prod_nonneg fun a ha => (hp a (hs ha)).le.trans (hg a (hs ha))
  have hgj := (hp j hj).le.trans (hg j hj)
  calc
    _ ≤ ((∏ a ∈ (s.erase i).erase j, g a) * (d * g j)) * (r * g i) :=
      mul_le_mul (mul_le_mul hprod h₂ (hp j hj).le hpos) h₁ (hp i hi).le
        (mul_nonneg hpos (mul_nonneg hd hgj))
    _ = _ := by ring

lemma hit_two {q : ℕ} {F B : Finset (Finset (Fin q))}
    {z e : ℝ} (hz : 0 < z) (hz' : z < 1/4) (he : 0 < e) (he' : e ≤ 1)
    {A : Finset (Fin q)} (hp : ∀ I ∈ F, (A ∩ I).card * z < 1)
    {x : Fin q} (hx : x ∈ A) {I J : Finset (Fin q)}
    (hi : I ∈ F) (hi' : I ∈ B) (hj : J ∈ F) (hne : I ≠ J)
    (hxi : x ∈ I) (hxj : x ∈ J) :
    (∏ L ∈ F, (1 - ((A ∩ L).card : ℝ) * (if L ∈ B then z else e*z))) <
      (1 - (1 + e/2)*z) *
        ∏ L ∈ F, (1 - (((A.erase x) ∩ L).card : ℝ) * (if L ∈ B then z else e*z)) := by
  let v (L : Finset (Fin q)) := if L ∈ B then z else e*z
  let f (U : Finset (Fin q)) (L : Finset (Fin q)) := 1 - ((U ∩ L).card : ℝ) * v L
  have hv (L) : e*z ≤ v L ∧ v L ≤ z := by
    have h : e*z ≤ z := mul_le_of_le_one_left hz.le he'
    unfold v
    split <;> exact ⟨by first | exact h | exact le_rfl, by first | exact h | exact le_rfl⟩
  have hpos (L) (hL : L ∈ F) : 0 < f A L := by
    apply sub_pos.mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hv L).2 (by positivity)) (hp L hL)
  have hmono (L) (_ : L ∈ F) : f A L ≤ f (A.erase x) L := by
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right _ ((mul_pos he hz).le.trans (hv L).1)
    exact_mod_cast card_le_card (inter_subset_inter (erase_subset x A) (Subset.refl L))
  have hvf (L) (hxL : x ∈ L) : f A L ≤ (1 - v L) * f (A.erase x) L := by
    have hid : A.erase x ∩ L = (A ∩ L).erase x := by ext; simp
    have hc := card_erase_add_one (mem_inter.mpr ⟨hx,hxL⟩)
    unfold f
    rw [hid,← hc]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ((A ∩ L).erase x).card)
        (sq_nonneg (v L))]
  have hi1 := hvf I hxi
  have hi2 : v I = z := if_pos hi'
  rw [hi2] at hi1
  have hj1 := (hvf J hxj).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (hv J).1 1) ((hpos J hj).le.trans (hmono J hj)))
  have ht : 0 < ∏ L ∈ F, f (A.erase x) L :=
    prod_pos fun L hL => (hpos L hL).trans_le (hmono L hL)
  refine lt_of_le_of_lt (two_factors hi hj hne hpos hmono
    (show 0 ≤ 1-e*z by nlinarith) hi1 hj1) ?_
  apply mul_lt_mul_of_pos_right _ ht
  nlinarith [mul_pos (mul_pos he hz) (show 0 < 1/2-z by linarith)]

end ColoringShort

open Finset in
theorem coloring_profile_short_deletion_bound
    {q c k : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card ≤ c)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (hk : 1 ≤ k) (hc : 1 ≤ c) (hz : 0 < z)
    (htiny : 8 * k * c * z ≤ 1)
    (A : Finset (Fin q)) (hs : ∀ x ∈ A, (F.filter (fun I => x ∈ I)).card ≤ k)
    (B : Finset (Finset (Fin q))) (hb : B ⊆ F) :
    0 < W A ∧
    let L := W (A \ B.biUnion id) * (∏ I ∈ B, (1 - ((A ∩ I).card : ℝ) * z)) *
      (1 - 8 * k * c * z * c * z) ^ (F.card - B.card)
    L ≤ W A ∧
    (L = W A → ∀ I ∈ B, ∀ x ∈ A, x ∈ I → F.filter (fun J => x ∈ J) = {I}) := by
  let e : ℝ := 8 * k * c * z
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := htiny
  have hcz : c * z ≤ (1/8 : ℝ) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ (c : ℝ)*z by positivity)]
  have hz' : z < 1/4 := by
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have localH := ColoringShort.local_step hsize hem recW hz hz' htiny
  have hdeg (T : Finset (Fin q)) (I) (hi : I ∈ F) : ((T ∩ I).card : ℝ) ≤ c := by
    exact_mod_cast (card_le_card inter_subset_right).trans (hsize I hi)
  have hp (T : Finset (Fin q)) (I) (hi : I ∈ F) : (T ∩ I).card * z < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hdeg T I hi) hz.le) (by linarith)
  have hmin : 0 < 1 - e * c * z := by
    nlinarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ (c : ℝ)*z by positivity)]
  let D (T : Finset (Fin q)) := ∏ I ∈ F,
    (1 - ((T ∩ I).card : ℝ) * (if I ∈ B then z else e*z))
  let R (T : Finset (Fin q)) := ∏ I ∈ B, (1 - ((T ∩ I).card : ℝ)*z)
  have hcompare (T : Finset (Fin q)) :
      R T * (1-e*c*z) ^ (F.card-B.card) ≤ D T ∧ D T ≤ R T := by
    let O := F \ B
    have ho : O.card = F.card - B.card := card_sdiff_of_subset hb
    have splitD : D T = R T * ∏ I ∈ O, (1 - ((T ∩ I).card : ℝ) * (e*z)) := by
      unfold D R
      rw [← prod_sdiff hb, mul_comm]
      congr 1
      · exact prod_congr rfl fun I hi => by rw [if_pos hi]
      · exact prod_congr rfl fun I hi => by rw [if_neg (mem_sdiff.mp hi).2]
    have hR : 0 ≤ R T := prod_nonneg fun I hi => (sub_pos.mpr (hp T I (hb hi))).le
    have hlo (I) (hi : I ∈ O) : 1 - e * c * z ≤ 1 - ((T ∩ I).card : ℝ) * (e*z) := by
      linarith only [mul_le_mul_of_nonneg_right (hdeg T I (mem_sdiff.mp hi).1) (mul_pos he hz).le]
    rw [splitD, ← ho, ← prod_const]
    constructor
    · exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => hmin.le) hlo) hR
    apply mul_le_of_le_one_right hR
    exact prod_le_one (fun I hi => hmin.le.trans (hlo I hi)) fun _ _ => sub_le_self _ (by positivity)
  refine ⟨(localH A hs).1, ?_⟩
  let privateAt (T : Finset (Fin q)) :=
    ∀ I ∈ B, ∀ x ∈ T, x ∈ I → F.filter (fun J => x ∈ J) = {I}
  have aux (T : Finset (Fin q)) (hT : T ⊆ A) :
      W (T \ B.biUnion id) * D T ≤ W T ∧
      (W (T \ B.biUnion id) * D T = W T → privateAt T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hpos := (localH (T \ B.biUnion id)
        (fun x hx => hs x (hT (mem_sdiff.mp hx).1))).1
      by_cases hpriv : privateAt T
      · refine ⟨?_, fun _ => hpriv⟩
        have hid := ColoringShort.isolated recW T B hpriv
        exact (mul_le_mul_of_nonneg_left (hcompare T).2 hpos.le).trans
          (by rw [mul_comm]; exact hid.ge)
      have hex : ∃ I ∈ B, ∃ x ∈ T, x ∈ I ∧ F.filter (fun J => x ∈ J) ≠ {I} := by
        unfold privateAt at hpriv
        push Not at hpriv
        exact hpriv
      obtain ⟨I,hi,x,hx,hxi,hne⟩ := hex
      obtain ⟨J,hj,hxj,hij⟩ : ∃ J ∈ F, x ∈ J ∧ I ≠ J := by
        by_contra! hn
        apply hne
        ext J
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => (hn J h.1 h.2).symm, fun h => h.symm ▸ ⟨hb hi,hxi⟩⟩
      have hm := ColoringShort.hit_two hz hz' he he' (hp T) hx (hb hi) hi hj hij hxi hxj
      have heq : T.erase x \ B.biUnion id = T \ B.biUnion id := by
        have hxB : x ∈ B.biUnion id := mem_biUnion.mpr ⟨I, hi, hxi⟩
        ext; simp only [mem_erase,mem_sdiff]; grind
      have hih := (ih (T.erase x) (erase_ssubset hx) ((erase_subset ..).trans hT)).1
      rw [heq] at hih
      have hh := (localH T (fun y hy => hs y (hT hy))).2 x hx
      have eg : 1 - (1 + e/2)*z = 1 - (1 + 4 * k * c * z)*z := by unfold e; ring
      have gpos : 0 ≤ 1 - (1 + e/2)*z := by nlinarith
      have hlt : W (T \ B.biUnion id) * D T < W T := by
        calc
          _ < W (T \ B.biUnion id) * ((1 - (1 + e/2)*z) * D (T.erase x)) :=
            mul_lt_mul_of_pos_left hm hpos
          _ = (1 - (1 + e/2)*z) * (W (T \ B.biUnion id) * D (T.erase x)) := by ring
          _ ≤ (1 - (1 + e/2)*z) * W (T.erase x) := mul_le_mul_of_nonneg_left hih gpos
          _ ≤ W T := by rw [eg]; exact hh
      exact ⟨hlt.le, fun h => False.elim (hlt.ne h)⟩
  have ha := aux A (Subset.refl _)
  have hw := (localH (A \ B.biUnion id) (fun x hx => hs x (mem_sdiff.mp hx).1)).1
  have hcmp := mul_le_mul_of_nonneg_left (hcompare A).1 hw.le
  rw [← mul_assoc] at hcmp
  exact ⟨hcmp.trans ha.1, fun h => ha.2 (le_antisymm ha.1 (h ▸ hcmp))⟩
