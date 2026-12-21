import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRowCavity
import AFTD.Kb.Tcs.ColoringProfileRowIncidence
import AFTD.Kb.Tcs.ColoringProfileShortDeletionBound

/-!
# coloring_profile_row_deletion_bound

Topic: information   Node: 9f41f8d60f59

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Take a finite covering family F of rows of size at most c, c ≥ 1 and W normalized at the empty set satisfying the negative-activity recurrence. Assume z > 0, g ≥ 1, h > 0, 0 < e ≤ 1, h ≤ 1−cz g^(k−2), g(1−(c−1)z g^(k−2)) ≥ 1 and g^m < 1+ehm for integers 1 ≤ m ≤ k−2. If each letter of A lies in fewer than k rows then W(A)>0. For any subfamily B, W(A) is at least W of A outside the union of B times the product over I in B of 1−z|A ∩ I|, times (1−ecz) for each row outside B. Equality forces every letter of A meeting B to lie in just one row.
-/

namespace ColoringRows
open Finset

lemma prod_linear {α : Type} (S : Finset α) (f : α → ℕ) {v : ℝ} (hv : 0 ≤ v) :
    1 + v * ((∑ i ∈ S, f i : ℕ) : ℝ) ≤ ∏ i ∈ S, (1 + v * (f i : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,Nat.cast_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    nlinarith only [mul_nonneg (mul_nonneg hv (Nat.cast_nonneg (α := ℝ) (f i)))
      (mul_nonneg hv (Nat.cast_nonneg (α := ℝ) (∑ j ∈ S, f j)))]

lemma row_change {q : ℕ} {F B : Finset (Finset (Fin q))}
    {z e : ℝ} (hz : 0 < z) (he : 0 < e) (he' : e ≤ 1)
    (T : Finset (Fin q)) (hp : ∀ J ∈ F, ((T ∩ J).card : ℝ) * z < 1)
    (I : Finset (Fin q)) (hi : I ∈ F) (hi' : I ∈ B) :
    let D (U : Finset (Fin q)) := ∏ J ∈ F,
      (1 - ((U ∩ J).card : ℝ) * (if J ∈ B then z else e*z))
    let n := ∑ x ∈ T ∩ I, ((F.erase I).filter (fun J => x ∈ J)).card
    (1 + e*z*(n : ℝ)) * D T ≤ (1 - ((T ∩ I).card : ℝ)*z) * D (T \ I) := by
  intro D n
  let v (J : Finset (Fin q)) := if J ∈ B then z else e*z
  let f (U J : Finset (Fin q)) := 1 - ((U ∩ J).card : ℝ) * v J
  let m (J : Finset (Fin q)) := ((T ∩ I) ∩ J).card
  have hv (J) : e*z ≤ v J ∧ v J ≤ z := by
    have h := mul_le_of_le_one_left hz.le he'
    unfold v
    split
    · exact ⟨h,le_rfl⟩
    · exact ⟨le_rfl,h⟩
  have hf (J) (hj : J ∈ F) : 0 < f T J :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left (hv J).2 (Nat.cast_nonneg _)).trans_lt (hp J hj))
  have hstep (J) (hj : J ∈ F.erase I) :
      (1+e*z*(m J : ℝ)) * f T J ≤ f (T \ I) J := by
    have h1 : f T J ≤ 1 := sub_le_self _
      (mul_nonneg (Nat.cast_nonneg _) ((mul_pos he hz).le.trans (hv J).1))
    have hcnt : m J + ((T \ I) ∩ J).card = (T ∩ J).card := by
      have ha : T ∩ I ∩ J = T ∩ J ∩ I := by ext; simp; tauto
      have hb : (T \ I) ∩ J = (T ∩ J) \ I := by ext; simp; tauto
      unfold m
      rw [ha,hb,card_inter_add_card_sdiff]
    have heq : f (T \ I) J = f T J + (m J : ℝ)*v J := by
      unfold f
      rw [← hcnt,Nat.cast_add]
      ring
    rw [heq,add_mul,one_mul]
    apply add_le_add_right
    exact (mul_le_of_le_one_right (by positivity) h1).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hv J).1 (by positivity))
  have hprod : (1 + e*z*(n : ℝ)) * (∏ J ∈ F.erase I, f T J) ≤
      ∏ J ∈ F.erase I, f (T \ I) J := by
    have hn : n = ∑ J ∈ F.erase I, m J := coloring_profile_row_incidence T I
    rw [hn]
    refine (mul_le_mul_of_nonneg_right (prod_linear (F.erase I) m (mul_pos he hz).le)
      (prod_nonneg fun J hj => (hf J (mem_erase.mp hj).2).le)).trans ?_
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun J hj => mul_nonneg (by positivity) (hf J (mem_erase.mp hj).2).le) hstep
  have hi1 : f T I = 1-((T ∩ I).card : ℝ)*z := by simp [f,v,hi']
  have hi2 : f (T \ I) I = 1 := by
    have : (T \ I) ∩ I = ∅ := by ext; simp
    simp [f,this]
  change _ * (∏ J ∈ F, f T J) ≤ _ * (∏ J ∈ F, f (T \ I) J)
  rw [← prod_erase_mul _ _ hi,← prod_erase_mul F (f (T \ I)) hi,hi2,mul_one,
    ← mul_assoc,← hi1,mul_comm (f T I)]
  exact mul_le_mul_of_nonneg_right hprod (hf I hi).le
end ColoringRows

namespace ColoringRows
open Finset

lemma slope {α : Type} {g h e z : ℝ} {k : ℕ}
    (hz : 0 < z) (he : 0 < e)
    (hslope : ∀ m : ℕ, 0 < m → m ≤ k-2 → g^m < 1+e*h*m)
    (S : Finset α) (b : α → ℕ) (hb : ∀ x ∈ S, b x ≤ k-2)
    (hlow : h ≤ 1-z * ∑ x ∈ S, g^(b x)) (hne : ∃ x ∈ S, 0 < b x) :
    1 - (S.card : ℝ)*z <
      (1+e*z*((∑ x ∈ S, b x : ℕ) : ℝ)) * (1-z * ∑ x ∈ S, g^(b x)) := by
  have hbound : ∑ x ∈ S, g^(b x) < ∑ x ∈ S, (1+e*h*(b x : ℝ)) := by
    obtain ⟨x,hx,hpos⟩ := hne
    refine sum_lt_sum (fun y hy => ?_) ⟨x,hx,hslope _ hpos (hb _ hx)⟩
    rcases (Nat.zero_le (b y)).eq_or_lt with heq|hlt
    · simp [← heq]
    exact (hslope _ hlt (hb _ hy)).le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,← Nat.cast_sum] at hbound
  linarith only [mul_lt_mul_of_pos_left hbound hz,
    mul_le_mul_of_nonneg_left hlow (show 0 ≤ e*z*((∑ x ∈ S, b x : ℕ) : ℝ) by positivity)]
end ColoringRows

open Finset in
lemma ColoringRows.strict_gain {q k c : ℕ} {F : Finset (Finset (Fin q))}
    {z g e h : ℝ} (hz : 0 < z) (hg : 1 ≤ g) (he : 0 < e)
    (hfull : h ≤ 1-c*z*g^(k-2))
    (hslope : ∀ m : ℕ, 0 < m → m ≤ k-2 → g^m < 1+e*h*m)
    (T : Finset (Fin q)) (I : Finset (Fin q)) (hi : I ∈ F)
    (hdeg : ((T ∩ I).card : ℝ) ≤ c)
    (hs : ∀ y ∈ T, (F.filter (fun L => y ∈ L)).card < k)
    (x : Fin q) (hx : x ∈ T) (hxi : x ∈ I)
    (J : Finset (Fin q)) (hj : J ∈ F) (hxj : x ∈ J) (hij : I ≠ J) :
    let b (y : Fin q) := ((F.erase I).filter (fun L => y ∈ L)).card
    let n := ∑ y ∈ T ∩ I, b y
    let L := 1-z * ∑ y ∈ T ∩ I, g^(b y)
    1-((T ∩ I).card : ℝ)*z < (1+e*z*(n : ℝ))*L := by
  intro b n L
  have hg0 : 0 < g := by linarith
  have hbnd (y) (hy : y ∈ T ∩ I) : b y ≤ k-2 := by
    have hyi := (mem_inter.mp hy).2
    have hfil : F.filter (fun L => y ∈ L) =
        insert I ((F.erase I).filter (fun L => y ∈ L)) := by
      have := hi
      ext J
      simp only [mem_filter,mem_erase,mem_insert]
      grind
    have ha := hs y (mem_inter.mp hy).1
    rw [hfil,card_insert_of_notMem (by simp)] at ha
    unfold b
    omega
  have hlow : h ≤ L := by
    have hsum : ∑ y ∈ T ∩ I, g^(b y) ≤ (c : ℝ)*g^(k-2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hdeg) (pow_nonneg hg0.le _))
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun y hy => pow_le_pow_right₀ hg (hbnd _ hy)
    unfold L
    linarith only [hfull,mul_le_mul_of_nonneg_left hsum hz.le]
  have hne' : ∃ y ∈ T ∩ I, 0 < b y :=
    ⟨x,mem_inter.mpr ⟨hx,hxi⟩,card_pos.mpr
      ⟨J,mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm,hj⟩,hxj⟩⟩⟩
  have hsl : 1-((T ∩ I).card : ℝ)*z < (1+e*z*(n : ℝ))*L :=
    ColoringRows.slope hz he hslope (T ∩ I) b hbnd hlow hne'
  exact hsl

open Finset in
lemma ColoringRows.compare {q c : ℕ} {F B : Finset (Finset (Fin q))} {z e : ℝ}
    (hz : 0 < z) (he : 0 < e) (he' : e ≤ 1) (hcz : (c : ℝ)*z < 1)
    (hb : B ⊆ F)
    (hdeg : ∀ T : Finset (Fin q), ∀ I ∈ F, ((T ∩ I).card : ℝ) ≤ c)
    (hp : ∀ T : Finset (Fin q), ∀ I ∈ F, (T ∩ I).card * z < 1)
    (U : Finset (Fin q)) :
    let D := ∏ I ∈ F, (1 - ((U ∩ I).card : ℝ) * (if I ∈ B then z else e*z))
    let R := ∏ I ∈ B, (1 - ((U ∩ I).card : ℝ)*z)
    R * (1-e*c*z) ^ (F.card-B.card) ≤ D ∧ D ≤ R := by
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
  exact hcompare U

open Finset in
theorem coloring_profile_row_deletion_bound
    {q c k : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card ≤ c)
    (hcov : F.biUnion id = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    {g h e : ℝ} (hc : 1 ≤ c) (hz : 0 < z) (hg : 1 ≤ g)
    (he : 0 < e) (he' : e ≤ 1) (hh : 0 < h)
    (hfull : h ≤ 1-c*z*g^(k-2))
    (hmiss : 1 ≤ g*(1-((c : ℝ)-1)*z*g^(k-2)))
    (hslope : ∀ m : ℕ, 0 < m → m ≤ k-2 → g^m < 1+e*h*m)
    (A : Finset (Fin q)) (hs : ∀ x ∈ A, (F.filter (fun I => x ∈ I)).card < k)
    (B : Finset (Finset (Fin q))) (hb : B ⊆ F) :
    0 < W A ∧
    let L := W (A \ B.biUnion id) * (∏ I ∈ B, (1 - ((A ∩ I).card : ℝ) * z)) *
      (1 - e * c * z) ^ (F.card - B.card)
    L ≤ W A ∧
    (L = W A → ∀ I ∈ B, ∀ x ∈ A, x ∈ I → F.filter (fun J => x ∈ J) = {I}) := by
  have hg0 : 0 < g := by linarith
  have hcz : c * z < 1 := by
    have := le_mul_of_one_le_right (show 0 ≤ (c : ℝ)*z by positivity)
      (one_le_pow₀ hg (n := k-2))
    linarith
  have localH := coloring_profile_row_cavity hsize hcov hem recW hz hg (by linarith : c*z*g^(k-2) < 1) hmiss
  have hdeg (T : Finset (Fin q)) (I) (hi : I ∈ F) : ((T ∩ I).card : ℝ) ≤ c := by
    exact_mod_cast (card_le_card inter_subset_right).trans (hsize I hi)
  have hp (T : Finset (Fin q)) (I) (hi : I ∈ F) : (T ∩ I).card * z < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hdeg T I hi) hz.le) (by linarith)
  let D (T : Finset (Fin q)) := ∏ I ∈ F,
    (1 - ((T ∩ I).card : ℝ) * (if I ∈ B then z else e*z))
  let R (T : Finset (Fin q)) := ∏ I ∈ B, (1 - ((T ∩ I).card : ℝ)*z)
  have hcompare (T : Finset (Fin q)) :
      R T * (1-e*c*z) ^ (F.card-B.card) ≤ D T ∧ D T ≤ R T :=
    ColoringRows.compare hz he he' hcz hb hdeg hp T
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
      let b (y : Fin q) := ((F.erase I).filter (fun L => y ∈ L)).card
      let n := ∑ y ∈ T ∩ I, b y
      let L := 1-z * ∑ y ∈ T ∩ I, g^(b y)
      have hsl : 1-((T ∩ I).card : ℝ)*z < (1+e*z*(n : ℝ))*L :=
        ColoringRows.strict_gain hz hg he hfull hslope T I (hb hi) (hdeg T I (hb hi))
          (fun y hy => hs y (hT hy)) x hx hxi J hj hxj hij
      have heq : (T \ I) \ B.biUnion id = T \ B.biUnion id := by
        have hIB : I ⊆ B.biUnion id := fun x hx => mem_biUnion.mpr ⟨I, hi, hx⟩
        ext y
        simp only [mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hy => h.2 (hIB hy)⟩,h.2⟩⟩
      have hss : T \ I ⊂ T := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hxi⟩
      have hih := (ih _ hss (hss.1.trans hT)).1
      rw [heq] at hih
      have hD : 0 < D (T \ I) := by
        apply prod_pos
        intro J hj
        apply sub_pos.mpr
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hp _ J hj)
        split
        · exact le_rfl
        exact mul_le_of_le_one_left hz.le he'
      have hlt : D T < L * D (T \ I) := by
        apply lt_of_mul_lt_mul_left _ (add_nonneg zero_le_one
          (mul_nonneg (mul_pos he hz).le (Nat.cast_nonneg (α := ℝ) n)))
        rw [← mul_assoc]
        exact lt_of_le_of_lt (ColoringRows.row_change hz he he' T (hp T) I (hb hi) hi)
          (mul_lt_mul_of_pos_right hsl hD)
      have hh' : L * W (T \ I) ≤ W T :=
        ((localH T (fun y hy => hs y (hT hy))).2 I (hb hi)).1
      have hstrict : W (T \ B.biUnion id) * D T < W T := by
        calc
          _ < W (T \ B.biUnion id) * (L * D (T \ I)) := mul_lt_mul_of_pos_left hlt hpos
          _ = L * (W (T \ B.biUnion id) * D (T \ I)) := by ring
          _ ≤ L * W (T \ I) := mul_le_mul_of_nonneg_left hih (nonneg_of_mul_nonneg_right ((sub_pos.mpr (hp T I (hb hi))).le.trans hsl.le) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_pos he hz).le (Nat.cast_nonneg _))))
          _ ≤ W T := hh'
      exact ⟨hstrict.le,fun h => False.elim (hstrict.ne h)⟩
  have ha := aux A (Subset.refl _)
  have hw := (localH (A \ B.biUnion id) (fun x hx => hs x (mem_sdiff.mp hx).1)).1
  have hcmp := mul_le_mul_of_nonneg_left (hcompare A).1 hw.le
  rw [← mul_assoc] at hcmp
  exact ⟨hcmp.trans ha.1, fun h => ha.2 (le_antisymm ha.1 (h ▸ hcmp))⟩
