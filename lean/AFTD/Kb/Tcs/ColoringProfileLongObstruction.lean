import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileShortDeletionBound
import AFTD.Kb.Tcs.ColoringProfileLongScalar
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_long_obstruction

Topic: information   Node: 493d280ba134

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For t distinct c-element rows and a normalized negative-activity deletion recurrence W, take 2 ≤ k < t, c ≥ 2 and 0 < z with cz < 1, 8kcz ≤ 1 and the strict cutoff inequality tcz < k(1−cz)^k (1−8kcz·cz)^(t−k). Assume all integer-core inequalities hold at z. If W of the entire alphabet is nonpositive, every symbol that lies in at least k rows lies in every row.
-/

namespace ColoringLong
open Finset

lemma prod_le_avg_pow {ι : Type} (B : Finset ι) (d : ι → ℝ)
    (hne : B.Nonempty) (hd : ∀ i ∈ B, 0 < d i) :
    (B.card : ℝ) * (∏ i ∈ B, (d i)⁻¹) ≤ ∑ i ∈ B, (d i ^ B.card)⁻¹ := by
  have hn := card_pos.mpr hne
  have hnr : 0 < (B.card : ℝ) := by positivity
  have h := Real.geom_mean_le_arith_mean_weighted B (fun _ => (B.card : ℝ)⁻¹)
    (fun i => (d i ^ B.card)⁻¹) (fun _ _ => by positivity)
    (by simp [hn.ne']) (fun i hi => by have := hd i hi; positivity)
  have eqn : (∏ i ∈ B, ((d i ^ B.card)⁻¹) ^ ((B.card : ℝ)⁻¹)) =
      ∏ i ∈ B, (d i)⁻¹ := by
    refine prod_congr rfl fun i hi => ?_
    rw [← inv_pow, Real.pow_rpow_inv_natCast (inv_nonneg.mpr (hd i hi).le) hn.ne']
  rw [eqn, ← mul_sum] at h
  simpa [← mul_assoc, hnr.ne'] using mul_le_mul_of_nonneg_left h hnr.le

lemma price {ι : Type} (t k : ℕ) (B : Finset ι) (d l : ι → ℝ)
    (hk : 0 < k) (hb : k ≤ B.card) (ht : B.card ≤ t)
    (z u : ℝ) (hz : 0 < z) (hu : 0 < u)
    (hd : ∀ i ∈ B, 0 < d i) (hl : ∀ i ∈ B, 0 < l i)
    (hsmall : ∀ i ∈ B, (t : ℝ)*(l i*z) < k*(d i)^k*u^(t-k))
    (hfull : ∀ i ∈ B, l i*z ≤ d i^t) :
    let p := (t : ℝ)*z / ((∏ i ∈ B, d i) * u^(t-B.card))
    p ≤ ∑ i ∈ B, (l i)⁻¹ ∧ (p = ∑ i ∈ B, (l i)⁻¹ → B.card = t) := by
  have hb0 := lt_of_lt_of_le hk hb
  have hn := card_pos.mp hb0
  have hbp : (0 : ℝ) < B.card := by positivity
  let M := (t : ℝ) * z / (B.card * u^(t-B.card))
  let g (i : ι) := M * (d i ^ B.card)⁻¹
  have hmul (i : ι) (hi : i ∈ B) :
      0 < (B.card : ℝ) * u^(t-B.card) * d i ^ B.card * l i := by
    have := hd i hi
    have := hl i hi
    positivity
  have hgap (i : ι) (hi : i ∈ B) :
      ((l i)⁻¹ - g i) * ((B.card : ℝ) * u^(t-B.card) * d i ^ B.card * l i) =
      B.card * (d i)^B.card * u^(t-B.card) - (t : ℝ)*(l i*z) := by
    have hdi := hd i hi
    have hli := hl i hi
    dsimp [g,M]
    field_simp

  have hlt (hbt : B.card < t) (i) (hi : i ∈ B) : g i < (l i)⁻¹ := by
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ (hmul i hi).le
    rw [hgap i hi]
    exact sub_pos.mpr (coloring_profile_long_scalar t k _ hk hb hbt (d i) u (l i*z)
      (hd i hi) hu (mul_pos (hl i hi) hz).le (hsmall i hi) (hfull i hi))
  have hle (i) (hi : i ∈ B) : g i ≤ (l i)⁻¹ := by
    rcases ht.eq_or_lt with he|hh
    · apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (hmul i hi)
      rw [hgap i hi, he, Nat.sub_self, pow_zero, mul_one]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hfull i hi) (by positivity))
    exact (hlt hh i hi).le
  have hp : (t : ℝ)*z / ((∏ i ∈ B, d i) * u^(t-B.card)) ≤ ∑ i ∈ B, g i := by
    unfold g
    rw [← mul_sum]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (prod_le_avg_pow B d hn hd)
      (by unfold M; positivity))
    rw [prod_inv_distrib]
    unfold M
    have hh := prod_pos hd
    field_simp
  exact ⟨hp.trans (sum_le_sum hle), fun he => ht.eq_or_lt.resolve_right fun hbt =>
    (hp.trans_lt (sum_lt_sum_of_nonempty hn (hlt hbt))).ne he⟩

lemma count_prices {q : ℕ} (F : Finset (Finset (Fin q))) (L : Finset (Fin q)) :
    (∑ x ∈ L, ∑ I ∈ F.filter (fun J => x ∈ J), (((I ∩ L).card : ℝ))⁻¹) ≤
      (F.card : ℝ) := by
  simp_rw [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _I ∈ F, (1 : ℝ) := by
      refine sum_le_sum fun I _ => ?_
      rw [← sum_filter, show L.filter (fun x => x ∈ I) = I ∩ L by ext; simp [and_comm],
        sum_const, nsmul_eq_mul]
      rcases eq_or_ne (I ∩ L).card 0 with he|he <;> simp [he]
    _ = _ := by simp

lemma add_long {q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (hz : 0 < z) {S L : Finset (Fin q)} (p : Fin q → ℝ)
    (hp : ∀ x ∈ L, 0 ≤ p x) (hP : ∑ x ∈ L, p x ≤ 1)
    (hpos : ∀ A ⊆ S, 0 < W A)
    (hcomp : ∀ A ⊆ S, ∀ x ∈ L,
      z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id) ≤ W A * p x)
    (T : Finset (Fin q)) (hT : T ⊆ L) (A : Finset (Fin q)) (hA : A ⊆ S)
    (hd : Disjoint T A) :
    W A * (1 - ∑ x ∈ T, p x) ≤ W (A ∪ T) ∧ W (A ∪ T) ≤ W A := by
  induction T using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hu|⟨y,hy⟩
    · simp [hu]
    obtain ⟨x,T,hx,rfl⟩ : ∃ x T, x ∉ T ∧ insert x T = U :=
      ⟨y,U.erase y,notMem_erase _ _,insert_erase hy⟩
    have hss : T ⊂ insert x T := ssubset_insert hx
    have hxL := hT (mem_insert_self x T)
    have hTL := (subset_insert x T).trans hT
    obtain ⟨hxA,hd'⟩ := disjoint_insert_left.mp hd
    obtain ⟨lo,up⟩ := ih T hss hTL A hA hd'
    let N := (F.filter (fun I => x ∈ I)).biUnion id
    have hs : A \ N ⊆ A := sdiff_subset
    have ht : T \ N ⊆ T := sdiff_subset
    obtain ⟨lo',up'⟩ := ih _ (Finset.ssubset_of_subset_of_ssubset ht hss) (ht.trans hTL) (A \ N) (hs.trans hA) (hd'.mono ht hs)
    have hsum : ∑ y ∈ T \ N, p y ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (ht.trans hTL) (fun y hy _ => hp y hy)).trans hP
    have h0 := (mul_nonneg (hpos _ (hs.trans hA)).le (sub_nonneg.mpr hsum)).trans lo'
    have e : A ∪ insert x T = insert x (A ∪ T) := by ext; simp
    have e' : (A ∪ T) \ N = (A \ N) ∪ (T \ N) := by ext; simp; tauto
    rw [e, recW _ _ (by simp [hxA,hx]), sum_insert hx]
    change _ ≤ W (A ∪ T) - z*W ((A ∪ T) \ N) ∧ W (A ∪ T) - z*W ((A ∪ T) \ N) ≤ _
    rw [e']
    have hc : z * W ((A \ N) ∪ (T \ N)) ≤ W A * p x :=
      (mul_le_mul_of_nonneg_left up' hz.le).trans (hcomp A hA x hxL)
    constructor
    · linarith only [lo,hc]
    · exact (sub_le_self _ (mul_nonneg hz.le h0)).trans up

end ColoringLong

open Finset in
theorem coloring_profile_long_obstruction
    {q t c k : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    {W : Finset (Fin q) → ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hem : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id))
    (hk : 2 ≤ k) (hkt : k < t) (hc : 2 ≤ c) (hz : 0 < z) (hcz : c*z < 1)
    (htiny : 8 * k * c * z ≤ 1)
    (hstart : (t : ℝ) * (c*z) < k * (1-c*z)^k * (1-8*k*c*z*c*z)^(t-k))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (hbad : W univ ≤ 0) (x : Fin q) (hx : k ≤ (F.filter (fun I => x ∈ I)).card) :
    F.filter (fun I => x ∈ I) = F := by
  let B (y : Fin q) := F.filter (fun I => y ∈ I)
  let L := univ.filter (fun y : Fin q => k ≤ (B y).card)
  let S := univ \ L
  let l (I : Finset (Fin q)) : ℝ := (I ∩ L).card
  let d (I : Finset (Fin q)) : ℝ := 1 - ((c : ℝ)-l I)*z
  let u : ℝ := 1-8*k*c*z*c*z
  have hu : 0 < u := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right htiny (show 0 ≤ (c : ℝ)*z by positivity)]
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs (A : Finset (Fin q)) (ha : A ⊆ S) (y : Fin q) (hy : y ∈ A) :
      (F.filter (fun I => y ∈ I)).card ≤ k := by
    have hn : y ∉ L := (mem_sdiff.mp (ha hy)).2
    exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ y,h⟩))
  have hdel (A : Finset (Fin q)) (ha : A ⊆ S) (T : Finset (Finset (Fin q))) (hT : T ⊆ F) :=
    coloring_profile_short_deletion_bound (fun I hi => (hsize I hi).le) hem recW
      (show 1 ≤ k by omega) (by omega) hz htiny A (hs A ha) T hT
  have hp (A) (ha : A ⊆ S) := (hdel A ha F (Subset.refl _)).1
  have hlow (I) : 1-(c : ℝ)*z ≤ d I := by
    unfold d l
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (I ∩ L).card) hz.le]
  have hd (I) : 0 < d I := (sub_pos.mpr hcz).trans_le (hlow I)
  let R (y : Fin q) := (∏ I ∈ B y, d I) * u^(t-(B y).card)
  have hR (y) : 0 < R y := mul_pos (prod_pos fun I _ => hd I) (by positivity)
  let p (y : Fin q) : ℝ := z / R y
  have hprice (y) (hy : y ∈ L) :
      (t : ℝ)*p y ≤ ∑ I ∈ B y, (l I)⁻¹ ∧
      ((t : ℝ)*p y = ∑ I ∈ B y, (l I)⁻¹ → B y = F) := by
    have hsub : B y ⊆ F := filter_subset .. 
    have hle : (B y).card ≤ t := hcard ▸ card_le_card hsub
    have hl (I) (hi : I ∈ B y) : 0 < l I := by
      unfold l
      exact_mod_cast card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_filter.mp hi).2,hy⟩⟩
    have hcI (I) (hi : I ∈ B y) : (I ∩ L).card ≤ c :=
      (card_le_card inter_subset_left).trans (hsize I (hsub hi)).le
    have hb (I) (hi : I ∈ B y) : (t : ℝ)*(l I*z) < k*(d I)^k*u^(t-k) := by
      have hlc : l I ≤ c := by unfold l; exact_mod_cast hcI I hi
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlc hz.le) ht.le) (hstart.trans_le ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_pos.mpr hcz).le (hlow I) k) (by positivity))
        (pow_nonneg hu.le _)
    have he (I) (hi : I ∈ B y) : l I*z ≤ d I^t := by
      rcases (hcI I hi).eq_or_lt with h|h
      · simp only [l,d,h,sub_self,zero_mul,sub_zero,one_pow]
        exact hcz.le
      exact hcore _ h
    have h := ColoringLong.price t k (B y) d l (by omega) (mem_filter.mp hy).2 hle
      z u hz hu (fun I _ => hd I) hl hb he
    have heq : (t : ℝ) * p y = (t : ℝ)*z / R y := (mul_div_assoc ..).symm
    rw [heq]
    exact ⟨h.1, fun hh => eq_of_subset_of_card_le hsub ((h.2 hh).trans hcard.symm).ge⟩
  have hcpr (A) (ha : A ⊆ S) (y) (_ : y ∈ L) :
      z * W (A \ (B y).biUnion id) ≤ W A * p y := by
    have hm := (hdel A ha (B y) (filter_subset ..)).2.1
    rw [hcard] at hm
    have hl (I) (hi : I ∈ B y) : d I ≤ 1 - ((A ∩ I).card : ℝ)*z := by
      have hs' : A ∩ I ⊆ I \ L := fun v hv =>
        mem_sdiff.mpr ⟨(mem_inter.mp hv).2,(mem_sdiff.mp (ha (mem_inter.mp hv).1)).2⟩
      have hn : (A ∩ I).card + (I ∩ L).card ≤ c := by
        have hI := hsize I (mem_filter.mp hi).1
        have := card_inter_add_card_sdiff I L
        have := card_le_card hs'
        omega
      have hr : ((A ∩ I).card : ℝ) ≤ (c : ℝ) - l I := by
        apply le_sub_iff_add_le.mpr
        unfold l
        exact_mod_cast hn
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hr hz.le) _
    have hsub : A \ (B y).biUnion id ⊆ S := sdiff_subset.trans ha
    have hq : W (A \ (B y).biUnion id) * R y ≤ W A := by
      unfold R
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (prod_le_prod (fun I _ => (hd I).le) hl) (hp _ hsub).le) (pow_nonneg hu.le _)).trans hm
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ (hR y)]
    linarith only [mul_le_mul_of_nonneg_left hq hz.le]
  have hxL : x ∈ L := mem_filter.mpr ⟨mem_univ _,hx⟩
  by_contra hne
  have hstrict : (t : ℝ) * (∑ y ∈ L, p y) < t := by
    rw [mul_sum]
    refine lt_of_lt_of_le (sum_lt_sum (g := fun y => ∑ I ∈ B y, (l I)⁻¹)
      (fun y hy => (hprice y hy).1)
      ⟨x,hxL,lt_of_le_of_ne (hprice x hxL).1 (fun h => hne ((hprice x hxL).2 h))⟩) ?_
    simpa only [hcard] using ColoringLong.count_prices F L
  have hsum : ∑ y ∈ L, p y < 1 := by
    apply lt_of_mul_lt_mul_left _ ht.le
    simpa using hstrict
  have hcomb := (ColoringLong.add_long recW hz (S := S) (L := L) p
    (fun y _ => (div_pos hz (hR y)).le) hsum.le hp hcpr L (Subset.refl _) S (Subset.refl _)
    disjoint_sdiff_self_right).1
  have heq : S ∪ L = univ := sdiff_union_of_subset (subset_univ _)
  rw [heq] at hcomb
  exact (mul_pos (hp S (Subset.refl _)) (sub_pos.mpr hsum)).not_ge (hcomb.trans hbad)
