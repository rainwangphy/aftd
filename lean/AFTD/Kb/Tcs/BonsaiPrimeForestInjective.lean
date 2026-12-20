import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_prime_forest_injective

Topic: combinatorics   Node: 37a4560fff5b

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69735. Specialization of the factorization method of arXiv:2302.08394 Theorem 9 and Proposition 12, following bonsai_forest_rows_injective.

Let w belong to an integrally closed domain with w−1 prime. Two equal-size induced rooted forests are isomorphic if, for each sample size, the unweighted sample polynomials counting missed vertices agree after evaluation at w.
-/

namespace BonsaiPrime
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {S : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] {w : S}
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V W : Finset (Fin n)}

def imageForm (w : S) (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  (BonsaiLeaf.form A U).map (eval₂RingHom (Int.castRingHom S) w)

omit [IsDomain S] [IsIntegrallyClosed S] in
lemma product (w : S) (h : BonsaiLeaf.part A U W) :
    imageForm w A U = imageForm w A W * imageForm w A (U \ W) := by
  rw [imageForm,BonsaiLeaf.part_form h,Polynomial.map_mul]
  rfl

omit [IsDomain S] [IsIntegrallyClosed S] in
lemma graft (w : S) (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (hh : ∀ x ∈ U, A r x) :
    imageForm w A U = X * imageForm w A (U.erase r) + C ((w-1) * w^(U.erase r).card) := by
  unfold imageForm
  rw [BonsaiLeaf.tree_form hA hr hh,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    map_mul,map_sub,map_pow,map_one]
  simp

omit [IsIntegrallyClosed S] in
lemma basic (w : S) (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (imageForm w A U).Monic ∧ (imageForm w A U).degree = ↑U.card ∧
    (imageForm w A U).map (Ideal.Quotient.mk (Ideal.span ({w-1} : Set S))) = X^U.card := by
  have ev : Ideal.Quotient.mk (Ideal.span ({w-1} : Set S)) (w-1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · simp [imageForm,BonsaiLeaf.empty]
    obtain ⟨W,hw⟩ := BonsaiLeaf.peel hA hu
    by_cases e : W = U
    · subst W
      obtain ⟨r,hr,hh⟩ := hw.2.1
      obtain ⟨p,q,s⟩ := ih (U.erase r) (erase_ssubset hr)
      have ec : U.card = (U.erase r).card+1 := (card_erase_add_one hr).symm
      have d : (X * imageForm w A (U.erase r)).degree = ↑U.card := by
        rw [degree_mul,degree_X,q,ec,Nat.cast_add,Nat.cast_one,add_comm]
      have cp : (0 : WithBot ℕ) < ↑U.card := by exact_mod_cast card_pos.mpr hu
      have lt : (C ((w-1)*w^(U.erase r).card) : S[X]).degree <
          (X * imageForm w A (U.erase r)).degree := d.symm ▸ degree_C_le.trans_lt cp
      rw [graft w hA hr hh]
      refine ⟨(monic_X.mul p).add_of_left lt,(degree_add_eq_left_of_degree_lt lt).trans d,?_⟩
      rw [Polynomial.map_add,Polynomial.map_mul,map_X,s,map_C,ec,pow_succ',map_mul,ev,
        zero_mul,map_zero,add_zero]
    · obtain ⟨p,q,s⟩ := ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hw.1,e⟩)
      obtain ⟨r,hr,_⟩ := hw.2.1
      have lt : U \ W ⊂ U := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hr))).2 hr⟩
      obtain ⟨a,b,c⟩ := ih _ lt
      have ec : U.card = W.card + (U \ W).card := by
        rw [card_sdiff_of_subset hw.1]
        have := card_le_card hw.1
        omega
      rw [product w hw,degree_mul,q,b,Polynomial.map_mul,s,c]
      exact ⟨p.mul a,by rw [← Nat.cast_add,← ec],by rw [← pow_add,← ec]⟩

omit [IsIntegrallyClosed S] in
lemma primeTree (hw : Prime (w-1)) (hA : is_bonsai_ancestor_order A) (h : BonsaiLeaf.rooted A U) :
    Irreducible (imageForm w A U) := by
  obtain ⟨r,hr,hh⟩ := h
  obtain ⟨mon,deg,c⟩ := basic w hA U
  have pr := (Ideal.span_singleton_prime hw.ne_zero).mpr hw
  refine irreducible_of_eisenstein_criterion pr ?_ ?_ ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff,Ideal.mem_span_singleton]
    exact hw.not_dvd_one
  · intro i hi
    rw [deg] at hi
    have lt : i < U.card := by exact_mod_cast hi
    rw [←Ideal.Quotient.eq_zero_iff_mem,←coeff_map,c,coeff_X_pow,if_neg (by omega)]
  · rw [deg]
    exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨r,hr⟩)
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,graft w hA hr hh,
      coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add,pow_two]
    intro bad
    have t := hw.dvd_of_dvd_pow ((mul_dvd_mul_iff_left hw.ne_zero).mp bad)
    exact hw.not_dvd_one (by simpa using dvd_sub t (dvd_refl (w-1)))

abbrev liftF (w : S) (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
    (imageForm w A U).map (algebraMap S (FractionRing S))

omit [IsIntegrallyClosed S] in
lemma mono (w : S) (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (liftF w A U).Monic := (basic w hA U).1.map _

lemma irred (h : Prime (w-1)) (hA : is_bonsai_ancestor_order A) (t : BonsaiLeaf.rooted A U) :
    Irreducible (liftF w A U) :=
  ((basic w hA U).1.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing S)).mp
    (primeTree h hA t)

omit [IsDomain S] [IsIntegrallyClosed S] in
lemma productF (w : S) (h : BonsaiLeaf.part A U W) :
    liftF w A U = liftF w A W * liftF w A (U \ W) := by
  rw [liftF,product w h,Polynomial.map_mul]

lemma matchTree (hζ : Prime (w-1)) (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hr : BonsaiLeaf.rooted A W) (dvd : liftF w A W ∣ liftF w B V) :
    ∃ T, BonsaiLeaf.part B V T ∧ liftF w A W = liftF w B T := by
  have ip := irred hζ hA hr
  have pp := irreducible_iff_prime.mp ip
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hv
    · have e : liftF w B ∅ = 1 := by simp [liftF,imageForm,BonsaiLeaf.empty]
      rw [e] at dvd
      exact (ip.not_isUnit (isUnit_of_dvd_one dvd)).elim
    obtain ⟨Y,hy⟩ := BonsaiLeaf.peel hB hv
    rw [productF w hy] at dvd
    rcases pp.dvd_or_dvd dvd with h|h
    · exact ⟨Y,hy,eq_of_monic_of_associated (mono w hA W) (mono w hB Y)
        (ip.associated_of_dvd (irred hζ hB hy.2.1) h)⟩
    obtain ⟨r,hr',_⟩ := hy.2.1
    have lt : V \ Y ⊂ V := ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (hy.1 hr'))).2 hr'⟩
    obtain ⟨T,ht,eq⟩ := ih _ lt h
    refine ⟨T,⟨ht.1.trans sdiff_subset,ht.2.1,?_⟩,eq⟩
    intro x hx y hyt
    obtain ⟨yv,yt⟩ := mem_sdiff.mp hyt
    by_cases yY : y ∈ Y
    · exact (hy.2.2 y yY x (ht.1 hx)).symm
    · exact ht.2.2 x hx y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yv,yY⟩,yt⟩)

omit [IsDomain S] [IsIntegrallyClosed S] in
lemma lower (e : liftF w A U = liftF w B V) : imageForm w A U = imageForm w B V :=
  Polynomial.map_injective _ (IsFractionRing.injective S (FractionRing S)) e

omit [IsIntegrallyClosed S] in
lemma size (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (e : imageForm w A U = imageForm w B V) : U.card = V.card := by
  have c := (basic w hA U).2.1
  rw [e,(basic w hB V).2.1] at c
  exact_mod_cast c.symm

lemma recover (hζ : Prime (w-1)) (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (e : imageForm w A U = imageForm w B V) : BonsaiLeaf.form A U = BonsaiLeaf.form B V := by
  induction U using Finset.strongInductionOn generalizing V with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · have z := size hA hB e
      have z' : V = ∅ := card_eq_zero.mp (z.symm.trans card_empty)
      rw [z',BonsaiLeaf.empty,BonsaiLeaf.empty]
    obtain ⟨W,hw⟩ := BonsaiLeaf.peel hA hu
    have eq : liftF w A U = liftF w B V := by rw [liftF,liftF,e]
    rw [productF w hw] at eq
    have dv : liftF w A W ∣ liftF w B V := by rw [← eq]; exact dvd_mul_right _ _
    obtain ⟨T,ht,wt⟩ := matchTree hζ hA hB hw.2.1 dv
    rw [productF w ht,←wt] at eq
    have z := lower (mul_left_cancel₀ (mono w hA W).ne_zero eq)
    obtain ⟨r,hr,ha⟩ := hw.2.1
    obtain ⟨s,hs,hb⟩ := ht.2.1
    have c := lower wt
    have co : (W.erase r).card = (T.erase s).card := by
      rw [card_erase_of_mem hr,card_erase_of_mem hs,size hA hB c]
    rw [graft w hA hr ha,graft w hB hs hb,co] at c
    have core := mul_left_cancel₀ X_ne_zero (add_right_cancel c)
    have a := ih _ (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hr) hw.1) core
    have lt : U \ W ⊂ U := ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (hw.1 hr))).2 hr⟩
    have b := ih _ lt z
    rw [BonsaiLeaf.part_form hw,BonsaiLeaf.part_form ht,BonsaiLeaf.tree_form hA hr ha,
      BonsaiLeaf.tree_form hB hs hb,co,a,b]

end
end BonsaiPrime

theorem bonsai_prime_forest_injective {S : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    (w : S) (hw : Prime (w-1))
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (eq : ∀ m, m ≤ U.card →
      (bonsai_forest_row A U m).eval₂ (Int.castRingHom S) w =
      (bonsai_forest_row B V m).eval₂ (Int.castRingHom S) w) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  have e : BonsaiPrime.imageForm w A U = BonsaiPrime.imageForm w B V := by
    rw [BonsaiPrime.imageForm,BonsaiPrime.imageForm,BonsaiLeaf.read_form,
      BonsaiLeaf.read_form,←size,Polynomial.map_sum,Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C]
    have h := eq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simp only [Polynomial.coe_eval₂RingHom,h]
  have h := BonsaiPrime.recover hw ha hb e
  apply bonsai_forest_rows_injective ha hb size
  suffices t : ∀ i j, U.card-j=i → j ≤ U.card → bonsai_forest_row A U j = bonsai_forest_row B V j
      from fun j b => t _ j rfl b
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j z b
    have u := BonsaiLeaf.readLead (A:=A) (B:=B) b size
      (fun k jk ku => ih (U.card-k) (by omega) k rfl ku) 0
    rw [h,sub_self,Polynomial.coeff_zero] at u
    exact sub_eq_zero.mp u.symm
