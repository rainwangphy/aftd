import AFTD.Prelude
import AFTD.Kb.Tcs.UnequalTerminalCutPairResponseRecovery
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.F

/-!
# unequal_cut_signed_tip_incidence_separation

Topic: graphs   Node: a6e4d98ba44d

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For an unequal bipartition, zero total and crossing-pair incidence responses force the signed planted subset polynomials on both sides to vanish whenever lengths add across the split.
-/

open Finset Polynomial SaturatedSide RecoverableCut TipIncidence
namespace MarkedPairSplit
variable {q : ℕ}
abbrev Labels (q : ℕ) := Finset (Fin q)
noncomputable def basic (L : Labels q) (len : Labels q → ℕ) : Code := ∑ U∈subs L,term U.card (len U)
noncomputable def part (L : Labels q) (b : Fin q → ℚ) (T : Labels q) := liftQ (∑ i∈T∩L,b i)
noncomputable def sideSum (L : Labels q) (b : Fin q → ℚ) (T : Labels q) := ∑ i∈T∩L,b i

private theorem subpart (L R U W : Labels q) (h : Disjoint L R) (u : U⊆L) (w : W⊆R) :
    (U∪W)∩L=U ∧ (U∪W)∩R=W := by
  simp [union_inter_distrib_right,inter_eq_left.mpr u,inter_eq_left.mpr w,
    Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left u),
    Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left w)]

private theorem deriv_term (k d : ℕ) : derivative (term k d)=k • term (k-1) d := by
  simp [term,derivative_mul,derivative_pow,nsmul_eq_mul]
  ring

private theorem degree_term (k d : ℕ) : (term k d).natDegree=k := by
  have h : ((X : Code)-1).natDegree=1 := by simpa using natDegree_X_sub_C (1 : ℚ[X])
  simp only [term,natDegree_mul_C (pow_ne_zero d X_ne_zero),natDegree_pow,h,mul_one]

private theorem basic_degree (L : Labels q) (n : L.Nonempty) (f : Labels q → ℕ) : (basic L f).natDegree=L.card := by
  have leading (k d : ℕ) : (term k d).coeff k=(X : ℚ[X])^d := by
    conv_lhs => arg 2; rw [←degree_term k d]
    rw [coeff_natDegree]
    simp only [term,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C]
    have h : (((X : Code)-1)).Monic := by simpa using monic_X_sub_C (1 : ℚ[X])
    rw [h,one_pow,one_mul]
  have top : (basic L f).coeff L.card=(X : ℚ[X])^(f L) := by
    rw [basic,finsetSum_coeff,sum_eq_single L,leading]
    · intro U h ne
      apply coeff_eq_zero_of_natDegree_lt
      rw [degree_term]
      exact card_lt_card (ssubset_of_subset_of_ne (mem_subs.mp h).2 ne)
    · exact fun no => (no (mem_subs.mpr ⟨n,Subset.rfl⟩)).elim
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (top ▸ pow_ne_zero _ X_ne_zero)
  exact natDegree_sum_le_of_forall_le _ _ (fun U h => (degree_term _ _) ▸ card_le_card (mem_subs.mp h).2)

private theorem marked_small (L : Labels q) (n : L.Nonempty) (f : Labels q → ℕ) (b : Fin q → ℚ) :
    (marked L f b).natDegree<L.card := by
  unfold marked
  apply lt_of_le_of_lt _ (Nat.sub_lt (card_pos.mpr n) (by decide : 0<1))
  apply natDegree_sum_le_of_forall_le
  intro U h
  have hi : U⊆L := (mem_subs.mp h).2
  have co := card_le_card hi
  exact (natDegree_mul_le.trans (by simp only [liftQ,natDegree_C,zero_add,degree_term]; omega))

private theorem ordinary_one (L R : Labels q) (dj : Disjoint L R) (b : Fin q → ℚ)
    (len f g : Labels q → ℕ) (split_ : ∀ U∈subs L,∀ W∈subs R,len (U∪W)=f U+g W) :
    (∑ T∈subs (L∪R),part L b T*term (T.card-1) (len T))=marked L len b+marked L f b*basic R g := by
  classical
  let F (T : Labels q):=part L b T*term (T.card-1) (len T)
  have cross_ (U : Labels q) (hu : U∈subs L) (W : Labels q) (hw : W∈subs R) :
      F (U∪W)=(liftQ (∑ i∈U,b i)*term (U.card-1) (f U))*term W.card (g W) := by
    have u := (mem_subs.mp hu).2; have w := (mem_subs.mp hw).2
    have pos := card_pos.mpr (mem_subs.mp hu).1
    dsimp only [F]
    rw [part,(subpart L R U W dj u w).1,card_union_of_disjoint (dj.mono u w),
      show U.card+W.card-1=(U.card-1)+W.card by omega,split_ U hu W hw,term_add]
    ring
  have eq := cross_sum L R dj F _ _ cross_
  have right_ : (∑ T∈subs R,F T)=0 := by
    apply sum_eq_zero
    intro T h
    simp [F,part,Finset.disjoint_iff_inter_eq_empty.mp (dj.symm.mono_left (mem_subs.mp h).2),liftQ]
  have left_ : (∑ T∈subs L,F T)=marked L len b := by
    exact sum_congr rfl (fun T h => by simp [F,part,inter_eq_left.mpr (mem_subs.mp h).2])
  rw [right_,left_,add_zero] at eq
  simpa only [F,marked,basic,subs] using eq

private theorem pair_one (L R : Labels q) (dj : Disjoint L R) (b : Fin q → ℚ)
    (len f g : Labels q → ℕ) (split_ : ∀ U∈subs L,∀ W∈subs R,len (U∪W)=f U+g W) :
    (∑ T∈subs (L∪R),(T∩R).card • (part L b T*term (T.card-2) (len T)))=
      marked L f b*(basic R g).derivative := by
  classical
  let F (T : Labels q):=(T∩R).card • (part L b T*term (T.card-2) (len T))
  have cross_ (U : Labels q) (hu : U∈subs L) (W : Labels q) (hw : W∈subs R) :
      F (U∪W)=(liftQ (∑ i∈U,b i)*term (U.card-1) (f U))*(W.card • term (W.card-1) (g W)) := by
    have u := (mem_subs.mp hu).2; have w := (mem_subs.mp hw).2
    have up := card_pos.mpr (mem_subs.mp hu).1; have wp := card_pos.mpr (mem_subs.mp hw).1
    have ⟨al,ar⟩ := subpart L R U W dj u w
    dsimp only [F]
    rw [part,al,ar,card_union_of_disjoint (dj.mono u w),
      show U.card+W.card-2=(U.card-1)+(W.card-1) by omega,split_ U hu W hw,term_add]
    simp only [nsmul_eq_mul]; ring
  have eq := cross_sum L R dj F _ _ cross_
  have zeroL : (∑ T∈subs L,F T)=0 := sum_eq_zero (fun T h => by
    simp [F,Finset.disjoint_iff_inter_eq_empty.mp (dj.mono_left (mem_subs.mp h).2)])
  have zeroR : (∑ T∈subs R,F T)=0 := sum_eq_zero (fun T h => by
    simp [F,part,Finset.disjoint_iff_inter_eq_empty.mp (dj.symm.mono_left (mem_subs.mp h).2),liftQ])
  rw [zeroL,zeroR,zero_add,zero_add] at eq
  simpa only [F,basic,derivative_sum,deriv_term,marked,subs] using eq
end MarkedPairSplit

open Finset Polynomial SaturatedSide RecoverableCut TipIncidence MarkedPairSplit in
theorem unequal_cut_signed_tip_incidence_separation {q : ℕ} (L R : Labels q) (dj : Disjoint L R) (l : L.Nonempty) (r : R.Nonempty)
    (order : R.card<L.card) (b : Fin q → ℚ) (len f g : Labels q → ℕ)
    (split_ : ∀ U∈subs L,∀ W∈subs R,len (U∪W)=f U+g W)
    (total : (∑ T∈subs (L∪R),(part L b T+part R b T)*term (T.card-1) (len T))=0)
    (pairs : (∑ T∈subs (L∪R),((T∩R).card • (part L b T*term (T.card-2) (len T))+
        (T∩L).card • (part R b T*term (T.card-2) (len T))))=0) :
    marked L f b=0 ∧ marked R g b=0 := by
  have flip (W) (hw : W∈subs R) (U) (hu : U∈subs L) : len (W∪U)=g W+f U := by rw [union_comm,split_ U hu W hw,add_comm]
  have ol := ordinary_one L R dj b len f g split_; have or_ := ordinary_one R L dj.symm b len g f flip
  have pl := pair_one L R dj b len f g split_; have pr := pair_one R L dj.symm b len g f flip
  rw [union_comm R L] at or_ pr
  simp only [add_mul,sum_add_distrib,ol,or_] at total
  rw [sum_add_distrib,pl,pr] at pairs
  apply unequal_terminal_cut_pair_response_recovery (basic L f) (basic R g) _ _
  · rw [basic_degree R r]; exact card_pos.mpr r
  · simpa only [basic_degree L l,basic_degree R r] using order
  · have eq : marked L f b*basic R g+marked R g b*basic L f = -(marked L len b+marked R len b) := by linear_combination total
    rw [eq,natDegree_neg,basic_degree L l]
    exact (natDegree_add_le ..).trans_lt (max_lt (marked_small L l len b) ((marked_small R r len b).trans order))
  · exact pairs
