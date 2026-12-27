import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalThinRank
import AFTD.Kb.Tcs.BonsaiTerminalRankOneBand
import AFTD.Kb.Tcs.BonsaiTerminalLeafWidth
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiTerminalDirectionCenters
import AFTD.Kb.Tcs.BonsaiTerminalCenterWidth
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bonsai_terminal_relative_width

Topic: combinatorics   Node: 747b4556e41a

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Necessary condition on the terminal quotient in the equal-center test. Experiments 80996 and 81122.

Suppose two induced forests have equal order and their sample forms differ by (Y−X)W. If every integer combination of Y rows with nonempty support has the same mean X exponent, then each X exponent j occurring in W is at least 3 and every other active exponent k is less than 4j.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiCone
open Polynomial Finset BonsaiCentroid BonsaiIdeals
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}
variable {W : Table} {i j k r L m : ℕ}

def initial (m L : ℕ) (F : Table) : ℤ := ((stretch F).coeff (m-L)).eval 1

lemma positive (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    0 < (-1 : ℤ)^(BonsaiLeaf.tips A U).card *
      initial U.card (BonsaiLeaf.tips A U).card (BonsaiLeaf.form A U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · simp [initial,BonsaiLeaf.empty,BonsaiLeaf.tips]
    obtain ⟨V,p⟩ := BonsaiLeaf.peel ha hu
    obtain ⟨x,hx,hroot⟩ := p.2.1
    by_cases hv : V = U
    · subst V
      rw [BonsaiLeaf.tree_form ha hx hroot,← card_erase_add_one hx]
      rcases (U.erase x).eq_empty_or_nonempty with z|a
      · have e : U = {x} := by rw [← insert_erase hx,z]; rfl
        have tip : BonsaiLeaf.tips A U = {x} := by rw [e]; simp [BonsaiLeaf.tips]
        rw [z,tip,card_singleton,card_empty,BonsaiLeaf.empty]
        norm_num [initial,stretchX,stretchC]
      rw [BonsaiLeaf.tipStep ha hx hroot a]
      have hi := ih _ (erase_ssubset hx)
      generalize U.erase x = T at *
      have b := (profile ha T a).bound
      have c := (profile ha T a).pos
      change 0 < _ * initial (T.card+1) _ (graft T.card (BonsaiLeaf.form A T))
      rw [initial,graft_eq,show T.card+1-(BonsaiLeaf.tips A T).card =
        T.card-(BonsaiLeaf.tips A T).card+1 by omega,coeff_add,coeff_C_mul,coeff_X_mul,
        coeff_mul_X_pow',eval_add,eval_mul,eval_X,one_mul]
      by_cases e : (BonsaiLeaf.tips A T).card=1
      · rw [if_pos (by omega : T.card ≤ T.card-(BonsaiLeaf.tips A T).card+1),
            show T.card-(BonsaiLeaf.tips A T).card+1-T.card=0 by omega]
        simp [initial,e] at hi ⊢
        omega
      rw [if_neg (by omega : ¬ T.card ≤ T.card-(BonsaiLeaf.tips A T).card+1)]
      simpa only [initial,eval_zero,add_zero] using hi
    have l := Finset.ssubset_iff_subset_ne.mpr ⟨p.1,hv⟩
    have dj : Disjoint V (U \ V) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have c := card_union_of_disjoint dj
    rw [union_sdiff_of_subset p.1] at c
    have f := ih _ l
    have g := ih (U \ V) ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (p.1 hx))).2 hx⟩
    have m := card_le_card (show BonsaiLeaf.tips A V ⊆ V from filter_subset _ _)
    have l' := card_le_card (show BonsaiLeaf.tips A (U \ V) ⊆ U \ V from filter_subset _ _)
    rw [BonsaiLeaf.tipPart p,c,BonsaiLeaf.part_form p,initial,map_mul,pow_add,
      show V.card + (U \ V).card - ((BonsaiLeaf.tips A V).card +
        (BonsaiLeaf.tips A (U \ V)).card) = V.card - (BonsaiLeaf.tips A V).card +
        ((U \ V).card - (BonsaiLeaf.tips A (U \ V)).card) by omega,
      first_product (first_zero ha V) (first_zero ha (U \ V)),eval_mul,mul_mul_mul_comm]
    exact mul_pos f g

lemma tip_le (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (e : ∀ d, ((stretch (BonsaiLeaf.form A U)).coeff d).eval 1 =
      ((stretch (BonsaiLeaf.form B V)).coeff d).eval 1) :
    (BonsaiLeaf.tips A U).card ≤ (BonsaiLeaf.tips B V).card := by
  by_contra! h
  have p := positive ha U
  have b := card_le_card (show BonsaiLeaf.tips A U ⊆ U from filter_subset _ _)
  rw [initial,e,first_zero hb V _ (by omega),eval_zero,mul_zero] at p
  exact lt_irrefl _ p

lemma tips_eq (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V) :
    (BonsaiLeaf.tips A U).card = (BonsaiLeaf.tips B V).card := by
  have e (d : ℕ) : ((stretch (BonsaiLeaf.form A U)).coeff d).eval 1 =
      ((stretch (BonsaiLeaf.form B V)).coeff d).eval 1 := by
    apply sub_eq_zero.mp
    rw [← eval_sub,← coeff_sub,← map_sub,← fac]
    change ((stretch (BonsaiLeaf.delta * W)).coeff d).eval 1 = 0
    rw [map_mul,stretch_delta,mul_assoc,coeff_C_mul,eval_mul,eval_sub,eval_X,eval_one,
      sub_self,zero_mul]
  exact le_antisymm (tip_le ha hb size e) (tip_le hb ha size.symm (fun d => (e d).symm))

def column (W : Table) (j : ℕ) := (Bivariate.swap W).coeff j

lemma read (W : Table) (i j : ℕ) : (column W j).coeff i = col W i j := by
  unfold column col
  induction W using Polynomial.induction_on' with
  | add p q ih ij => simp only [map_add,coeff_add,ih,ij]
  | monomial a c =>
    induction c using Polynomial.induction_on' with
    | add b c ih ij => simp only [map_add,coeff_add,ih,ij]
    | monomial b z =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : a = i <;> by_cases hj : b = j <;>
        simp [coeff_monomial,hi,hj]

lemma leaf_cover {S : Finset (Fin n)} (h : S ⊆ U) :
    (BonsaiLeaf.tips A U).card ≤ (BonsaiLeaf.miss A U S).card + S.card := by
  have sub : BonsaiLeaf.tips A U ⊆ BonsaiLeaf.miss A U S ∪ S := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [mem_union]
    by_cases e : x ∈ S
    · exact .inr e
    exact .inl (mem_filter.mpr ⟨a,fun y hy hxy => e ((b y (h hy) hxy).symm ▸ hy)⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

lemma sample_div (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (j : ℕ) :
    (X-1 : ℤ[X])^((BonsaiLeaf.tips A U).card-j) ∣ column (BonsaiLeaf.form A U) j := by
  rw [column,BonsaiLeaf.form,map_sum,finsetSum_coeff]
  refine Finset.dvd_sum ?_
  intro S hs
  rw [BonsaiLeaf.term,map_mul,map_pow,map_sub,Bivariate.swap_Y,map_one,
    Bivariate.swap_C,Polynomial.map_pow,Polynomial.map_X,show C X - (1:Table) = C (X-1) by simp,← map_pow,coeff_C_mul]
  by_cases e : (BonsaiLeaf.miss A U S).card = j
  · have := leaf_cover (A:=A) (mem_powerset.mp hs)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  simp [coeff_X_pow,e,Ne.symm e]

lemma relatively : IsCoprime (X-1 : ℤ[X]) X := by
  exact ⟨-1,1,by ring⟩

lemma order (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V) (j : ℕ) :
    (X-1 : ℤ[X])^((BonsaiLeaf.tips A U).card-j) ∣ column W j := by
  have eq := tips_eq ha hb size fac
  induction j with
  | zero =>
    have h := sample_div A U 0
    have g := sample_div B V 0
    rw [← eq] at g
    have b := dvd_sub h g
    rw [column,column,← coeff_sub,← map_sub,← fac,map_mul,map_sub,
      Bivariate.swap_Y,Bivariate.swap_X,sub_mul,coeff_sub,coeff_C_mul,coeff_X_mul_zero,sub_zero] at b
    exact relatively.pow_left.dvd_of_dvd_mul_left b
  | succ j ih =>
    have h := sample_div A U (j+1)
    have g := sample_div B V (j+1)
    rw [← eq] at g
    have b := dvd_sub h g
    rw [column,column,← coeff_sub,← map_sub,← fac,map_mul,map_sub,
      Bivariate.swap_Y,Bivariate.swap_X,sub_mul,coeff_sub,coeff_C_mul,coeff_X_mul] at b
    have d := dvd_trans (pow_dvd_pow (X-1 : ℤ[X]) (show
      (BonsaiLeaf.tips A U).card-(j+1) ≤ (BonsaiLeaf.tips A U).card-j by omega)) ih
    exact relatively.pow_left.dvd_of_dvd_mul_left ((dvd_sub_left d).mp b)

lemma width (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (h : col W r j ≠ 0) (hk : k ∈ dir W r j) (d : ℕ)
    (range : ∀ i j, col W i j ≠ 0 →
      U.card+d ≤ i+j+1+(BonsaiLeaf.tips A U).card ∧ i+j+1+d ≤ U.card) :
    k+2*d ≤ 2*j := by
  have ne : column W j ≠ 0 := by
    intro e
    rw [← read,e,coeff_zero] at h
    exact h rfl
  have lower : (X : ℤ[X])^(U.card+d-(j+1+(BonsaiLeaf.tips A U).card)) ∣ column W j := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [read]
    by_contra he
    have := (range i j he).1
    omega
  have co : IsCoprime ((X-1 : ℤ[X])^((BonsaiLeaf.tips A U).card-j))
      (X^(U.card+d-(j+1+(BonsaiLeaf.tips A U).card))) := relatively.pow
  have le := natDegree_le_of_dvd (co.mul_dvd (order ha hb size fac j) lower) ne
  have e : (X-1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℤ)
  have u : (X-1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  rw [natDegree_mul (pow_ne_zero _ e) (pow_ne_zero _ X_ne_zero),
    natDegree_pow,natDegree_pow,natDegree_X,u,mul_one,mul_one] at le
  have top : col W (column W j).natDegree j ≠ 0 := by
    rw [← read,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ne
  have hi := (range _ _ (shared h hk top)).2
  omega

lemma double (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (h : col W r j ≠ 0) (hk : k ∈ dir W r j) : k ≤ 2*j := by
  have eq := tips_eq ha hb size fac
  exact width ha hb size fac h hk 0
    (fun _ _ ne => BonsaiIdeals.band ha hb size le_rfl eq.ge fac ne)

lemma sameDir (h : col W r j ≠ 0) (hk : k ∈ dir W r j) : j ∈ dir W r k := by
  refine mem_filter.mpr ⟨active h,fun i => ?_⟩
  rw [mul_comm,← (mem_filter.mp hk).2 i,mul_comm]

lemma compare (t : tie W) (h : col W r j ≠ 0)
    (bound : ∀ a b c, col W a b ≠ 0 → c ∈ dir W a b → c ≤ 2*b)
    (pos : 0 < j) :
    (poles W).card * j < 2*(∑ k ∈ poles W, k) ∧
    (∑ k ∈ poles W, k) < (poles W).card * (2*j) := by
  have m := center t h
  have p := Finset.card_pos.mpr (show (dir W r j).Nonempty from ⟨j,belongs h⟩)
  have v : ∑ _ ∈ dir W r j, j < ∑ k ∈ dir W r j, 2*k := by
    exact sum_lt_sum (fun k hk => bound _ _ _ (shared h hk h) (sameDir h hk))
      ⟨j,belongs h,by omega⟩
  have u : ∑ k ∈ dir W r j, k < ∑ _ ∈ dir W r j, 2*j := by
    exact sum_lt_sum (fun k hk => bound _ _ _ h hk) ⟨j,belongs h,by omega⟩
  rw [sum_const,smul_eq_mul,← Finset.mul_sum] at v
  rw [sum_const,smul_eq_mul] at u
  have ap := Finset.card_pos.mpr (show (poles W).Nonempty from ⟨j,active h⟩)
  have cancel (m : ℕ) {a b : ℕ} (h : m*a < m*b) : a < b := Nat.lt_of_mul_lt_mul_left h
  constructor
  · apply cancel (dir W r j).card
    rw [mul_left_comm _ 2,← m,mul_left_comm _ (poles W).card,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left v ap
  · apply cancel (dir W r j).card
    rw [← m,mul_left_comm (dir W r j).card (poles W).card]
    exact Nat.mul_lt_mul_of_pos_left u ap


lemma wide (t : tie W) (h : col W r j ≠ 0)
    (bound : ∀ a b c, col W a b ≠ 0 → c ∈ dir W a b → c ≤ 2*b)
    (hk : k ∈ poles W) (pos : 0 < k) : k < 4*j := by
  obtain ⟨s,g⟩ := witness hk
  have d := (compare t g bound pos).1
  have w := center t h
  have ap := Finset.card_pos.mpr (show (poles W).Nonempty from ⟨j,active h⟩)
  have p := Finset.card_pos.mpr (show (dir W r j).Nonempty from ⟨j,belongs h⟩)
  have u : ∑ x ∈ dir W r j, x ≤ ∑ _ ∈ dir W r j, 2*j :=
    sum_le_sum (fun x hx => bound _ _ _ h hx)
  rw [sum_const,smul_eq_mul] at u
  have a : (∑ x ∈ poles W, x) ≤ (poles W).card * (2*j) := by
    apply Nat.le_of_mul_le_mul_left _ p
    rw [← w,mul_left_comm (dir W r j).card (poles W).card]
    exact Nat.mul_le_mul_left _ u
  have z := d.trans_le (Nat.mul_le_mul_left 2 a)
  rw [mul_left_comm 2,← mul_assoc 2,show 2*2=4 by decide] at z
  exact Nat.lt_of_mul_lt_mul_left z

lemma short (t : tie W) (h : col W r j ≠ 0)
    (bound : ∀ a b c, col W a b ≠ 0 → c ∈ dir W a b → c ≤ 2*b)
    (small : j ≤ 2) (hk : k ∈ poles W) : k ≤ 4 := by
  by_contra! bad
  obtain ⟨s,g⟩ := witness hk
  have b : ∀ x ∈ dir W s k, 3 ≤ x := fun x hx => by
    have := bound _ _ _ (shared g hx g) (sameDir g hx)
    omega
  have c : ∑ _ ∈ dir W s k, 3 < ∑ x ∈ dir W s k, x :=
    sum_lt_sum b ⟨k,belongs g,by omega⟩
  rw [sum_const,smul_eq_mul] at c
  have p := Finset.card_pos.mpr (show (dir W s k).Nonempty from ⟨k,belongs g⟩)
  have ap := Finset.card_pos.mpr (show (poles W).Nonempty from ⟨j,active h⟩)
  have e := Nat.mul_lt_mul_of_pos_left c ap
  rw [center t g,mul_left_comm (poles W).card] at e
  have lo := Nat.lt_of_mul_lt_mul_left e
  have f := near (K:=1) (b:=1) (belongs h) (by decide) (fun x hx => by
    have := bound _ _ _ h hx
    omega)
  have d := Nat.mul_le_mul_left (poles W).card f.1
  rw [center t h,mul_left_comm (poles W).card] at d
  have hi := Nat.le_of_mul_le_mul_left d
    (Finset.card_pos.mpr (show (dir W r j).Nonempty from ⟨j,belongs h⟩))
  exact lo.not_ge (hi.trans (Nat.mul_le_mul_left _ (by omega)))
lemma away (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (t : tie W) (h : col W r j ≠ 0) : 3 ≤ j := by
  by_contra! lt
  have b : ∀ a b c, col W a b ≠ 0 → c ∈ dir W a b → c ≤ 2*b :=
    fun _ _ _ x y => double ha hb size fac x y
  have close : ∀ l ∈ poles W, ∀ k ∈ poles W, l ≤ k+2 := by
    intro l hl k hk
    have lo := short t h b (by omega) hl
    obtain ⟨s,g⟩ := witness hk
    by_cases pos : 0 < l
    · have := wide t g b hl pos
      omega
    omega
  have rank := narrow t (axes size fac).2 (few _ close)
  have eq := tips_eq ha hb size fac
  have tight : ∀ i k, col W i k ≠ 0 →
      U.card+1 ≤ i+k+1+(BonsaiLeaf.tips A U).card ∧ i+k+1+1 ≤ U.card :=
    fun _ _ ne => bonsai_terminal_rank_one_band ha hb size le_rfl eq.ge fac rank ne
  have m := many _ ((axes size fac).2 r) (Polynomial.mem_support_iff.mpr h)
  obtain ⟨k,hk,ne⟩ := Finset.exists_mem_ne (show 1 < (W.coeff r).support.card from m) j
  have g : col W r k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have u : k ∈ dir W r j := mem_filter.mpr
    ⟨active g, fun i => (rank r j i k).trans (mul_comm _ _)⟩
  have v := width ha hb size fac h u 1 tight
  have w := width ha hb size fac g (sameDir h u) 1 tight
  omega

end
end BonsaiCone

open Polynomial BonsaiCentroid in
theorem bonsai_terminal_relative_width
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ))
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V)
    (t : tie W) : ∀ j ∈ poles W, ∀ k ∈ poles W, 3 ≤ j ∧ k < 4*j := by
  intro j hj k hk
  obtain ⟨r,h⟩ := witness hj
  obtain ⟨s,g⟩ := witness hk
  have pos := BonsaiCone.away ha hb size fac t g
  exact ⟨BonsaiCone.away ha hb size fac t h,
    BonsaiCone.wide t h (fun _ _ _ x y => BonsaiCone.double ha hb size fac x y) hk (by omega)⟩
