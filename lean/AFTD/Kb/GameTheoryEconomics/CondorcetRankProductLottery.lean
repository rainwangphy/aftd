import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCubeZero

/-!
# condorcet_rank_product_lottery

Topic: social_choice   Node: c1f0ec523f31

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition as in https://hexagonmath.org/pdf/2611.00898v1 and the lottery approach in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/product_lottery.md.

Given at least four candidates and a designated outsider g(S) for every four-set S, there are strictly positive weights on candidates. With mass of a four-set given by the product of its weights, for every subset A the total inclusion mass counted over the members of A is at most four times the mass of sets with designated outsider in A plus 1/10000 of total mass.
-/

open Finset
namespace SeatMeasure
noncomputable section
set_option maxHeartbeats 1300000
abbrev Vector (m : ℕ) := Fin m → ℝ
abbrev Rival (m : ℕ) := Finset (Fin m) → Fin m

def family (m : ℕ) := (univ : Finset (Fin m)).powersetCard 4

variable {m : ℕ}
def wt (w : Vector m) (S : Finset (Fin m)) : ℝ := ∏ i ∈ S, w i
def total (w : Vector m) : ℝ := ∑ S ∈ family m, wt w S
def inc (w : Vector m) (i : Fin m) := ∑ S ∈ family m, if i ∈ S then wt w S else 0
def resp (g : Rival m) (w : Vector m) (i : Fin m) :=
  ∑ S ∈ family m, if g S = i then wt w S else 0
def size (m : ℕ) : ℝ := (family m).card
def fieldR (g : Rival m) (e : ℝ) (w : Vector m) : Vector m := fun i =>
  4*resp g w i-inc w i+e*(1-m*w i)+4*size m*w i*(1-∑ j,w j)

lemma mem {S : Finset (Fin m)} : S ∈ family m ↔ S.card=4 := by simp [family]
lemma fam (hm : 4 ≤ m) : (family m).Nonempty := by
  obtain ⟨S,_,e⟩ := exists_subset_card_eq
    (show 4 ≤ (univ : Finset (Fin m)).card by simpa using hm)
  exact ⟨S,mem.mpr e⟩

lemma field_cont (g : Rival m) (e : ℝ) : Continuous (fieldR g e) := by
  apply continuous_pi
  intro i
  have r : Continuous (fun w => resp g w i) := by
    apply continuous_finsetSum
    intro S _
    by_cases u : g S=i <;> simp [u,wt] <;> fun_prop
  have a : Continuous (fun w : Vector m => inc w i) := by
    apply continuous_finsetSum
    intro S _
    by_cases u : i ∈ S <;> simp [u,wt] <;> fun_prop
  unfold fieldR
  fun_prop

lemma nn {w : Vector m} (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin m)) : 0 ≤ wt w S :=
  prod_nonneg (fun j _ => hw j)
lemma rp {w : Vector m} (hw : ∀ i, 0 ≤ w i) (g : Rival m) (i : Fin m) : 0 ≤ resp g w i := by
  exact sum_nonneg fun S _ => by split; exact nn hw S; exact le_rfl

lemma excl {g : Rival m} (outside : ∀ S ∈ family m, g S ∉ S)
    (w : Vector m) (hw : ∀ i, 0 ≤ w i) (i : Fin m) :
    resp g w i + inc w i ≤ total w := by
  unfold resp inc total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  by_cases a : g S=i
  · have u : i ∉ S := a ▸ outside S hS
    simp [a,u]
  split_ifs <;> simp_all only [not_true_eq_false,zero_add,le_refl,nn hw]

lemma face {g : Rival m} (outside : ∀ S ∈ family m, g S ∉ S)
    {w : Vector m} (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i≤1) (i : Fin m) (a : w i=1) :
    resp g w i ≤ size m * ((∑ j,w j)-1) := by
  have s : ∑ j ∈ univ.erase i, w j = (∑ j,w j)-1 := by
    linarith only [sum_erase_add _ w (mem_univ i),a]
  have p : 0 ≤ (∑ j,w j)-1 := s ▸ sum_nonneg (fun j _ => hw j)
  calc
    _ ≤ ∑ _S ∈ family m, ((∑ j,w j)-1) := by
      apply sum_le_sum
      intro S hS
      split
      next eq =>
        obtain ⟨j,hj⟩ := card_pos.mp (show 0<S.card by rw [mem.mp hS];decide)
        have ne : j≠i := by
          intro u
          exact outside S hS (by rw [eq,← u];exact hj)
        have b := single_le_sum (f:=w) (fun k _ => hw k) (mem_erase.mpr ⟨ne,mem_univ j⟩)
        rw [s] at b
        have u := prod_le_one (s:=S.erase j) (fun k _ => hw k) (fun k _ => hu k)
        unfold wt
        rw [← prod_erase_mul _ w hj]
        exact (mul_le_of_le_one_left (hw j) u).trans b
      exact p
    _ = _ := by rw [sum_const,nsmul_eq_mul,size]

lemma balance {g : Rival m} (outside : ∀ S ∈ family m, g S ∉ S) (hm : 4 ≤ m)
    (e : ℝ) (he : 0 < e) : ∃ w : Vector m, (∀ i, 0 < w i) ∧ (∑ i,w i)=1 ∧
      ∀ i, 4*resp g w i-inc w i = e*(m*w i-1) := by
  have bottom (w : Vector m) (hw : 0 ≤ w) (i : Fin m) (h : w i=0) :
      0<fieldR g e w i := by
    have z : inc w i = 0 := by
      apply sum_eq_zero
      intro S _
      split
      next hi => exact prod_eq_zero hi h
      exact rfl
    unfold fieldR
    rw [h,z]
    linarith only [rp hw g i,he]
  have top (w : Vector m) (hw : w ∈ Set.Icc (0 : Vector m) (fun _ => 1))
      (i : Fin m) (h : w i=1) : fieldR g e w i ≤ 0 := by
    have pos : 0 ≤ inc w i := by
      apply sum_nonneg
      intro S _
      split
      · exact nn hw.1 _
      exact le_rfl
    have mu : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    unfold fieldR
    rw [h]
    linarith only [pos,face outside hw.1 hw.2 i h,mul_le_mul_of_nonneg_left mu he.le]
  obtain ⟨w,hw,eq⟩ := condorcet_rank_cube_zero m _ (field_cont g e)
    (fun w hw i a => (bottom w hw.1 i a).le) top
  have p (i : Fin m) : 0 < w i := lt_of_le_of_ne (hw.1 i) (fun z =>
    (bottom w hw.1 i z.symm).ne (congrFun eq i).symm)
  have s : (∑ i, inc w i)=4*total w := by
    unfold inc total
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [← sum_filter,show univ.filter (fun i => i ∈ S)=S by ext; simp,sum_const,nsmul_eq_mul,
      mem.mp hS]
    norm_num
  have t : (∑ i, resp g w i)=total w := by
    unfold resp total
    rw [sum_comm]
    simp
  have z : (∑ i, fieldR g e w i) = 0 := by rw [eq];simp
  simp only [fieldR,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  have u : 0< (m:ℝ)*e + 4*size m*(∑ i,w i) := by
    have ms : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have ss : 0 ≤ size m := Nat.cast_nonneg _
    have wp := sum_nonneg (s:=univ) (fun i _ => (p i).le)
    positivity
  have a : ∑ i,w i=1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((m:ℝ)*e + 4*size m*(∑ i,w i))*((∑ i,w i)-1)=0 from by
      rw [s,t] at z; linarith only [z])).resolve_left u.ne'
  refine ⟨w,p,a,fun i => ?_⟩
  have q : fieldR g e w i = 0 := congrFun eq i
  unfold fieldR at q
  rw [a] at q
  linarith only [q]

lemma total_pos {w : Vector m} (p : ∀ i, 0 < w i) (hm : 4 ≤ m) : 0 < total w :=
  sum_pos (fun S _ => prod_pos fun i _ => p i) (fam hm)
lemma one_le {w : Vector m} (p : ∀ i, 0 < w i) {S : Finset (Fin m)} (a : S ∈ family m) :
    wt w S ≤ total w :=
  single_le_sum (f:=wt w) (fun _ _ => nn (fun i => (p i).le) _) a
lemma exchange {w : Vector m} (p : ∀ i, 0 < w i) {S : Finset (Fin m)} (a : S ∈ family m)
    {i j : Fin m} (hi : i ∉ S) (hj : j ∈ S) :
    wt w S * w i ≤ total w * w j := by
  have t : insert i (S.erase j) ∈ family m := by
    rw [mem,card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)),card_erase_of_mem hj,mem.mp a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_le p t) (p j).le)
  unfold wt
  rw [← prod_erase_mul _ w hj,prod_insert (fun h => hi (mem_of_mem_erase h))]
  exact le_of_eq (by ring)

lemma big {w : Vector m} {g : Rival m} (outside : ∀ S ∈ family m, g S ∉ S)
    (hm : 4 ≤ m) (p : ∀ i, 0 < w i) (s : (∑ i,w i)=1) (e : ℝ) (he : 0 < e)
    (eq : ∀ i, 4*resp g w i-inc w i=e*(m*w i-1))
    (c : ℝ) (cp : 0 < c) (cs : (m:ℝ)*size m*c=1/10) :
    c^4 ≤ total w := by
  have mp : 0 < m := by omega
  obtain ⟨i,_,mx⟩ := exists_max_image univ w (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp mp))
  have a : 1≤(m:ℝ)*w i := by
    have u := sum_le_sum mx
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s] at u
    exact u
  have b : inc w i ≤ 4*resp g w i := sub_nonneg.mp ((eq i).symm ▸
    mul_nonneg he.le (sub_nonneg.mpr a) : 0 ≤ 4*resp g w i-inc w i)
  have np := fun j => (p j).le
  have Z := total_pos p hm
  by_contra! small
  have h : total w ≤ inc w i + size m * (m*c*total w) := by
    have row (S : Finset (Fin m)) (hs : S ∈ family m) :
        wt w S ≤ (if i ∈ S then wt w S else 0)+m*c*total w := by
      by_cases hi : i ∈ S
      · rw [if_pos hi];exact le_add_of_nonneg_right (by positivity)
      rw [if_neg hi,zero_add]
      have x : ∃ j ∈ S, w j<c := by
        by_contra! q
        have z := prod_le_prod (s:=S) (fun j _ => cp.le) q
        rw [prod_const,mem.mp hs] at z
        exact small.not_ge (z.trans (one_le p hs))
      obtain ⟨j,hj,v⟩ := x
      have u := (exchange p hs hi hj).trans (mul_le_mul_of_nonneg_left v.le Z.le)
      linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) m),
        mul_le_mul_of_nonneg_left a (nn np S)]
    have f := sum_le_sum row
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at f
    exact f
  linarith only [h,b,excl outside w np i,congrArg (fun u : ℝ => u*total w) cs,Z]
end
end SeatMeasure
open SeatMeasure

theorem condorcet_rank_product_lottery (m : ℕ) (hm : 4 ≤ m)
    (g : Finset (Fin m) → Fin m) (outside : ∀ S ∈ SeatMeasure.family m, g S ∉ S) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ A : Finset (Fin m), (∑ i ∈ A, SeatMeasure.inc w i) ≤
        4*(∑ i ∈ A, SeatMeasure.resp g w i) + SeatMeasure.total w/10000 := by
  have ms : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have sz : 0 < SeatMeasure.size m :=
    Nat.cast_pos.mpr (card_pos.mpr (SeatMeasure.fam hm))
  let c := 1/(10*(m:ℝ)*SeatMeasure.size m)
  let e := c^4/(10000*m)
  have cp : 0 < c := by unfold c;positivity
  have ep : 0 < e := by unfold e;positivity
  obtain ⟨w,p,s,a⟩ := SeatMeasure.balance outside hm e ep
  have z := SeatMeasure.big outside hm p s e ep a c cp (by unfold c;field_simp)
  refine ⟨w,p,fun A => ?_⟩
  have b (i : Fin m) (_ : i ∈ A) : SeatMeasure.inc w i ≤ 4*SeatMeasure.resp g w i + e := by
    linarith only [a i,mul_nonneg ep.le (mul_nonneg ms.le (p i).le)]
  have u := sum_le_sum b
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at u
  have r : (A.card:ℝ) ≤ m := by exact_mod_cast (by simpa using card_le_univ A : A.card ≤ m)
  have t : (m:ℝ)*e=c^4/10000 := by unfold e;field_simp
  linarith only [u,t,mul_le_mul_of_nonneg_right r ep.le,z]
