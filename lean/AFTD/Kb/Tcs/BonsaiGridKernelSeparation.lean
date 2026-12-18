import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_grid_kernel_separation

Topic: combinatorics   Node: e9601838dac4

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Separation of rooted trees expanded by uniform paths. Experiment 66982.

For a finite set of positive integer offsets separated pairwise by more than L, real coefficients indexed by these offsets and j<L vanish if the sum of the coefficients times the product of t+1+i for i<j divided by the product of t+offset+i for i<j+2 vanishes at all positive integers t up to the number of offsets times L+1.
-/

namespace BonsaiKernel
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℝ

def prod (a : ℕ) (W : Finset ℕ) : R := ∏ i ∈ W, (X+C ((a:ℝ)+i))
def all (a L : ℕ) := prod a (range (L+1))
def coeff (a j L : ℕ) := prod 1 (range j) * prod a (Ico (j+2) (L+1))
def others (A : Finset ℕ) (a L : ℕ) := ∏ b ∈ A.erase a, all b L
def total (A : Finset ℕ) (L : ℕ) (c : ℕ → ℕ → ℝ) :=
  ∑ a ∈ A, ∑ j ∈ range L, C (c a j) * (others A a L * coeff a j L)
def row (a j t : ℕ) : ℝ :=
  (∏ i ∈ range j, ((t:ℝ)+1+i)) / (∏ i ∈ range (j+2), ((t:ℝ)+a+i))

lemma degree (a : ℕ) (W : Finset ℕ) : (prod a W).natDegree ≤ W.card := by
  unfold prod
  refine (natDegree_prod_le W (fun i => (X+C ((a:ℝ)+i)))).trans ?_
  simp only [natDegree_X_add_C]
  simp
lemma calcAt (a : ℕ) (W : Finset ℕ) (x : ℝ) :
    (prod a W).eval x = ∏ i ∈ W, (x+a+i) := by
  simp [prod,eval_prod,add_assoc]
lemma bound (A : Finset ℕ) (L : ℕ) (c : ℕ → ℕ → ℝ)
    (ha : A.Nonempty) (hl : 0 < L) :
    (total A L c).natDegree < A.card*(L+1) := by
  have t : 0 < A.card := card_pos.mpr ha
  have z : 0 < A.card*(L+1) := by positivity
  suffices (total A L c).natDegree ≤ A.card*(L+1)-1 by omega
  apply natDegree_sum_le_of_forall_le
  intro a h
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have s : (others A a L).natDegree ≤ (A.card-1)*(L+1) := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ A.erase a, (L+1) := sum_le_sum fun b _ => (degree b _).trans (card_range _).le
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem h]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le s
    (natDegree_mul_le_of_le (degree 1 (range j)) (degree a (Ico (j+2) (L+1))))).trans ?_)
  have l := mem_range.mp hj
  have z' : L+1 ≤ A.card*(L+1) := Nat.le_mul_of_pos_left _ t
  rw [card_range,Nat.card_Ico,Nat.sub_mul,one_mul]
  omega

lemma identity (a j L t : ℕ) (hj : j < L) (ht : 0 < t) :
    (coeff a j L).eval (t:ℝ) = (all a L).eval (t:ℝ) * row a j t := by
  have d : (∏ i ∈ range (j+2), ((t:ℝ)+a+i)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have s := prod_range_mul_prod_Ico (fun i : ℕ => (t:ℝ)+a+i) (show j+2 ≤ L+1 by omega)
  rw [coeff,eval_mul,calcAt,calcAt,all,calcAt,←s,row]
  simp only [Nat.cast_one]
  field_simp

lemma clear (A : Finset ℕ) (L : ℕ) (c : ℕ → ℕ → ℝ) (t : ℕ) (ht : 0<t) :
    (total A L c).eval (t:ℝ) = (∏ a ∈ A, (all a L).eval (t:ℝ)) *
      ∑ a ∈ A, ∑ j ∈ range L, c a j * row a j t := by
  rw [total,eval_finsetSum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [eval_finsetSum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul,eval_C,eval_mul,identity a j L t (mem_range.mp hj) ht,
    ←mul_prod_erase A (fun b => (all b L).eval (t:ℝ)) ha,others,eval_prod]
  ring

variable {A : Finset ℕ} {L a j : ℕ}
def pole (a j : ℕ) := -((a:ℝ)+(j+1:ℕ))
lemma vanishes {s : ℕ} {W : Finset ℕ} (h : j+1 ∈ W) :
    (prod s W).eval (pole s j)=0 := by
  rw [calcAt]
  exact prod_eq_zero h (by unfold pole; ring)
lemma distant (gap : ∀ a ∈ A, ∀ b ∈ A, a < b → a+L < b)
    (ha : a ∈ A) (hj : j < L) :
    (others A a L).eval (pole a j) ≠ 0 := by
  rw [others,eval_prod]
  refine prod_ne_zero_iff.mpr fun s hs => ?_
  obtain ⟨ne,h⟩ := mem_erase.mp hs
  rw [all,calcAt]
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  have il := mem_range.mp hi
  have z : a+(j+1) ≠ s+i := by
    rcases lt_or_gt_of_ne ne with l|l
    · have := gap s h a ha l; omega
    have := gap a ha s h l; omega
  intro e
  apply z
  have u : (a:ℝ) + (j+1:ℕ) = (s:ℝ)+i := by unfold pole at e; linarith
  exact_mod_cast u
lemma live (ha : 0<a) (_hj : j<L) :
    (coeff a j L).eval (pole a j) ≠ 0 := by
  rw [coeff,eval_mul,calcAt,calcAt]
  apply mul_ne_zero
  · refine prod_ne_zero_iff.mpr fun i hi => ?_
    have t : (i:ℝ)<j := by exact_mod_cast mem_range.mp hi
    have r : (0:ℝ)<a := by exact_mod_cast ha
    unfold pole; push_cast; linarith
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  have t : (j:ℝ)+2 ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
  unfold pole; push_cast; linarith


lemma extract (pos : ∀ a ∈ A, 0<a) (gap : ∀ a ∈ A, ∀ b ∈ A, a<b → a+L<b)
    (c : ℕ → ℕ → ℝ)
    (tests : ∀ t : ℕ, 0<t → t ≤ A.card*(L+1) →
      ∑ a ∈ A, ∑ j ∈ range L, c a j * row a j t = 0) :
    ∀ a ∈ A, ∀ j < L, c a j=0 := by
  intro a ha b hb
  have z : total A L c = 0 := by
    let f := fun i : Fin (A.card*(L+1)) => ((i.val+1:ℕ):ℝ)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=f)
    · intro i j e
      apply Fin.ext
      exact Nat.add_right_cancel (show i.val+1=j.val+1 by unfold f at e; exact_mod_cast e)
    · intro i
      unfold f
      rw [clear A L c (i.val+1) (by omega),tests (i.val+1) (by omega) i.isLt,mul_zero]
    rw [Fintype.card_fin]
    exact bound _ _ _ ⟨a,ha⟩ (by omega)
  by_contra ne
  let T := (range L).filter (fun j => c a j ≠ 0)
  obtain ⟨j,hj,maximal⟩ := Finset.exists_max_image T id
    ⟨b,mem_filter.mpr ⟨mem_range.mpr hb,ne⟩⟩
  have lj := mem_range.mp (mem_filter.mp hj).1
  have test : (total A L c).eval (pole a j) = 0 := by rw [z,eval_zero]
  rw [total,eval_finsetSum,sum_eq_single_of_mem a ha] at test
  · rw [eval_finsetSum,sum_eq_single_of_mem j (mem_range.mpr lj)] at test
    · rw [eval_mul,eval_C,eval_mul] at test
      exact mul_ne_zero (mem_filter.mp hj).2 (mul_ne_zero (distant gap ha lj)
        (live (pos _ ha) lj)) test
    intro i hi ij
    by_cases u : c a i = 0
    · simp [u]
    have t : i ≤ j := maximal i (mem_filter.mpr ⟨hi,u⟩)
    rw [eval_mul,eval_mul,coeff,eval_mul,vanishes (show j+1 ∈ Ico (i+2) (L+1) from
      mem_Ico.mpr ⟨by omega,by omega⟩),mul_zero,mul_zero,mul_zero]
  intro s _ ns
  have a' := mem_erase.mpr ⟨Ne.symm ns,ha⟩
  rw [eval_finsetSum]
  apply sum_eq_zero
  intro i _
  have h : (others A s L).eval (pole a j)=0 := by
    rw [others,eval_prod]
    exact prod_eq_zero a' (vanishes (mem_range.mpr (show j+1<L+1 by omega)))
  rw [eval_mul,eval_mul,h,zero_mul,mul_zero]

end
end BonsaiKernel

theorem bonsai_grid_kernel_separation (A : Finset ℕ) (L : ℕ)
    (pos : ∀ a ∈ A, 0<a) (gap : ∀ a ∈ A, ∀ b ∈ A, a<b → a+L<b)
    (c : ℕ → ℕ → ℝ)
    (tests : ∀ t : ℕ, 0<t → t ≤ A.card*(L+1) →
      ∑ a ∈ A, ∑ j ∈ Finset.range L, c a j *
        ((∏ i ∈ Finset.range j, ((t:ℝ)+1+i)) / (∏ i ∈ Finset.range (j+2), ((t:ℝ)+a+i))) = 0) :
    ∀ a ∈ A, ∀ j < L, c a j=0 := by
  exact BonsaiKernel.extract pos gap c tests
