import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_delay_finite_block

Topic: combinatorics   Node: 423f10b007f6

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Uniform finite block reduction for bonsai_leaf_bounded_delay. See experiment 67441.

Let L,S,B,G be natural numbers, w=L+S+G+1 and D=(S+1)w. There is a threshold M so that for every natural m>M and finite sets I,H of natural numbers of cardinality at most S, the following holds. Let the integer array c have absolute values at most B. In row r at h sum c(i,h) times (r-i+1)...(r-i+L) over i in I up to r. If for all r from 0 through D the sum of these rows over h in H weighted by 1/(m+h-r) vanishes, then there is a positive b with b+w at most D+1 and no index from I in [b,b+w). For each h in H the same product sum on all i in I below b vanishes identically for all natural r, without restricting i to be at most r.
-/

namespace BonsaiDelay
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2400000

lemma gap (S w : ℕ) (hw : 0 < w) (I : Finset ℕ) (hI : I.card ≤ S) :
    ∃ b : ℕ, 0 < b ∧ b + w ≤ (S+1)*w+1 ∧ ∀ i ∈ I, i < b ∨ b+w ≤ i := by
  have hc : (I.image fun i => (i-1)/w).card < (range (S+1)).card :=
    (card_image_le.trans hI).trans_lt (by simp)
  obtain ⟨j,hj,h⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨j*w+1, by omega, ?_, ?_⟩
  · have t := Nat.mul_le_mul_right w (show j+1 ≤ S+1 from mem_range.mp hj)
    rw [Nat.succ_mul j] at t
    omega
  intro i hi
  by_contra! bad
  apply h
  refine mem_image.mpr ⟨i,hi,?_⟩
  have lo : j ≤ (i-1)/w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have up : (i-1)/w < j+1 := (Nat.div_lt_iff_lt_mul hw).mpr (by
    rw [Nat.succ_mul]; omega)
  omega

lemma rootBound {α : Type} [Fintype α] (f : α → ℚ[X]) :
    ∃ M : ℕ, ∀ a : α, ∀ z : ℕ, M < z → (f a).eval (z:ℚ) = 0 → f a = 0 := by
  classical
  have each (a : α) : ∃ M : ℕ, ∀ z : ℕ, M < z → (f a).eval (z:ℚ) = 0 → f a = 0 := by
    by_cases h : f a = 0
    · exact ⟨0,fun _ _ _ => h⟩
    obtain ⟨R,hR⟩ := (finite_setOfPred_isRoot h).bddAbove
    obtain ⟨M,hM⟩ := exists_nat_gt R
    refine ⟨M,fun z hz he => False.elim ?_⟩
    have he' : IsRoot (f a) (z:ℚ) := he
    exact (hM.trans (show (M:ℚ) < z by exact_mod_cast hz)).not_ge (hR he')
  choose bound ok using each
  exact ⟨univ.sup bound,fun a z hz => ok a z ((le_sup (mem_univ a)).trans_lt hz)⟩

def den (m h : ℕ) : ℚ[X] := C ((m:ℚ)+h) - X

lemma separation (L m b w : ℕ) (H : Finset ℕ) (P : ℕ → ℚ[X])
    (hw : L+H.card < w) (hm : b + w ≤ m)
    (degree : ∀ h ∈ H, (P h).natDegree ≤ L)
    (test : ∀ r : ℕ, b ≤ r → r < b+w →
      ∑ h ∈ H, (P h).eval (r:ℚ) / ((m:ℚ)+h-r) = 0) :
    ∀ h ∈ H, (P h).eval ((m:ℚ)+h) = 0 := by
  let Q := ∑ h ∈ H, P h * ∏ l ∈ H.erase h, den m l
  have z : Q = 0 := by
    let f := fun i : Fin w => ((b+i.val:ℕ):ℚ)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=f)
    · intro i j e
      apply Fin.ext
      exact Nat.add_left_cancel (show b+i.val=b+j.val by unfold f at e; exact_mod_cast e)
    · intro i
      let r := b+i.val
      have hi := i.isLt
      have tr := test r (by unfold r; omega) (by unfold r; omega)
      change Q.eval (r:ℚ) = 0
      rw [← mul_zero (∏ h ∈ H, ((m:ℚ)+h-r)), ← tr]
      unfold Q
      rw [eval_finsetSum,mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [eval_mul,eval_prod,← mul_prod_erase H (fun h => (m:ℚ)+h-r) hh]
      have pos : (r:ℚ) < m := by exact_mod_cast (show r < m by unfold r; omega)
      have ne : (m:ℚ)+h-r ≠ 0 := by
        have : (0:ℚ) ≤ h := by positivity
        linarith
      simp only [den,eval_sub,eval_C,eval_X]
      field_simp
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt ?_ hw
    unfold Q
    apply natDegree_sum_le_of_forall_le
    intro h hh
    apply natDegree_mul_le_of_le (degree h hh)
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ H.erase h, (1:ℕ) := sum_le_sum fun l _ =>
        (natDegree_sub_le _ _).trans (by simp only [natDegree_C,natDegree_X]; decide)
      _ ≤ H.card := by simpa using card_le_card (erase_subset h H)
  intro h hh
  have e : Q.eval ((m:ℚ)+h) = 0 := by rw [z,eval_zero]
  unfold Q at e
  rw [eval_finsetSum,sum_eq_single_of_mem h hh] at e
  · rw [eval_mul,eval_prod] at e
    refine (mul_eq_zero.mp e).resolve_right (prod_ne_zero_iff.mpr ?_)
    intro l hl
    have ne := (mem_erase.mp hl).1
    simp [den,sub_eq_zero,ne]
  intro l _ ne
  rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,hh⟩),mul_zero]
  simp [den]

def factor (L i : ℕ) : ℚ[X] := ∏ j ∈ range L, (X + C ((j:ℚ)+1-i))

lemma factor_eval (L i r : ℕ) :
    (factor L i).eval (r:ℚ) = ∏ j ∈ range L, ((r:ℚ)-i+j+1) := by
  rw [factor,eval_prod]
  apply prod_congr rfl
  intro j _
  rw [eval_add,eval_X,eval_C]
  ring

lemma uniform (L D B : ℕ) :
    ∃ M : ℕ, ∀ J : Finset ℕ, J ⊆ range (D+1) → ∀ c : ℕ → ℤ,
      (∀ i, |c i| ≤ (B:ℤ)) → ∀ z : ℕ, M < z →
      (∑ i ∈ J, C (c i:ℚ) * factor L i).eval (z:ℚ) = 0 →
        (∑ i ∈ J, C (c i:ℚ) * factor L i) = 0 := by
  classical
  let A := (range (D+1)).powerset
  let f (y : ↥A × (Fin (D+1) → Set.Icc (-(B:ℤ)) (B:ℤ))) : ℚ[X] :=
    ∑ i ∈ y.1.val, C (if hi : i < D+1 then ((y.2 ⟨i,hi⟩).val:ℚ) else 0) * factor L i
  obtain ⟨M,hM⟩ := rootBound f
  refine ⟨M,?_⟩
  intro J hJ c hc z hz
  let y : ↥A × (Fin (D+1) → Set.Icc (-(B:ℤ)) (B:ℤ)) :=
    (⟨J,mem_powerset.mpr hJ⟩,fun i => ⟨c i.val,abs_le.mp (hc _)⟩)
  have e : f y = ∑ i ∈ J, C (c i:ℚ) * factor L i := by
    unfold f
    apply sum_congr rfl
    intro i hi
    have h : i < D+1 := mem_range.mp (hJ hi)
    simp [y,h]
  exact e ▸ hM y z hz
end
end BonsaiDelay

open Finset in
theorem bonsai_delay_finite_block (L S B G : ℕ) :
    let w := L + S + G + 1
    let D := (S+1)*w
    ∃ M : ℕ, ∀ m : ℕ, M < m →
      ∀ I H : Finset ℕ, I.card ≤ S → H.card ≤ S →
      ∀ c : ℕ → ℕ → ℤ, (∀ i h, |c i h| ≤ (B:ℤ)) →
      (∀ r ≤ D, ∑ h ∈ H, (∑ i ∈ I.filter (· ≤ r),
        (c i h:ℚ) * ∏ j ∈ range L, ((r:ℚ)-i+j+1)) / ((m:ℚ)+h-r) = 0) →
      ∃ b : ℕ, 0 < b ∧ b+w ≤ D+1 ∧ (∀ i ∈ I, i < b ∨ b+w ≤ i) ∧
        ∀ h ∈ H, ∀ r : ℕ, (∑ i ∈ I.filter (· < b),
          (c i h:ℚ) * ∏ j ∈ range L, ((r:ℚ)-i+j+1)) = 0 := by
  classical
  intro w D
  obtain ⟨M,ok⟩ := BonsaiDelay.uniform L D B
  refine ⟨D+M,?_⟩
  intro m hm I H hI hH c hc eq
  obtain ⟨b,hb,bd,gap⟩ := BonsaiDelay.gap S w (by unfold w; omega) I hI
  change b+w ≤ D+1 at bd
  refine ⟨b,hb,bd,gap,?_⟩
  let J := I.filter (· < b)
  have hJ : J ⊆ range (D+1) := by
    intro i hi
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  let P := fun h => ∑ i ∈ J, Polynomial.C (c i h:ℚ) * BonsaiDelay.factor L i
  have pe (h r : ℕ) : (P h).eval (r:ℚ) =
      ∑ i ∈ J, (c i h:ℚ) * ∏ j ∈ range L, ((r:ℚ)-i+j+1) := by
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      BonsaiDelay.factor_eval]
  have deg (h : ℕ) (_ : h ∈ H) : (P h).natDegree ≤ L := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    unfold BonsaiDelay.factor
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_add_C]
    simp
  have z := BonsaiDelay.separation L m b w H P (by unfold w; omega) (by omega) deg
  have tests (r : ℕ) (lo : b ≤ r) (hi : r < b+w) :
      ∑ h ∈ H, (P h).eval (r:ℚ) / ((m:ℚ)+h-r) = 0 := by
    have e : I.filter (· ≤ r) = J := by
      ext i
      simp only [J,mem_filter]
      constructor
      · rintro ⟨iI,ir⟩
        have := gap i iI
        exact ⟨iI,by omega⟩
      exact fun t => ⟨t.1,lt_of_lt_of_le t.2 lo |>.le⟩
    simpa only [pe,e] using eq r (by omega)
  intro h hh r
  have atPole := z tests h hh
  have ph : P h = 0 := by
    apply ok J hJ (fun i => c i h) (fun i => hc i h) (m+h) (by omega)
    rw [Nat.cast_add]
    exact atPole
  change (∑ i ∈ J, (c i h:ℚ) * ∏ j ∈ range L, ((r:ℚ)-i+j+1)) = 0
  rw [←pe,ph,Polynomial.eval_zero]
