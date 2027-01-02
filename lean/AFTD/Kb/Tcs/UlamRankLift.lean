import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_rank_lift

Topic: combinatorics   Node: d0b0872d433b

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Mean rank test in the campaign for ulam_three_anticode.

Given any permutation family on n labels with every two orders sharing t labels in order, t≤n, there is such a family on n+1 labels of (n+1) times the size. Each old label x, now numbered x+1, has one-based rank sum multiplied by n+2. The sum of ranks of the new label 0 is the old family size times (n+1)(n+2)/2.
-/

open Finset UBound
namespace URankLift

variable {n : ℕ}

-- Insert label 0 in slot j, relabeling x by x.succ.
private def ins (z : Word n × Fin (n+1)) : Word (n+1) :=
  ((finSuccEquiv' z.2).trans (Equiv.optionCongr z.1)).trans (finSuccEquiv n).symm

private lemma fresh (w : Word n) (j : Fin (n+1)) : (ins (w,j)).symm 0 = j := by
  simp [ins]
  rfl

private lemma old (w : Word n) (j : Fin (n+1)) (x : Fin n) :
    (ins (w,j)).symm x.succ = j.succAbove (w.symm x) := by
  simp [ins]
  rfl

private lemma distinct : Function.Injective (ins (n:=n)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have e : i = j := by
    rw [← fresh a i, eq, fresh]
  subst j
  have e : a.symm = b.symm := by
    apply Equiv.ext
    intro x
    apply (Fin.strictMono_succAbove i).injective
    rw [← old, ← old, eq]
  have ab : a = b := by simpa using congrArg Equiv.symm e
  rw [ab]

private lemma subsequence (a b : Word n) (i j : Fin (n+1)) :
    ulam_lcs n a b ≤ ulam_lcs (n+1) (ins (a,i)) (ins (b,j)) := by
  unfold ulam_lcs
  refine Finset.sup_le fun S hS => ?_
  have h := (mem_filter.mp hS).2
  have sz : (S.image Fin.succ).card = S.card := card_image_of_injective _ (Fin.succ_injective n)
  rw [← sz]
  refine Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,?_⟩)
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  simpa only [old, Fin.succAbove_lt_succAbove_iff] using h u hu v hv

private lemma old_sum (w : Word n) (x : Fin n) :
    (∑ j : Fin (n+1), (pos (ins (w,j)) x.succ + 1)) = (n+2) * (pos w x + 1) := by
  have point (j : Fin (n+1)) :
      pos (ins (w,j)) x.succ + 1 = (pos w x + 1) +
        if j ≤ (w.symm x).castSucc then 1 else 0 := by
    unfold pos
    rw [old]
    by_cases h : j ≤ (w.symm x).castSucc
    · rw [Fin.succAbove_of_le_castSucc _ _ h, if_pos h, Fin.val_succ]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h), if_neg h,
        Fin.val_castSucc, add_zero]
  have s : univ.filter (fun j => j ≤ (w.symm x).castSucc) = Iic (w.symm x).castSucc := by
    ext j
    simp
  simp_rw [point]
  rw [sum_add_distrib, sum_boole, s, Fin.card_Iic, sum_const, card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul]
  simp only [Nat.cast_id, Fin.val_castSucc, pos]
  ring

private lemma fresh_sum (w : Word n) :
    2 * (∑ j : Fin (n+1), (pos (ins (w,j)) 0 + 1)) = (n+1) * (n+2) := by
  simp only [pos, fresh]
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => i),
    sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_add,
    mul_comm 2 (∑ i ∈ range (n+1), i), sum_range_id_mul_two, Nat.add_sub_cancel]
  ring

end URankLift

open URankLift

theorem ulam_rank_lift {n t : ℕ} (F : Fam n) (ht : t ≤ n) (ha : Anti F (n-t)) :
    ∃ P : Fam (n+1), Anti P (n+1-t) ∧ P.card = F.card * (n+1) ∧
      (∀ x : Fin n, (∑ w ∈ P, (pos w x.succ + 1)) = (n+2) * ∑ w ∈ F, (pos w x + 1)) ∧
      2 * (∑ w ∈ P, (pos w 0 + 1)) = F.card * (n+1) * (n+2) := by
  classical
  refine ⟨(F ×ˢ univ).image ins, ?_, ?_, ?_, ?_⟩
  · intro a ha' b hb'
    obtain ⟨⟨w,i⟩,hw,rfl⟩ := mem_image.mp ha'
    obtain ⟨⟨v,j⟩,hv,rfl⟩ := mem_image.mp hb'
    have h := ha w (mem_product.mp hw).1 v (mem_product.mp hv).1
    exact le_trans (by omega : n+1-(n+1-t) ≤ ulam_lcs n w v) (subsequence w v i j)
  · rw [card_image_of_injective _ distinct, card_product, card_univ, Fintype.card_fin]
  · intro x
    rw [sum_image distinct.injOn, sum_product, mul_sum]
    exact sum_congr rfl fun w _ => old_sum w x
  · rw [sum_image distinct.injOn, sum_product, mul_sum]
    calc
      _ = ∑ _w ∈ F, (n+1) * (n+2) := sum_congr rfl fun w _ => fresh_sum w
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_assoc]
