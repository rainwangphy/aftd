import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_hook_row_puncture_window

Topic: combinatorics   Node: 24bc2723ff9c

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69852, 69885 and 69886.

For any two relations on Fin n with identical raw hook rows at all orders from m through n, and any k in that interval, both the number of descendant sets of size k and the number of ordered pairs of vertices whose first descendant set minus the second has size k agree.
-/

namespace BonsaiPuncture
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
variable {n k m : ℕ} {A B : Fin n → Fin n → Prop}

local notation "D" => bonsai_descendants

def puncture (A : Fin n → Fin n → Prop) (p : Fin n × Fin n) :=
  D A p.1 \ D A p.2

lemma count (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    (univ.filter (fun x => ∀ y ∈ U, A x y)).card *
      (univ.filter (fun x => ∀ y ∈ U, ¬ A x y)).card =
    ∑ p : Fin n × Fin n, if U ⊆ puncture A p then 1 else 0 := by
  rw [←card_product,←sum_filter,sum_const_nat (m:=1) (by simp),Nat.mul_one]
  congr 1
  ext ⟨x,y⟩
  simp only [mem_product,mem_filter,mem_univ,true_and,puncture,Finset.subset_iff,
    mem_sdiff,bonsai_descendants_mem]
  exact ⟨fun ⟨a,b⟩ z hz => ⟨a z hz,b z hz⟩,
    fun h => ⟨fun z hz => (h hz).1,fun z hz => (h hz).2⟩⟩

lemma derivativeCount (A : Fin n → Fin n → Prop) (k : ℕ) :
    (derivative (bonsai_hook_row A k)).eval 1 =
      ((∑ p : Fin n × Fin n, (puncture A p).card.choose k : ℕ):ℤ) := by
  have h (p : Fin n × Fin n) :
      (puncture A p).card.choose k =
      ∑ U ∈ univ.powersetCard k, if U ⊆ puncture A p then 1 else 0 := by
    have e : (univ.powersetCard k).filter (fun U => U ⊆ puncture A p) =
        (puncture A p).powersetCard k := by
      ext
      simp [and_comm]
    rw [←sum_filter,e]
    simp [card_powersetCard]
  simp_rw [h]
  rw [sum_comm,bonsai_hook_row,map_sum,eval_finsetSum,Nat.cast_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [←count A U,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow,
    eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,Nat.cast_mul]
  congr 3 <;> ext <;> simp

lemma group {ι : Type} [Fintype ι] (f : ι → ℕ) (n k : ℕ) (hf : ∀ i, f i ≤ n) :
    ∑ i, (f i).choose k =
    ∑ j ∈ range (n+1), (univ.filter (fun i => f i=j)).card * j.choose k := by
  rw [←sum_fiberwise_of_maps_to (g:=f)
    (fun i (_ : i ∈ (univ : Finset ι)) => mem_range.mpr (Nat.lt_succ_of_le (hf i)))]
  refine sum_congr rfl fun j _ => ?_
  rw [←smul_eq_mul,←sum_const]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma triangle {ι : Type} [Fintype ι] (f g : ι → ℕ)
    (hf : ∀ i, f i ≤ n) (hg : ∀ i, g i ≤ n)
    (eq : ∀ k, m ≤ k → k ≤ n → ∑ i, (f i).choose k = ∑ i, (g i).choose k) :
    ∀ k, m ≤ k → k ≤ n →
      (univ.filter (fun i => f i=k)).card = (univ.filter (fun i => g i=k)).card := by
  suffices h : ∀ d k, n-k=d → m ≤ k → k ≤ n →
      (univ.filter (fun i => f i=k)).card = (univ.filter (fun i => g i=k)).card from
    fun k a b => h _ k rfl a b
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k e a b
    have u := eq k a b
    rw [group f n k hf,group g n k hg] at u
    have q := mem_range.mpr (Nat.lt_succ_of_le b)
    rw [←add_sum_erase _ _ q,←add_sum_erase (range (n+1))
      (fun j => (univ.filter (fun i => g i=j)).card * j.choose k) q,
      Nat.choose_self,mul_one,mul_one] at u
    have v : ∑ j ∈ (range (n+1)).erase k,
        (univ.filter (fun i => g i=j)).card * j.choose k =
        ∑ j ∈ (range (n+1)).erase k,
        (univ.filter (fun i => f i=j)).card * j.choose k := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨ne,t⟩ := mem_erase.mp hj
      have := mem_range.mp t
      rcases lt_or_gt_of_ne ne with lt|lt
      · simp [Nat.choose_eq_zero_of_lt lt]
      rw [ih (n-j) (by omega) j rfl (by omega) (by omega)]
    rw [v] at u
    exact Nat.add_right_cancel u

lemma valueCount (A : Fin n → Fin n → Prop) (k : ℕ) :
    (bonsai_hook_row A k).eval 1 =
      ((∑ x : Fin n, (D A x).card.choose k : ℕ):ℤ) := by
  have h (x : Fin n) :
      (D A x).card.choose k =
      ∑ U ∈ univ.powersetCard k, if ∀ y ∈ U, A x y then 1 else 0 := by
    have e : (univ.powersetCard k).filter (fun U => ∀ y ∈ U, A x y) =
        (D A x).powersetCard k := by
      ext
      simp [Finset.subset_iff,bonsai_descendants_mem,and_comm]
    rw [←sum_filter,e]
    simp [card_powersetCard]
  simp_rw [h]
  rw [sum_comm,bonsai_hook_row,eval_finsetSum,Nat.cast_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [←sum_filter]
  simp
  congr 1
  ext
  simp

end
end BonsaiPuncture

theorem bonsai_hook_row_puncture_window {n m : ℕ} {A B : Fin n → Fin n → Prop}
    (he : ∀ k, m ≤ k → k ≤ n → bonsai_hook_row A k = bonsai_hook_row B k) :
    ∀ k, m ≤ k → k ≤ n → bonsai_fringe_count A k = bonsai_fringe_count B k ∧
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        ((bonsai_descendants A p.1) \ (bonsai_descendants A p.2)).card = k)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        ((bonsai_descendants B p.1) \ (bonsai_descendants B p.2)).card = k)).card := by
  have size (S : Finset (Fin n)) : S.card ≤ n := by simpa using Finset.card_le_univ S
  intro k a b
  constructor
  · apply BonsaiPuncture.triangle (fun x => (bonsai_descendants A x).card)
      (fun x => (bonsai_descendants B x).card) (fun _ => size _) (fun _ => size _) _ k a b
    intro i u v
    have t := congrArg (Polynomial.eval (1:ℤ)) (he i u v)
    rw [BonsaiPuncture.valueCount,BonsaiPuncture.valueCount] at t
    exact_mod_cast t
  · apply BonsaiPuncture.triangle (fun x => (BonsaiPuncture.puncture A x).card)
      (fun x => (BonsaiPuncture.puncture B x).card) (fun _ => size _) (fun _ => size _) _ k a b
    intro i u v
    have t := congrArg (fun f : Polynomial ℤ => (Polynomial.derivative f).eval 1) (he i u v)
    rw [BonsaiPuncture.derivativeCount,BonsaiPuncture.derivativeCount] at t
    exact_mod_cast t
