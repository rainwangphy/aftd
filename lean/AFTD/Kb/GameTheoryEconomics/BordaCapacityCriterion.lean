import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaMonotoneRankSubsetBound
import AFTD.Kb.GameTheoryEconomics.BordaRankSumsOfMajorization

/-!
# borda_capacity_criterion

Topic: social_choice   Node: 2b302d4ad7ad

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1. For the general feasibility problem see arXiv:1909.04650 §5.3, arXiv:1909.02155 Theorem 1.7 and Problem 8.4, https://arxiv.org/pdf/1909.02155#page=3. Only the consecutive weights 0 to n−1 are used here. There can be unused capacity.

For k at least three and any vector of n natural capacities C there exist k permutations of ranks zero through n minus one whose sum at every i is at most C(i) if and only if for every subset A twice the sum of its capacities is at least k times the size of A times one less than that size.
-/

namespace BordaCap
open Finset

private def floorSum (k m : ℕ) := k * ∑ i ∈ range m, i
private lemma floorNext (k m : ℕ) :
    floorSum k (m+1) = floorSum k m + k*m := by simp [floorSum,sum_range_succ,mul_add]
private lemma castFloor (k m s : ℕ) :
    floorSum k m ≤ s ↔ k * m * (m-1) ≤ 2*s := by
  unfold floorSum
  rw [mul_assoc,← sum_range_id_mul_two,← mul_assoc]
  omega

private lemma trimRankCaps {n k : ℕ} (hk : 0 < k) (C : Fin n → ℕ)
    (h : ∀ A : Finset (Fin n), floorSum k A.card ≤ ∑ i ∈ A, C i) :
    ∃ s : Fin n → ℕ, (∀ i, s i ≤ C i) ∧ (∑ i, s i) = floorSum k n ∧
      ∀ A : Finset (Fin n), floorSum k A.card ≤ ∑ i ∈ A, s i := by
  classical
  have hi : floorSum k n ≤ ∑ i, C i := by simpa using h univ
  rcases hi.eq_or_lt with e|lt
  · exact ⟨C,fun _ => le_rfl,e.symm,h⟩
  have pos : 0 < ∑ i, C i := lt_of_le_of_lt (Nat.zero_le _) lt
  have non : (univ : Finset (Fin n)).Nonempty :=
    by by_contra! empty; simp [empty] at pos
  obtain ⟨x,_,mx⟩ := exists_max_image univ C non
  have strict (A : Finset (Fin n)) (xin : x ∈ A) :
      floorSum k A.card < ∑ i ∈ A, C i := by
    by_cases eu : A = univ
    · subst A; simpa using lt
    obtain ⟨y,_,hy⟩ := exists_of_ssubset (ssubset_univ_iff.mpr eu)
    have big := h (insert y A)
    rw [card_insert_of_notMem hy,sum_insert hy,floorNext] at big
    have small := h (A.erase x)
    have sz : A.card = (A.erase x).card + 1 := by
      rw [card_erase_add_one xin]
    have gap : k*(A.erase x).card < k*A.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) hk
    have pre := sum_erase_add _ C xin
    have mon := mx y (mem_univ y)
    have step : floorSum k A.card = floorSum k (A.erase x).card + k * (A.erase x).card := by
      rw [← floorNext,← sz]
    omega
  have xp : 0 < C x := by
    have t := strict {x} (mem_singleton_self _)
    simpa [floorSum] using t
  let B (i) := if i = x then C i - 1 else C i
  have eq (A : Finset (Fin n)) :
      (∑ i ∈ A, B i) + (if x ∈ A then 1 else 0) = ∑ i ∈ A, C i := by
    have add (i) : B i + (if i = x then 1 else 0) = C i := by
      by_cases e : i = x
      · subst i; simp [B]; omega
      · simp [B,e]
    simpa only [sum_add_distrib,sum_ite_eq'] using sum_congr (s₁:=A) rfl (fun i _ => add i)
  have hb (A : Finset (Fin n)) : floorSum k A.card ≤ ∑ i ∈ A, B i := by
    have a := eq A
    by_cases e : x ∈ A
    · have := strict A e
      rw [if_pos e] at a; omega
    · have := h A
      rw [if_neg e] at a; omega
  obtain ⟨s,sb,hs,hA⟩ := trimRankCaps hk B hb
  exact ⟨s,fun i => (sb i).trans (by unfold B; split <;> omega),hs,hA⟩
termination_by ∑ i, C i
decreasing_by
  have := eq univ
  rw [if_pos (mem_univ _)] at this
  exact Nat.lt_of_succ_le this.le

end BordaCap
open BordaCap Finset

theorem borda_capacity_criterion (n k : ℕ) (hk : 3 ≤ k) (C : Fin n → ℕ) :
    (∃ P : Fin k → Equiv.Perm (Fin n), ∀ i, (∑ v, (P v i).val) ≤ C i) ↔
      ∀ A : Finset (Fin n), k * A.card * (A.card-1) ≤ 2 * (∑ i ∈ A, C i) := by
  constructor
  · rintro ⟨P,hP⟩ A
    rw [← castFloor]
    have b (v : Fin k) : (∑ j ∈ range A.card, j) ≤ ∑ i ∈ A, (P v i).val :=
      borda_monotone_rank_subset_bound n A _ (fun _ _ _ _ h => (P v).injective (Fin.ext h))
        id monotone_id
    have e := sum_le_sum (s:=univ) (fun v _ => b v)
    rw [sum_comm (s:=univ) (t:=A)] at e
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
    exact e.trans (sum_le_sum fun i _ => hP i)
  · intro lower
    obtain ⟨s,sub,total,hs⟩ := trimRankCaps (k:=k) (by omega) C (fun A => (castFloor _ _ _).mpr (lower A))
    unfold floorSum at total
    rw [← Fin.sum_univ_eq_sum_range (fun i => i)] at total
    obtain ⟨P,eq⟩ := borda_rank_sums_of_majorization n k hk s total
      (fun A => (castFloor _ _ _).mp (hs A))
    exact ⟨P,fun i => (eq i).le.trans (sub i)⟩
