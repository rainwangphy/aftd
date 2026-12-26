import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPacketFullTest

/-!
# bonsai_terminal_direction_centers

Topic: combinatorics   Node: 31c3759f7d25

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2536. Terminal quotients and pole means, experiments 70064, 79915, 79933 and 80108.

In an integer coefficient matrix with rows indexed by powers of Y and columns indexed by powers of X, suppose one class of proportional nonzero columns has mean index different from that of all nonzero columns. Then two integer linear combinations of the rows have supports with different mean indices.
-/

namespace BonsaiCentroid
open Polynomial Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
abbrev Table := Polynomial (Polynomial ℤ)

def col (W : Table) (i j : ℕ) := (W.coeff i).coeff j
def poles (W : Table) := W.support.biUnion fun i => (W.coeff i).support
def probe (W : Table) (c : ℕ → ℤ) := ∑ i ∈ W.support, C (c i) * W.coeff i
def tie (W : Table) : Prop :=
  ∀ c d : ℕ → ℤ, (probe W c).support.card * (∑ k ∈ (probe W d).support, k) =
    (probe W d).support.card * (∑ k ∈ (probe W c).support, k)
def dir (W : Table) (r j : ℕ) :=
  (poles W).filter fun k => ∀ i : ℕ, col W r j * col W i k = col W i j * col W r k

variable {W : Table} {r i j k : ℕ}
lemma member (h : col W i j ≠ 0) : i ∈ W.support := by
  rw [Polynomial.mem_support_iff]
  intro e
  simp [col,e] at h

lemma active (h : col W i j ≠ 0) : j ∈ poles W :=
  mem_biUnion.mpr ⟨i, member h, Polynomial.mem_support_iff.mpr h⟩

lemma witness (h : j ∈ poles W) : ∃ i, col W i j ≠ 0 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact ⟨i,Polynomial.mem_support_iff.mp hi⟩

lemma belongs (h : col W r j ≠ 0) : j ∈ dir W r j :=
  mem_filter.mpr ⟨active h,fun _ => mul_comm _ _⟩

lemma shared (h : col W r j ≠ 0) (hk : k ∈ dir W r j) (he : col W i j ≠ 0) :
    col W i k ≠ 0 := by
  obtain ⟨hk,s⟩ := mem_filter.mp hk
  obtain ⟨l,hl⟩ := witness hk
  have a := mul_ne_zero h hl
  rw [s l] at a
  intro e
  exact (mul_ne_zero he (right_ne_zero_of_mul a)) ((s i).symm.trans (by rw [e,mul_zero]))

lemma point (c : ℕ → ℤ) (j : ℕ) :
    (probe W c).coeff j = ∑ i ∈ W.support, c i * col W i j := by
  simp only [probe,finsetSum_coeff,coeff_C_mul,col]

lemma inside (c : ℕ → ℤ) : (probe W c).support ⊆ poles W := by
  intro j hj
  rw [Polynomial.mem_support_iff, point] at hj
  by_contra e
  exact hj (sum_eq_zero fun i _ => mul_eq_zero_of_right _
    (by by_contra a; exact e (active a)))

lemma full (W : Table) : ∃ c, (probe W c).support = poles W := by
  obtain ⟨c,h⟩ := bonsai_packet_full_test W
  exact ⟨c,Subset.antisymm (inside c) (fun j hj => by
    obtain ⟨i,hi⟩ := witness hj
    exact h i (Polynomial.mem_support_iff.mpr hi))⟩

lemma avoid (h : col W r j ≠ 0) :
    ∃ c, (probe W c).support = poles W \ dir W r j := by
  let a (i k : ℕ) : ℤ := col W r j * col W i k - col W i j * col W r k
  let f (k : ℕ) : Polynomial ℤ := ∑ i ∈ W.support, C (a i k) * X ^ i
  let S := poles W \ dir W r j
  have good (k : ℕ) (hk : k ∈ S) : f k ≠ 0 := by
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    intro bad
    apply hk'
    apply mem_filter.mpr
    refine ⟨hk,fun i => ?_⟩
    by_cases hi : i ∈ W.support
    · have e := congrArg (fun P : Polynomial ℤ => P.coeff i) bad
      change (f k).coeff i = (0 : Polynomial ℤ).coeff i at e
      simp only [f,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at e
      simpa [hi,a,sub_eq_zero] using e
    · have e := Polynomial.notMem_support_iff.mp hi
      simp [col,e]
  have hprod : (∏ k ∈ S, f k) ≠ 0 := prod_ne_zero_iff.mpr good
  obtain ⟨z,hz⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card (∏ k ∈ S, f k)
    hprod (by rw [Cardinal.mk_int]; exact Cardinal.natCast_lt_aleph0) 
  rw [Polynomial.eval_prod] at hz
  let c := fun i : ℕ => col W r j * z^i - if i = r then (probe W (fun l => z^l)).coeff j else 0
  have val (k : ℕ) : (probe W c).coeff k = (f k).eval z := by
    rw [point]
    simp only [c,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq',member h, if_true, point,f,eval_finsetSum,eval_mul,eval_C,
      eval_X_pow,a]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨c,Subset.antisymm ?_ ?_⟩
  · intro k hk
    refine mem_sdiff.mpr ⟨inside c hk,fun hd => ?_⟩
    rw [Polynomial.mem_support_iff,val] at hk
    apply hk
    have zero (i : ℕ) : a i k = 0 := sub_eq_zero.mpr ((mem_filter.mp hd).2 i)
    simp [f,zero]
  · intro k hk
    rw [Polynomial.mem_support_iff,val]
    exact prod_ne_zero_iff.mp hz k hk

lemma center (t : tie W) (h : col W r j ≠ 0) :
    (poles W).card * (∑ k ∈ dir W r j, k) =
    (dir W r j).card * (∑ k ∈ poles W, k) := by
  obtain ⟨c,hc⟩ := full W
  obtain ⟨d,hd⟩ := avoid h
  have e := t c d
  rw [hc,hd] at e
  have sub : dir W r j ⊆ poles W := filter_subset _ _
  have z := Finset.sum_sdiff sub (f:=fun k => k)
  have v := Finset.card_sdiff_add_card_eq_card sub
  have w := congrArg (fun b => (poles W).card * b) z
  have x := congrArg (fun b => b * (∑ k ∈ poles W, k)) v
  rw [mul_add,e] at w
  rw [add_mul] at x
  exact Nat.add_left_cancel (w.trans x.symm)
end
end BonsaiCentroid

open BonsaiCentroid in
theorem bonsai_terminal_direction_centers (W : Polynomial (Polynomial ℤ)) (r j : ℕ)
    (h : col W r j ≠ 0)
    (diff : (poles W).card * (∑ k ∈ dir W r j, k) ≠
    (dir W r j).card * (∑ k ∈ poles W, k)) :
    let S := fun c : ℕ → ℤ => (probe W c).support
    ∃ c d, (S c).card * (∑ k ∈ S d, k) ≠ (S d).card * (∑ k ∈ S c, k) := by
  dsimp only
  by_contra! bad
  exact diff (center bad h)
