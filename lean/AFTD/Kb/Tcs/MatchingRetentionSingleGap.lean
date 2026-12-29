import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionGapRestriction
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matching_retention_single_gap

Topic: combinatorics   Node: c779a8d0faba

Provenance: helper lemma. IN-3377, OP-4566. Testing the proposed partition budget toward arXiv:1801.05471 Conjecture 3. Experiments 91350 and 91363.

For a rank-two system with two disjoint winning parts satisfying the proposed budget, twice the number of top sets plus the reflected occurrence gap of either part against the full winning family is at most half the cube.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace Retain.Pure

open Finset
variable {V ι : Type} [DecidableEq V] [DecidableEq ι] [Fintype ι]
  {H : Finset (Finset V)} {W : Finset V} {B : ι → Finset V}

lemma outside_pair_with_gap (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) (hp : ¬ Pack H W (Fintype.card ι + 1))
    (i : ι) (F : Finset (Finset V)) (hF : good H B W univ ⊆ F)
    (hsub : F ⊆ good H B W (univ.erase i))
    (ht : ∀ X ∈ F, Pack H X (Fintype.card ι)) :
    (((F \ good H B W univ).card +
        (avoidsOne H B W i \ good H B W univ).card : ℕ) : ℤ) +
      Gaps.gap W (Gaps.joint
        (fun X => ∀ j ∈ univ.erase i, Pack H (X ∩ B j) 1)
        (fun X => Pack H X 1)) ≤
      ((blank H B W univ i).card : ℤ) := by
  let R := Gaps.joint (fun X => ∀ j ∈ univ.erase i, Pack H (X ∩ B j) 1)
    (fun X => Pack H X 1)
  have ep : Gaps.packed W R = avoidsOne H B W i := by
    ext X
    simp only [Gaps.packed, mem_filter, Gaps.split, R, Gaps.joint, mem_avoids]
  have hr : Gaps.reflected W R ⊆ good H B W (univ.erase i) := by
    intro X hx
    obtain ⟨hw,ha,_⟩ := (Gaps.mem_reflected X W R).mp hx
    exact mem_filter.mpr ⟨hw,ha⟩
  have hd : Disjoint F (Gaps.reflected W R) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨hw,_,ha⟩ := (Gaps.mem_reflected X W R).mp hy
    exact hp (grow (join_pack hne (ht X hx) ha disjoint_sdiff_self_right)
      (union_subset (mem_powerset.mp hw) sdiff_subset))
  have hc := card_le_card (union_subset hsub hr)
  rw [card_union_of_disjoint hd] at hc
  have hs := separate_count hB hsep (exclusive hne hsep hB hwin hp) univ (mem_univ i)
  have hu := card_sdiff_add_card_eq_card (all_good (H := H) (W := W) hsep i)
  have hv := card_sdiff_add_card_eq_card hF
  change (((F \ good H B W univ).card +
        (avoidsOne H B W i \ good H B W univ).card : ℕ) : ℤ) +
      Gaps.gap W R ≤ _
  unfold Gaps.gap
  rw [ep]
  omega

lemma top_charge_with_gap (hne : ∀ a ∈ H, a.Nonempty)
    (hsep : Pairwise fun i j => Disjoint (B i) (B j)) (hB : ∀ i, B i ⊆ W)
    (hwin : ∀ i, Pack H (B i) 1) (hp : ¬ Pack H W (Fintype.card ι + 1)) (j : ι) :
    let A := W.powerset.filter fun X => Pack H X (Fintype.card ι)
    let Z := A \ univ.biUnion (avoidsOne H B W)
    let J := A \ univ.biUnion (fun i : ι => good H B W (univ.erase i))
    2*(A.card : ℤ) + Gaps.gap W (Gaps.joint
      (fun X => ∀ i ∈ univ.erase j, Pack H (X ∩ B i) 1)
      (fun X => Pack H X 1)) ≤
      ((2*(good H B W univ).card + (∑ i, (blank H B W univ i).card) +
        Z.card + J.card : ℕ) : ℤ) := by
  intro A Z J
  let T := good H B W univ
  let D (i : ι) := good H B W (univ.erase i)
  let F (i : ι) := A ∩ D i
  let C := avoidsOne H B W
  have hT : ∀ i, T ⊆ F i := by
    intro i X hx
    obtain ⟨hw,h⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hw,has_top hne hsep (all_good hsep i hx)⟩,
      mem_filter.mpr ⟨hw,fun k hk => h k (mem_of_mem_erase hk)⟩⟩
  have htop : ∀ i, ∀ X ∈ F i, Pack H X (Fintype.card ι) :=
    fun _ _ h => (mem_filter.mp (mem_inter.mp h).1).2
  have hC := row_cover A T C C (fun _ => inter_subset_right)
  have hF := row_cover A T D F (fun _ => Subset.refl _)
  have hq : ∑ i ∈ univ.erase j, ((F i \ T).card + (C i \ T).card) ≤
      ∑ i ∈ univ.erase j, (blank H B W univ i).card :=
    sum_le_sum fun i _ => outside_pair hne hsep hB hwin hp i (F i) (hT i)
      inter_subset_right (htop i)
  rw [Finset.sum_add_distrib] at hq
  have hg := outside_pair_with_gap hne hsep hB hwin hp j (F j) (hT j)
    inter_subset_right (htop j)
  change (((F j \ T).card + (C j \ T).card : ℕ) : ℤ) + _ ≤ _ at hg
  have eF := sum_erase_add univ (fun i => (F i \ T).card) (mem_univ j)
  have eC := sum_erase_add univ (fun i => (C i \ T).card) (mem_univ j)
  have eb := sum_erase_add univ (fun i => (blank H B W univ i).card) (mem_univ j)
  change 2*(A.card : ℤ) + _ ≤
    ((2*T.card + (∑ i, (blank H B W univ i).card) +
      (A \ univ.biUnion C).card + (A \ univ.biUnion D).card : ℕ) : ℤ)
  omega

end Retain.Pure

open Finset Retain Retain.Pure in
/-- For a rank-two system with two disjoint winning parts satisfying the proposed budget, twice the number of top sets plus the reflected occurrence gap of either part against the full winning family is at most half the cube. -/
theorem matching_retention_single_gap {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V)
    (hne : ∀ a ∈ H, a.Nonempty) (_hpos : 0 < (2 : ℕ)) (hp : ¬ Pack H W (2+1))
    (_hs : ∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) 2)
    (B : Fin 2 → Finset V) (hsep : Pairwise fun i j => Disjoint (B i) (B j))
    (hB : ∀ i, B i ⊆ W) (_hcover : ∀ v ∈ W, ∃ i, v ∈ B i)
    (hwin : ∀ i, Pack H (B i) 1)
    (hbudget :
      let A := W.powerset.filter fun X => Pack H X 2
      let Z := A \ univ.biUnion (avoidsOne H B W)
      let J := A \ univ.biUnion (fun i : Fin 2 => good H B W (univ.erase i))
      2^2 * (2*(good H B W univ).card + (∑ i, (blank H B W univ i).card) +
        Z.card + J.card) ≤ 2*2^W.card)
    (i : Fin 2) :
    4 * (2 * (Retain.total H W 2 : ℤ) +
      Retain.Gaps.gap W (Retain.Gaps.joint
        (fun X => Pack H (X ∩ B i) 1) (fun X => Pack H X 1))) ≤
      2 * 2^W.card := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, univ.erase j = {i} := by
    fin_cases i <;> decide
  have e : (fun X : Finset V => ∀ k ∈ univ.erase j, Pack H (X ∩ B k) 1) =
      (fun X => Pack H (X ∩ B i) 1) := by
    funext X
    simp [hj]
  have hp' : ¬ Pack H W (Fintype.card (Fin 2) + 1) := by simpa using hp
  have h := top_charge_with_gap hne hsep hB hwin hp' j
  rw [Fintype.card_fin,e] at h
  refine (mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ 4 by decide)).trans ?_
  exact_mod_cast hbudget
