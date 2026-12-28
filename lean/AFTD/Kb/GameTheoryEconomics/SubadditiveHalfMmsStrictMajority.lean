import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSeventhAuction
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking

/-!
# subadditive_half_mms_strict_majority

Topic: fair_division   Node: 28fe6305239e

Provenance: helper lemma. OP-4106, IN-3057. Intermediate step toward two uses of each good in state/campaigns/subadditive_one_quarter_mms.md. See the fixed-sample comparison in arXiv:2612.31277 §3.1 and the mixed comparison in mms_seventh_auction.

For n positive and m arbitrary, suppose n agents have normalized monotone subadditive real valuations on the subsets of m goods. There is a complete allocation in which strictly more than half the agents get at least half their n-way maximin share.
-/

set_option maxHeartbeats 1500000

open Finset MmsBids in
theorem subadditive_half_mms_strict_majority (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, 2 * (univ.filter fun i =>
      v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) n).card < n := by
  classical
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  let W (i : Fin n) (S : Finset (Fin m)) := (1/2:ℝ) * maximin_share (v i) n ≤ v i S
  have mono : ∀ i S T, S ⊆ T → W i S → W i T :=
    fun i S T sub h => le_trans h ((hv i).2.1.2 S T sub)
  obtain ⟨C,hh⟩ := mms_share_blocks hn v (fun i => (hv i).2.2)
  have h : mms_cut_blocks W C := hh
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases ne : Nonempty (Fin m)
  swap
  · refine ⟨fun _ => ⟨0,hn⟩,?_⟩
    have ok (i : Fin n) : W i (bundle_of (fun _ => ⟨0,hn⟩) i) := by
      rcases (h i).2 ⟨0,hn⟩ ∅ with a|a <;> exact mono i _ _ (fun e => (ne ⟨e⟩).elim) a
    simp only [W] at ok
    have neg := fun i => not_lt.mpr (ok i)
    have emp : (univ.filter fun i => v i (bundle_of (fun _ => (⟨0,hn⟩ : Fin n)) i) <
        (1/2:ℝ)*maximin_share (v i) n) = ∅ :=
      eq_empty_of_forall_notMem fun i hi => neg i (mem_filter.mp hi).2
    rw [emp,card_empty,Nat.mul_zero]
    exact hn
  let u : ℝ := 1/(2*n)
  let b := 2 + u/2
  have u0 : 0 < u := by unfold u; positivity
  have u1 : u ≤ 1 := by unfold u; rw [div_le_iff₀ (by positivity)]; linarith
  have b0 : 0 < b := by unfold b; positivity
  let f (i) (S) := b * ind (¬ W i S)
  have nn (i S) : 0 ≤ f i S := mul_nonneg b0.le (ind_nonneg _)
  have anti (i) : Antitone (f i) := fun A B hAB =>
    mul_le_mul_of_nonneg_left (ind_le fun nb ha => nb (mono i A B hAB ha)) b0.le
  have offer (i) (w : Fin m → ℝ) (nw : ∀ e, 0 ≤ w e) :
      ∃ D : Finset (Fin m), (1+u)*(∑ e ∈ D, w e)*((n:ℝ)-7/8) ≤ ∑ e, w e ∧
      ∀ (r : ℕ) (U : Fin r → Finset (Fin m)),
      (∀ j t, j ≠ t → D ⊆ U j ∪ U t) → ∑ j, f i (U j) ≤ b := by
    obtain ⟨a,_,least⟩ := exists_min_image univ (fun j => ∑ e ∈ C i j, w e) univ_nonempty
    refine ⟨C i a,?_,?_⟩
    · have coeff : (1+u)*((n:ℝ)-7/8) ≤ n := by
        have eq : u * (2*n) = 1 := div_mul_cancel₀ _ (by positivity)
        linarith only [eq,u0]
      calc
        _ = (1+u)*((n:ℝ)-7/8)*(∑ e ∈ C i a, w e) := by ring
        _ ≤ n * (∑ e ∈ C i a, w e) :=
          mul_le_mul_of_nonneg_right coeff (sum_nonneg fun e _ => nw e)
        _ = ∑ _j : Fin n, ∑ e ∈ C i a, w e := by simp
        _ ≤ ∑ j, ∑ e ∈ C i j, w e := sum_le_sum least
        _ = ∑ e ∈ univ.biUnion (C i), w e :=
          (sum_biUnion (fun j _ k _ jk => (h i).1 jk)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => nw e
    intro r U cover
    have cnt : ∑ j, ind (¬ W i (U j)) ≤ 1 := by
      by_cases hU : ∃ j, ¬W i (U j)
      · obtain ⟨j,hj⟩ := hU
        rw [sum_eq_single j, ind_true hj]
        · intro k _ kj
          have hk : W i (U k) := by
            rcases (h i).2 a (U j) with yes|yes
            · exact (hj (mono _ _ _ inter_subset_right yes)).elim
            apply mono _ _ _ _ yes
            intro e he
            exact (mem_union.mp (cover j k kj.symm (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
          simp [ind,hk]
        · simp
      push Not at hU
      simp [ind,hU]
    simp only [f,← mul_sum]
    exact mul_le_of_le_one_right b0.le cnt
  obtain ⟨S,dis,pay⟩ := mms_seventh_auction hn f nn anti (by
    intro i w nw
    obtain ⟨D,price,cap⟩ := offer i w nw
    refine ⟨D,1,u,b,u0.le,u1,b0.le,by simpa using price,?_,cap⟩
    unfold b
    norm_num
    nlinarith [sq_nonneg u])
  let σ (e : Fin m) := if a : ∃ i, e ∈ S i then a.choose else (⟨0,hn⟩ : Fin n)
  have sub (i) : S i ⊆ bundle_of σ i := by
    intro e he
    have ex : ∃ j, e ∈ S j := ⟨i,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [σ,dif_pos ex]
    exact Classical.byContradiction fun j => disjoint_left.mp (dis j) ex.choose_spec he
  have high := (sum_le_sum (s:=univ) fun i _ => anti i (sub i)).trans pay
  simp only [f,← mul_sum,W,ind,not_le,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at high
  refine ⟨σ,?_⟩
  have strict : 2 * ((univ.filter fun i =>
      v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) n).card : ℝ) < n := by
    by_contra! no
    unfold b at high
    nlinarith [mul_le_mul_of_nonneg_left no u0.le]
  exact_mod_cast strict
