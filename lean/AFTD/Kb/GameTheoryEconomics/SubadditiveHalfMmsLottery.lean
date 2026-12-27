import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSeventhAuction
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# subadditive_half_mms_lottery

Topic: fair_division   Node: 2a0253928b3f

Provenance: formalization of a published result. Source: OP-4106, IN-3057. The d-way MMS specialization of Lemmas 3.1 and 1.2 in arXiv:2612.31277. Uses the fixed sample comparison of mms_seventh_auction.

Let n and d be positive integers and m and r be natural numbers with r*n ≤ d. For n agents with normalized monotone subadditive real valuations on m goods there is a probability distribution over complete allocations in which, for each agent, the probability of receiving strictly less than half the d-way maximin share is at most 1/(r+1). There is also one complete allocation in which at most n/(r+1) agents miss this threshold.
-/

set_option maxHeartbeats 1500000
namespace MmsQuarter
open Finset MmsBids MmsSeventhAuction
variable {n d r m : ℕ}

lemma fixed_price (hd : 0 < d) (hr : r*n ≤ d)
    {C : Fin d → Finset (Fin m)} (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ j, (r:ℝ) * (∑ e ∈ C j, w e) * ((n:ℝ)-7/8) ≤ ∑ e, w e := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨j,_,cheap⟩ := exists_min_image univ (fun j => ∑ e ∈ C j, w e) univ_nonempty
  refine ⟨j, ?_⟩
  have a : (r:ℝ) * ((n:ℝ)-7/8) ≤ d := by
    have b : (r:ℝ)*n ≤ d := by exact_mod_cast hr
    linarith [show 0 ≤ (r:ℝ) by positivity]
  calc
    _ = (r:ℝ) * ((n:ℝ)-7/8) * (∑ e ∈ C j, w e) := by ring
    _ ≤ d * (∑ e ∈ C j, w e) :=
      mul_le_mul_of_nonneg_right a (sum_nonneg fun e _ => hw e)
    _ = ∑ _i : Fin d, ∑ e ∈ C j, w e := by simp
    _ ≤ ∑ i, ∑ e ∈ C i, w e := sum_le_sum cheap
    _ = ∑ e ∈ univ.biUnion C, w e :=
      (sum_biUnion (fun i _ j _ ne => hC ne)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hw e

lemma fixed_round [Nonempty (Fin m)] (hn : 0 < n) (hd : 0 < d) (hr : r*n ≤ d)
    (C : Fin n → Fin d → Finset (Fin m)) (dis : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (f : Fin n → Finset (Fin m) → ℝ) (nn : ∀ i S, 0 ≤ f i S) (anti : ∀ i, Antitone (f i))
    (cap : ∀ i a (U : Fin (r+1) → Finset (Fin m)),
      (∀ j k, j ≠ k → C i a ⊆ U j ∪ U k) → ∑ j, f i (U j) ≤ (r:ℝ)+1) :
    ∃ σ : Fin m → Fin n, ∑ i, f i (bundle_of σ i) ≤ n := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F (σ : Fin m → Fin n) := ∑ i, f i (bundle_of σ i)
  obtain ⟨σ,_,opt⟩ := exists_min_image univ F univ_nonempty
  refine ⟨σ, ?_⟩
  change F σ ≤ n
  by_contra! h
  let c := (n:ℝ)-7/8
  have cn : 0 ≤ c := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold c
    linarith
  let M := (Fintype.card (Fin m) : ℝ)
  have m0 : 0 ≤ M := by unfold M; positivity
  let t := (F σ - n) / (2 * n * (c*M+1))
  have ts : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (8 * (∑ i, f i ∅) / t)
  have paycap : ∑ i, f i ∅ ≤ t * L / 8 := by
    rw [div_lt_iff₀ ts] at hL
    linarith
  have reply (i) (q : (Fin m → Fin (L+1)) → ℝ) (q0 : ∀ y, 0 ≤ q y) (q1 : ∑ y, q y = 1) :
      ∃ x, ∑ y, payment (f i) t c x y * q y ≤ 1 + t*c*M := by
    obtain ⟨a,ha⟩ := fixed_price hd hr (dis i) (price q)
      (fun e => sum_nonneg fun y _ => mul_nonneg (q0 _) (Nat.cast_nonneg _))
    obtain ⟨x,hx⟩ := respond_one (f i) (anti i) q q0 q1 t c ts.le cn
      (C i a) ((r:ℝ)+1) r (cap i a)
    rw [div_self (by positivity)] at hx
    change _ * c ≤ _ at ha
    refine ⟨x,hx.trans ?_⟩
    unfold M
    linarith only [mul_le_mul_of_nonneg_left ha ts.le]
  obtain ⟨x,hx⟩ := combine f t c ts reply
  have low := (charge_le f nn anti t ts paycap x).trans hx
  let τ (e : Fin m) := if he : ∃ i, e ∈ share x i then he.choose else (⟨0,hn⟩ : Fin n)
  have le : F σ ≤ (n:ℝ) * (1 + t*c*M + t) := by
    refine (opt τ (mem_univ _)).trans ((sum_le_sum fun i _ => anti i ?_).trans low)
    intro e he
    have ex : ∃ j, e ∈ share x j := ⟨i, he⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [τ, dif_pos ex]
    by_contra ne
    exact (not_lt.mpr ((mem_filter.mp he).2 _ ne).le)
      ((mem_filter.mp ex.choose_spec).2 _ (Ne.symm ne))
  have eq : t * (2 * n * (c*M+1)) = F σ - n := div_mul_cancel₀ _ (by positivity)
  linarith only [h,le,eq]

lemma weighted (hn : 0 < n) (hd : 0 < d) (hr : r*n ≤ d)
    {W : Fin n → Finset (Fin m) → Prop} {C : Fin n → Fin d → Finset (Fin m)}
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) (h : mms_cut_blocks W C)
    (w : Fin n → ℝ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) :
    ∃ σ : Fin m → Fin n, ∑ i, (1 - ((r:ℝ)+1) * ind (¬ W i (bundle_of σ i))) * w i ≥ 0 := by
  classical
  by_cases ne : Nonempty (Fin m)
  swap
  · refine ⟨fun _ => ⟨0,hn⟩, sum_nonneg fun i _ => ?_⟩
    have ok : W i (bundle_of (fun _ : Fin m => (⟨0,hn⟩ : Fin n)) i) := by
      rcases (h i).2 ⟨0,hd⟩ ∅ with a|a <;> exact mono i _ _ (fun e => (ne ⟨e⟩).elim) a
    simpa [ind,ok] using w0 i
  let f (i : Fin n) (S : Finset (Fin m)) := 1 - w i + ((r:ℝ)+1)*w i * ind (¬ W i S)
  have nn (i S) : 0 ≤ f i S :=
    add_nonneg (sub_nonneg.mpr (w1 i)) (mul_nonneg (mul_nonneg (by positivity) (w0 i)) (ind_nonneg _))
  have anti (i) : Antitone (f i) := by
    intro A B sub
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ind_le fun nb ha => nb (mono i A B sub ha)) (mul_nonneg (by positivity) (w0 i)))
  have cap (i a) (U : Fin (r+1) → Finset (Fin m))
      (cover : ∀ j k, j ≠ k → C i a ⊆ U j ∪ U k) : ∑ j, f i (U j) ≤ (r:ℝ)+1 := by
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
    simp only [f, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left cnt (mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity) (w0 i))]
  obtain ⟨σ,hσ⟩ := fixed_round hn hd hr C (fun i => (h i).1) f nn anti cap
  refine ⟨σ, ?_⟩
  have key : ∑ i, (1 - ((r:ℝ)+1) * ind (¬ W i (bundle_of σ i))) * w i =
      ∑ i, (1 - f i (bundle_of σ i)) := sum_congr rfl fun i _ => by unfold f; ring
  rw [key, sum_sub_distrib]
  simpa using sub_nonneg.mpr hσ

end MmsQuarter

open Finset in
theorem subadditive_half_mms_lottery {n m d r : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hr : r*n ≤ d) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    (∃ p : (Fin m → Fin n) → ℝ, (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      ∀ i, ((r:ℝ)+1) * ∑ σ, (if v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) d
        then p σ else 0) ≤ 1) ∧
    ∃ σ : Fin m → Fin n, (r+1) * (univ.filter fun i =>
      v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) d).card ≤ n := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let W (i : Fin n) (S : Finset (Fin m)) := (1/2:ℝ) * maximin_share (v i) d ≤ v i S
  have mono : ∀ i S T, S ⊆ T → W i S → W i T :=
    fun i S T sub h => le_trans h ((hv i).2.1.2 S T sub)
  obtain ⟨C,hC⟩ := mms_share_blocks hd v (fun i => (hv i).2.2)
  let A (σ : Fin m → Fin n) (i : Fin n) := 1 - ((r:ℝ)+1) * MmsBids.ind (¬ W i (bundle_of σ i))
  constructor
  · obtain ⟨p,q,z,p0,p1,q0,q1,lo,hi⟩ := Minimax.minimax A
    have qle (i) : q i ≤ 1 := (single_le_sum (fun j _ => q0 j) (mem_univ i)).trans_eq q1
    obtain ⟨σ,hσ⟩ := MmsQuarter.weighted hn hd hr mono hC q q0 qle
    refine ⟨p,p0,p1,fun i => ?_⟩
    have b : 0 ≤ ∑ τ, p τ * A τ i := (hσ.trans (hi σ)).trans (lo i)
    simp only [A,mul_sub,mul_one,sum_sub_distrib,p1,sub_nonneg] at b
    refine le_trans (le_of_eq ?_) b
    rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    simp only [MmsBids.ind,W,not_le]
    split <;> ring
  obtain ⟨σ,hσ⟩ := MmsQuarter.weighted hn hd hr mono hC (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl)
  refine ⟨σ, ?_⟩
  simp only [ge_iff_le,mul_one,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_nonneg,MmsBids.ind,W,not_le,← sum_filter] at hσ
  exact_mod_cast hσ
