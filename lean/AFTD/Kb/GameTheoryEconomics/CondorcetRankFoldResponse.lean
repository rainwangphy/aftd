import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSparseWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetRankAreaSuperset
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFreshCutoff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_rank_fold_response

Topic: social_choice   Node: 8933983ee0ca

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For a score bounded by P that is invariant under resetting a uniform mark, choose an antitone cutoff and fold the score around it, then apply the capped growth rule. Under the stated separation and resampling hypotheses there are enough active voters, and the increment cost for any next-level threshold outside an event decreasing in that mark is at most the convex area increment plus Q times one fiber size, for any enclosing previous-level set.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_rank_fold_response
    {V : Type} [Fintype V] [DecidableEq V] {N Q P D b C : ℕ}
    (hN : 0 < N) (hQ : 0 < Q) (size : Fintype.card V = N*C)
    (B : ℕ → ℕ) (h0 : B 0 = 0) (hm : Monotone B)
    (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t))
    (mark : V → Fin N) (put : V → Fin N → V)
    (hmark : ∀ v i, mark (put v i) = i)
    (hvol : ∀ f : V → ℕ, (∑ v, ∑ i, f (put v i)) = N * ∑ v, f v)
    (m : V → ℕ) (hub : ∀ v, m v ≤ P) (hfreeze : ∀ v i, m (put v i) = m v)
    (w z : ℕ → Fin N → ℕ) (hz : ∀ i, z 0 i = 0)
    (hd : ∀ j, 0 < j → ∀ i l : Fin N, i < l → 2*z j i < z j l)
    (gap : ∀ j < D, ∀ k l, z j k + 8*b < w (j+1) l) :
    ∃ T : Fin N → ℕ, Antitone T ∧
      let A := univ.filter (fun v => m v < T (mark v))
      let X := fun v => min P (min (m v) (2*T (mark v)-m v) + 8*b -
        min (m v) (2*T (mark v)-m v) / b)
      B (Fintype.card V) ≤ Q * A.card + Q*C ∧
      ∀ j < D, ∀ l, ∀ U E : Finset V,
        (∀ i v, z j i ≤ m v → v ∈ U) →
        (∀ v i k, i ≤ k → put v k ∈ E → put v i ∈ E) →
        Q * ((univ.filter fun v => w (j+1) l ≤ X v) \ E).card + B (U ∩ E).card ≤
           B U.card + Q*C := by
  classical
  let W (t : ℕ) := univ.filter (fun v => t ≤ m v ∧ m v ≤ 2*t)
  have sparse (j : ℕ) : ∃ k, z j k = 0 ∨ (W (z j k)).card ≤ C := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact ⟨⟨0,hN⟩,Or.inl (hz _)⟩
    obtain ⟨k,h⟩ := condorcet_rank_sparse_window m N hN (z j) (fun i => 2*z j i) (hd j hj)
    rw [size] at h
    exact ⟨k,Or.inr (Nat.le_of_mul_le_mul_left h hN)⟩
  choose k hk using sparse
  let s (j : ℕ) := z j (k j)
  let S := insert 0 ((range D).image s)
  obtain ⟨T,anti,ht,pay,cut⟩ := condorcet_rank_fresh_cutoff hN hQ B h0 hm hl hc
    mark put hmark hvol m hub hfreeze S (mem_insert_self ..)
  let A := univ.filter (fun v => m v < T (mark v))
  let spill (v : V) (t : ℕ) := 0 < t ∧ t ≤ m v ∧ m v ≤ 2*t
  let bad := univ.filter (fun v => spill v (T (mark v)))
  have sb (i : Fin N) : (univ.filter (fun v => spill v (T i))).card ≤ C := by
    rcases mem_insert.mp (ht i) with high|inside
    · rw [high]
      have emp : (univ.filter (fun v => spill v (P+1))) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact Nat.not_succ_le_self P (le_trans (mem_filter.mp hv).2.2.1 (hub v))
      simp [emp]
    rcases mem_insert.mp inside with h|h
    · simp [h,spill]
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    rw [← hj]
    rcases hk j with he|he
    · simp [s,he,spill]
    exact le_trans (card_le_card (show _ ⊆ W (s j) from fun v hv =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩)) he
  have badle : bad.card ≤ C := by
    have hz' := hvol (fun v => if v ∈ bad then 1 else 0)
    have swap (v : V) (i : Fin N) : put v i ∈ bad ↔ spill v (T i) := by
      simp [bad,spill,hmark,hfreeze]
    rw [Finset.sum_comm] at hz'
    simp only [swap,Finset.sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at hz'
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [← hz']
    refine (sum_le_sum (s:=univ) ?_).trans_eq (show (∑ _i : Fin N, C) = N*C by simp)
    intro i hi
    have hhi := sb i
    rw [Finset.card_filter] at hhi
    exact hhi
  refine ⟨T,anti,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hN
    rw [Nat.mul_add, mul_left_comm N Q C, ← size]
    exact pay
  · intro j hj l U E hu he
    let F := univ.filter (fun v => s j ≤ m v)
    let X (v : V) := min P (min (m v) (2*T (mark v)-m v) + 8*b -
        min (m v) (2*T (mark v)-m v) / b)
    let G := univ.filter fun v => w (j+1) l ≤ X v
    have hf : F ⊆ U := fun v hv => hu (k j) v (mem_filter.mp hv).2
    have hpart := condorcet_rank_area_superset B hm hc E hf
    have hs : s j ∈ S := mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hj))
    have hcut : Q * ((F ∩ A) \ E).card + B (F ∩ E).card ≤ B F.card := cut _ hs E he
    have sub : G \ E ⊆ ((F ∩ A) \ E) ∪ bad := by
      intro v hv
      obtain ⟨hg,hne⟩ := mem_sdiff.mp hv
      have high : w (j+1) l ≤ X v := (mem_filter.mp hg).2
      have sp : s j + 8*b < w (j+1) l := gap _ hj _ _
      have hh : s j < min (m v) (2*T (mark v)-m v) := by
        have hle : X v ≤ min (m v) (2*T (mark v)-m v) + 8*b :=
          (min_le_right _ _).trans (Nat.sub_le _ _)
        exact Nat.lt_of_add_lt_add_right (sp.trans_le (high.trans hle))
      have h1 := lt_of_lt_of_le hh (min_le_left _ _)
      have h2 := lt_of_lt_of_le hh (min_le_right _ _)
      by_cases h : m v < T (mark v)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,h1.le⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩,hne⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by unfold spill; clear hh; omega⟩)
    have hcard := Nat.mul_le_mul_left Q ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.mul_add] at hcard
    have := Nat.mul_le_mul_left Q badle
    change Q * (G \ E).card + _ ≤ _
    omega
