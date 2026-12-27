import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsChronologicalPacking
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_nine_halves_benchmark

Topic: fair_division   Node: a7d391db8bfa

Provenance: helper lemma. OP-4106, IN-3057. See state/campaigns/subadditive_one_quarter_mms/chronology.md. Uses the mirroring bid of mms_repeated_bid_packing (compare arXiv:2612.31277 §3.1) with a reverse chronological count in place of mms_box_escape.

For any natural n, m, d with n positive and 9*n < 2*d, any normalized monotone subadditive real valuations of n agents on subsets of m goods admit a complete allocation giving each agent half of their d-way maximin share or more.
-/

theorem subadditive_half_mms_nine_halves_benchmark (n m d : ℕ) (hn : 0 < n) (hd : 9*n < 2*d)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (bundle_of σ i) := by
  classical
  obtain ⟨C, hc⟩ := mms_share_blocks (d := d) (by omega) v (fun i => (hv i).2.2)
  obtain ⟨S,ok,sep⟩ := mms_chronological_packing (C:=C)
    (W:=fun i S => (1/2:ℝ) * maximin_share (v i) d ≤ v i S) hn hd
    (fun i A B ab h => le_trans h ((hv i).2.1.2 A B ab)) hc
  let assign (e : Fin m) := if h : ∃ i, e ∈ S i then h.choose else (⟨0,hn⟩ : Fin n)
  refine ⟨assign,fun i => (ok i).trans ((hv i).2.1.2 _ _ ?_)⟩
  intro e he
  have ex : ∃ j, e ∈ S j := ⟨i,he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simp only [assign,dif_pos ex]
  exact Classical.byContradiction fun ne => Finset.disjoint_left.mp (sep ne) ex.choose_spec he
