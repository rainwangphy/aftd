import AFTD.Prelude
import AFTD.Kb.Tcs.LinePcTspInstance

/-!
# line_pctsp_offline_opt

Topic: online_algorithms   Node: 27d71144891b

Provenance: formalization of a published result. Source: arXiv:2612.40366 Section 2

The offline optimal prize-collecting TSP cost on the line for realization vector y, defined as the minimum over all subsets of accepted requests I of the tour length 2 * (max - min) of visited locations including the depot at 0 (so the set of locations is {0} union {inst.loc v | i ∈ I, y i = some v}) plus the rejection penalties of unserved requests.
-/

/-- The offline optimal PC-TSP cost for a realization vector y on the line. -/
noncomputable def line_pctsp_offline_opt (inst : LinePcTspInstance) (y : Fin inst.n → Option inst.V) : ℝ :=
  let all_I := (Finset.univ : Finset (Fin inst.n)).powerset
  let h_nonempty : all_I.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  (all_I.image (fun I =>
    let S : Finset ℝ := insert (0 : ℝ) (I.biUnion (fun i => match y i with | some v => {inst.loc v} | none => ∅))
    let hS : Finset.Nonempty S := ⟨(0 : ℝ), Finset.mem_insert_self (0 : ℝ) _⟩
    2 * (S.max' hS - S.min' hS) + ∑ i ∈ Finset.univ \ I, match y i with | some v => inst.w v | none => 0
  )).min' (h_nonempty.image _)
