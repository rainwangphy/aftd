import AFTD.Prelude
import AFTD.Kb.Tcs.DccGadget

/-!
# dccSeq

Topic: approximation   Node: d945189ec682

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

Explicit sequence of active sets at time s: for s ≤ b+2 it ramps up (∅, {u}, {u,v}, then adding gp's one by one); afterwards, with r = s-(b+2), phase index i = r/(2b) and offset o = r mod 2b, the set is {u,v} together with the gp's (resp. gm's) not yet removed and the gm's (resp. gp's) already added, so that each step changes exactly one vertex and the plus set is reached at offsets 0 of even phases and the minus set at offsets 0 of odd phases.
-/

/-- Explicit vertex-set sequence: ramp up to the plus set, then alternate plus/minus phases of length 2b. -/
noncomputable def dccSeq (b q : ℕ) (s : ℕ) : Finset (DccGadget b) := if s ≤ b + 2 then
    (if s = 0 then ∅
     else if s = 1 then {DccGadget.u}
     else insert .u (insert .v ((Finset.univ.filter (fun j : Fin b => (j:ℕ) < s - 2)).image (DccGadget.gp))))
  else
    let r := s - (b + 2)
    let i := r / (2 * b)
    let o := r % (2 * b)
    if i % 2 = 0 then
      insert .u (insert .v ((Finset.univ.filter (fun j : Fin b => (j:ℕ) + o < b)).image (DccGadget.gp)
        ∪ (Finset.univ.filter (fun j : Fin b => (j:ℕ) + b < o)).image (DccGadget.gm)))
    else
      insert .u (insert .v ((Finset.univ.filter (fun j : Fin b => (j:ℕ) + o < b)).image (DccGadget.gm)
        ∪ (Finset.univ.filter (fun j : Fin b => (j:ℕ) + b < o)).image (DccGadget.gp)))
