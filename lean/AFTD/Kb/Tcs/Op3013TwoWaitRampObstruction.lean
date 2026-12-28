import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_two_wait_ramp_obstruction

Topic: automata   Node: d5ec9a03feb9

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5, IN-3141, see state/campaigns/op_3013_missing_marker_cover_ramps.md and experiments 85491, 85494, 85507 and 85513 with dfa_reverse_wait.

Take the reverse hit list in GateWidth.Ramp.events scaled by any positive integer k. Use excess 64k, a target hit at reverse distance ky with y at most 193, an initial synchronization distance aky with a between 0 and 3, and a jump within k of ky/h for h between 1 and 3. The final target is neither the first release after synchronization nor the first available hit after that release and jump. This concerns these timings only.
-/

namespace GateWidth.Ramp

/-- Reverse times, in units of the dilation. -/
def events : List ℕ :=
  [1,2,49,60,63,68,84,88,98,110,118,121,124,131,147,160,166,174,194,258,275,304,325,356,411]

def prev (q : ℕ) := events.foldl (fun r i => if i ≤ q then i else r) 0
def earlier (y : ℕ) := events.foldr (fun i r => if y < i then i else r) 412

/-- Both waits use the first available hit. When a=0 this reduces to one wait. -/
def first (y a : ℕ) := prev (prev (64+y+a*y) - a*y)

def apart (y a h : ℕ) : Bool :=
  let z := first y a
  decide (z ≠ y ∧ (h*z+h < h*y+y ∨ h*(earlier y)+y+h ≤ h*z))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
lemma table :
    (events.filter (· ≤ 193)).all (fun y =>
      [0,1,2,3].all (fun a => [1,2,3].all (fun h => apart y a h))) = true := by
  decide

end GateWidth.Ramp

open GateWidth.Ramp in
theorem op_3013_two_wait_ramp_obstruction
    (k y a h δ : ℕ) (hk : 0 < k) (hy : y ∈ events) (yt : y ≤ 193)
    (ha : a ≤ 3) (hh : 1 ≤ h) (ht : h ≤ 3)
    (low : k*y ≤ h*(δ+k)) (high : h*δ ≤ k*(y+h)) :
    first y a ≠ y ∧ ¬ (k*y+δ ≤ k*first y a ∧ k*first y a < k*earlier y+δ) := by
  have c := List.all_eq_true.mp table y (List.mem_filter.mpr ⟨hy,decide_eq_true yt⟩)
  have b := List.all_eq_true.mp c a (by simp; omega)
  have s := List.all_eq_true.mp b h (by simp; omega)
  simp only [apart,decide_eq_true_eq] at s
  refine ⟨s.1,?_⟩
  rintro ⟨u,v⟩
  rcases s.2 with small|large
  · have l := Nat.mul_lt_mul_of_pos_left small hk
    have r := Nat.mul_le_mul_left h u
    nlinarith only [low,l,r]
  have l := Nat.mul_le_mul_left k large
  have r := Nat.mul_lt_mul_of_pos_left v hh
  nlinarith only [high,l,r]
