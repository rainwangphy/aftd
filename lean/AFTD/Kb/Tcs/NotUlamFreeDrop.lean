import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFreeTicket

/-!
# not_ulam_free_drop

Topic: combinatorics   Node: 92acaa94d69d

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/free-tickets.md. The auxiliary statement is not asserted by those papers.

It is false that whenever w has length three, w++s has distinct labels, d is absent from w++s and F is a list without duplicates of permutations of w++s containing w as a sublist, the one-bonus score UFreeTicket.value 1 (UFreeTicket.free d (UFreeTicket.indicator F)) (d::s) w starting at w after erasing d for the membership payoff is at most (w.length+s.length+2) times the one-bonus score UFreeTicket.value 1 (UFreeTicket.indicator F) s w. Both sides use UFreeTicket.value with bonus multiplicity one. The list condition is UFreeTicket.isAbove w s F = true.
-/

open UFreeTicket

namespace UFreeTicket
def sample : List W :=
  [[4,3,0,1,2],[3,4,0,1,2],[4,0,3,1,2],[0,3,4,1,2],
   [4,0,1,3,2],[0,1,3,4,2],[4,0,1,2,3],[0,1,2,3,4]]

def indicator (F : List W) (w : W) : ℕ := if F.contains w then 1 else 0

def isAbove (w s : W) (F : List W) : Bool :=
  decide F.Nodup && F.all fun u =>
    decide (u.Perm (w++s)) && decide (w.Sublist u)
end UFreeTicket

set_option maxRecDepth 3000
set_option maxHeartbeats 800000

theorem not_ulam_free_drop :
    ¬ (∀ (d : ℕ) (w s : W) (F : List W), w.length = 3 → (w++s).Nodup →
        d ∉ w++s → UFreeTicket.isAbove w s F = true →
        UFreeTicket.value 1 (free d (indicator F)) (d::s) w ≤
          (w.length+s.length+2)*UFreeTicket.value 1 (indicator F) s w) := by
  intro h
  have a : UFreeTicket.value 1 (free 5 (indicator UFreeTicket.sample)) [5,3,4] [0,1,2] = 108 :=
    by decide +kernel
  have b : UFreeTicket.value 1 (indicator UFreeTicket.sample) [3,4] [0,1,2] = 15 :=
    by decide +kernel
  have k := h 5 [0,1,2] [3,4] UFreeTicket.sample rfl (by decide) (by decide) (by decide)
  rw [a,b] at k
  revert k
  decide
