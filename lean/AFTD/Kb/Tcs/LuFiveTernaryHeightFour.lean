import AFTD.Prelude
import AFTD.Kb.Tcs.LuFiveCheckWord
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuMixedPowerWord

/-!
# lu_five_ternary_height_four

Topic: graphs   Node: 2c6f39e9fcd2

Provenance: original. Related work: Partial result for lu_five_ternary_runs toward OP-3475, arXiv:2612.15984, Conjecture 1. Experiment #72212 using the local sign search, followed by LUTorus.repeat_valid.

Let F be any finite field (F : Type with Field F and Finite F) satisfying Nat.card F = 5. For all natural numbers i and r with i ≤ 4 there exists a list w : List F of length 5^r * 3^i satisfying LUJac.Valid w. This predicate requires every letter c to be nonzero and, for each polynomial x over F of positive degree, the product LUJac.P x w of the matrices with rows (x,−c) and (1,0), in reverse list order, to have trace x raised to the length of w.
-/

namespace LUPureCert
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
def w0 : List ℕ := [1]
def w1 : List ℕ := [4,3,3]
def w2 : List ℕ := [3,4,3,4,1,2,3,4,1]
def w3 : List ℕ := [2,1,1,2,4,3,4,1,1,2,4,3,3,3,4,1,1,3,2,3,4,3,1,1,1,3,4]
def w4 : List ℕ := [3,2,3,3,2,4,2,1,2,1,2,1,3,3,4,1,4,1,4,3,2,1,4,4,4,3,3,1,3,1,1,3,3,4,4,4,1,2,1,3,3,1,1,2,1,3,1,2,1,1,1,3,4,2,1,2,4,3,4,2,2,2,1,2,2,2,1,3,3,3,3,3,3,1,3,2,3,4,2,3,4]
lemma witness (i : ℕ) (hi : i≤4) : ∃ w : List ℕ, w.length = 3^i ∧ test w = true := by
  interval_cases i
  · exact ⟨w0,rfl,by decide +kernel⟩
  · exact ⟨w1,rfl,by decide +kernel⟩
  · exact ⟨w2,rfl,by decide +kernel⟩
  · exact ⟨w3,rfl,by decide +kernel⟩
  · exact ⟨w4,rfl,by decide +kernel⟩

end LUPureCert

theorem lu_five_ternary_height_four (F : Type) [Field F] [Finite F] (hq : Nat.card F = 5)
    (i r : ℕ) (hi : i ≤ 4) : ∃ w : List F, w.length = 5^r * 3^i ∧ LUJac.Valid w := by
  let _ := Fintype.ofFinite F
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : CharP F 5 := charP_of_card_eq_prime (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨w,hw,ht⟩ := LUPureCert.witness i hi
  have h := lu_five_check_word (F:=F) w ht
  refine ⟨_,?_,LUTorus.repeat_valid _ h 5 r⟩
  rw [(LUWalk.replicate_info _ h.1 _).1,List.length_map,hw,mul_comm]
