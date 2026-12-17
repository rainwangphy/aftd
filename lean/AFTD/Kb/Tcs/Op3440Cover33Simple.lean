import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440Cover33Orders
import AFTD.Kb.Tcs.V

/-!
# op3440_cover33_simple

Topic: graphs   Node: ee8b7b418ff9

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Internal certificate for not_op3440_simple_exclusive_covers from 65546–51.

No partition of the 33 sites into two parts of at least two sites each has exactly four crossing tracks.
-/

set_option maxHeartbeats 13500000
set_option maxRecDepth 5500
namespace OP3440.Check33
open Finset Shade Trace Cord

def arc (x y v : V) := (decide (x < v) != decide (y < v))

lemma arc_changes : ∀ x y : V, x ≠ y → ∀ v : V,
    (arc x y v ≠ arc x y (s false v) ↔ v=x ∨ v=y) := by decide +kernel

lemma arc_test : ∀ x y : V,
    (∀ d, 2 ≤ (univ.filter fun v => arc x y v=d).card) →
    (univ.filter fun e : E => arc x y e.2 ≠ arc x y (dst e)).card ≠ 4 := by
  decide +kernel

lemma propagate (d : Bool) (f : V → Bool) (r : V)
    (h : ∀ v, v≠r → f v = f (s d v)) (v) : f v=f r := by
  have eq := orders.all d (fun i => if f i then 1 else 0) r
    (fun i ne => by rw [h i ne]) v
  cases a : f v <;> cases b : f r <;> simp [a,b] at eq ⊢

lemma simple (b : V → Bool)
    (size : ∀ d, 2 ≤ (univ.filter fun v => b v=d).card) :
    (univ.filter fun e : E => b e.2 ≠ b (s e.1 e.2)).card ≠ 4 := by
  let T := univ.filter fun e : E => b e.2 ≠ b (s e.1 e.2)
  have diff (d : Bool) (r : V) : ∃ v : V, v ≠ r ∧ b v ≠ b (s d v) := by
    by_contra! no
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (size (!b r)))
    have ne := (mem_filter.mp hv).2
    rw [propagate d b r no v] at ne
    cases h : b r <;> rw [h] at ne <;> contradiction
  have twoSteps (d : Bool) : ∃ x y : V, x ≠ y ∧ (d,x) ∈ T ∧ (d,y) ∈ T := by
    obtain ⟨x,_,hx⟩ := diff d 0
    obtain ⟨y,ne,hy⟩ := diff d x
    exact ⟨x,y,ne.symm,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  intro four
  obtain ⟨x,y,xy,hx,hy⟩ := twoSteps false
  obtain ⟨u,v,uv,hu,hv⟩ := twoSteps true
  have cover : ({(false,x),(false,y),(true,u),(true,v)} : Finset E) = T := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hx,hy,hu,hv⟩
    · change T.card = 4 at four
      rw [four,card_insert_of_notMem (by simp [xy]),card_insert_of_notMem (by simp),
        card_pair (by simp [uv])]
  have red (i : V) : b i ≠ b (s false i) ↔ arc x y i ≠ arc x y (s false i) := by
    have h := Finset.ext_iff.mp cover (false,i)
    simp [T] at h
    rw [arc_changes x y xy]
    exact h.symm
  have eq (i : V) : (b i != arc x y i) = (b 0 != arc x y 0) := by
    apply propagate false (fun j => b j != arc x y j) 0 _ i
    intro j _
    exact (show ∀ a b c d : Bool, (a ≠ b ↔ c ≠ d) → (a != c) = (b != d) by decide)
      _ _ _ _ (red j)
  let c := (b 0 != arc x y 0)
  have cmp (i : V) (a : Bool) : arc x y i=a ↔ b i=(a != c) :=
    (show ∀ u v w a : Bool, (u != v) = w → (v=a ↔ u = (a != w)) by decide)
      (b i) (arc x y i) c a (eq i)
  have ok (a : Bool) : 2 ≤ (univ.filter fun i => arc x y i=a).card := by
    simp only [cmp]
    exact size _
  apply arc_test x y ok
  have same : (univ.filter fun e : E => arc x y e.2 ≠ arc x y (dst e)) = T := by
    apply filter_congr
    intro e _
    exact (show ∀ a b u v : Bool, (a != u) = (b != v) → (u ≠ v ↔ a ≠ b) by decide)
      _ _ _ _ ((eq e.2).trans (eq (dst e)).symm)
  rw [same]
  exact four

end OP3440.Check33

open Finset OP3440 OP3440.Check33 OP3440.Shade OP3440.Trace OP3440.Cord in
theorem op3440_cover33_simple (b : V → Bool)
    (size : ∀ d, 2 ≤ (univ.filter fun v => b v=d).card) :
    (univ.filter fun e : E => b e.2 ≠ b (s e.1 e.2)).card ≠ 4 := by
  exact simple b size
