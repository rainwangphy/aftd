import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeelPlacement
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_peel_opposite

Topic: combinatorics   Node: f75cdf984ac3

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

In a slot placement on C and X with d colors, assume opposite orders on C within each color, complementary prefix counts for the chosen color at each pair of gaps and strictly decreasing targets within each color. Then the source and target agree in order on at most d labels of C union X.
-/

set_option maxHeartbeats 1200000
open UBound Finset UPacket
namespace UPeel
variable {n d : ℕ} {a b : Word n} {C T : Pool n}

lemma rank_eq (co : Same a b T) (sub : C ⊆ T) {x : Fin n} (hx : x ∈ T) :
    rk a C x = rk b C x := by
  unfold rk
  exact congrArg card (filter_congr fun y hy => co y (sub hy) x hx)

lemma before {x : Fin n} (hx : x ∈ C) (a : Word n) (y : Fin n) :
    pos a x < pos a y ↔ rk a C x < rk a C y := ⟨rk_strict hx,pos_of_rk⟩

lemma short {r : Fin n → ℕ} (hr : ranked a b C d r) :
    C.card < UBound.dist a b C + (d+1) := by
  obtain ⟨E,ec,ed,same⟩ := deletion a b C
  have inj : Set.InjOn r ↑(C \ E) := by
    intro x hx y hy e
    have xc := (mem_sdiff.mp hx).1
    have yc := (mem_sdiff.mp hy).1
    rcases lt_trichotomy (pos a x) (pos a y) with l|eq|l
    · exact ((hr.2 x xc y yc e l).asymm ((same x hx y hy).mp l)).elim
    · exact pos_inj a eq
    exact ((hr.2 y yc x xc e.symm l).asymm ((same y hy x hx).mp l)).elim
  have le : (C \ E).card ≤ (range d).card :=
    card_le_card_of_injOn r (fun x hx => mem_range.mpr (hr.1 x (mem_sdiff.mp hx).1)) inj
  rw [card_sdiff_of_subset ec,card_range] at le
  omega

end UPeel
open UPeel

theorem ulam_peel_opposite {n d : ℕ} {C X : Pool n} {a b w p : Word n}
    (dis : Disjoint C X) (co : Same a p C)
    {r : Fin n → ℕ} (hr : ranked p w C d r) (K : Finset ℕ) (v : Fin n)
    (mem : ∀ x ∈ X, part a C v x ∈ K)
    {f c : ℕ → ℕ}
    (ok : ∀ i ∈ K, f i ≤ C.card ∧ c i < d ∧ edge p w C r (i/2) (f i) (c i))
    (decr : ∀ i ∈ K, ∀ j ∈ K, i < j → c i = c j → f j < f i)
    (placed : Placed C X a w b v f) :
    (C ∪ X).card < UBound.dist a b (C ∪ X) + (d+1) := by
  let z (x : Fin n) := if x ∈ C then r x else c (part a C v x)
  have inside (x) (hx : x ∈ C) : z x = r x := if_pos hx
  have outside (x) (hx : x ∈ X) : z x = c (part a C v x) :=
    if_neg (disjoint_right.mp dis hx)
  have mixed (x) (hx : x ∈ C) (y) (hy : y ∈ X) (eq : z x = z y) :
      pos a x < pos a y ↔ ¬ pos b x < pos b y := by
    rw [inside x hx, outside y hy] at eq
    have op := UPeel.flip hr (ok _ (mem y hy)).2.2 x hx eq
    rw [half] at op
    rw [before hx a y, before hx b y, rank_eq co Subset.rfl hx,
      rank_eq placed.1 Subset.rfl hx, placed.2.1 y hy]
    exact op
  apply UPeel.short (r:=z)
  constructor
  · intro x hx
    rcases mem_union.mp hx with xc|xx
    · rw [inside x xc]
      exact hr.1 x xc
    rw [outside x xx]
    exact (ok _ (mem x xx)).2.1
  intro x hx y hy e lt
  rcases mem_union.mp hx with xc|xx <;> rcases mem_union.mp hy with yc|yx
  · rw [inside _ xc, inside _ yc] at e
    exact (placed.1 y yc x xc).mpr (hr.2 _ xc _ yc e ((co _ xc _ yc).mp lt))
  · exact lt_of_le_of_ne (le_of_not_gt ((mixed _ xc _ yx e).mp lt))
      fun h => lt.ne (congrArg (pos a) (pos_inj b h.symm))
  · by_contra h
    exact lt.asymm ((mixed y yc x xx e.symm).mpr h)
  rw [outside _ xx,outside _ yx] at e
  rcases (part_mono (v:=v) (C:=C) lt).eq_or_lt with h|h
  · exact placed.2.2 _ xx _ yx h lt
  apply pos_of_rk (S:=C)
  rw [placed.2.1 _ yx,placed.2.1 _ xx]
  exact decr _ (mem _ xx) _ (mem _ yx) h e
