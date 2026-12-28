import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmChordData
import AFTD.Kb.Tcs.TwoArmOffset
import AFTD.Kb.Tcs.TwoArmCrossRank
import AFTD.Kb.Tcs.TwoArmCrossCount

/-!
# two_arm_digraph

Topic: graphs   Node: e70502a765fb

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The orientation of the cycle-plus-chords graph constructed in the proof of Theorem 1.2: both arms directed from s to t, the longest chord st directed t -> s, chords inside an arm directed towards increasing offset, and the cross-chords split by rank along the first arm: the first floor(c/2) directed from the first arm to the second and the rest in reverse.
-/

/-- The two-arm orientation of Theorem 1.2: arms s -> t, longest chord t -> s, internal chords forward, first floor(c/2) cross-chords first-arm to second-arm and the rest reversed. -/
def two_arm_digraph {n : ℕ} [NeZero n] {M : Fin n → Fin n → Prop} [DecidableRel M]
    (D : TwoArmChordData n M) : Digraph (Fin n) := ⟨fun u v : Fin n =>
    (v = u + 1 ∧ two_arm_offset n D.s u ≤ D.a) ∨
    (v = u - 1 ∧ (two_arm_offset n D.s u = 0 ∨ D.a + 2 ≤ two_arm_offset n D.s u)) ∨
    (u = D.s + Fin.ofNat n (D.a + 1) ∧ v = D.s) ∨
    (M u v ∧ 1 ≤ two_arm_offset n D.s u ∧ 1 ≤ two_arm_offset n D.s v ∧
        two_arm_offset n D.s v ≤ D.a ∧ two_arm_offset n D.s u < two_arm_offset n D.s v) ∨
    (M u v ∧ D.a + 2 ≤ two_arm_offset n D.s v ∧ two_arm_offset n D.s v < two_arm_offset n D.s u) ∨
    (M u v ∧ 1 ≤ two_arm_offset n D.s u ∧ two_arm_offset n D.s u ≤ D.a ∧
        D.a + 2 ≤ two_arm_offset n D.s v ∧
        two_arm_cross_rank n M D.s D.a u ≤ two_arm_cross_count n M D.s D.a / 2) ∨
    (M u v ∧ D.a + 2 ≤ two_arm_offset n D.s u ∧ 1 ≤ two_arm_offset n D.s v ∧
        two_arm_offset n D.s v ≤ D.a ∧
        two_arm_cross_count n M D.s D.a / 2 < two_arm_cross_rank n M D.s D.a v)⟩
