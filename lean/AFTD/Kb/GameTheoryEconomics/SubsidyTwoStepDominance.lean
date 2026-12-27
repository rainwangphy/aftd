import AFTD.Prelude

/-!
# subsidy_two_step_dominance

Topic: fair_division   Node: fb4bb50a5670

Provenance: helper lemma. OP-4525, IN-2974. Local path obstruction at a fixed set of pairs, experiments 83208 and 83213.

Let H be a symmetric real function of two elements on any type that satisfies the four-point maximum exchange inequality including repetitions. Suppose H(b,c)<H(b,d), H(c,d)<H(c,p), H(d,p)≤H(c,p), H(b,p)≤H(b,b). For every q, H(q,b)−H(q,d) is at least H(c,p)−H(c,d), and H(q,b)−H(q,c) is at least H(c,p)−H(c,d)+H(b,d)−H(b,c).
-/

set_option maxHeartbeats 1300000

theorem subsidy_two_step_dominance {α : Type} (H : α → α → ℝ)
    (hs : ∀ x y, H x y = H y x)
    (he : ∀ u v s t, H u v + H s t ≤ max (H u s + H v t) (H u t + H v s))
    (b c d p : α) (hbc : H b c < H b d) (hcd : H c d < H c p)
    (hmax : H d p ≤ H c p) (hweak : H b p ≤ H b b) :
    ∀ q, H c p - H c d ≤ H q b - H q d ∧
      H c p - H c d + H b d - H b c ≤ H q b - H q c := by
  intro q
  have xx := he b d c p
  rw [hs d c] at xx
  have t : H b d + H c p ≤ H b p + H c d := by
    rcases le_max_iff.mp xx with z|z
    · linarith only [z,hbc,hmax]
    · exact z
  have ext (y : α) : H q y + H b b ≤ H q b + H b y := by
    have z := he q y b b
    rwa [hs y b,max_self] at z
  constructor
  · linarith only [t,hweak,ext d]
  · linarith only [t,hweak,ext c]
