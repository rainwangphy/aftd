import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoStepDominance

/-!
# subsidy_no_three_step_path

Topic: fair_division   Node: 5c3e90581cad

Provenance: helper lemma. OP-4525, IN-2974. Local path obstruction at a fixed set of pairs, experiments 83208 and 83213.

For any symmetric real function H on two arguments satisfying four-point maximum exchange with repetitions, consider singleton labels a,b,c,d and opposite pair labels r,s,p. Assume H(a,r)≤H(a,c), H(b,s)≤H(b,d), H(b,p)≤H(b,b). The three strict improvements H(a,r)>H(a,b), H(b,s)>H(b,c), H(c,p)>H(c,d) cannot all hold with H(c,p)≥H(d,p).
-/

set_option maxHeartbeats 1300000

theorem subsidy_no_three_step_path {α : Type} (H : α → α → ℝ)
    (hs : ∀ x y, H x y = H y x)
    (he : ∀ u v s t, H u v + H s t ≤ max (H u s + H v t) (H u t + H v s))
    (a b c d r s p : α) (hr : H a r ≤ H a c) (hs' : H b s ≤ H b d)
    (hp : H b p ≤ H b b) :
    ¬ (H a b < H a r ∧ H b c < H b s ∧ H c d < H c p ∧ H d p ≤ H c p) := by
  rintro ⟨ha,hb,hc,hm⟩
  have t := (subsidy_two_step_dominance H hs he b c d p (hb.trans_le hs') hc hm hp a).2
  linarith only [ha,hb,hc,hr,hs',t]
