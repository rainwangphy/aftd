import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_tail_cut_loss

Topic: combinatorics   Node: 78a66a270028

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For natural numbers with s < x ≤ s+e and y ≤ d, suppose (t+1)e ≤ M(x−s) and ye ≤ (s+e−x)d. Then (t+1)d ≤ M(d−y).
-/

theorem kneser_tail_cut_loss {M t x y s d e : ℕ} (hx : s < x) (hb : x ≤ s+e)
    (h : (t+1)*e ≤ M*(x-s)) (hxy : y*e ≤ (s+e-x)*d) (hy : y ≤ d) :
    (t+1)*d ≤ M*(d-y) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < e by omega)
  have cr : (x-s)*d ≤ (d-y)*e := by
    have eq : s+e-x+(x-s) = e := by omega
    have eq' : d-y+y=d := by omega
    nlinarith only [hxy,congrArg (· * d) eq,congrArg (· * e) eq']
  calc
    _ = (t+1)*e*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = M*((x-s)*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cr
    _ = _ := by ring
