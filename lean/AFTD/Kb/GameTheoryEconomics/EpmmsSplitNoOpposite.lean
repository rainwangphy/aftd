import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.G

/-!
# epmms_split_no_opposite

Topic: fair_division   Node: 9e2cd9660ce9

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

For four nonnegative additive voters the opposite-favorites obstruction in the three-agent split dichotomy is impossible. More generally, whenever a single voter's partition P,Q,C,Y is hard for Y, this voter can divide C together with Y into two accepted bundles.
-/

set_option maxHeartbeats 2000000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y Z : Goods m} {a b c i : Fin n}

lemma hardAt.recover (d : hardAt u b P Q C Y) (hu : ∀ k g, 0 ≤ u k g)
    (e : indexed a b c i) : double u b (C ∪ Y) := by
  have pc := valueTop hu e b d.1.ab.bc.ab d.2.2.1 d.2.1 d.2.2.2.1
  have qc := valueTop hu e b d.1.bc.ab d.2.1 d.2.2.1 d.2.2.2.1
  exact upperPair hu e b d.1.bc.ab.cd.bc pc (d.low hu e).le qc (d.flip.low hu e).le

end E3130.Obstacle

theorem epmms_split_no_opposite {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (k : Fin 4) (A B X Y : Goods m) :
    ¬lowFailure u k A B X Y := by
  intro d
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  obtain ⟨P,Q,h⟩ := d.2.2.2.1
  have e' : ∃ a c i : Fin 4, indexed a k c i := by
    fin_cases k
    · exact ⟨1,2,3,by unfold indexed; decide⟩
    · exact ⟨0,2,3,e⟩
    · exact ⟨0,1,3,by unfold indexed; decide⟩
    exact ⟨0,1,2,by unfold indexed; decide⟩
  obtain ⟨a,c,i,t⟩ := e'
  exact d.2.2.2.2.2.2.1 (h.recover hu t)
