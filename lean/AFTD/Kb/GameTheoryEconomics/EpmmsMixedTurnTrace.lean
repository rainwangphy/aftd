import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedTurnForcesHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_mixed_turn_trace

Topic: fair_division   Node: d5d72bff4db9

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Fix a four-partition A,X,S,T where A reaches X and A with X cannot be cut into two approvals for either of two voters. If outside X there is no partition into three parts each approved or priced at least at X by some voter, S and T straddle X strictly for both voters, with the same more expensive part. Neither voter accepts the cheaper part.
-/

set_option maxHeartbeats 2300000
open E3130 E3130.Spare E3130.Ordering E3130.Obstacle E3130.Joint

theorem epmms_mixed_turn_trace {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (X A S T : Goods m) (p : four A X S T)
    (xa : worth (u a) X ≤ worth (u a) A) (xb : worth (u b) X ≤ worth (u b) A)
    (da : ¬ double u a (A ∪ X)) (db : ¬ double u b (A ∪ X))
    (no : ¬ mixedTurn u a b X) :
    (worth (u a) X < worth (u a) S ∧ worth (u b) X < worth (u b) S ∧
      worth (u a) T < worth (u a) X ∧ worth (u b) T < worth (u b) X ∧
      ¬ takes u a T ∧ ¬ takes u b T) ∨
    (worth (u a) X < worth (u a) T ∧ worth (u b) X < worth (u b) T ∧
      worth (u a) S < worth (u a) X ∧ worth (u b) S < worth (u b) X ∧
      ¬ takes u a S ∧ ¬ takes u b S) := by
  have lost {D : Goods m} (n : ¬ eligible u a b X D) :
      worth (u a) D < worth (u a) X ∧ worth (u b) D < worth (u b) X ∧
      ¬ takes u a D ∧ ¬ takes u b D :=
    ⟨lt_of_not_ge (fun t => n (.inr (.inl t))),lt_of_not_ge (fun t => n (.inr (.inr t))),
     fun t => n (.inl (.inl t)),fun t => n (.inl (.inr t))⟩
  by_cases hs : eligible u a b X S
  · have lo := lost (D:=T) (fun t => no ⟨A,S,T,p.bc.cd,.inr (.inl xa),hs,t⟩)
    exact .inl ⟨lt_of_not_ge (fun z => da (upperPair hu e a p (z.trans xa) z
        (lo.1.le.trans xa) lo.1.le)),
      lt_of_not_ge (fun z => db (upperPair hu e b p (z.trans xb) z
        (lo.2.1.le.trans xb) lo.2.1.le)),lo⟩
  have lo := lost hs
  exact .inr ⟨lt_of_not_ge (fun z => da (upperPair hu e a p (lo.1.le.trans xa) lo.1.le
      (z.trans xa) z)),
    lt_of_not_ge (fun z => db (upperPair hu e b p (lo.2.1.le.trans xb) lo.2.1.le
      (z.trans xb) z)),lo⟩
