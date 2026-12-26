import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_exterior_threshold_agreement

Topic: fair_division   Node: 80188105a09f

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

With mutual requirements outside X, suppose S forms partitions S,T,A,X and S,U,B,X. The second voter accepts A, which the first prices at least at X. The first accepts B, which the second prices at least at X. For the first voter, S and T cannot both reach X and either A is rejected or A with X splits into two parts each costing at most S plus T minus X. Assume the analogous hypotheses for the second voter on S,U,B. Then S is either removable, rejected and below X for both, or nonremovable, approved and above X for both.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Spare E3130.Ordering E3130.Obstacle E3130.Sieve
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i k : Fin 4}
    {S T A X : Goods m}

def exteriorBound (u : Fin 4 → Fin m → ℝ) (k : Fin 4) (S T A X : Goods m) : Prop :=
  ¬ takes u k A ∨ ∃ K L, four S T K L ∧
    worth (u k) K + worth (u k) X ≤ worth (u k) S + worth (u k) T ∧
    worth (u k) L + worth (u k) X ≤ worth (u k) S + worth (u k) T

lemma exteriorBound.swap (h : exteriorBound u k S T A X) :
    exteriorBound u k T S A X := by
  rcases h with r|⟨K,L,p,l,r⟩
  · exact .inl r
  exact .inr ⟨K,L,p.ab,by rwa [add_comm (worth (u k) T)],by rwa [add_comm (worth (u k) T)]⟩

lemma exteriorBound.tall (h : exteriorBound u k S T A X) (hu : ∀ j g, 0 ≤ u j g)
    (e : indexed a b c i) (p : four S T A X) (ha : worth (u k) X ≤ worth (u k) A)
    (lt : worth (u k) T < worth (u k) X) :
    worth (u k) X < worth (u k) S ∧ takes u k S := by
  rcases h with r|⟨K,L,q,l,r⟩
  · have y : worth (u k) A < worth (u k) S := by
      by_contra! z
      exact r (fourTop hu e k p.bc.ab z (lt.le.trans ha) ha)
    exact ⟨ha.trans_lt y,fourTop hu e k p (lt.le.trans (ha.trans y.le)) y.le (ha.trans y.le)⟩
  have z : worth (u k) X < worth (u k) S := by
    linarith only [fourSum p (u k),fourSum q (u k),ha,lt,l,r]
  exact ⟨z,fourTop hu e k q (lt.le.trans z.le) (by linarith only [lt,l])
    (by linarith only [lt,r])⟩

lemma exteriorBound.cut (h : exteriorBound u k S T A X) (hu : ∀ j g, 0 ≤ u j g)
    (e : indexed a b c i) (p : four S T A X) (ha : worth (u k) X ≤ worth (u k) A)
    (miss : ¬ (worth (u k) X ≤ worth (u k) S ∧ worth (u k) X ≤ worth (u k) T)) :
    (worth (u k) S < worth (u k) X ∧ takes u k T) ∨
    (worth (u k) X < worth (u k) S ∧ takes u k S) := by
  rcases lt_or_ge (worth (u k) S) (worth (u k) X) with q|q
  · exact .inl ⟨q,(h.swap.tall hu e p.ab ha q).2⟩
  exact .inr (h.tall hu e p ha (lt_of_not_ge fun z => miss ⟨q,z⟩))

end E3130.Joint
open E3130.Joint

theorem epmms_exterior_threshold_agreement {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (X A B S T U : Goods m) (h : mutualAt u a b X)
    (p : four S T A X) (q : four S U B X) (ba : takes u b A) (ab : takes u a B)
    (ha : worth (u a) X ≤ worth (u a) A) (hb : worth (u b) X ≤ worth (u b) B)
    (ra : exteriorBound u a S T A X) (rb : exteriorBound u b S U B X)
    (ma : ¬ (worth (u a) X ≤ worth (u a) S ∧ worth (u a) X ≤ worth (u a) T))
    (mb : ¬ (worth (u b) X ≤ worth (u b) S ∧ worth (u b) X ≤ worth (u b) U)) :
    (leavePair u a b X S ∧ ¬ takes u a S ∧ ¬ takes u b S ∧
      worth (u a) S < worth (u a) X ∧ worth (u b) S < worth (u b) X) ∨
    (¬ leavePair u a b X S ∧ takes u a S ∧ takes u b S ∧
      worth (u a) X < worth (u a) S ∧ worth (u b) X < worth (u b) S) := by
  have forbidA (t : takes u a T) (bs : takes u b S) : False :=
    (h.2.1 A S T p.bc.ab ba bs t).low hu (swapIndex e) |>.not_ge ha
  have forbidB (u0 : takes u b U) (as0 : takes u a S) : False :=
    (h.1 B S U q.bc.ab ab as0 u0).low hu e |>.not_ge hb
  rcases ra.cut hu e p ha ma with ⟨sa,ta⟩|⟨sa,ta⟩ <;>
    rcases rb.cut hu e q hb mb with ⟨sb,tb⟩|⟨sb,tb⟩
  · exact .inl ⟨⟨T,A,p.ab.bc,ta,ba⟩,forbidB tb,forbidA ta,sa,sb⟩
  · exact (forbidA ta tb).elim
  · exact (forbidB tb ta).elim
  refine .inr ⟨?_,ta,tb,sa,sb⟩
  rintro ⟨P,Q,d,ap,bq⟩
  exact h.2.2 P Q S d ⟨S,Q,d.ab.bc.ab,ta,bq⟩ ⟨P,S,d.bc,ap,tb⟩ ⟨P,Q,d,ap,bq⟩
