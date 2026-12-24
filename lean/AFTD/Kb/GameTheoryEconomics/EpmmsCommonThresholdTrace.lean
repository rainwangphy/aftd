import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_common_threshold_trace

Topic: fair_division   Node: 5aa40b62b5a2

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

Assume the four indices are distinct, valuations nonnegative, and the two voters satisfy both demands and the prohibition on three removable parts outside Y. Let P and Q be parts accepted by the first and the second voter respectively, each separately removable while serving the two voters. For any part D avoiding P,Q,Y the two voters agree. Either D is removable, rejected by both and below Y for both, or D is not removable, accepted by both and strictly above Y for both, with the stronger quantitative bounds in the conclusion. In the latter case Y paired with D admits a strict improvement on Y for each voter.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Ordering
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {P Q R D E U V Y : Goods m}
lemma leaveExchange (h : leavePair u a b Y D) : leavePair u b a Y D := by
  obtain ⟨P,Q,f,p,q⟩ := h
  exact ⟨Q,P,f.ab,q,p⟩

lemma mutualExchange (h : mutualAt u a b Y) : mutualAt u b a Y := by
  refine ⟨h.2.1,h.1,?_⟩
  exact fun D E F p l r s => h.2.2 D E F p (leaveExchange l) (leaveExchange r) (leaveExchange s)

lemma lowCut (nn : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (h : mutualAt u a b Y) (ap : takes u a P) (lu : leavePair u a b Y P)
    (part : four D E P Y) (ld : worth (u b) D ≤ worth (u b) E) :
    worth (u b) D < worth (u b) Y ∧ ¬ takes u b D ∧ leavePair u a b Y D ∧
    worth (u b) Y < worth (u b) E ∧ takes u b E ∧ ¬ leavePair u a b Y E ∧
    worth (u b) univ < worth (u b) E + worth (u b) P + 2 * worth (u b) Y ∧
    ¬ ok (u b) Y E := by
  obtain ⟨Q,R,p,aq,br⟩ := lu
  have hard := h.1 P Q R p.bc.ab ap aq br
  have pl := (hard.low nn e).le
  have no : ¬ double u b (D ∪ E) := by
    have w : D ∪ E = R ∪ Q := by
      ext j
      have t := part j
      have l := p j
      simp only [mem_union]
      grind
    rw [w]
    exact hard.2.2.2.2.2
  have dl : worth (u b) D < worth (u b) Y := by
    by_contra! z
    exact no (upperPair nn e b part (pl.trans z) (pl.trans (z.trans ld)) z (z.trans ld))
  have eh : worth (u b) Y < worth (u b) E := by
    by_contra! z
    exact hard.2.2.2.1 (fourTop nn e b part.cd.bc.ab dl.le z pl)
  have be := fourTop nn e b part.ab ld (pl.trans eh.le) eh.le
  have l : leavePair u a b Y D := ⟨P,E,part.ab.bc.ab,ap,be⟩
  refine ⟨dl,fun bd => no ⟨D,E,part.dj,rfl,bd,be⟩,l,eh,be,
    fun r => h.2.2 D E P part l r ⟨Q,R,p,aq,br⟩,?_,?_⟩
  · linarith only [fourSum part (u b),dl]
  intro ye
  exact hard.2.2.2.1 (E3130.Sieve.bid (nn b) part.cd pl
    (epmms_ok_of_value _ _ _ dl.le part.cd.bc.ab.dj) ye)

lemma restrictedVote (nn : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (h : mutualAt u a b Y) (ap : takes u a P) (lu : leavePair u a b Y P)
    (part : four D E P Y) :
    (worth (u b) D < worth (u b) Y ∧ ¬ takes u b D ∧ leavePair u a b Y D) ∨
    (worth (u b) Y < worth (u b) D ∧ takes u b D ∧ ¬ leavePair u a b Y D ∧
      worth (u b) univ < worth (u b) D + worth (u b) P + 2 * worth (u b) Y ∧ ¬ ok (u b) Y D) := by
  rcases le_total (worth (u b) D) (worth (u b) E) with z|z
  · obtain ⟨l,r,s,_⟩ := lowCut nn e h ap lu part z
    exact .inl ⟨l,r,s⟩
  exact .inr (lowCut nn e h ap lu part.ab z).2.2.2
end E3130.Ordering

theorem epmms_common_threshold_trace {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (Y P Q D E F : Goods m) (h : mutualAt u a b Y)
    (ap : takes u a P) (bq : takes u b Q)
    (lp : leavePair u a b Y P) (lq : leavePair u a b Y Q)
    (r : four D E P Y) (s : four D F Q Y) :
    (leavePair u a b Y D ∧ ¬ takes u a D ∧ ¬ takes u b D ∧
      worth (u a) D < worth (u a) Y ∧ worth (u b) D < worth (u b) Y) ∨
    (¬ leavePair u a b Y D ∧ takes u a D ∧ takes u b D ∧
      worth (u a) Y < worth (u a) D ∧ worth (u b) Y < worth (u b) D ∧
      worth (u a) univ < worth (u a) D + worth (u a) Q + 2 * worth (u a) Y ∧
      worth (u b) univ < worth (u b) D + worth (u b) P + 2 * worth (u b) Y ∧
      ¬ ok (u a) Y D ∧ ¬ ok (u b) Y D) := by
  rcases restrictedVote hu e h ap lp r with ⟨l,n,t⟩|⟨l,n,t,k,k1⟩ <;>
    rcases restrictedVote hu (swapIndex e) (mutualExchange h) bq (leaveExchange lq) s with
      ⟨m1,d,w⟩|⟨m1,d,w,j,j1⟩
  · exact .inl ⟨t,d,n,m1,l⟩
  · exact False.elim (w (leaveExchange t))
  · exact False.elim (t (leaveExchange w))
  exact .inr ⟨t,d,n,m1,l,j,k,j1,k1⟩
