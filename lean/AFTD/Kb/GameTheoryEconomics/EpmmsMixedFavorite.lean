import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# epmms_mixed_favorite

Topic: fair_division   Node: a4f76a07a471

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

In the two-voter test let X be rejected by the chooser. Write G for her total value minus four times X. In any partition outside X approved in full by the divider, one part still has price strictly above X plus G to the chooser even after all goods of any set with individual prices at most G are deleted, assuming the paired demand condition.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Obstacle E3130.Ordering E3130.Spare Finset
namespace E3130.Sieve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {v : Fin m → ℝ}
    {A B D E F P Q R X Y W U V : Goods m} {l h δ : ℝ}
noncomputable def excess (v : Fin m → ℝ) (X : Goods m) := worth v univ - 4 * worth v X

lemma fourSum (p : four P Q R X) (v : Fin m → ℝ) :
    worth v univ = worth v P + worth v Q + worth v R + worth v X := by
  have all : P ∪ Q ∪ R ∪ X = univ := by
    apply eq_univ_of_forall
    intro g
    have t := p g
    simp only [mem_union]
    grind
  rw [← all,worth_add v (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨p.cd.bc.dj,p.ab.cd.bc.dj⟩,p.bc.ab.cd.bc.dj⟩),sum3 p]

lemma forcedMass (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : hardAt u b P Q R X) (fine : ∀ j ∈ Y, u b j ≤ excess (u b) X) :
    worth (u b) Q + worth (u b) R - worth (u b) X < worth (u b) (R \ Y) := by
  by_contra! no
  have low := d.low hu e
  have low' := d.flip.low hu e
  have eq := fourSum d.1 (u b)
  let W := R ∩ Y
  have sell : R \ Y ∪ W = R := sdiff_union_inter _ _
  have dw : Disjoint (R \ Y) W := sdiff_disjoint.mono_right inter_subset_right
  have qr := d.1.ab.bc.dj
  have qr' := qr.mono_right (show R \ Y ⊆ R from sdiff_subset)
  have qw : Disjoint Q W := qr.mono_right inter_subset_left
  have h : worth (u b) (R \ Y) + worth (u b) W = worth (u b) R :=
    (worth_add _ dw).symm.trans (congrArg _ sell)
  have big : 0 ≤ excess (u b) X := by
    by_cases hy : Y.Nonempty
    · obtain ⟨j,w⟩ := hy
      exact (hu b j).trans (fine j w)
    rw [not_nonempty_iff_eq_empty.mp hy,sdiff_empty] at no
    linarith
  unfold excess at big fine
  obtain ⟨L,M,dj,eq',ls,ms⟩ := E3130.Turn.refill (x:=worth (u b) X) (hu b) qr' qw dw
    (by linarith) (by linarith) (by linarith)
    (fun j hj => by linarith [fine j (mem_inter.mp hj).2])
  rw [union_assoc,sell] at eq'
  have pair := upperPair hu e b (d.1.ab.bc.replace dj eq')
    (low.le.trans ls) (low.le.trans ms) ls ms
  exact d.2.2.2.2.2 (by rwa [union_comm,← eq'])

lemma largeBare (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : hardAt u b P Q R X) (fine : ∀ j ∈ Y, u b j ≤ excess (u b) X) :
    worth (u b) X + excess (u b) X < worth (u b) (R \ Y) := by
  unfold excess
  linarith [fourSum d.1 (u b),d.low hu e,forcedMass hu e d fine]
end E3130.Sieve
open E3130.Sieve

theorem epmms_mixed_favorite {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (P Q R X Y : Goods m) (p : four P Q R X) (ins : insists u a b X)
    (bx : ¬takes u b X) (ap : takes u a P) (aq : takes u a Q) (ar : takes u a R)
    (fine : ∀ j ∈ Y, u b j ≤ E3130.Sieve.excess (u b) X) :
    worth (u b) X + E3130.Sieve.excess (u b) X < worth (u b) (P \ Y) ∨
    worth (u b) X + E3130.Sieve.excess (u b) X < worth (u b) (Q \ Y) ∨
    worth (u b) X + E3130.Sieve.excess (u b) X < worth (u b) (R \ Y) := by
  rcases commonForce hu e ins bx p ap aq ar with d|d|d
  · exact .inr (.inr (largeBare hu e d fine))
  · exact .inl (largeBare hu e d fine)
  exact .inr (.inl (largeBare hu e d fine))
