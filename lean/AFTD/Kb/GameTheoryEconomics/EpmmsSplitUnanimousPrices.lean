import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitNoOpposite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# epmms_split_unanimous_prices

Topic: fair_division   Node: 2c18073b9d7a

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Take four distinct voters a, b, c and i and a partition A, B, X, Y, with a and b accepting A and B respectively. Suppose neither X nor Y can be left over after assigning three accepted bundles to a, b and c. For every subset P of the goods in A and B accepted by at least one of a, b and c, all three voters value P strictly above both X and Y. The complementary part Q is arbitrary. The implication holds whether or not the third voter agrees with the majority on the split pieces.
-/

set_option maxHeartbeats 2000000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y : Goods m} {a b c i : Fin n}

lemma blocked.outsidePair (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (byx : worth (u b) Y ≤ worth (u b) X) (cyx : worth (u c) Y ≤ worth (u c) X) :
    ¬double u a (B ∪ X) ∧ ¬double u a (B ∪ Y) := by
  constructor
  · intro t
    exact (d.small hu byx t).1.not_ge
      (byx.trans (d.swap.last.exchange.strict hu byx cyx).le)
  rintro ⟨P,Q,dj,eq,ap,aq⟩
  have r := d.part.cd.ab.bc.replace dj eq
  have ax := d.swap.last.strict hu byx cyx
  have ba : takes u b A := by
    by_contra bna
    have cna : ¬takes u c A := by
      intro ca
      rcases choose4 hu d.idx b r bna d.bx with bp|bq
      · exact d.nx ⟨Q,P,A,r.ab,aq,bp,ca⟩
      exact d.nx ⟨P,Q,A,r,ap,bq,ca⟩
    have aa := d.ha.resolve_right (fun h => h.elim bna cna)
    rcases force hu d.idx d.nx r ap aq aa d.bx d.cx with f|f|f
    · exact (choose4 hu d.idx b r bna d.bx).elim f.2.1 f.2.2.1
    · exact ax.not_gt (f.low hu d.idx)
    exact ax.not_gt (f.flip.low hu d.idx)
  have ca : takes u c A := by
    by_contra cna
    rcases choose4 hu d.idx c r cna d.cx with cp|cq
    · exact d.nx ⟨Q,A,P,r.ab.bc,aq,ba,cp⟩
    exact d.nx ⟨P,A,Q,r.bc,ap,ba,cq⟩
  have f := block hu d.idx d.nx r ap aq d.bx d.cx ba ca
  have dbl := f.recover hu d.idx
  exact (d.swap.last.exchange.neitherCut hu byx cyx).1 dbl

lemma blocked.allCuts (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g) :
    ¬double u a (B ∪ X) ∧ ¬double u a (B ∪ Y) := by
  rcases le_total (worth (u b) Y) (worth (u b) X) with b1|b1 <;>
    rcases le_total (worth (u c) Y) (worth (u c) X) with c1|c1
  · exact d.outsidePair hu b1 c1
  · rcases le_total (worth (u a) Y) (worth (u a) X) with a1|a1
    · exact d.neitherCut hu a1 b1
    exact (d.last.turn.neitherCut hu a1 c1).symm
  · rcases le_total (worth (u a) Y) (worth (u a) X) with a1|a1
    · exact d.last.neitherCut hu a1 c1
    exact (d.turn.neitherCut hu a1 b1).symm
  exact (d.turn.outsidePair hu b1 c1).symm

lemma blocked.aboveX (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (yx : worth (u a) Y ≤ worth (u a) X) : worth (u a) X < worth (u a) A := by
  by_contra! ax
  have xb := (higher hu d.idx a d.part d.ax yx ax).1.le
  exact (d.allCuts hu).1
    (upperPair hu d.idx a d.part.ab.bc (ax.trans xb) ax (yx.trans xb) yx)

lemma blocked.highSupport (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (r : four P Q X Y) (own : canHold u a b c P)
    (yx : worth (u a) Y ≤ worth (u a) X) : worth (u a) X < worth (u a) P := by
  by_contra! px
  have aq := (higher hu d.idx a r d.ax yx px).2
  have h : blocked u a b c i P Q X Y :=
    ⟨d.idx,r,own,.inl aq,d.nx,d.ny,d.ax,d.ay,d.bx,d.byy,d.cx,d.cy⟩
  exact px.not_gt (h.aboveX hu yx)

lemma blocked.supported (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (r : four P Q X Y) (own : canHold u a b c P) :
    max (worth (u a) X) (worth (u a) Y) < worth (u a) P := by
  rcases le_total (worth (u a) Y) (worth (u a) X) with h|h
  · rw [max_eq_left h]
    exact d.highSupport hu r own h
  rw [max_eq_right h]
  exact d.turn.highSupport hu r.cd own h

lemma blocked.everyone (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (r : four P Q X Y) (own : canHold u a b c P)
    (k : Fin n) (hk : k = a ∨ k = b ∨ k = c) :
    max (worth (u k) X) (worth (u k) Y) < worth (u k) P := by
  rcases hk with rfl|rfl|rfl
  · exact d.supported hu r own
  · apply d.swap.supported hu r
    unfold canHold at *
    tauto
  apply d.last.swap.supported hu r
  unfold canHold at *
  tauto

end E3130.Obstacle

theorem epmms_split_unanimous_prices {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin n) (e : indexed a b c i)
    (A B X Y : Goods m) (h : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y)
    (P Q : Goods m) (r : four P Q X Y) (own : canHold u a b c P)
    (k : Fin n) (hk : k = a ∨ k = b ∨ k = c) :
    max (worth (u k) X) (worth (u k) Y) < worth (u k) P := by
  have d : blocked u a b c i A B X Y :=
    ⟨e,h,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny h aa bb,
      firstOnly hu e ny nx h.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) h.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) h.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,h,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,h.cd,aa,bb,cy⟩⟩
  exact d.everyone hu r own k hk
