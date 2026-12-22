import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitUnanimousPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_sorted_pair_obstruction

Topic: fair_division   Node: f3a2b17d5f46

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

In the three-agent split setting with a,b accepting the two retained bundles and neither X nor Y possible as remainder, some instance with the same counts admits two majority voters with simultaneous traps and prices. The three regions X,Y and their complement have common rankings. For each choice of excluded piece, when one of the two voters accepts two parts and the other accepts the third, the latter has a hard partition with that third part as favorite. Moreover no partition outside the excluded piece has all three parts individually removable while serving the two voters on the other goods.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Spare E3130.Obstacle
namespace E3130.Ordering
variable {m n : ℕ} {u v : Fin n → Fin m → ℝ} {a b c i : Fin n} {A B C X Y : Goods m}
  {g h : Fin m}

def insists (u : Fin n → Fin m → ℝ) (j k : Fin n) (D : Goods m) :=
  ∀ P Q R, four P Q R D → takes u j P → takes u j Q → takes u k R →
    hardAt u k P Q R D

def leavePair (u : Fin n → Fin m → ℝ) (j k : Fin n) (D R : Goods m) :=
  ∃ P Q, four P Q R D ∧ takes u j P ∧ takes u k Q

def noCover (u : Fin n → Fin m → ℝ) (j k : Fin n) (D : Goods m) :=
  ∀ P Q R, four P Q R D → leavePair u j k D P → leavePair u j k D Q →
    leavePair u j k D R → False

def mutualAt (u : Fin n → Fin m → ℝ) (j k : Fin n) (D : Goods m) :=
  insists u j k D ∧ insists u k j D ∧ noCover u j k D

lemma hardDemand (hu : ∀ k j, 0 ≤ u k j) (f : blocked u a b c i A B X Y) :
    insists u a b Y := by
  intro P Q R h ap aq br
  have cr : takes u c R := by
    by_contra cn
    rcases choose4 hu f.idx c h cn f.cy with cp|cq
    · exact f.ny ⟨Q,R,P,h.ab.bc,aq,br,cp⟩
    exact f.ny ⟨P,R,Q,h.bc,ap,br,cq⟩
  exact block hu f.idx f.ny h ap aq f.byy f.cy br cr

lemma mutualOf (hu : ∀ k j, 0 ≤ u k j) (f : blocked u a b c i A B X Y) :
    mutualAt u a b Y := by
  refine ⟨hardDemand hu f,hardDemand hu f.swap,?_⟩
  have bad {R} (r : leavePair u a b Y R) : ¬ takes u c R := by
    obtain ⟨P,Q,h,ap,bq⟩ := r
    exact fun cr => f.ny ⟨P,Q,R,h,ap,bq,cr⟩
  intro P Q R h lp lq lr
  exact (choose4 hu f.idx c h (bad lr) f.cy).elim (bad lp) (bad lq)

def paired (n m : ℕ) :=
  ∃ (u : Fin n → Fin m → ℝ), (∀ k j, 0 ≤ u k j) ∧
    ∃ a b X Y, sortedIn u X Y ∧ a ≠ b ∧ trapped u a X Y ∧ trapped u b X Y ∧
      prices u a b X Y ∧ prices u b a X Y ∧ mutualAt u a b X ∧ mutualAt u a b Y

lemma sortedPair (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : survives u a b c X Y) : paired n m := by
  obtain ⟨v,hv,⟨⟨A,B,w,aa,ab⟩,nx,ny,ax,ay,bx,byy,cx,cy⟩,s⟩ := arrange hu d
  have f : blocked v a b c i A B X Y :=
    ⟨e,w,.inl aa,.inl ab,nx,ny,ax,ay,bx,byy,cx,cy⟩
  have aux {j k l : Fin n} {D E : Goods m} (z : blocked v j k l i A B D E)
      (st : sortedIn v D E) (h1 : worth (v j) E ≤ worth (v j) D)
      (h2 : worth (v k) E ≤ worth (v k) D) : paired n m :=
    ⟨v,hv,j,k,D,E,st,z.idx.1,z.trap hv h1 h2,z.swap.trap hv h2 h1,
      z.prices hv h1 h2,z.swap.prices hv h2 h1,mutualOf hv z.turn,mutualOf hv z⟩
  have st : sortedIn v Y X := fun g h gh t => s g h gh ⟨t.2,t.1⟩
  rcases le_total (worth (v a) Y) (worth (v a) X) with p|p <;>
    rcases le_total (worth (v b) Y) (worth (v b) X) with q|q
  · exact aux f s p q
  · rcases le_total (worth (v c) Y) (worth (v c) X) with r|r
    · exact aux f.last s p r
    exact aux f.turn.swap.last st q r
  · rcases le_total (worth (v c) Y) (worth (v c) X) with r|r
    · exact aux f.swap.last s q r
    exact aux f.turn.last st p r
  exact aux f.turn st p q

end E3130.Ordering
open E3130.Ordering

theorem epmms_sorted_pair_obstruction {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin n) (e : indexed a b c i)
    (A B X Y : Goods m) (p : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y) : paired n m := by
  have f : blocked u a b c i A B X Y :=
    ⟨e,p,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny p aa bb,
      firstOnly hu e ny nx p.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) p.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) p.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,p,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,p.cd,aa,bb,cy⟩⟩
  have init {D E} (d : blocked u a b c i A B D E)
      (de : worth (u a) E ≤ worth (u a) D) : paired n m := by
    have l := (d.aboveX hu de).le
    have r := (d.exchange.aboveX hu de).le
    obtain ⟨P,Q,dj,eq,ap,aq⟩ := upperPair hu e a d.part l r (de.trans l) (de.trans r)
    exact sortedPair hu e (X:=D) (Y:=E)
      ⟨⟨P,Q,d.part.replace dj eq,ap,aq⟩,d.nx,d.ny,d.ax,d.ay,d.bx,d.byy,d.cx,d.cy⟩
  exact (le_total (worth (u a) Y) (worth (u a) X)).elim (init f) (init f.turn)
