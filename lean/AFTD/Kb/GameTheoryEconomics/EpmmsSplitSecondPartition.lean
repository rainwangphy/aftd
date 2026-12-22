import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsHighRequiresNine
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitUnanimousPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# epmms_split_second_partition

Topic: fair_division   Node: dfd5dd8fe49a

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

If both three-member reassignments fail in a four-voter instance, a majority voter has a trapped configuration with an additional requirement. Either two hard partitions holding out the lesser split piece Y have both low parts meeting all three parts of the other partition, in both directions, or a hard partition also exists holding out the greater piece X and no division of the original pair satisfies the conditions of epmms_no_reverse_hard.
-/

set_option maxHeartbeats 3000000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Turn
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {A B X Y : Goods m}

lemma common (hu : ∀ k g, 0 ≤ u k g) (f : blocked u a b c i A B X Y)
    (byx : worth (u b) Y ≤ worth (u b) X) :
    ∃ P Q R, hardAt u a P Q R Y ∧ hardAt u c P Q R Y ∧
      worth (u b) Y ≤ worth (u b) P ∧ worth (u b) Y ≤ worth (u b) Q ∧
      worth (u b) Y ≤ worth (u b) R := by
  obtain ⟨P,Q,R,h,bp,bq,br,yp,yq,yr⟩ := threeHigh hu b f.part
    (byx.trans (f.swap.aboveX hu byx).le) (byx.trans (f.swap.exchange.aboveX hu byx).le) byx
  have both {D E F} (d : hardAt u a D E F Y)
      (bd : takes u b D) (be : takes u b E) : hardAt u c D E F Y := by
    have af := (choose4 hu f.idx a d.1.bc.ab d.2.2.1 f.ay).resolve_right d.2.1
    have cf : takes u c F := by
      by_contra nc
      rcases choose4 hu f.idx c d.1 nc f.cy with cd|ce
      · exact f.ny ⟨F,E,D,d.1.ab.bc.ab,af,be,cd⟩
      exact f.ny ⟨F,D,E,d.1.bc.ab,af,bd,ce⟩
    exact block hu f.swap.last.idx f.swap.last.ny d.1 bd be f.cy f.ay cf af
  rcases force hu f.swap.idx f.swap.ny h bp bq br f.ay f.cy with d|d|d
  · exact ⟨_,_,_,d,both d bp bq,yp,yq,yr⟩
  · exact ⟨_,_,_,d,both d br bq,yr,yq,yp⟩
  exact ⟨_,_,_,d,both d bp br,yp,yr,yq⟩

def crossHard (u : Fin 4 → Fin m → ℝ) (k : Fin 4) (Y : Goods m) :=
  ∃ P Q R U V W, hardAt u k P Q R Y ∧ hardAt u k U V W Y ∧
    across P U V W ∧ across Q U V W ∧ across U P Q R ∧ across V P Q R

def second (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (X Y : Goods m) :=
  crossHard u a Y ∨
    ((∃ P Q R, hardAt u a P Q R X) ∧ ∀ D E, four D E X Y → ¬fineSide (u a) D E X Y)

lemma required (hu : ∀ k g, 0 ≤ u k g) (f : blocked u a b c i A B X Y)
    (ayx : worth (u a) Y ≤ worth (u a) X) (byx : worth (u b) Y ≤ worth (u b) X) :
    trapped u a X Y ∧ second u a X Y := by
  refine ⟨f.trap hu ayx byx,?_⟩
  rcases le_total (worth (u c) X) (worth (u c) Y) with cxy|cyx
  · obtain ⟨P,Q,R,h,_⟩ := common hu f.last.turn cxy
    exact .inr ⟨⟨P,Q,R,h⟩,fun D E z s =>
      epmms_no_reverse_hard u hu b a c i f.swap.idx D E X Y z ayx s P Q R h⟩
  obtain ⟨P,Q,R,da,dc,ep,eq,er⟩ := common hu f byx
  obtain ⟨U,V,W,ea,eb,eu,ev,ew⟩ := common hu f.last cyx
  exact .inl ⟨P,Q,R,U,V,W,da,ea,crosses dc hu f.last.idx ea.1 eu ev ew,
    crosses dc.flip hu f.last.idx ea.1 eu ev ew,crosses eb hu f.idx da.1 ep eq er,
    crosses eb.flip hu f.idx da.1 ep eq er⟩

def repeated (u : Fin 4 → Fin m → ℝ) :=
  ∃ a X Y, trapped u a X Y ∧ second u a X Y

lemma repeatOf (hu : ∀ k g, 0 ≤ u k g) (f : blocked u a b c i A B X Y) : repeated u := by
  have aux {j k l : Fin 4} {U V}
      (d : blocked u j k l i A B U V) (x : worth (u j) V ≤ worth (u j) U)
      (y : worth (u k) V ≤ worth (u k) U) : repeated u := ⟨j,U,V,required hu d x y⟩
  rcases le_total (worth (u a) Y) (worth (u a) X) with p|p <;>
    rcases le_total (worth (u b) Y) (worth (u b) X) with q|q
  · exact aux f p q
  · rcases le_total (worth (u c) Y) (worth (u c) X) with r|r
    · exact aux f.last p r
    exact aux f.turn.swap.last q r
  · rcases le_total (worth (u c) Y) (worth (u c) X) with r|r
    · exact aux f.swap.last q r
    exact aux f.turn.last p r
  exact aux f.turn p q
end E3130.Turn
open E3130.Turn

theorem epmms_split_second_partition {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y : Goods m) (p : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y) : repeated u := by
  exact repeatOf hu (show blocked u a b c i A B X Y from
    ⟨e,p,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny p aa bb,
      firstOnly hu e ny nx p.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) p.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) p.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,p,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,p.cd,aa,bb,cy⟩⟩)
