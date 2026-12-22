import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitNoOpposite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitSingleBundle
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsOfSplitChoice
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F

/-!
# epmms_split_three_two_traps

Topic: fair_division   Node: 37f8db553e60

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

The three-agent split-choice conclusion holds unless there are exactly four agents and two distinct voters trapped with the same split pieces X,Y. A trapped voter has a high obstruction and at least one approved division of the goods outside X,Y. In every such division both parts are strictly above X in value, and neither can be divided into two approvals together with either X or Y. In any approved triple on the complement of Y, at least two parts must meet X and both sides of every such division. The pair of parts meeting all these conditions is chosen before the division. Moreover each voter values every subset of the original two bundles accepted by the other strictly above X. An accepted part of either voter leaving value at least twice Y for that voter cannot be cheapest for the other in a partition of the complement of Y with both other parts worth at least Y to the latter voter.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Spare E3130.Obstacle E3130.Remain Finset
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y Z : Goods m} {a b c i : Fin n}

lemma blocked.strict (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X) :
    worth (u a) X < worth (u a) A := by
  by_contra! ax
  have f := d.opposite hu ayx byx ax
  obtain ⟨P,Q,t⟩ := f.2.2.2.1
  exact f.2.2.2.2.2.2.1 (t.recover hu (lastIndex d.idx))

lemma blocked.neitherCut (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X) :
    ¬double u a (B ∪ X) ∧ ¬double u a (B ∪ Y) := by
  constructor
  · intro t
    exact (d.small hu byx t).1.not_ge
      (byx.trans (d.exchange.swap.strict hu byx ayx).le)
  rintro ⟨P,Q,dj,eq,ap,aq⟩
  have r := d.part.cd.ab.bc.replace dj eq
  have ax := d.swap.strict hu byx ayx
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
  have t := (d.swap.exchange.small hu ayx dbl).1
  exact t.not_ge (ayx.trans (d.strict hu ayx byx).le)

def drawn (u : Fin n → Fin m → ℝ) (a : Fin n) (X Y P Q : Goods m) :=
  four P Q X Y ∧ takes u a P ∧ takes u a Q

lemma blocked.redraw (d : blocked u a b c i A B X Y) (r : drawn u a X Y P Q) :
    blocked u a b c i P Q X Y :=
  ⟨d.idx,r.1,.inl r.2.1,.inl r.2.2,d.nx,d.ny,d.ax,d.ay,d.bx,d.byy,d.cx,d.cy⟩

def hits (u : Fin n → Fin m → ℝ) (a : Fin n) (X Y P : Goods m) :=
  ∀ A B, drawn u a X Y A B → across P A B X

lemma blocked.hit (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X)
    (t : hardAt u b P Q R Y) : hits u a X Y P := by
  intro U V r
  have z := (d.redraw r).swap
  exact crosses t hu d.idx r.1
    (byx.trans (z.strict hu byx ayx).le)
    (byx.trans (z.exchange.strict hu byx ayx).le) byx

def trapped (u : Fin n → Fin m → ℝ) (a : Fin n) (X Y : Goods m) :=
  (∃ A B, highFailure u a A B X Y) ∧
  (∃ A B, drawn u a X Y A B) ∧
  (∀ A B, drawn u a X Y A B → worth (u a) X < worth (u a) A ∧
    ¬double u a (A ∪ X) ∧ ¬double u a (A ∪ Y)) ∧
  ∀ P Q R, four P Q R Y → takes u a P → takes u a Q → takes u a R →
    hits u a X Y P ∨ hits u a X Y Q

lemma blocked.trap (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X) : trapped u a X Y := by
  have xa := (d.strict hu ayx byx).le
  have xb := (d.exchange.strict hu ayx byx).le
  have g := d.aligned hu ayx byx xa xb (d.swap.strict hu byx ayx).le
    (d.swap.exchange.strict hu byx ayx).le
  obtain ⟨U,V,dj,eq,au,av⟩ := upperPair hu d.idx a d.part xa xb (ayx.trans xa) (ayx.trans xb)
  refine ⟨⟨A,B,g⟩,⟨U,V,d.part.replace dj eq,au,av⟩,?_,?_⟩
  · intro L M r
    exact ⟨(d.redraw r).strict hu ayx byx,(d.redraw r).exchange.neitherCut hu ayx byx⟩
  intro P Q R h ap aq ar
  rcases force hu d.idx d.ny h ap aq ar d.byy d.cy with f|f|f
  · exact .inl (d.hit hu ayx byx f)
  · exact .inr (d.hit hu ayx byx f.flip)
  exact .inl (d.hit hu ayx byx f)


def prices (u : Fin n → Fin m → ℝ) (a b : Fin n) (X Y : Goods m) :=
  (∀ D E, four D E X Y → takes u a D → worth (u b) X < worth (u b) D) ∧
  ∀ D E F, four D E F Y → takes u a D →
    2 * worth (u a) Y ≤ worth (u a) E + worth (u a) F →
    worth (u b) D ≤ worth (u b) E → worth (u b) D ≤ worth (u b) F →
    worth (u b) Y ≤ worth (u b) E → worth (u b) Y ≤ worth (u b) F → False

lemma blocked.prices (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X) : Obstacle.prices u a b X Y := by
  constructor
  · intro D E r ad
    by_contra! dx
    have be := (higher hu d.idx b r d.bx byx dx).2
    have z : blocked u a b c i D E X Y :=
      ⟨d.idx,r,.inl ad,.inr (.inl be),d.nx,d.ny,d.ax,d.ay,d.bx,d.byy,d.cx,d.cy⟩
    exact dx.not_gt (z.swap.strict hu byx ayx)
  intro D E F r ad rest de df ye yf
  exact d.ny (epmms_split_single_bundle u hu a b c i d.idx D E F Y r d.ay d.cy ad rest
    (upperPair hu d.idx b r.ab.bc de df ye yf))

def twins (u : Fin n → Fin m → ℝ) :=
  ∃ a b X Y, a ≠ b ∧ trapped u a X Y ∧ trapped u b X Y ∧ prices u a b X Y ∧ prices u b a X Y

lemma blocked.both (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g)
    (ayx : worth (u a) Y ≤ worth (u a) X)
    (byx : worth (u b) Y ≤ worth (u b) X) : twins u :=
  ⟨a,b,X,Y,d.idx.1,d.trap hu ayx byx,d.swap.trap hu byx ayx,d.prices hu ayx byx,
    d.swap.prices hu byx ayx⟩
lemma blocked.majorityBoth (d : blocked u a b c i A B X Y) (hu : ∀ k g, 0 ≤ u k g) :
    twins u := by
  rcases le_total (worth (u a) Y) (worth (u a) X) with p|p <;>
    rcases le_total (worth (u b) Y) (worth (u b) X) with q|q
  · exact d.both hu p q
  · rcases le_total (worth (u c) Y) (worth (u c) X) with r|r
    · exact d.last.both hu p r
    exact d.turn.swap.last.both hu q r
  · rcases le_total (worth (u c) Y) (worth (u c) X) with r|r
    · exact d.swap.last.both hu q r
    exact d.turn.last.both hu p r
  exact d.turn.both hu p q

lemma blocked.startBoth (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (h : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y) : twins u := by
  have t : blocked u a b c i A B X Y :=
    ⟨e,h,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny h aa bb,
      firstOnly hu e ny nx h.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) h.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) h.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,h,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,h.cd,aa,bb,cy⟩⟩
  exact t.majorityBoth hu

end E3130.Obstacle
open E3130.Obstacle E3130.Remain

theorem epmms_split_three_two_traps {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (safe : n = 4 → ¬ twins u) (S : Finset (Fin n)) (sz : S.card = 3)
    (i : Fin n) (ni : i ∉ S) (x : Fin n → Goods m) (hx : pack u S i x)
    (j : Fin n) (js : j ∈ S) (D : Goods m) (ds : D ⊆ x i ∪ x j) :
    free u S i D ∨ free u S i ((x i ∪ x j) \ D) := by
  classical
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show (S.erase j).card = 2 by
    rw [card_erase_of_mem js,sz])
  have se : S = {j,a,b} := by rw [← eq,insert_erase js]
  have aj : a ≠ j := (mem_erase.mp (show a ∈ S.erase j by simp [eq])).1
  have bj : b ≠ j := (mem_erase.mp (show b ∈ S.erase j by simp [eq])).1
  have as' : a ∈ S := by simp [se]
  have bs : b ∈ S := by simp [se]
  have ai : a ≠ i := fun h => ni (h ▸ as')
  have bi : b ≠ i := fun h => ni (h ▸ bs)
  have ji : j ≠ i := fun h => ni (h ▸ js)
  have e : indexed a b j i := ⟨ab,aj,ai,bj,bi,ji⟩
  have n4 : 4 ≤ n := by
    have t := card_le_univ (insert i S)
    rw [card_insert_of_notMem ni,sz,Fintype.card_fin] at t
    exact t
  by_cases hn : 5 ≤ n
  · exact epmms_split_three_with_spare u hu hn S sz i ni x hx j js D ds
  have h := fourOfTab hx.1 e (by
    intro k ka kb kj ki
    exact hx.2.2 k ki (by simp [se,ka,kb,kj]))
  have h' : four (x i) (x j) (x a) (x b) := h.cd.bc.ab.cd.bc
  have h'' := h'.replace (X:=D) (Y:=(x i ∪ x j) \ D) disjoint_sdiff
    (union_sdiff_of_subset ds)
  have box : four (x a) (x b) D ((x i ∪ x j) \ D) := h''.bc.ab.cd.bc
  by_contra! bad
  apply safe (by omega)
  exact blocked.startBoth hu e box (hx.2.1 _ as') (hx.2.1 _ bs)
    (fun t => bad.1 (toFree e se t)) (fun t => bad.2 (toFree e se t))
