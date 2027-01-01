import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_bonus_replacement

Topic: fair_division   Node: 793ccef707dc

Provenance: helper lemma. OP-7, IN-3872. Apply the ordinary voting implication motivated by arXiv:2612.45371 Proposition D.3 after distributing one helper’s deletion deficit across the threshold bundle. The voting implication is an explicit hypothesis.

There are three helpers and two copies of w, with positive additive values and no complete EFX allocation. A helper is seated when she passes every deletion test against all four other slots. Three bundles are free when two distinct helpers can be seated at the other slots of a partition. No three free bundles all beat T for w. A and B beat T for w, but no deletion of either does. At A,B,T at least one pair of seated helpers strictly prefers their own bundles to all three free sets. For every seating the missing helper prefers some occupied deletion to all three free sets. Suppose w and helper i have distinct subset sums, and at T another helper covers deletions of both A and B while i fails this test. Add nonnegative bonuses to i on T, totaling exactly the shortfall to her largest deletion value of A and B. Assume the ordinary vote for the modified rows. The ordinary vote says that in the presence of such a strict pair and such blocking of every missing helper, if two helpers cover deletions of A and B at T, either the three helpers can be seated with A and B free or some strict enlargement of T is free with A and B. Then in the original profile A,B and some Y are free, with the two other helpers seated. Y receives positive bonus, is worth less than T to the twins and more than T to i, and even counting bonuses i values Y at least as much as T. With the bonuses i is seated at Y.
-/

set_option maxHeartbeats 800000
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f s : Row m} {u : Rows m} {P Q A B T Y : Bag m} {a b c i j : I}

def raiseAt (u : Rows m) (i : I) (s : Row m) : Rows m :=
  fun j g => if j = i then u j g + s g else u j g

def Bonus (s : Row m) (f : Row m) (A B T : Bag m) :=
  (∀ g, 0 ≤ s g) ∧ (∀ g, g ∉ T → s g = 0) ∧
    EfxTwin.V f T + EfxTwin.V s T = max (price f T A) (price f T B)

def Pick (u : Rows m) (w : Row m) (A B T : Bag m) (i : I) (s : Row m) :=
  ∃ a b P Q Y, Apart a b i ∧ Two u a b P Q A B Y ∧
    0 < EfxTwin.V s Y ∧ EfxTwin.V w Y < EfxTwin.V w T ∧ EfxTwin.V (u i) T < EfxTwin.V (u i) Y ∧
    EfxTwin.V (u i) T + EfxTwin.V s T ≤ EfxTwin.V (u i) Y + EfxTwin.V s Y ∧
    OK (raiseAt u i s i) Y A B P Q

def PairVote (u : Rows m) (A B T : Bag m) :=
  Block u A B T → (∃ a b, Strong u a b A B T) →
    Both (fun j => Seat (u j) T A B) → Ordinary u A B ∨ ∃ U, T ⊂ U ∧ Free u A B U

lemma raiseEq (u : Rows m) (i : I) (s : Row m) (D : Bag m) :
    EfxTwin.V (raiseAt u i s i) D = EfxTwin.V (u i) D + EfxTwin.V s D := by
  simp [raiseAt,EfxTwin.V,additive_valuation,sum_add_distrib]

lemma sameRow (u : Rows m) (s : Row m) (h : j ≠ i) : raiseAt u i s j = u j := by
  funext g
  exact if_neg h

lemma Bonus.mono (h : Bonus s (u i) A B T) (j : I) (D : Bag m) :
    EfxTwin.V (u j) D ≤ EfxTwin.V (raiseAt u i s j) D := by
  by_cases e : j = i
  · subst j
    rw [raiseEq]
    exact le_add_of_nonneg_right (sum_nonneg (fun g _ => h.1 g))
  rw [sameRow u s e]

lemma Bonus.off (h : Bonus s (u i) A B T) (j : I) (d : Disjoint Y T) :
    EfxTwin.V (raiseAt u i s j) Y = EfxTwin.V (u j) Y := by
  by_cases e : j = i
  · subst j
    rw [raiseEq,show EfxTwin.V s Y = 0 from sum_eq_zero (fun g hg => h.2.1 g (disjoint_left.mp d hg)),add_zero]
  rw [sameRow u s e]

lemma Bonus.down (h : Bonus s (u i) A B T) (j : I)
    (z : EfxTwin.V (raiseAt u i s j) Y = EfxTwin.V (u j) Y)
    (r : Pass (raiseAt u i s j) Y P) : Pass (u j) Y P := by
  intro g hg
  exact (h.mono j _).trans ((r g hg).trans z.le)

lemma Bonus.downTwo (h : Bonus s (u i) A B T) {U : Bag m}
    (d : Two (raiseAt u i s) a b P Q A B U) (sub : T ⊆ U) : Two u a b P Q A B U := by
  obtain ⟨ab,e,p,q⟩ := d
  have l := h.off a (e.2.2.2.1.mono_right sub)
  have r := h.off b (e.2.2.2.2.2.2.1.mono_right sub)
  exact ⟨ab,e,⟨h.down a l p.1,h.down a l p.2.1,h.down a l p.2.2.1,h.down a l p.2.2.2⟩,
    h.down b r q.1,h.down b r q.2.1,h.down b r q.2.2.1,h.down b r q.2.2.2⟩

lemma Bonus.barEq (h : Bonus s (u i) A B T) (hu : ∀ j, Pos (u j)) (j : I)
    (da : Disjoint A T) (db : Disjoint B T) : bar (raiseAt u i s j) A B T = bar (u j) A B T := by
  by_cases e : j = i
  · subst j
    unfold bar
    rw [h.off i da,h.off i db,raiseEq,h.2.2]
    let d := bar (u i) A B T
    have ta : EfxTwin.V (u i) T ≤ d := (le_max_right _ _).trans (le_max_right _ _)
    have pa : price (u i) T A ≤ d :=
      priceLe ta (fun g _ => ((sm (hu i)).monotone (erase_subset g A)).trans (le_max_left _ _))
    have pb : price (u i) T B ≤ d := priceLe ta (fun g _ =>
      ((sm (hu i)).monotone (erase_subset g B)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    exact le_antisymm (max_le (le_max_left _ _)
      (max_le ((le_max_left _ _).trans (le_max_right _ _)) (max_le pa pb)))
      (max_le_max le_rfl (max_le_max le_rfl (lePrice.trans (le_max_left _ _))))
  rw [sameRow u s e]

lemma Bonus.block (h : Bonus s (u i) A B T) (hu : ∀ j, Pos (u j))
    (bl : Block u A B T) : Block (raiseAt u i s) A B T := by
  intro a b c P Q abc d
  obtain ⟨D,k,g,hg,p⟩ := bl a b c P Q abc (h.downTwo d Subset.rfl)
  have e := d.2.1
  refine ⟨D,k,g,hg,?_⟩
  change bar (raiseAt u i s c) A B T < _
  rw [h.barEq hu c e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1]
  exact p.trans_le (h.mono c _)

lemma Bonus.pair (h : Bonus s (u i) A B T) (hu : ∀ j, Pos (u j))
    (st : ∃ a b, Strong u a b A B T) : ∃ a b, Strong (raiseAt u i s) a b A B T := by
  obtain ⟨a,b,P,Q,⟨ab,e,p,q⟩,x,y⟩ := st
  have newPos (k : I) : Pos (raiseAt u i s k) := by
    intro g
    unfold raiseAt
    split
    · exact add_pos_of_pos_of_nonneg (hu k _) (h.1 _)
    exact hu k _
  have l := h.off a e.2.2.2.1
  have r := h.off b e.2.2.2.2.2.2.1
  have px : bar (raiseAt u i s a) A B T < EfxTwin.V (raiseAt u i s a) P := by
    rwa [h.barEq hu a e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1,l]
  have qy : bar (raiseAt u i s b) A B T < EfxTwin.V (raiseAt u i s b) Q := by
    rwa [h.barEq hu b e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1,r]
  refine ⟨a,b,P,Q,⟨ab,e,barOK (newPos a) px.le ?_,barOK (newPos b) qy.le ?_⟩,px,qy⟩
  · intro g hg
    rw [h.off a (e.2.2.2.2.2.2.1.mono_left (erase_subset _ _)),l]
    exact p.1 g hg
  · intro g hg
    rw [h.off b (e.2.2.2.1.mono_left (erase_subset _ _)),r]
    exact q.1 g hg

lemma labelThird (d : Ordinary u A B) (i : I) :
    ∃ a b P Q Y, Apart a b i ∧ Two u a b P Q Y A B ∧ OK (u i) Y A B P Q := by
  obtain ⟨a,b,c,P,Q,Y,abc,e,o⟩ := d
  rcases EfxThird.all3 abc.1 abc.2.1 abc.2.2 i with h|h|h
  · rw [h]
    obtain ⟨p,q,r,t⟩ := e.2.2.1
    exact ⟨c,b,Y,Q,P,⟨abc.2.2.symm,abc.2.1.symm,abc.1.symm⟩,swapHolder abc e o,r,t,q,p⟩
  · rw [h]
    obtain ⟨p,q,r,t⟩ := e.2.2.2
    exact ⟨c,a,Y,P,Q,⟨abc.2.1.symm,abc.2.2.symm,abc.1⟩,swapHolder
      ⟨abc.1.symm,abc.2.2,abc.2.1⟩ e.rev ⟨o.1,o.2.1,o.2.2.2,o.2.2.1⟩,r,t,q,p⟩
  rw [h]
  exact ⟨_,_,_,_,_,abc,e,o⟩

lemma Bonus.paid (h : Bonus s (u i) A B T) (short : ¬Seat (u i) T A B)
    (e : OK (raiseAt u i s i) Y A B P Q) :
    EfxTwin.V (u i) T + EfxTwin.V s T ≤ EfxTwin.V (u i) Y + EfxTwin.V s Y := by
  have lt : EfxTwin.V (u i) T < EfxTwin.V (raiseAt u i s i) Y := by
    by_contra! k
    exact short ⟨fun g hg => (h.mono i _).trans ((e.1 g hg).trans k),
      fun g hg => (h.mono i _).trans ((e.2.1 g hg).trans k)⟩
  rw [h.2.2,←raiseEq]
  exact max_le (priceLe lt.le (fun g hg => (h.mono i _).trans (e.1 g hg)))
    (priceLe lt.le (fun g hg => (h.mono i _).trans (e.2.1 g hg)))

lemma Bonus.receipt (h : Bonus s (u i) A B T) (hu : ∀ j, Pos (u j)) (hw : Pos w)
    (inj : Function.Injective (EfxTwin.V w)) (ii : Function.Injective (EfxTwin.V (u i)))
    (no : ¬Solved u w) (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (bl : Block u A B T) (short : ¬Seat (u i) T A B)
    (d : Ordinary (raiseAt u i s) A B) : Pick u w A B T i s := by
  obtain ⟨a,b,P,Q,Y,abi,e,o⟩ := labelThird d i
  have t : Two u a b P Q Y A B := by
    obtain ⟨ne,p,oa,ob⟩ := e
    rw [sameRow u s abi.2.1] at oa
    rw [sameRow u s abi.2.2] at ob
    exact ⟨ne,p,oa,ob⟩
  have pos : 0 < EfxTwin.V s Y := by
    by_contra! q
    have z := le_antisymm q (show 0 ≤ EfxTwin.V s Y from sum_nonneg fun g _ => h.1 g)
    have k : EfxTwin.V (raiseAt u i s i) Y = EfxTwin.V (u i) Y := by rw [raiseEq,z,add_zero]
    exact noOrdinary hw cap ca cb no ⟨a,b,i,P,Q,Y,abi,t,h.down i k o.1,h.down i k o.2.1,
      h.down i k o.2.2.1,h.down i k o.2.2.2⟩
  have neq : Y ≠ T := by
    rintro rfl
    obtain ⟨D,k,g,hg,l⟩ := bl a b i P Q abi t.rot
    have high := h.barEq hu i
    simp only [mem_insert,mem_singleton] at k
    have cover : EfxTwin.V (u i) (D.erase g) ≤ EfxTwin.V (raiseAt u i s i) Y := by
      rcases k with rfl|rfl
      · exact (h.mono i _).trans (o.2.2.1 g hg)
      · exact (h.mono i _).trans (o.2.2.2 g hg)
    have bod := t.rot.2.1
    exact l.not_ge (cover.trans (((le_max_right _ _).trans (le_max_right _ _)).trans
      (high bod.2.2.2.2.2.2.2.2.1 bod.2.2.2.2.2.2.2.2.2.1).le))
  have low : EfxTwin.V w Y < EfxTwin.V w T := lt_of_le_of_ne
    (le_of_not_gt fun k => cap A B Y ⟨a,b,P,Q,t.rot⟩ ca.1 cb.1 k) (mt (@inj Y T) neq)
  have sum := h.paid short o
  have le : EfxTwin.V s Y ≤ EfxTwin.V s T := calc
    _ ≤ EfxTwin.V s univ := sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun g _ _ => h.1 g)
    _ = EfxTwin.V s T := (sum_subset (subset_univ T) (fun g _ hg => h.2.1 g hg)).symm
  exact ⟨a,b,P,Q,Y,abi,t.rot,pos,low,lt_of_le_of_ne (by linarith)
    (fun k => neq (ii k.symm)),sum,o⟩

lemma oneReplacement (hu : ∀ j, Pos (u j)) (hw : Pos w)
    (inj : Function.Injective (EfxTwin.V w)) (ii : Function.Injective (EfxTwin.V (u i)))
    (no : ¬Solved u w) (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (bl : Block u A B T) (st : ∃ a b, Strong u a b A B T)
    (short : ¬Seat (u i) T A B) (ok : Seat (u j) T A B)
    (h : Bonus s (u i) A B T) (vote : PairVote (raiseAt u i s) A B T) :
    Pick u w A B T i s := by
  have ji : j ≠ i := fun e => short (e ▸ ok)
  have safe : Seat (raiseAt u i s i) T A B := by
    obtain ⟨a,b,P,Q,t,_,_⟩ := st
    have da := t.2.1.2.2.2.2.2.2.2.2.1
    have db := t.2.1.2.2.2.2.2.2.2.2.2.1
    constructor
    · intro g hg
      rw [h.off i (da.mono_left (erase_subset _ _)),raiseEq,h.2.2]
      exact (erasePrice hg).trans (le_max_left _ _)
    · intro g hg
      rw [h.off i (db.mono_left (erase_subset _ _)),raiseEq,h.2.2]
      exact (erasePrice hg).trans (le_max_right _ _)
  have both : Both (fun k => Seat (raiseAt u i s k) T A B) :=
    ⟨j,i,ji,by change Seat (raiseAt u i s j) T A B; rw [sameRow u s ji]; exact ok,safe⟩
  rcases vote (h.block hu bl) (h.pair hu st) both with d|⟨U,sub,a,b,P,Q,t⟩
  · exact h.receipt hu hw inj ii no cap ca cb bl short d
  exact (cap A B U ⟨a,b,P,Q,h.downTwo t sub.1⟩ ca.1 cb.1 (sm hw sub)).elim
end EfxThreeFree

open EfxThreeFree EfxTwin

theorem efx_twin_bonus_replacement {m : ℕ} (u : Fin 3 → Fin m → ℝ) (w : Fin m → ℝ)
    (A B T : Finset (Fin m)) (i j : Fin 3) (s : Fin m → ℝ)
    (hu : ∀ k g, 0 < u k g) (hw : ∀ g, 0 < w g)
    (inj : Function.Injective (additive_valuation w)) (ii : Function.Injective (additive_valuation (u i)))
    (no : ¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (bl : Block u A B T) (st : ∃ a b, Strong u a b A B T)
    (short : ¬Seat (u i) T A B) (ok : Seat (u j) T A B)
    (h : Bonus s (u i) A B T) (vote : PairVote (raiseAt u i s) A B T) :
    Pick u w A B T i s := by
  exact oneReplacement hu hw inj ii (fun p => no (EfxThreeFree.real p)) cap ca cb bl st short ok h vote
