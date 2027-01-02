import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeat
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_three_high_sets

Topic: fair_division   Node: c40c2b8efab9

Provenance: helper lemma. OP-7, IN-3967. A three-set alternative at the four-set bound of efx_twin_three_reserves. The remaining seat need only be acceptable to one helper. Reuse the paid cut from efx_twin_high_seat.

There are three positive additive helper rows and two copies of a positive additive row w. Call three sets free if two helpers divide their complement in mutual EFX covering all deletions of the three sets. No free triple has all three w values above w(T). Partition the goods into L,T,A,B,J with each of A,B,J worth more than T for w and each deletion worth at most T. Some helper can take L against the four others on deletion. Then either all five agents have a complete EFX allocation or one helper can take L and both others insist on the same one of A,B,J. Each values some single deletion of this set strictly above the full values of the other two high sets, full T and every one-good deletion of L. Their chosen deletions may differ. The holder of L may change.
-/

set_option maxHeartbeats 1400000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w f : Row m} {T A B J L : Bag m} {a b c j : I}

def Refuses (f : Row m) (L T A B J : Bag m) :=
  ¬ Covers f T A B J ∧ ∀ g ∈ L, ¬ Covers f (L.erase g) A B J

def Insists (f : Row m) (L T A B J : Bag m) :=
  ∃ g ∈ A, max (EfxTwin.V f T) (max (EfxTwin.V f B) (EfxTwin.V f J)) <
    EfxTwin.V f (A.erase g) ∧ ∀ x ∈ L, EfxTwin.V f (L.erase x) < EfxTwin.V f (A.erase g)

lemma Refuses.sw (r : Refuses f L T A B J) : Refuses f L T B A J :=
  ⟨fun h => r.1 ⟨h.2.1,h.1,h.2.2⟩,fun g hg h => r.2 g hg ⟨h.2.1,h.1,h.2.2⟩⟩

lemma Refuses.rot (r : Refuses f L T A B J) : Refuses f L T J A B :=
  ⟨fun h => r.1 ⟨h.2.1,h.2.2,h.1⟩,fun g hg h => r.2 g hg ⟨h.2.1,h.2.2,h.1⟩⟩

lemma findHolder (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (cj : Clean w T J)
    (e : Pack L T A B J) (old : OK (u j) L T A B J) :
    ∃ b, OK (u b) L T A B J ∧ ∀ a, a ≠ b → Refuses (u a) L T A B J := by
  by_cases h : ∃ b g, g ∈ L ∧ OK (u b) (L.erase g) J A B T
  · obtain ⟨b,g,gl,p⟩ := h
    obtain ⟨hl,cut⟩ := paidCut hu hw cap ca.1 cb.1 cj.1 e gl Subset.rfl p
    exact ⟨b,hl,fun a ne => exclusive hu hw cap e ca.1 cb.1 cj.1 hl ne cut⟩
  refine ⟨j,old,?_⟩
  intro a ne
  have low (g) (hg : g ∈ L) (p : Covers (u a) (L.erase g) A B J) :
      EfxTwin.V (u a) (L.erase g) < EfxTwin.V (u a) T := by
    by_contra! bad
    exact h ⟨a,g,hg,p.2.2,p.1,p.2.1,pass_le (hu a) bad⟩
  have nt : ¬ Covers (u a) T A B J := by
    intro t
    have tl : Pass (u a) T L := by
      intro g hg
      by_contra! up
      exact (low g hg ⟨fun z hz => (t.1 z hz).trans up.le,fun z hz => (t.2.1 z hz).trans up.le,
        fun z hz => (t.2.2 z hz).trans up.le⟩).not_ge up.le
    exact cap A B J ⟨j,a,L,T,ne.symm,e,old,tl,t⟩ ca.1 cb.1 cj.1
  refine ⟨nt,?_⟩
  intro g hg p
  have le := (low g hg p).le
  exact nt ⟨fun z hz => (p.1 z hz).trans le,fun z hz => (p.2.1 z hz).trans le,
    fun z hz => (p.2.2 z hz).trans le⟩

lemma Refuses.choose (r : Refuses f L T A B J) (pf : Pos f)
    (l : EfxTwin.V f B ≤ EfxTwin.V f A) (q : EfxTwin.V f J ≤ EfxTwin.V f A) :
    OK f A B J T L := by
  have h := adv pf r.1 r.2 A ⟨pass_le pf le_rfl,pass_le pf l,pass_le pf q⟩
  exact ⟨pass_le pf l,pass_le pf q,pass_le pf h.1.le,h.2⟩

lemma insistOn (pf : Pos f) (r : Refuses f L T A B J)
    (nb : ¬ OK f B A J T L) (nj : ¬ OK f J A B T L) :
    Insists f L T A B J ∧ OK f A B J T L := by
  obtain ⟨p,ok⟩ := dropPrice pf r.1 r.2 nb nj
  have high : max (EfxTwin.V f T) (max (EfxTwin.V f B) (EfxTwin.V f J)) < price f T A := by
    have t := lt_of_le_of_lt (lePrice (f:=f) (T:=T) (A:=J)) p
    by_contra! x
    rcases le_total (EfxTwin.V f B) (EfxTwin.V f J) with bj|jb
    · rw [max_eq_right bj] at x
      have lj : price f T A ≤ EfxTwin.V f J := (le_max_iff.mp x).resolve_left (not_le.mpr t)
      have y : Covers f J A B J :=
        ⟨fun _ hg => (erasePrice hg).trans lj,pass_le pf bj,pass_le pf le_rfl⟩
      obtain ⟨z,h⟩ := adv pf r.1 r.2 J y
      exact nj ⟨y.1,y.2.1,pass_le pf z.le,h⟩
    rw [max_eq_left jb] at x
    have lb : price f T A ≤ EfxTwin.V f B := (le_max_iff.mp x).resolve_left (not_le.mpr t)
    have y : Covers f B A B J :=
      ⟨fun _ hg => (erasePrice hg).trans lb,pass_le pf le_rfl,pass_le pf jb⟩
    obtain ⟨z,h⟩ := adv pf r.1 r.2 B y
    exact nb ⟨y.1,y.2.2,pass_le pf z.le,h⟩
  have g : ∃ z ∈ A, price f T A ≤ EfxTwin.V f (A.erase z) := by
    have m0 := max'_mem (insert (EfxTwin.V f T) (A.image (fun z => EfxTwin.V f (A.erase z))))
      (insert_nonempty _ _)
    change price f T A ∈ _ at m0
    rcases mem_insert.mp m0 with eq|h
    · exact ((max_lt_iff.mp high).1.ne eq.symm).elim
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    exact ⟨z,hz,eq.ge⟩
  obtain ⟨z,hz,k⟩ := g
  have top := high.trans_le k
  have pay := max_lt_iff.mp (max_lt_iff.mp top).2
  have y : Covers f (A.erase z) A B J :=
    ⟨fun _ hx => (erasePrice hx).trans k,pass_le pf pay.1.le,pass_le pf pay.2.le⟩
  refine ⟨⟨z,hz,top,?_⟩,ok⟩
  intro x hx
  by_contra! lo
  exact r.2 x hx ⟨fun _ h => (y.1 _ h).trans lo,fun _ h => (y.2.1 _ h).trans lo,
    fun _ h => (y.2.2 _ h).trans lo⟩

lemma mustMatch (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (cj : Clean w T J)
    (e : Pack L T A B J) (no : ¬ Solved u w)
    (d : Apart a b c) (hold : OK (u b) L T A B J)
    (ra : Refuses (u a) L T A B J) (hc : OK (u c) A B J T L) :
    Insists (u a) L T A B J ∧ OK (u a) A B J T L := by
  have clean := cleanL hu hw cap e ca.1 cb.1 cj.1
  have rev : Apart c b a := ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩
  apply insistOn (hu a) ra
  · exact fun ob => no (finish hw rev e ca cb cj clean hold hc ob)
  intro oj
  exact no (finish hw rev (packSwap (packRot (packRot e))) ca cj cb clean
    ⟨hold.1,hold.2.1,hold.2.2.2,hold.2.2.1⟩ ⟨hc.2.1,hc.1,hc.2.2⟩ oj)

lemma matchPair (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (cj : Clean w T J)
    (e : Pack L T A B J) (no : ¬ Solved u w)
    (d : Apart a b c) (hold : OK (u b) L T A B J)
    (ra : Refuses (u a) L T A B J) (rc : Refuses (u c) L T A B J)
    (x : EfxTwin.V (u c) B ≤ EfxTwin.V (u c) A)
    (y : EfxTwin.V (u c) J ≤ EfxTwin.V (u c) A) :
    Insists (u a) L T A B J ∧ Insists (u c) L T A B J := by
  obtain ⟨fa,oa⟩ := mustMatch hu hw cap ca cb cj e no d hold ra (rc.choose (hu c) x y)
  exact ⟨fa,(mustMatch hu hw cap ca cb cj e no ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩ hold rc oa).1⟩
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_three_high_sets {m : ℕ} {u : Rows m} {w : Row m} {L T A B J : Bag m} {j : I}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (cj : Clean w T J)
    (e : Pack L T A B J) (old : OK (u j) L T A B J) :
    (∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ) ∨
    ∃ a b c, Apart a b c ∧ OK (u b) L T A B J ∧
      ((Insists (u a) L T A B J ∧ Insists (u c) L T A B J) ∨
       (Insists (u a) L T B A J ∧ Insists (u c) L T B A J) ∨
       (Insists (u a) L T J A B ∧ Insists (u c) L T J A B)) := by
  by_cases yes : Solved u w
  · exact .inl (EfxThreeFree.real yes)
  obtain ⟨b,hold,r⟩ := findHolder hu hw cap ca cb cj e old
  obtain ⟨a,ab⟩ := exists_ne b
  obtain ⟨c,ac,bc⟩ := EfxThird.three _ _ ab
  have d : Apart a b c := ⟨ab,ac,bc⟩
  have ra := r a ab
  have rc := r c bc.symm
  refine .inr ⟨a,b,c,d,hold,?_⟩
  have top : (EfxTwin.V (u c) B ≤ EfxTwin.V (u c) A ∧ EfxTwin.V (u c) J ≤ EfxTwin.V (u c) A) ∨
      (EfxTwin.V (u c) A ≤ EfxTwin.V (u c) B ∧ EfxTwin.V (u c) J ≤ EfxTwin.V (u c) B) ∨
      (EfxTwin.V (u c) A ≤ EfxTwin.V (u c) J ∧ EfxTwin.V (u c) B ≤ EfxTwin.V (u c) J) := by
    rcases le_total (EfxTwin.V (u c) A) (EfxTwin.V (u c) B) with h|h <;>
      rcases le_total (EfxTwin.V (u c) A) (EfxTwin.V (u c) J) with t|t <;>
      rcases le_total (EfxTwin.V (u c) B) (EfxTwin.V (u c) J) with p|p <;> grind
  rcases top with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact .inl (matchPair hu hw cap ca cb cj e yes d hold ra rc x y)
  · exact .inr (.inl (matchPair hu hw cap cb ca cj (packSwap e) yes d
      ⟨hold.1,hold.2.2.1,hold.2.1,hold.2.2.2⟩ ra.sw rc.sw x y))
  exact .inr (.inr (matchPair hu hw cap cj ca cb (packRot (packRot e)) yes d
    ⟨hold.1,hold.2.2.2,hold.2.1,hold.2.2.1⟩ ra.rot rc.rot x y))
