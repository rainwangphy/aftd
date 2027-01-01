import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_enlargement

Topic: fair_division   Node: 9f5b0f7e7204

Provenance: helper lemma. OP-7, IN-3872. Enlarge one of three free bundles with a repeated cutter. Two active holders adapt the contested-slot argument of arXiv:2612.45371 Appendix D.1, then transferring a good to the threshold set uses the deletion comparison for those two holders.

Write τ for the largest one-good deletion value, with value zero at the empty set. In a five-part partition a seated helper passes the deletion tests against all other slots. Three sets are free if two distinct helpers are seated at the other slots. A helper backs A against B,T if A meets the larger of her full value of T and her deletion value of B, and every deletion of T is worth at most some deletion of A. Suppose valuations are positive additive and no three free sets all beat T for the common row w. Let A and B beat T for w. Suppose two different helpers back A. If some proper enlargement U of A is free alongside B,T with both seated helpers receiving at least their values of T, then B,T can be left free while all three helpers are seated and each receives at least her value of T.
-/

set_option maxHeartbeats 1000000
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T U : Bag m} {a b c : I}

def FullTwo (u : Rows m) (a b : I) (P Q U B T : Bag m) :=
  Two u a b P Q U B T ∧ EfxTwin.V (u a) T ≤ EfxTwin.V (u a) P ∧ EfxTwin.V (u b) T ≤ EfxTwin.V (u b) Q
def Reach (u : Rows m) (U B T : Bag m) := ∃ a b P Q, FullTwo u a b P Q U B T
def Fill (u : Rows m) (B T : Bag m) :=
  ∃ a b c P Q U, Apart a b c ∧ FullTwo u a b P Q U B T ∧
    EfxTwin.V (u c) T ≤ EfxTwin.V (u c) U ∧ OK (u c) U B T P Q
def Active (f : Row m) (U B T : Bag m) := EfxTwin.V f T ≤ EfxTwin.V f U ∧ Pass f U B

lemma FullTwo.rev (d : FullTwo u a b P Q U B T) : FullTwo u b a Q P U B T :=
  ⟨d.1.rev,d.2.2,d.2.1⟩
lemma activeOK (pf : Pos f) (act : Active f U B T) (v : EfxTwin.V f U ≤ EfxTwin.V f P)
    (p : Pass f P Q) : OK f P Q U B T :=
  ⟨p,pass_le pf v,fun g hg => (act.2 g hg).trans v,pass_le pf (act.1.trans v)⟩
lemma takeLeft (pf : Pos (u c)) (cb : c ≠ b) (d : FullTwo u a b P Q U B T)
    (act : Active (u c) U B T) (v : EfxTwin.V (u c) U ≤ EfxTwin.V (u c) P) (p : Pass (u c) P Q) :
    FullTwo u c b P Q U B T :=
  ⟨⟨cb,d.1.2.1,activeOK pf act v p,d.1.2.2.2⟩,act.1.trans v,d.2.2⟩

lemma displaced (hu : ∀ i, Pos (u i)) (no : ¬Fill u B T)
    (abc : Apart a b c) (act : Active (u c) U B T) (d : FullTwo u a b P Q U B T)
    (cant : ¬FullTwo u a c P Q U B T) :
    ∃ g ∈ P, EfxTwin.V (u c) U < EfxTwin.V (u c) (P.erase g) ∧ EfxTwin.V (u c) Q < EfxTwin.V (u c) (P.erase g) := by
  have miss : ¬(EfxTwin.V (u c) U ≤ EfxTwin.V (u c) Q ∧ Pass (u c) Q P) :=
    fun h => cant (takeLeft (hu c) abc.2.1.symm d.rev act h.1 h.2).rev
  by_cases y : EfxTwin.V (u c) U ≤ EfxTwin.V (u c) Q
  · have e : ¬ Pass (u c) Q P := fun w => miss ⟨y,w⟩
    unfold Pass at e
    push Not at e
    obtain ⟨g,hg,k⟩ := e
    exact ⟨g,hg,y.trans_lt k,k⟩
  have e : ¬ Pass (u c) U P := fun w =>
    no ⟨a,b,c,P,Q,U,abc,d,act.1,act.2,pass_le (hu c) act.1,w,pass_le (hu c) (le_of_not_ge y)⟩
  unfold Pass at e
  push Not at e
  obtain ⟨g,hg,k⟩ := e
  exact ⟨g,hg,k,(le_of_not_ge y).trans_lt k⟩

lemma cutLeft (hu : ∀ i, Pos (u i)) (no : ¬Fill u B T)
    (abc : Apart a b c) (act : Active (u c) U B T) (d : FullTwo u a b P Q U B T)
    (cant : ¬FullTwo u a c P Q U B T)
    (lo : ∀ D L, FullTwo u c b D L U B T → P.card ≤ D.card) :
    FullTwo u c b P Q U B T ∧
      ∃ X Y, Split (P ∪ Q) X Y ∧ EfxTwin.V (u c) U ≤ EfxTwin.V (u c) X ∧ EfxTwin.V (u c) U ≤ EfxTwin.V (u c) Y := by
  obtain ⟨g,hg,v,h⟩ := displaced hu no abc act d cant
  have sub := (sm (hu c)).monotone (erase_subset g P)
  refine ⟨takeLeft (hu c) abc.2.2.symm d act (v.le.trans sub) (pass_le (hu c) (h.le.trans sub)),?_⟩
  have s : Split (P ∪ Q) (P.erase g) (insert g Q) := by
    simpa [union_comm Q P] using (Split.move (S:=Q ∪ P) ⟨d.1.2.1.1.symm,rfl⟩ hg).rev
  refine ⟨_,_,s,v.le,?_⟩
  by_contra! bad
  have e := d.1.2.2.2
  have ok : OK (u b) (insert g Q) (P.erase g) U B T :=
    ⟨pass_shrink (hu b) e.1 (subset_insert _ _) (erase_subset _ _),
     pass_shrink (hu b) e.2.1 (subset_insert _ _) Subset.rfl,
     pass_shrink (hu b) e.2.2.1 (subset_insert _ _) Subset.rfl,
     pass_shrink (hu b) e.2.2.2 (subset_insert _ _) Subset.rfl⟩
  exact (card_erase_lt_of_mem hg).not_ge (lo _ _ ⟨⟨abc.2.2.symm,recut d.1.2.1 s,
    activeOK (hu c) act v.le (pass_le (hu c) (bad.le.trans v.le)),ok⟩,act.1.trans v.le,
    d.2.2.trans ((sm (hu b)).monotone (subset_insert _ _))⟩)

lemma chooseActive (hu : ∀ i, Pos (u i)) (no : ¬Fill u B T)
    (ne : a ≠ c) (aa : Active (u a) U B T) (ac : Active (u c) U B T)
    (r : Reach u U B T) : ∃ P Q, FullTwo u a c P Q U B T := by
  classical
  by_contra lost
  have deny (i j : I) (ij : i = a ∧ j = c ∨ i = c ∧ j = a) (P Q) : ¬FullTwo u i j P Q U B T := by
    intro h
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lost ⟨_,_,h⟩
    · exact lost ⟨_,_,h.rev⟩
  obtain ⟨b,ab,cb⟩ := EfxThird.three a c ne
  let R := fun D => ∃ i L, (i = a ∨ i = c) ∧ FullTwo u i b D L U B T
  have someR : (univ.filter R).Nonempty := by
    obtain ⟨i,j,P,Q,d⟩ := r
    have dist := d.1.1
    have all := EfxThird.all3 ne ab cb
    rcases all i with g|g|g <;> rcases all j with z|z|z <;> rw [g,z] at d dist <;>
      first | exact (dist rfl).elim | exact (lost ⟨_,_,d⟩).elim | exact (lost ⟨_,_,d.rev⟩).elim |
        exact ⟨P,mem_filter.mpr ⟨mem_univ _,a,Q,Or.inl rfl,d⟩⟩ |
        exact ⟨P,mem_filter.mpr ⟨mem_univ _,c,Q,Or.inr rfl,d⟩⟩ |
        exact ⟨Q,mem_filter.mpr ⟨mem_univ _,a,P,Or.inl rfl,d.rev⟩⟩ |
        exact ⟨Q,mem_filter.mpr ⟨mem_univ _,c,P,Or.inr rfl,d.rev⟩⟩
  obtain ⟨P,mem,lo⟩ := (univ.filter R).exists_min_image card someR
  obtain ⟨i,Q,ii,d⟩ := (mem_filter.mp mem).2
  obtain ⟨j,ij⟩ : ∃ j, i = a ∧ j = c ∨ i = c ∧ j = a := by
    rcases ii with h|h
    · exact ⟨c,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨a,Or.inr ⟨h,rfl⟩⟩
  have perm : (j = a ∧ i = c ∨ j = c ∧ i = a) := by tauto
  have facts : Apart i b j ∧ Active (u i) U B T ∧ Active (u j) U B T := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨⟨ab,ne,cb.symm⟩,aa,ac⟩
    · exact ⟨⟨cb,ne.symm,ab.symm⟩,ac,aa⟩
  obtain ⟨h,hi,hj⟩ := facts
  have minR (k) (hk : k = a ∨ k = c) (D L) (e : FullTwo u k b D L U B T) : P.card ≤ D.card :=
    lo D (mem_filter.mpr ⟨mem_univ _,k,L,hk,e⟩)
  obtain ⟨d',X,Y,s,x,y⟩ := cutLeft hu no h hj d (deny i j ij _ _) (minR j (by tauto))
  obtain ⟨_,M,N,t,p,q⟩ := cutLeft hu no ⟨h.2.2.symm,h.2.1.symm,h.1.symm⟩ hi d'
    (deny j i perm _ _) (minR i ii)
  obtain ⟨D,L,z,l,r,dl,ld⟩ := floorcut (s:=EfxTwin.V (u j) U) (hu i) (hu j) t p q (by linarith [s.sum (u j)])
  exact deny i j ij D L ⟨⟨h.2.1,recut d.1.2.1 z,activeOK (hu i) hi l dl,activeOK (hu j) hj r ld⟩,
    hi.1.trans l,hj.1.trans r⟩

def Backs (f : Row m) (A B T : Bag m) :=
  Active f A B T ∧ ∀ t ∈ T, ∃ x ∈ A, EfxTwin.V f (T.erase t) ≤ EfxTwin.V f (A.erase x)

lemma Backs.more (h : Backs f A B T) (pf : Pos f) (sub : A ⊆ U) : Active f U B T :=
  ⟨h.1.1.trans ((sm pf).monotone sub),pass_shrink pf h.1.2 sub Subset.rfl⟩

lemma Backs.move (h : Backs f A B T) (pf : Pos f) (sub : A ⊆ U)
    (cu : Pass f P U) (ct : EfxTwin.V f T ≤ EfxTwin.V f P) {g} (hg : g ∈ U) (ha : g ∉ A) (ht : g ∉ T) :
    Pass f P (insert g T) := by
  intro t mem
  rcases mem_insert.mp mem with rfl|mem
  · simpa [ht] using ct
  obtain ⟨x,hx,le⟩ := h.2 _ mem
  have s : insert g (A.erase x) ⊆ U.erase x := by
    exact insert_subset (mem_erase.mpr ⟨fun e => ha (e ▸ hx),hg⟩) (erase_subset_erase _ sub)
  have e : (insert g T).erase t = insert g (T.erase t) := by
    ext
    simp only [mem_erase,mem_insert]
    grind
  rw [e]
  apply le_trans _ (((sm pf).monotone s).trans (cu x (sub hx)))
  have na : g ∉ A.erase x := fun k => ha (mem_of_mem_erase k)
  have nt : g ∉ T.erase t := fun k => ht (mem_of_mem_erase k)
  simpa [EfxTwin.V,additive_valuation,na,nt] using le

lemma grow (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T))
    (ha : EfxTwin.V w T < EfxTwin.V w A) (hb : EfxTwin.V w T < EfxTwin.V w B)
    (ne : a ≠ b) (aa : Backs (u a) A B T) (ab : Backs (u b) A B T)
    (sub : A ⊂ U) (r : Reach u U B T) : Fill u B T := by
  by_contra no
  obtain ⟨P,Q,⟨_,e,op,oq⟩,pt,qt⟩ := chooseActive hu no ne
    (aa.more (hu a) sub.1) (ab.more (hu b) sub.1) r
  obtain ⟨g,hg,na⟩ := exists_of_ssubset sub
  have nt := disjoint_left.mp e.2.2.2.2.2.2.2.2.1 hg
  have p : Pack P Q (U.erase g) B (insert g T) := by
    simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ,mem_insert,mem_erase] at e ⊢
    grind
  apply cap (U.erase g) B (insert g T) _ (ha.trans_le ((sm hw).monotone (subset_erase.mpr ⟨sub.1,na⟩)))
    hb (sm hw (ssubset_insert nt))
  exact ⟨a,b,P,Q,ne,p,⟨op.1,pass_shrink (hu a) op.2.1 Subset.rfl (erase_subset _ _),op.2.2.1,
    aa.move (hu a) sub.1 op.2.1 pt hg na nt⟩,oq.1,pass_shrink (hu b) oq.2.1 Subset.rfl (erase_subset _ _),
      oq.2.2.1,ab.move (hu b) sub.1 oq.2.1 qt hg na nt⟩
end EfxThreeFree

open EfxTwin EfxThreeFree

theorem efx_twin_enlargement {m : ℕ} (u : Fin 3 → Fin m → ℝ) (w : Fin m → ℝ)
    (A B T U : Finset (Fin m)) (a b : Fin 3) (hu : ∀ i g, 0 < u i g) (hw : ∀ g, 0 < w g)
    (cap : Cap u w (EfxTwin.V w T)) (ha : EfxTwin.V w T < EfxTwin.V w A) (hb : EfxTwin.V w T < EfxTwin.V w B) (ne : a ≠ b)
    (aa : Backs (u a) A B T) (ab : Backs (u b) A B T) (sub : A ⊂ U) (r : Reach u U B T) :
    Fill u B T := by
  exact grow hw hu cap ha hb ne aa ab sub r
