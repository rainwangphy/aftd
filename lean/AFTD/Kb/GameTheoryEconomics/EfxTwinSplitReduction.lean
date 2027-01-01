import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinEnlargement
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_split_reduction

Topic: fair_division   Node: f350acdb47d8

Provenance: helper lemma. OP-7, IN-3872. Conditional reduction for a repeated cutter. The three voting implications in the hypotheses are motivated by arXiv:2612.45371 Proposition D.3. The paper does not state the repeated-row result.

Write τ for the largest one-good deletion value, with value zero at the empty set. In a five-part partition a seated helper passes the deletion tests against all other slots. Three sets are free if two distinct helpers are seated at the other slots. A helper backs A against B,T if A meets the larger of her full value of T and her deletion value of B, and every deletion of T is worth at most some deletion of A. Suppose three helpers and twins with common row w have positive additive values and there is no complete EFX allocation. No three free sets all beat T for w. Both A and B beat T but none of their deletions does, measured by w. Assume all three of the following voting implications. If two helpers could take T against deletions of A and B then either A and B can be left free with all three helpers seated, or T can be enlarged leaving the three sets free. If two helpers value A at least as highly as T and as every deletion of B then either B,T can be left free with all three helpers seated, or A can be enlarged leaving the three sets free. In this second implication each seated helper must receive at least her value of T. Assume also this second implication after interchanging A and B. Then either the full-coverage conclusion of efx_twin_critical_coverage holds or the three helpers split as follows. One backs A alone and prefers a deletion of A to T, another backs B alone and prefers a deletion of B to T, and the last backs neither and prefers T weakly to every deletion of either set.
-/

set_option maxHeartbeats 800000
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T U : Bag m} {a b c : I}

def Both (s : I → Prop) := ∃ a b, a ≠ b ∧ s a ∧ s b
def Ordinary (u : Rows m) (A B : Bag m) :=
  ∃ a b c P Q R, Apart a b c ∧ Two u a b P Q R A B ∧ OK (u c) R A B P Q
def ReverseVote (u : Rows m) (A B T : Bag m) :=
  Both (fun i => Active (u i) A B T) → Fill u B T ∨ ∃ U, A ⊂ U ∧ Reach u U B T
def Votes (u : Rows m) (A B T : Bag m) :=
  (Both (fun i => Seat (u i) T A B) → Ordinary u A B ∨ ∃ U, T ⊂ U ∧ Free u A B U) ∧
    ReverseVote u A B T ∧ ReverseVote u B A T

def SplitVotes (u : Rows m) (A B T : Bag m) :=
  ∃ a b c, Apart a b c ∧
    (¬Pass (u a) T A ∧ Backs (u a) A B T ∧ ¬Backs (u a) B A T) ∧
    (¬Pass (u b) T B ∧ Backs (u b) B A T ∧ ¬Backs (u b) A B T) ∧
    (Seat (u c) T A B ∧ ¬Backs (u c) A B T ∧ ¬Backs (u c) B A T)

lemma noOrdinary (hw : Pos w) (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A)
    (cb : Clean w T B) (no : ¬Solved u w) : ¬Ordinary u A B := by
  rintro ⟨a,b,c,P,Q,R,d,e,h⟩
  have p : EfxTwin.V w P ≤ EfxTwin.V w T := by
    by_contra! bad
    exact cap P A B ⟨_,_,_,_,swapHolder d e h⟩ bad ca.1 cb.1
  have q : EfxTwin.V w Q ≤ EfxTwin.V w T := by
    by_contra! bad
    exact cap Q A B ⟨_,_,_,_,swapHolder ⟨d.1.symm,d.2.2,d.2.1⟩ e.rev
      ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩⟩ bad ca.1 cb.1
  have r : EfxTwin.V w R ≤ EfxTwin.V w T := by
    by_contra! bad
    exact cap R A B ⟨_,_,_,_,e⟩ bad ca.1 cb.1
  have ok (D E : Bag m) (de : Clean w T D) (ed : Clean w T E) : OK w D R E P Q :=
    ⟨pass_le hw (r.trans de.1.le),fun g hg => (ed.2 g hg).trans de.1.le,
      pass_le hw (p.trans de.1.le),pass_le hw (q.trans de.1.le)⟩
  exact no ⟨a,b,c,P,Q,R,A,B,d,e,h,ok A B ca cb,ok B A cb ca⟩

lemma picks (pf : Pos f) (t : ¬Pass f T A) (ab : Pass f A B) : Backs f A B T := by
  unfold Pass at t
  push Not at t
  obtain ⟨x,hx,e⟩ := t
  exact ⟨⟨e.le.trans ((sm pf).monotone (erase_subset _ _)),ab⟩,
    fun _ _ => ⟨x,hx,((sm pf).monotone (erase_subset _ _)).trans e.le⟩⟩

lemma oneOf (pf : Pos f) :
    (¬Pass f T A ∧ Backs f A B T) ∨ (¬Pass f T B ∧ Backs f B A T) ∨ Seat f T A B := by
  by_cases a : Pass f T A
  · by_cases b : Pass f T B
    · exact .inr (.inr ⟨a,b⟩)
    have v : EfxTwin.V f T ≤ EfxTwin.V f B := le_of_not_gt fun e => b (pass_le pf e.le)
    exact .inr (.inl ⟨b,picks pf b (fun x hx => (a x hx).trans v)⟩)
  by_cases ab : Pass f A B
  · exact .inl ⟨a,picks pf a ab⟩
  have v : EfxTwin.V f T ≤ EfxTwin.V f A := le_of_not_gt fun e => a (pass_le pf e.le)
  have b : ¬Pass f T B := fun e => ab (fun x hx => (e x hx).trans v)
  have ba : EfxTwin.V f A ≤ EfxTwin.V f B := le_of_not_gt fun e => ab (pass_le pf e.le)
  exact .inr (.inl ⟨b,picks pf b (pass_le pf ba)⟩)

lemma distinctThree (x y z : I → Prop) (d : ∀ i, x i ∨ y i ∨ z i)
    (nx : ¬Both x) (ny : ¬Both y) (nz : ¬Both z) :
    ∃ a b c, Apart a b c ∧ x a ∧ y b ∧ z c := by
  classical
  let ok (i k : I) := if k = 0 then x i else if k = 1 then y i else z i
  have choose (i) : ∃ k, ok i k := by
    rcases d i with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  choose k hk using choose
  have inj : Function.Injective k := by
    intro i j e
    by_contra ne
    have a := hk i
    rw [e] at a
    have b := hk j
    unfold ok at a b
    split at a <;> rename_i h <;> simp only [h,if_true,if_false] at b
    · exact nx ⟨i,j,ne,a,b⟩
    split at a <;> rename_i t <;> simp only [t,if_true,if_false] at b
    · exact ny ⟨i,j,ne,a,b⟩
    · exact nz ⟨i,j,ne,a,b⟩
  have sur := Finite.injective_iff_surjective.mp inj
  obtain ⟨a,ha⟩ := sur 0
  obtain ⟨b,hb⟩ := sur 1
  obtain ⟨c,hc⟩ := sur 2
  have xa := hk a
  have yb := hk b
  have zc := hk c
  rw [ha] at xa
  rw [hb] at yb
  rw [hc] at zc
  refine ⟨a,b,c,⟨?_,?_,?_⟩,xa,yb,zc⟩ <;> intro e <;> subst_vars <;> grind

lemma splitCase (hu : ∀ i, Pos (u i))
    (x : ¬Both (fun i => Backs (u i) A B T))
    (y : ¬Both (fun i => Backs (u i) B A T))
    (z : ¬Both (fun i => Seat (u i) T A B)) : SplitVotes u A B T := by
  obtain ⟨i,j,k,h,p,q,r⟩ := distinctThree
    (fun i => ¬Pass (u i) T A ∧ Backs (u i) A B T)
    (fun i => ¬Pass (u i) T B ∧ Backs (u i) B A T)
    (fun i => Seat (u i) T A B) (fun i => oneOf (hu i))
    (by rintro ⟨a,b,n,s,t⟩;exact x ⟨a,b,n,s.2,t.2⟩)
    (by rintro ⟨a,b,n,s,t⟩;exact y ⟨a,b,n,s.2,t.2⟩) z
  exact ⟨i,j,k,h,⟨p.1,p.2,fun e => y ⟨i,j,h.1,e,q.2⟩⟩,
    ⟨q.1,q.2,fun e => x ⟨i,j,h.1,p.2,e⟩⟩,r,
    fun e => x ⟨i,k,h.2.1,p.2,e⟩,fun e => y ⟨j,k,h.2.2,q.2,e⟩⟩

lemma noBoth (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (v : ReverseVote u A B T) (no : ¬Fill u B T) :
    ¬Both (fun i => Backs (u i) A B T) := by
  rintro ⟨a,b,ne,p,q⟩
  rcases v ⟨a,b,ne,p.1,q.1⟩ with e|⟨U,s,r⟩
  · exact no e
  exact no (grow hw hu cap ca.1 cb.1 ne p q s r)
def Covered (u : Rows m) (w : Row m) (T : Bag m) :=
  ∃ (R : Finset (Fin m)) (σ : Fin m → Fin 5), Clean w T R ∧
    bundle_of σ 3 = R ∧ bundle_of σ 4 = T ∧
    ∀ i : Fin 3, EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (bundle_of σ (idx i)) ∧
      efx_seated ![u 0,u 1,u 2,w,w] σ (idx i)

lemma completeLabel (cb : Clean w T B) (fill : Fill u B T) : Covered u w T := by
  obtain ⟨a,b,c,P,Q,U,abc,⟨⟨_,e,p,q⟩,pt,qt⟩,ut,o⟩ := fill
  let label : Fin 5 → Fin 5 := ![idx a,idx b,idx c,3,4]
  let X : Fin 5 → Bag m := ![P,Q,U,B,T]
  have inj : Function.Injective label := by
    have all : ∀ i j k : I, Apart i j k →
        ∀ l r : Fin 5, (![idx i,idx j,idx k,3,4] : Fin 5 → Fin 5) l =
          (![idx i,idx j,idx k,3,4] : Fin 5 → Fin 5) r → l = r := by
      unfold Apart
      decide
    exact fun i j => all a b c abc i j
  have par : is_partial_allocation X := by
    intro i j ne
    unfold X
    unfold Pack at e
    fin_cases i <;> fin_cases j <;> simp [Fin.zero_eta,Fin.reduceFinMk] at ne ⊢ <;> tauto
  have cov (g) : ∃ i, g ∈ X i := by
    have l : g ∈ P ∪ Q ∪ U ∪ B ∪ T := by
      rw [e.2.2.2.2.2.2.2.2.2.2]
      exact mem_univ _
    simp only [mem_union] at l
    rcases l with (((k|k)|k)|k)|k
    · exact ⟨0,k⟩
    · exact ⟨1,k⟩
    · exact ⟨2,k⟩
    · exact ⟨3,k⟩
    · exact ⟨4,k⟩
  choose s hs using cov
  let σ := fun g => label (s g)
  have eq (i) : bundle_of σ (label i) = X i := by
    ext g
    constructor
    · intro hg
      have h := inj (show label (s g) = label i from (mem_filter.mp hg).2)
      exact h ▸ hs g
    intro hg
    refine mem_filter.mpr ⟨mem_univ _,congrArg label ?_⟩
    by_contra h
    exact disjoint_left.mp (par _ _ h) (hs g) hg
  refine ⟨B,σ,cb,eq 3,eq 4,?_⟩
  have ok (i : I) (k : Fin 5) (ik : idx i = label k)
      (tv : EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X k))
      (safe : ∀ j, j ≠ k → Pass (u i) (X k) (X j)) :
      EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (bundle_of σ (idx i)) ∧ efx_seated (profile u w) σ (idx i) := by
    constructor
    · rwa [ik,eq]
    intro j ne
    obtain ⟨l,rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
    rw [row,ik,eq,eq]
    exact safe l (fun h => ne (ik.trans (congrArg label h.symm)))
  intro i
  rcases EfxThird.all3 abc.1 abc.2.1 abc.2.2 i with rfl|rfl|rfl
  · refine ok _ 0 rfl pt ?_
    intro j z
    fin_cases j
    · exact (z rfl).elim
    · exact p.1
    · exact p.2.1
    · exact p.2.2.1
    · exact p.2.2.2
  · refine ok _ 1 rfl qt ?_
    intro j z
    fin_cases j
    · exact q.1
    · exact (z rfl).elim
    · exact q.2.1
    · exact q.2.2.1
    · exact q.2.2.2
  · refine ok _ 2 rfl ut ?_
    intro j z
    fin_cases j
    · exact o.2.2.1
    · exact o.2.2.2
    · exact (z rfl).elim
    · exact o.1
    · exact o.2.1

end EfxThreeFree

open EfxThreeFree EfxTwin

theorem efx_twin_split_reduction {m : ℕ} (u : Fin 3 → Fin m → ℝ) (w : Fin m → ℝ)
    (A B T : Finset (Fin m)) (hu : ∀ i g, 0 < u i g) (hw : ∀ g, 0 < w g)
    (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (no : ¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ) (vote : Votes u A B T) :
    Covered u w T ∨ SplitVotes u A B T := by
  by_cases fa : Fill u A T
  · exact Or.inl (completeLabel ca fa)
  by_cases fb : Fill u B T
  · exact Or.inl (completeLabel cb fb)
  refine Or.inr (splitCase hu (noBoth hw hu cap ca cb vote.2.1 fb)
    (noBoth hw hu cap cb ca vote.2.2 fa) ?_)
  intro both
  rcases vote.1 both with e|⟨U,s,r⟩
  · exact noOrdinary hw cap ca cb (fun p => no (EfxThreeFree.real p)) e
  exact cap A B U r ca.1 cb.1 (sm hw s)
