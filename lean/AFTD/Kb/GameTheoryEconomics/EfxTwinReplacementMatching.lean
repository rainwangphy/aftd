import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_replacement_matching

Topic: fair_division   Node: 9a2a4e1a1dd0

Provenance: helper lemma. OP-7, IN-3967. Local consequences of the free-triple minimum in efx_twin_three_reserves, keeping both high sets and all unused goods at once. Also used in the exact comparison-row screen efx_twin_weights.

Take three positive additive helper rows and a positive comparison row w. Call three disjoint sets free if two helpers divide their complement in mutual EFX covering all three on deletion. A,B,T are free with exterior R. Call a set high if w values it above T, and clean if also no deletion is high. No free triple is entirely high. A,B are clean and at this T minimize the sum of their prices over clean pairs free with T. Each set’s price is the sum over helpers of the larger of T and that set’s maximum one-good deletion value, evaluated in the helper’s row. Two different helpers i,j hold disjoint parts X,Y of R in mutual EFX strictly above the maximum of full T and the deletion values of A,B in their respective rows. Call a set available if disjoint from X and Y and each holder covers all its deletions. The available high sets include A and B and have maximum disjoint family size two. Among disjoint pairs of them avoiding T, the original pair minimizes total price even without cleanliness. In particular any available high set disjoint from T and cheaper than A must intersect B. The symmetric condition holds as well. Furthermore, if g is outside T and T plus g is available, then every such high pair avoiding T contains g in one member and removing g makes that member no longer high.
-/

set_option maxHeartbeats 1800000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T X Y A B J L U P Q : Bag m} {i j : I}

def Available (u : Rows m) (i j : I) (X Y D : Bag m) :=
  Disjoint X D ∧ Disjoint Y D ∧ Pass (u i) X D ∧ Pass (u j) Y D

lemma Available.down (a : Available u i j X Y J) (hu : ∀ i, Pos (u i)) (s : U ⊆ J) :
    Available u i j X Y U :=
  ⟨a.1.mono_right s,a.2.1.mono_right s,pass_shrink (hu i) a.2.2.1 Subset.rfl s,
    pass_shrink (hu j) a.2.2.2 Subset.rfl s⟩

lemma leaveThree (hu : ∀ i, Pos (u i)) (d : i ≠ j)
    (xy : Disjoint X Y) (ix : Pass (u i) X Y) (jy : Pass (u j) Y X)
    (a : Available u i j X Y J) (b : Available u i j X Y L) (c : Available u i j X Y U)
    (ab : Disjoint J L) (ac : Disjoint J U) (bc : Disjoint L U) :
    Free u J L U := by
  let S := univ \ (X ∪ Y ∪ J ∪ L ∪ U)
  have ds : Disjoint (X ∪ Y) S :=
    disjoint_left.mpr fun _ e t => (mem_sdiff.mp t).2
      (mem_union_left _ (mem_union_left _ (mem_union_left _ e)))
  obtain ⟨P,Q,cut,p,q,px,qy⟩ := absorb (hu i) (hu j) xy ds ix jy
  have reg : Region (X ∪ Y ∪ S) J L U := by
    obtain ⟨xa,ya,-⟩ := a
    obtain ⟨xb,yb,-⟩ := b
    obtain ⟨xc,yc,-⟩ := c
    simp only [Region,Pack,disjoint_left,S,mem_sdiff,mem_union,mem_univ,
      notMem_empty,Finset.ext_iff] at xa ya xb yb xc yc ab ac bc ⊢
    grind
  exact ⟨i,j,P,Q,d,reg.cut cut,⟨px,fun _ z => (a.2.2.1 _ z).trans p,fun _ z => (b.2.2.1 _ z).trans p,
    fun _ z => (c.2.2.1 _ z).trans p⟩,qy,fun _ z => (a.2.2.2 _ z).trans q,
    fun _ z => (b.2.2.2 _ z).trans q,fun _ z => (c.2.2.2 _ z).trans q⟩

lemma valueMonotone (hu : ∀ i, Pos (u i)) (s : J ⊆ A) : Phi u T J ≤ Phi u T A := by
  unfold Phi
  refine sum_le_sum fun i _ => priceLe lePrice fun g hg => ?_
  exact ((sm (hu i)).monotone (erase_subset_erase g s)).trans (erasePrice (s hg))

def HighChoice (u : Rows m) (w : Row m) (i j : I) (X Y T D : Bag m) :=
  Available u i j X Y D ∧ EfxTwin.V w T < EfxTwin.V w D

def Cheapest (u : Rows m) (w : Row m) (i j : I) (X Y T A B : Bag m) :=
  ∀ J L, HighChoice u w i j X Y T J → HighChoice u w i j X Y T L →
    Disjoint J L → Disjoint J T → Disjoint L T →
    Phi u T A + Phi u T B ≤ Phi u T J + Phi u T L

lemma payMatch (hu : ∀ i, Pos (u i)) (d : i ≠ j)
    (xy : Disjoint X Y) (ix : Pass (u i) X Y) (jy : Pass (u j) Y X)
    (t : Available u i j X Y T) (mn : Minimum u w T A B) :
    Cheapest u w i j X Y T A B := by
  intro J L a b ab at' bt
  obtain ⟨P,s,cp⟩ := selectClean a.2
  obtain ⟨Q,r,cq⟩ := selectClean b.2
  have f := leaveThree hu d xy ix jy (a.1.down hu s) (b.1.down hu r) t
    ((ab.mono_left s).mono_right r) (at'.mono_left s) (bt.mono_left r)
  exact (mn.2.2.2 _ _ f cp cq).trans (add_le_add (valueMonotone hu s) (valueMonotone hu r))

def ThirdLow (u : Rows m) (w : Row m) (i j : I) (X Y T : Bag m) :=
  ∀ J L U, HighChoice u w i j X Y T J → HighChoice u w i j X Y T L →
    Available u i j X Y U → Disjoint J L → Disjoint J U → Disjoint L U →
    EfxTwin.V w U ≤ EfxTwin.V w T

lemma forcedGood (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (bound : ThirdLow u w i j X Y T)
    (a : HighChoice u w i j X Y T J) (b : HighChoice u w i j X Y T L)
    (ab : Disjoint J L) (jt : Disjoint J T) (lt : Disjoint L T)
    (g : Fin m) (ng : g ∉ T) (allow : Available u i j X Y (insert g T)) :
    (g ∈ J ∧ EfxTwin.V w (J.erase g) ≤ EfxTwin.V w T) ∨
    (g ∈ L ∧ EfxTwin.V w (L.erase g) ≤ EfxTwin.V w T) := by
  have hit {P Q : Bag m} (x : HighChoice u w i j X Y T P) (y : HighChoice u w i j X Y T Q)
      (pq : Disjoint P Q) (pt : Disjoint P T) (qt : Disjoint Q T) :
      g ∈ P ∨ g ∈ Q := by
    by_contra! miss
    exact (sm hw (ssubset_insert ng)).not_ge (bound _ _ _ x y allow pq
      (disjoint_insert_right.mpr ⟨miss.1,pt⟩) (disjoint_insert_right.mpr ⟨miss.2,qt⟩))
  rcases hit a b ab jt lt with h|h
  · refine .inl ⟨h,?_⟩
    by_contra! gt
    exact (hit ⟨a.1.down hu (erase_subset g J),gt⟩ b (ab.mono_left (erase_subset _ _))
      (jt.mono_left (erase_subset _ _)) lt).elim (notMem_erase _ _) (disjoint_left.mp ab h)
  refine .inr ⟨h,?_⟩
  by_contra! gt
  exact (hit a ⟨b.1.down hu (erase_subset g L),gt⟩ (ab.mono_right (erase_subset _ _))
    jt (lt.mono_left (erase_subset _ _))).elim (disjoint_left.mp ab.symm h) (notMem_erase _ _)

end EfxSpare
open EfxSpare Finset EfxTwin EfxThreeFree

theorem efx_twin_replacement_matching {m : ℕ} {u : Rows m} {w : Row m} {R T X Y A B : Bag m} {i j : I}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (mn : Minimum u w T A B) (reg : Region R A B T)
    (d : i ≠ j) (p : Duo u (highest u A B T) R X Y i j) :
    HighChoice u w i j X Y T A ∧ HighChoice u w i j X Y T B ∧
    ThirdLow u w i j X Y T ∧ Cheapest u w i j X Y T A B ∧
    (∀ J, HighChoice u w i j X Y T J → Disjoint J T →
      (Phi u T J < Phi u T A → ¬ Disjoint J B) ∧
      (Phi u T J < Phi u T B → ¬ Disjoint J A)) ∧
    ∀ J L, HighChoice u w i j X Y T J → HighChoice u w i j X Y T L →
      Disjoint J L → Disjoint J T → Disjoint L T →
      ∀ g, g ∉ T → Available u i j X Y (insert g T) →
        (g ∈ J ∧ EfxTwin.V w (J.erase g) ≤ EfxTwin.V w T) ∨
        (g ∈ L ∧ EfxTwin.V w (L.erase g) ≤ EfxTwin.V w T) := by
  have xs := (show X ⊆ X ∪ Y from subset_union_left).trans p.sub
  have ys := (show Y ⊆ X ∪ Y from subset_union_right).trans p.sub
  obtain ⟨xa,xb⟩ := (payCosts (hu i) ((sm (hu i)).monotone (empty_subset X))).mp
    ((costPay i).trans p.ix.le)
  obtain ⟨ya,yb⟩ := (payCosts (hu j) ((sm (hu j)).monotone (empty_subset Y))).mp
    ((costPay j).trans p.jy.le)
  have ac : HighChoice u w i j X Y T A :=
    ⟨⟨reg.2.1.mono_left xs,reg.2.1.mono_left ys,xa,ya⟩,mn.2.1.1⟩
  have bc : HighChoice u w i j X Y T B :=
    ⟨⟨reg.sw.2.1.mono_left xs,reg.sw.2.1.mono_left ys,xb,yb⟩,mn.2.2.1.1⟩
  have t : Available u i j X Y T :=
    ⟨reg.last.mono_left xs,reg.last.mono_left ys,pass_le (hu i) ((highPay i).trans p.ix.le),
      pass_le (hu j) ((highPay j).trans p.jy.le)⟩
  have bound : ThirdLow u w i j X Y T := by
    intro J L U a b c ab au bu
    exact le_of_not_gt (cap _ _ _ (leaveThree hu d p.xy p.ip p.jp a.1 b.1 c ab au bu) a.2 b.2)
  have best := payMatch hu d p.xy p.ip p.jp t mn
  refine ⟨ac,bc,bound,best,?_,fun J L a b ab jt lt => forcedGood hu hw bound a b ab jt lt⟩
  have ta : Disjoint A T := reg.2.2.2.2.2.2.2.2.1
  have tb : Disjoint B T := reg.2.2.2.2.2.2.2.2.2.1
  intro J a jt
  constructor
  · intro low dis
    exact (add_lt_add_left low _).not_ge (best _ _ a bc dis jt tb)
  intro low dis
  exact (add_lt_add_right low _).not_ge (best _ _ ac a dis.symm ta jt)
