import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinReplacementMatching
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction

/-!
# efx_twin_reserve_swap_bound

Topic: fair_division   Node: dc1d2a38538b

Provenance: helper lemma. OP-7, IN-3967. Price and omission tests for a single swap at the minimum in efx_twin_replacement_matching.

Take three positive additive helper rows and a positive comparison row w. Call three disjoint sets free if two helpers divide their complement in mutual EFX covering all three on deletion. A,B,T are free with exterior R. Call a set high if w values it above T, and clean if also no deletion is high. No free triple is entirely high. A,B are clean and at this T minimize the sum of their prices over clean pairs free with T. Each set’s price is the sum over helpers of the larger of T and that set’s maximum one-good deletion value, evaluated in the helper’s row. Two different helpers i,j hold disjoint parts X,Y of R in mutual EFX strictly above the maximum of full T and the deletion values of A,B in their respective rows. Call a set available if disjoint from X and Y and each holder covers all its deletions. Let x be in A and g an unused good in R. In each helper row let p denote its contribution to the price of A. Define the saving to be the smaller of p minus max(T,A minus x) and the value of x minus the value of g. The saving may be negative. In each holder’s row suppose the value of g minus that of x does not exceed the holder’s payment minus p. Then either w values x above g by at least the whole difference w(A) minus w(T), or both of the following hold. The three savings sum to at most zero, and at least one holder fails against T plus x on deletion.
-/

set_option maxHeartbeats 1400000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w f : Row m} {R T X Y A B J : Bag m} {i j : I} {x g : Fin m}

/-- Conservative decrease in the deletion price when x is exchanged for g. -/
noncomputable def saving (f : Row m) (T A : Bag m) (x g : Fin m) :=
  min (price f T A - max (EfxTwin.V f T) (EfxTwin.V f (A.erase x))) (f x - f g)

lemma movedSum (f : Row m) (hx : x ∈ A) (ng : g ∉ A) :
    EfxTwin.V f (insert g (A.erase x)) + f x = EfxTwin.V f A + f g := by
  unfold EfxTwin.V additive_valuation
  rw [sum_insert (show g ∉ A.erase x from fun h => ng (mem_of_mem_erase h)),add_assoc,
    sum_erase_add _ _ hx,add_comm]

lemma movePrice (f : Row m) (hx : x ∈ A) (ng : g ∉ A) :
    price f T (insert g (A.erase x)) ≤ price f T A - saving f T A x g := by
  have l : saving f T A x g ≤ price f T A - max (EfxTwin.V f T) (EfxTwin.V f (A.erase x)) :=
    min_le_left _ _
  have r : saving f T A x g ≤ f x - f g := min_le_right _ _
  have up : max (EfxTwin.V f T) (EfxTwin.V f (A.erase x)) ≤ price f T A - saving f T A x g :=
    by linarith only [l]
  apply priceLe (max_le_iff.mp up).1
  intro z hz
  by_cases zg : z = g
  · subst z
    rw [erase_insert (show g ∉ A.erase x from fun h => ng (mem_of_mem_erase h))]
    exact (max_le_iff.mp up).2
  have h := (mem_insert.mp hz).resolve_left zg
  have za := mem_of_mem_erase h
  have xz : x ∈ A.erase z := mem_erase.mpr ⟨(mem_erase.mp h).1.symm,hx⟩
  rw [erase_insert_of_ne (Ne.symm zg),erase_right_comm]
  have eq := movedSum f xz (show g ∉ A.erase z from fun u => ng (mem_of_mem_erase u))
  have sub : EfxTwin.V f (A.erase z) ≤ price f T A := erasePrice za
  linarith only [eq,r,sub]

lemma moveCovered (f : Row m) (hx : x ∈ A) (ng : g ∉ A)
    (pay : price f T A ≤ EfxTwin.V f X)
    (head : f g - f x ≤ EfxTwin.V f X - price f T A) :
    Pass f X (insert g (A.erase x)) := by
  have base : max (EfxTwin.V f T) (EfxTwin.V f (A.erase x)) ≤ price f T A :=
    max_le lePrice (erasePrice hx)
  have gap : price f T A - EfxTwin.V f X ≤ saving f T A x g := by
    exact le_min (sub_le_sub_left (base.trans pay) _) (by linarith only [head])
  have le : price f T (insert g (A.erase x)) ≤ EfxTwin.V f X :=
    (movePrice f hx ng).trans (by linarith only [gap])
  exact fun _ hz => (erasePrice hz).trans le

lemma paidAt (hu : ∀ i, Pos (u i)) (lt : highest u A B T i < EfxTwin.V (u i) X) :
    price (u i) T A ≤ EfxTwin.V (u i) X := by
  obtain ⟨a,-⟩ := (payCosts (hu i) ((sm (hu i)).monotone (empty_subset X))).mp
    ((costPay i).trans lt.le)
  exact priceLe ((highPay i).trans lt.le) a

end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_reserve_swap_bound {m : ℕ} {u : Rows m} {w : Row m} {R T X Y A B : Bag m}
    {i j : I} {x g : Fin m}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (mn : Minimum u w T A B) (reg : Region R A B T)
    (d : i ≠ j) (p : Duo u (highest u A B T) R X Y i j)
    (hx : x ∈ A) (gg : g ∈ R \ (X ∪ Y))
    (pi : u i g - u i x ≤ EfxTwin.V (u i) X - price (u i) T A)
    (pj : u j g - u j x ≤ EfxTwin.V (u j) Y - price (u j) T A) :
    w g + (EfxTwin.V w A - EfxTwin.V w T) ≤ w x ∨
    ((∑ r, saving (u r) T A x g) ≤ 0 ∧
      ¬ (Pass (u i) X (insert x T) ∧ Pass (u j) Y (insert x T))) := by
  obtain ⟨ac,bc,-,best,-,hit⟩ := efx_twin_replacement_matching hu hw cap mn reg d p
  obtain ⟨gr,out⟩ := mem_sdiff.mp gg
  have ga := disjoint_left.mp reg.2.1 gr
  have gb := disjoint_left.mp reg.sw.2.1 gr
  have gt := disjoint_left.mp reg.last gr
  have ab : Disjoint A B := reg.2.2.2.2.2.2.2.1
  have ta : Disjoint A T := reg.2.2.2.2.2.2.2.2.1
  have tb : Disjoint B T := reg.2.2.2.2.2.2.2.2.2.1
  let J := insert g (A.erase x)
  by_cases low : EfxTwin.V w J ≤ EfxTwin.V w T
  · left
    unfold J at low
    linarith only [low,movedSum w hx ga]
  right
  have new : HighChoice u w i j X Y T J :=
    ⟨⟨disjoint_insert_right.mpr ⟨fun h => out (mem_union_left _ h),ac.1.1.mono_right (erase_subset _ _)⟩,
      disjoint_insert_right.mpr ⟨fun h => out (mem_union_right _ h),ac.1.2.1.mono_right (erase_subset _ _)⟩,
      moveCovered _ hx ga (paidAt hu p.ix) pi,moveCovered _ hx ga (paidAt hu p.jy) pj⟩,lt_of_not_ge low⟩
  have jb : Disjoint J B := disjoint_insert_left.mpr ⟨gb,ab.mono_left (erase_subset _ _)⟩
  have jt : Disjoint J T := disjoint_insert_left.mpr ⟨gt,ta.mono_left (erase_subset _ _)⟩
  constructor
  · have lo := best _ _ new bc jb jt tb
    have up : Phi u T J ≤ Phi u T A - ∑ r, saving (u r) T A x g := by
      unfold Phi
      rw [← sum_sub_distrib]
      exact sum_le_sum fun i _ => movePrice (u i) hx ga
    linarith only [lo,up]
  rintro ⟨ix,jy⟩
  have ok : Available u i j X Y (insert x T) :=
    ⟨disjoint_insert_right.mpr ⟨disjoint_left.mp ac.1.1.symm hx,
      reg.last.mono_left (subset_union_left.trans p.sub)⟩,
     disjoint_insert_right.mpr ⟨disjoint_left.mp ac.1.2.1.symm hx,
      reg.last.mono_left (subset_union_right.trans p.sub)⟩,ix,jy⟩
  rcases hit _ _ new bc jb jt tb x (disjoint_left.mp ta hx) ok with ⟨xj,-⟩ | ⟨xb,-⟩
  · exact (mem_insert.mp xj).elim (fun e => ga (e ▸ hx)) (notMem_erase _ _)
  exact disjoint_left.mp ab hx xb
