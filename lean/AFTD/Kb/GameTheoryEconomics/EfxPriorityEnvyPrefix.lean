import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPrioritySameDonor
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_priority_envy_prefix

Topic: fair_division   Node: abd6319cf4f1

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

For a tour with only row zero envying its last seat, suppose the last row maximizes utility and its seat cannot be made unenvied while fixed. It is impossible to give row one a strict gain covered by rows two through last and have disjoint safe improving transfers from rows one through penultimate to their successors, with no such offer wanted by row one and the specified untouched seats disjoint.
-/

-- In the case with envy, the first two rows share a choice. If the priority seat does not improve,
-- a suitable prefix of the transfers removes all envy of that seat.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_envy_prefix {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)
    {p : ℕ → Fin n} {k : ℕ} (card : n = k + 2) (sz : 2 ≤ k)
    (hu : ∀ i g, 0 < u i g) (cy : tour univ p) (hx : pass u X)
    (top : high u X (p (k+1))) (tie : calm u X (p (k+1)))
    (envy : win u X (p 0) (X (p (k+1))))
    (only : ∀ i j, win u X i (X j) → i = p 0 ∧ j = p (k+1))
    (D : ℕ → Bag m) (T : Bag m)
    (tv : win u X (p 1) T)
    (tl : ∀ i, 2 ≤ i → i ≤ k+1 → ¬win u X (p i) T)
    (ok : ∀ i, 1 ≤ i → i ≤ k → gets u X (p (i+1)) (D i))
    (lo : ∀ i, 1 ≤ i → i ≤ k → ¬win u X (p 1) (D i))
    (dt : ∀ i, 1 ≤ i → i ≤ k → Disjoint T (D i))
    (dd : ∀ i, 1 ≤ i → i ≤ k → ∀ j, 1 ≤ j → j ≤ k → i ≠ j → Disjoint (D i) (D j))
    (tx : ∀ i, 2 ≤ i → i ≤ k+1 → Disjoint T (X (p i)))
    (dx : ∀ i, 1 ≤ i → i ≤ k → ∀ j, 2 ≤ j → j ≤ k+1 → i ≠ j → Disjoint (D i) (X (p j))) :
    False := by
  classical
  have nc : (univ : Finset (Fin n)).card = k + 2 := by rw [card_univ, Fintype.card_fin, card]
  have inj (i j : ℕ) (hi : i ≤ k + 1) (hj : j ≤ k + 1) (h : p i = p j) : i = j :=
    cy.1.2 i (by rw [nc]; omega) j (by rw [nc]; omega) h
  have cover (r : Fin n) : ∃ i, i ≤ k+1 ∧ p i = r := by
    obtain ⟨i,hi,hr⟩ := cy.2.2 r (mem_univ _)
    rw [nc] at hi
    exact ⟨i,by omega,hr⟩
  choose idx bd rep using cover
  have idxp (i : ℕ) (hi : i ≤ k+1) : idx (p i) = i := inj _ _ (bd _) hi (rep _)
  have mono (r : Fin n) {A B : Bag m} (h : A ⊆ B) : val u r A ≤ val u r B :=
    sum_le_sum_of_subset_of_nonneg h (fun x _ _ => (hu r x).le)
  let B : Finset (Bag m) :=
    ((Icc 2 (k+1)).image fun i => X (p i)) ∪ ((Icc 1 k).image D)
  have memX (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ k+1) : X (p i) ∈ B :=
    mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,hj⟩,rfl⟩))
  have memD (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ k) : D i ∈ B :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,hj⟩,rfl⟩))
  have hH := memX (k+1) (by omega) le_rfl
  have index {U : Bag m} (hu' : U ∈ B) : ∃ t : ℕ, 1 ≤ t ∧ t ≤ k+1 ∧
      ((U = X (p t) ∧ 2 ≤ t) ∨ (U = D t ∧ t ≤ k)) := by
    rcases mem_union.mp hu' with h | h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      exact ⟨t,by omega,b,Or.inl ⟨rfl,a⟩⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      exact ⟨t,a,by omega,Or.inr ⟨rfl,b⟩⟩
  have props {U : Bag m} (hb : U ∈ B) :
      safe u X U ∧ Disjoint T U ∧ val u (p 1) U ≤ own u X (p 1) := by
    obtain ⟨t,ht,tk,⟨rfl,lt⟩ | ⟨rfl,lt⟩⟩ := index hb
    · refine ⟨fun i => hx.2 i (p t), tx _ lt tk, le_of_not_gt ?_⟩
      intro w
      have := inj 1 0 (by omega) (by omega) (only _ _ w).1
      omega
    · exact ⟨(ok _ ht lt).1, dt _ ht lt, le_of_not_gt (lo _ ht lt)⟩
  obtain ⟨A,hA,fav⟩ := B.exists_max_image (val u (p 1)) ⟨_,hH⟩
  have atv : val u (p 1) A < val u (p 1) T := (props hA).2.2.trans_lt tv
  let C := T.powerset.filter fun U => val u (p 1) A < val u (p 1) U
  obtain ⟨Z,hz,minZ⟩ := C.exists_min_image Finset.card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), atv⟩⟩
  have sub : Z ⊆ T := mem_powerset.mp (mem_filter.mp hz).1
  have better : val u (p 1) A < val u (p 1) Z := (mem_filter.mp hz).2
  have del (x : Fin m) (hx' : x ∈ Z) : val u (p 1) (Z.erase x) ≤ val u (p 1) A := by
    refine le_of_not_gt fun h => ?_
    have le := minZ (Z.erase x) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans sub), h⟩)
    exact not_lt_of_ge le (card_erase_lt_of_mem hx')
  have zd {U : Bag m} (hb : U ∈ B) : Disjoint Z U :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp (props hb).2.1 (sub h) h'
  -- Rows 0 and 1 take U and Z in some order. The index of U fixes the prefix
  -- of offers to use for the remaining rows.
  have solve (U V W : Bag m) (hU : U ∈ B) (sw : (V = U ∧ W = Z) ∨ (V = Z ∧ W = U))
      (v0 : val u (p 0) (X (p (k+1))) ≤ val u (p 0) V)
      (vz : val u (p 0) Z ≤ val u (p 0) V)
      (w1 : val u (p 1) A ≤ val u (p 1) W) : False := by
    obtain ⟨t,ht,tk,which⟩ := index hU
    let R (i : ℕ) := if i ≤ t then D (i-1) else X (p i)
    have tail (i : ℕ) (hi : 2 ≤ i) (hk : i ≤ k+1) :
        R i ∈ B ∧ own u X (p i) ≤ val u (p i) (R i) ∧ Disjoint U (R i) := by
      by_cases it : i ≤ t
      · simp only [R, if_pos it]
        have wi := (ok (i-1) (by omega) (by omega)).2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at wi
        refine ⟨memD _ (by omega) (by omega),le_of_lt wi,?_⟩
        rcases which with ⟨eq,lt⟩ | ⟨eq,lt⟩
        · rw [eq]
          exact (dx (i-1) (by omega) (by omega) t lt tk (by omega)).symm
        · rw [eq]
          exact dd t ht lt (i-1) (by omega) (by omega) (by omega)
      · simp only [R, if_neg it]
        refine ⟨memX _ hi hk,le_rfl,?_⟩
        rcases which with ⟨eq,lt⟩ | ⟨eq,lt⟩
        · rw [eq]
          exact hx.1 _ _ (fun e => it (inj _ _ tk hk e).ge)
        · rw [eq]
          exact dx t ht lt i hi hk (by omega)
    have rd (i j : ℕ) (hi : 2 ≤ i) (ij : i < j) (hj : j ≤ k+1) :
        Disjoint (R i) (R j) := by
      by_cases jt : j ≤ t
      · have it : i ≤ t := by omega
        simp only [R, if_pos jt, if_pos it]
        exact dd _ (by omega) (by omega) _ (by omega) (by omega) (by omega)
      by_cases it : i ≤ t
      · simp only [R, if_neg jt, if_pos it]
        exact dx _ (by omega) (by omega) _ (by omega) hj (by omega)
      · simp only [R, if_neg jt, if_neg it]
        exact hx.1 _ _ (fun e => ij.ne (inj i j (by omega) hj e))
    let S (i : ℕ) := if i = 0 then V else if i = 1 then W else R i
    have s0 : S 0 = V := by simp [S]
    have s1 : S 1 = W := by simp [S]
    have sr (i : ℕ) (hi : 2 ≤ i) : S i = R i := by
      simp [S, show i ≠ 0 by omega, show i ≠ 1 by omega]
    have dis (i j : ℕ) (ij : i < j) (hj : j ≤ k+1) : Disjoint (S i) (S j) := by
      by_cases q : j = 1
      · rw [show i = 0 by omega, q, s0, s1]
        rcases sw with ⟨a,b⟩ | ⟨a,b⟩
        · rw [a,b]
          exact (zd hU).symm
        · rw [a,b]
          exact zd hU
      rw [sr j (by omega)]
      have h := tail j (by omega) hj
      by_cases a : i = 0
      · rw [a,s0]
        rcases sw with ⟨e,_⟩ | ⟨e,_⟩
        · rw [e]
          exact h.2.2
        · rw [e]
          exact zd h.1
      by_cases b : i = 1
      · rw [b,s1]
        rcases sw with ⟨_,e⟩ | ⟨_,e⟩
        · rw [e]
          exact zd h.1
        · rw [e]
          exact h.2.2
      rw [sr i (by omega)]
      exact rd _ _ (by omega) ij hj
    have types (i : ℕ) (hi : i ≤ k+1) : S i = Z ∨ S i ∈ B := by
      by_cases a : i = 0
      · rw [a,s0]
        rcases sw with ⟨e,_⟩ | ⟨e,_⟩
        · exact Or.inr (e.symm ▸ hU)
        · exact Or.inl e
      by_cases b : i = 1
      · rw [b,s1]
        rcases sw with ⟨_,e⟩ | ⟨_,e⟩
        · exact Or.inl e
        · exact Or.inr (e.symm ▸ hU)
      rw [sr i (by omega)]
      exact Or.inr (tail i (by omega) hi).1
    have weak (i : ℕ) (hi : i ≤ k+1) (ine : i ≠ 1) :
        own u X (p i) ≤ val u (p i) (S i) := by
      by_cases a : i = 0
      · rw [a,s0]
        exact (le_of_lt envy).trans v0
      rw [sr i (by omega)]
      exact (tail i (by omega) hi).2.1
    have coversZ (i : ℕ) (hi : i ≤ k+1) (ine : i ≠ 1) :
        val u (p i) Z ≤ val u (p i) (S i) := by
      by_cases a : i = 0
      · rw [a,s0]
        exact vz
      exact (mono _ sub).trans ((le_of_not_gt (tl i (by omega) hi)).trans (weak i hi ine))
    have test (i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) (g : Fin m) (hg : g ∈ S j) :
        val u (p i) ((S j).erase g) ≤ val u (p i) (S i) := by
      by_cases ine : i = 1
      · rw [ine,s1]
        apply le_trans _ w1
        rcases types j hj with e | b
        · rw [e] at hg ⊢
          exact del _ hg
        · exact (mono _ (erase_subset _ _)).trans (fav _ b)
      rcases types j hj with e | b
      · rw [e]
        exact (mono _ (erase_subset _ _)).trans (coversZ i hi ine)
      · exact ((props b).1 _ g hg).trans (weak i hi ine)
    let Y : Table n m := fun r => S (idx r)
    have py (i : ℕ) (hi : i ≤ k+1) : Y (p i) = S i := by simp [Y,idxp i hi]
    have passY : pass u Y := by
      constructor
      · intro a b h
        have ne : idx a ≠ idx b := fun e => h ((rep a).symm.trans ((congrArg p e).trans (rep b)))
        rcases lt_or_gt_of_ne ne with ab | ba
        · exact dis _ _ ab (bd b)
        · exact (dis _ _ ba (bd a)).symm
      · intro i j g hg
        simpa only [rep] using test (idx i) (idx j) (bd i) (bd j) g hg
    by_cases tall : k+1 ≤ t
    · have yH : Y (p (k+1)) = D k := by
        rw [py _ le_rfl, sr _ (by omega)]
        simp [R,tall]
      apply top Y passY
      rw [yH]
      exact (ok k (by omega) le_rfl).2
    have yH : Y (p (k+1)) = X (p (k+1)) := by
      rw [py _ le_rfl, sr _ (by omega)]
      simp [R,tall]
    have calmAt (i : ℕ) (hi : i ≤ k+1) :
        val u (p i) (X (p (k+1))) ≤ val u (p i) (S i) := by
      by_cases a : i = 0
      · rw [a,s0]
        exact v0
      by_cases b : i = 1
      · rw [b,s1]
        exact (fav _ hH).trans w1
      refine le_trans ?_ (weak i hi b)
      exact le_of_not_gt fun w => a (inj i 0 hi (by omega) (only _ _ w).1)
    obtain ⟨r,hr⟩ := tie ⟨p 0,envy⟩ Y passY yH
    have hr' : val u r (X (p (k+1))) ≤ val u r (S (idx r)) := by
      simpa only [rep] using calmAt (idx r) (bd r)
    exact not_lt_of_ge hr' hr
  rcases le_total (val u (p 0) Z) (val u (p 0) (X (p (k+1)))) with le | le
  · exact solve _ _ _ hH (Or.inl ⟨rfl,rfl⟩) le_rfl le better.le
  · exact solve _ _ _ hA (Or.inr ⟨rfl,rfl⟩) le le_rfl le_rfl
