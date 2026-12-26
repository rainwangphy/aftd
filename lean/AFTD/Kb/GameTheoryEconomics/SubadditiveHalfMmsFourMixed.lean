import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFourMixedCutPacking
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_four_mixed

Topic: fair_division   Node: 41a313392f95

Provenance: original. Related work: OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. The paper gives the partition sizes (3,3,4,4). Tight replacement permits a third agent to use the three-way benchmark.

For every natural number m and four agents indexed 0 through 3 with normalized monotone subadditive real valuations on subsets of the m goods, there is a complete allocation giving agent 0 at least half its four-way maximin share and each of agents 1, 2 and 3 at least half its own three-way maximin share. Normalization means zero on the empty set.
-/

open Finset

theorem subadditive_half_mms_four_mixed (m : ℕ)
    (v : Fin 4 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin 4, ∀ i,
      (1/2 : ℝ) * maximin_share (v i) (if i = 0 then 4 else 3) ≤ v i (bundle_of σ i) := by
  classical
  let n (i : Fin 4) : ℕ := if i = 0 then 4 else 3
  let W (i : Fin 4) (S : Finset (Fin m)) := (1/2 : ℝ) * maximin_share (v i) (n i) ≤ v i S
  have parts (i : Fin 4) (k : ℕ) (hk : n i = k) :
      ∃ P : Fin k → Finset (Fin m), (Pairwise fun a b => Disjoint (P a) (P b)) ∧
        ∀ j S, W i (P j ∩ S) ∨ W i (P j \ S) := by
    have pos : 0 < k := by rw [← hk]; unfold n; split <;> decide
    let _ : NeZero k := ⟨pos.ne'⟩
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin k => ⨅ j, v i (bundle_of Q j))
    refine ⟨bundle_of P,?_,?_⟩
    · intro a b ne
      exact disjoint_left.mpr fun _ x y => ne
        ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
    intro j S
    have low : maximin_share (v i) (n i) ≤ v i (bundle_of P j) := by
      rw [hk,maximin_share,← hP]
      exact ciInf_le (Finite.bddBelow_range _) j
    have sub := (hv i).2.2 (bundle_of P j ∩ S) (bundle_of P j \ S)
    have eq : (bundle_of P j ∩ S) ∪ (bundle_of P j \ S) = bundle_of P j := by
      ext z
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    rw [eq] at sub
    unfold W
    by_contra! no
    linarith
  choose C hc hw using fun i : Fin 3 => parts i.succ 3 (by simp [n])
  obtain ⟨D,d,r⟩ := parts 0 4 rfl
  have blocks : mms_cut_blocks (fun i : Fin 3 => W i.succ) C := fun i => ⟨hc i,hw i⟩
  obtain ⟨X,Y,x,y,p,q⟩ := mms_four_mixed_cut_packing blocks d r
  let F : Fin 4 → Finset (Fin m) := Fin.cons Y X
  have good : ∀ i, W i (F i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact y
    | succ i => simpa [F] using x i
  have dis : Pairwise fun i j => Disjoint (F i) (F j) := by
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rename_i j
      simpa [F] using (q j).symm
    · rename_i i
      simpa [F] using q i
    · rename_i i j
      simpa [F] using p (show i ≠ j from fun e => ne (congrArg Fin.succ e))
  have assign (z : Fin m) : ∃ i, ∀ j, z ∈ F j → i = j := by
    by_cases h : ∃ i, z ∈ F i
    · obtain ⟨i,e⟩ := h
      exact ⟨i,fun j s => Classical.byContradiction fun ne => disjoint_left.mp (dis ne) e s⟩
    exact ⟨0,fun j s => (h ⟨j,s⟩).elim⟩
  choose σ hs using assign
  exact ⟨σ,fun i => (good i).trans ((hv i).2.1.2 _ _ (fun z h =>
    mem_filter.mpr ⟨mem_univ _,hs z i h⟩))⟩
