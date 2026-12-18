import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairOneThirdCut
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.IsSingleValuePerturbation
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# op_3600_tight_worst_case_repair_cost

Topic: fair_division   Node: b7c68ae94187

Provenance: formalization of a published result. Source: arXiv:2612.18859:Sec 3, before Prop 3.5

Open Problem OP-3600 (arXiv:2612.18859, Sec. 3): There exist real constants c < 1/2 and C such that for every natural number m ≥ 1, any two-agent additive valuation profile v with non-negative values, any non-negative single-value perturbation v' of v that preserves all strict inequalities between bundle valuations under v (for every agent i and all subsets of goods S, T, if additive_valuation (v i) S < additive_valuation (v i) T then additive_valuation (v' i) S < additive_valuation (v' i) T), and every allocation A that is EF1 under v, there exists an allocation B that is EF1 under v' with (allocation_dist A B : ℝ) ≤ c * (m : ℝ) + C.
-/

/-- Open Problem OP-3600: Closing the gap between m/3 and m/2 for the worst-case EF1 repair cost under infinitesimal perturbations for two agents. -/
theorem op_3600_tight_worst_case_repair_cost :
  ∃ c : ℝ, c < 1 / 2 ∧ ∃ C : ℝ, ∀ (m : ℕ) (hm : 1 ≤ m) (v v' : Fin 2 → Fin m → ℝ),
    (∀ i g, 0 ≤ v i g) → (∀ i g, 0 ≤ v' i g) →
    is_single_value_perturbation v v' →
    (∀ i : Fin 2, ∀ S T : Finset (Fin m),
      additive_valuation (v i) S < additive_valuation (v i) T →
      additive_valuation (v' i) S < additive_valuation (v' i) T) →
    ∀ A : Fin m → Fin 2, is_ef1_goods v A →
      ∃ B : Fin m → Fin 2, is_ef1_goods v' B ∧ (allocation_dist A B : ℝ) ≤ c * (m : ℝ) + C := by
  refine ⟨1/3, by norm_num, 16/3, ?_⟩
  intro m _hm v w hv hw hpert ord A ha
  obtain ⟨i,g,hi⟩ := hpert
  obtain ⟨j,ji⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  have cases₂ (a : Fin 2) : a = i ∨ a = j := by omega
  have eqj : w j = v j := funext fun x => hi j x (fun he => ji (congrArg Prod.fst he))
  have cx (L : Fin m → Fin 2) : bundle_of L j = (bundle_of L i)ᶜ := by
    ext x
    simp only [bundle_of,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    rcases cases₂ (L x) with t|t <;> simp [t,ji,Ne.symm ji]
  have d := ha i j
  have e := ha j i
  rw [cx A] at d e
  obtain ⟨V,b,a,c⟩ := ef1_repair_one_third_cut (X:=bundle_of A i) (g:=g) (hv i) (hw i) (hv j)
    (fun x hx => hi i x (fun he => hx (congrArg Prod.snd he))) (ord i) d e
  let B := fun x => if x ∈ V then i else j
  have ib : bundle_of B i = V := by
    ext x
    by_cases h : x ∈ V <;> simp [B,bundle_of,h,ji]
  have jb : bundle_of B j = Vᶜ := by rw [cx,ib]
  refine ⟨B,?_,?_⟩
  · intro r s
    rcases cases₂ r with rt | rt <;> rcases cases₂ s with st | st <;> rw [rt,st]
    · exact Or.inl le_rfl
    · rw [ib,jb]
      exact a
    · rw [ib,jb,eqj]
      exact c
    · exact Or.inl le_rfl
  · have ed : allocation_dist A B = (symmDiff (bundle_of A i) V).card := by
      unfold allocation_dist hammingDist
      congr 1
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_symmDiff,bundle_of]
      by_cases hx : x ∈ V <;> rcases cases₂ (A x) with t | t <;>
        simp [B,hx,t,ji,Ne.symm ji]
    rw [ed]
    have t : (3 : ℝ) * ((symmDiff (bundle_of A i) V).card : ℝ) ≤ (m : ℝ) + 16 := by
      exact_mod_cast b
    linarith
