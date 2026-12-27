import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDensityTrapProfile
import AFTD.Kb.GameTheoryEconomics.EjrDensityForcedPrefix
import AFTD.Kb.GameTheoryEconomics.IsEjrCommitteeIffCandidateSubsets
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_no_local_density_ranking

Topic: social_choice   Node: b58da1cb30eb

Provenance: original. Related work: OP-22, arXiv:2007.01795 open questions Q2. Refutes the maximum group density route of AFTD memory 4342 and 4867. Related fixed-size and adjacent-size results in arXiv:2302.01989, Proposition 8. The extra Pareto requirement in arXiv:2612.35194, Theorem 3, is different from this local comparison.

There is an approval profile of 54 voters on 14 candidates for which there is no permutation assigning ranks from zero through thirteen with both of the following properties. For each k from zero through five, let W be the candidates of rank below k. For the candidate c of rank k there is a positive integer l such that, for every candidate b, the number of voters approving c with fewer than l approved candidates in W is at least l times the number of voters approving b with fewer than one approved candidate in W. Also the committee of candidates with rank below nine satisfies extended justified representation for size nine.
-/

open Finset
set_option maxHeartbeats 800000 in

theorem ejr_no_local_density_ranking :
    ∃ A : Fin 54 → Finset (Fin 14), ¬ ∃ σ : Equiv.Perm (Fin 14),
      (∀ k < 6, let W := univ.filter fun c => (σ c).val < k;
        ∃ c : Fin 14, (σ c).val = k ∧ ∃ l : ℕ, 1 ≤ l ∧ ∀ b : Fin 14,
          (univ.filter (fun i => b ∈ A i ∧ (A i ∩ W).card < 1)).card * l ≤
          (univ.filter (fun i => c ∈ A i ∧ (A i ∩ W).card < l)).card) ∧
      is_ejr_committee A 9 (univ.filter fun c => (σ c).val < 9) := by
  classical
  obtain ⟨A,base,total,rest,T,size,late,dis,groups⟩ := ejr_density_trap_profile
  refine ⟨A,?_⟩
  rintro ⟨σ,h,ej⟩
  have forced := ejr_density_forced_prefix A σ base total rest h
  let W := univ.filter fun c => (σ c).val < 9
  let B := Iio (⟨6,by decide⟩ : Fin 14)
  have u : B ⊆ W := by
    intro x hx
    have hx' : x.val < 6 := by have := mem_Iio.mp hx; exact this
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (forced x hx') (by decide)⟩
  have cnt : (W \ B).card = 3 := by
    have cw : W.card = 9 := ej.1
    have cb : B.card = 6 := Fin.card_Iio _
    rw [card_sdiff_of_subset u, cw, cb]
  have all (j : Fin 4) : (T j ∩ W).Nonempty := by
    by_contra empty
    obtain ⟨G,cg,hg⟩ := groups j
    have bound := ((is_ejr_committee_iff_candidate_subsets A 9 W).mp ej).2
      (T j) (card_pos.mp (by rw [size]; decide))
    have s : G ⊆ univ.filter (fun i => T j ⊆ A i ∧ (A i ∩ W).card < (T j).card) := by
      intro i hi
      obtain ⟨a,b⟩ := hg i hi
      refine mem_filter.mpr ⟨mem_univ _,a,?_⟩
      have sub : A i ∩ W ⊆ A i \ T j := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun h' =>
          empty ⟨x,mem_inter.mpr ⟨h',(mem_inter.mp hx).2⟩⟩⟩
      rw [size]
      exact lt_of_le_of_lt ((card_le_card sub).trans b) (by decide)
    rw [size] at bound s
    have := card_le_card s
    omega
  choose c f using all
  have mem (i : Fin 4) := (mem_inter.mp (f i)).1
  have inj : Function.Injective c := by
    intro i j he
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (mem i) (he.symm ▸ mem j)
  have sub : univ.image c ⊆ W \ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp (f i)).2,fun hi => ?_⟩
    have lt := mem_Iio.mp hi
    exact Nat.not_lt_of_le (late i _ (mem i)) lt
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,cnt] at le
  omega
