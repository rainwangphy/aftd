import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedSignalLevelsIff
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_signal_second_drop

Topic: fair_division   Node: 9e0fbf5b6422

Provenance: helper lemma. IN-3518, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiment 86621 from IN-3145, one_reserve.md. Strict decrease of the layer operator used to eliminate an unknown observer.

With two observers and four marked items out of eight, give score one for at least two marks and zero otherwise. In the descending layers of possible outcomes for observer zero, the set of all unmarked items belongs to the first layer and fails to belong to the second.
-/

open Finset BDel Sig3145

theorem balanced_signal_second_drop (M : Sig3145.Out 8) (cm : M.card = 4) :
    let v : Fin 2 → Sig3145.Out 8 → ℝ := fun _ X => if 2 ≤ (X ∩ M).card then 1 else 0
    Mᶜ ∈ Sig3145.layer 0 v 1 ∧ Mᶜ ∉ Sig3145.layer 0 v 2 := by
  intro v
  have nz : (1 : Fin 2) ≠ 0 := by decide
  have other (i : Fin 2) (ne : i ≠ 0) : i = 1 := by
    fin_cases i
    · exact (ne rfl).elim
    · rfl
  have cc : (Mᶜ).card = 4 := by rw [card_compl, Fintype.card_fin, cm]
  constructor
  · let σ : Fin 8 → Fin 2 := fun x => if x ∈ M then 1 else 0
    have z : bundle_of σ 0 = Mᶜ := by ext x; by_cases h : x ∈ M <;> simp [bmem, σ, h, nz]
    have o : bundle_of σ 1 = M := by ext x; by_cases h : x ∈ M <;> simp [bmem, σ, h, Ne.symm nz]
    refine ⟨σ,⟨?_,?_⟩,?_,fun j _ => ⟨_,self_near _,Set.mem_univ _⟩⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [z,o,cc,cm]
    · intro i ne j
      refine ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,?_⟩
      rw [other i ne, o, sdiff_empty, sdiff_empty]
      simp only [v, inter_self, cm, show 2 ≤ 4 by decide, if_true]
      split <;> norm_num
    · rw [z]
      exact self_near _
  · have low (Y : Out 8) (hy : Y ∈ layer 0 v 1) : (Y ∩ M).card ≤ 2 := by
      obtain ⟨τ,⟨_,ok⟩,⟨sub,_⟩,_⟩ := hy
      obtain ⟨X,_,D,_,_,cd,le⟩ := ok 1 nz 0
      by_contra! many
      have high : 2 ≤ ((bundle_of τ 0 \ D) ∩ M).card := by
        have a := card_sdiff_add_card_inter (Y ∩ M) D
        have b := card_le_card (show (Y ∩ M) ∩ D ⊆ D from inter_subset_right)
        have c := card_le_card (show (Y ∩ M) \ D ⊆ (bundle_of τ 0 \ D) ∩ M by
          intro x hx
          obtain ⟨h,hd⟩ := mem_sdiff.mp hx
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨sub (mem_inter.mp h).1,hd⟩,(mem_inter.mp h).2⟩)
        omega
      have small : ¬ 2 ≤ ((bundle_of τ 1 \ X) ∩ M).card := by
        have a := card_sdiff_add_card_eq_card (show Y ∩ M ⊆ M from inter_subset_right)
        have b := card_le_card (show (bundle_of τ 1 \ X) ∩ M ⊆ M \ (Y ∩ M) by
          intro x hx
          obtain ⟨h,hm⟩ := mem_inter.mp hx
          refine mem_sdiff.mpr ⟨hm,fun h' => nz ?_⟩
          exact (bmem.mp (mem_sdiff.mp h).1).symm.trans (bmem.mp (sub (mem_inter.mp h').1)))
        omega
      norm_num [v,high,small] at le
    rintro ⟨σ,⟨bal,_⟩,⟨sub,_⟩,riv⟩
    obtain ⟨Y,⟨hy,cy⟩,mem⟩ := riv 1 nz
    have dis : Disjoint (bundle_of σ 0) (bundle_of σ 1) := by
      exact disjoint_left.mpr fun _ a b => nz ((bmem.mp b).symm.trans (bmem.mp a))
    have cov : bundle_of σ 0 ∪ bundle_of σ 1 = univ := by
      ext x
      simp only [mem_union,bmem,mem_univ,iff_true]
      exact or_iff_not_imp_left.mpr (other (σ x))
    have cnt := card_union_of_disjoint dis
    rw [cov,card_univ,Fintype.card_fin] at cnt
    have b := bal 0 1
    have hYM : Y ∩ M = Y := by
      apply inter_eq_left.mpr
      intro x hx
      by_contra bad
      exact disjoint_left.mp dis (sub (mem_compl.mpr bad)) (hy hx)
    have l := low Y mem
    rw [hYM] at l
    have a := card_sdiff_add_card_eq_card hy
    omega
