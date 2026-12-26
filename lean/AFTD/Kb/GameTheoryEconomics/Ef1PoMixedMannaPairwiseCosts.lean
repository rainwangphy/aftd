import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimumDeficitStructure
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# ef1_po_mixed_manna_pairwise_costs

Topic: fair_division   Node: 44e2aa8a9519

Provenance: original. Related work: OP-13, arXiv:1807.10684. The nonnegative allocation case is Theorem 4 of The Surprising Frontier of Fairness and Efficiency for Mixed Manna. The deficit minimization and pairwise cost arguments address instances with no such allocation.

For arbitrary signed additive utilities and any positive number of agents, assume positive rescalings of the agents’ rows exist such that for each ordered pair i,j at most one universally strictly negative item costs j more than i after rescaling. A complete EF1 and integrally Pareto-optimal allocation exists. The other items have arbitrary values.
-/

theorem ef1_po_mixed_manna_pairwise_costs (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ (i j : Fin n) (x y : Fin m), (∀ k, v k x < 0) → (∀ k, v k y < 0) →
      w j * v j x < w i * v i x → w j * v j y < w i * v i y → x = y) :
    ∃ a : Fin m → Fin n, ef1_po_mixed_manna_is_ef1 v a ∧ ef1_po_mixed_manna_is_po v a := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let u (i : Fin n) (g : Fin m) := w i * v i g
  have neg (i : Fin n) (g : Fin m) (e : u i g < 0) : v i g < 0 := by
    by_contra! he
    exact e.not_ge (mul_nonneg (hw i).le he)
  obtain ⟨a,hp,_,hf'⟩ := mixed_manna_minimum_deficit_structure n m hn u
  have hf : MixedManna.fair u a := by
    intro i j
    rcases hf' i j with he | he | ⟨_,_,x,_,y,_,hne,hx,hy,hl,hm⟩
    · exact Or.inl he
    · exact Or.inr he
    exact (hne (h i j x y (fun k => neg k x (hx k)) (fun k => neg k y (hy k)) hl hm)).elim
  change MixedManna.efficient u a at hp
  change ∃ b : Fin m → Fin n, MixedManna.fair v b ∧ MixedManna.efficient v b
  simp only [MixedManna.fair,MixedManna.efficient,MixedManna.value,u,← Finset.mul_sum] at hf hp
  refine ⟨a,?_,?_⟩
  · intro i j
    rcases hf i j with e | ⟨g,hg,e⟩
    · exact Or.inl ((mul_le_mul_iff_right₀ (hw i)).mp e)
    · exact Or.inr ⟨g,hg,(mul_le_mul_iff_right₀ (hw i)).mp e⟩
  · rintro ⟨b,he,i,hi⟩
    exact hp ⟨b,fun k => mul_le_mul_of_nonneg_left (he k) (hw k).le,
      i,mul_lt_mul_of_pos_left hi (hw i)⟩
