import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyAssignmentExchange
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy

/-!
# subsidy_of_reserve_balance

Topic: fair_division   Node: 513edbcfd5f9

Provenance: helper lemma. OP-4525, IN-2862. Reduction to balancing one family of replacement welfares.

For an arbitrary finite bundle valuation profile, suppose some complete assignment of goods has a distinguished bundle k. Replace k in the menu by another copy of any one bundle x, allowing x = k. Suppose the optimal assignment welfares of these menus all lie within one of each other. Then a complete allocation with envy-free payments between zero and one exists. Menu multiplicities are expressed by summing arbitrary real functions over bundle labels.
-/

theorem subsidy_of_reserve_balance {m n : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Fin m → Fin n) (k : Fin n)
    (h : ∀ (x y : Fin n) (f : Fin n → Fin n),
      (∀ r : Fin n → ℝ, (∑ i, r (f i)) + r k = (∑ i, r i) + r x) →
      ∃ g : Fin n → Fin n,
        (∀ r : Fin n → ℝ, (∑ i, r (g i)) + r k = (∑ i, r i) + r y) ∧
        (∑ i, v i (bundle_of σ (f i))) ≤ (∑ i, v i (bundle_of σ (g i))) + 1) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ), is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  classical
  let w := fun i j => v i (bundle_of σ j)
  let W := fun d : Fin n → Fin n => ∑ i, w i (d i)
  have test (a b : Fin n) (d : Fin n → Fin n)
      (hd : ∀ r : Fin n → ℝ, (∑ i, r (d i)) + r a = (∑ i, r i) + r b) :
      ∃ π : Equiv.Perm (Fin n), W d ≤ W π + 1 := by
    let S := Finset.univ.filter fun g : Fin n → Fin n =>
      ∀ r : Fin n → ℝ, (∑ i, r (g i)) + r k = (∑ i, r i) + r a
    obtain ⟨g,hg,_⟩ := h k a id (fun _ => rfl)
    obtain ⟨e,he,opt⟩ := Finset.exists_max_image S W
      ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
    have ex (r : Fin n → ℝ) : (∑ i, (r (d i) + r (e i))) + r k =
        (∑ i, (r i + r i)) + r b := by
      simp only [Finset.sum_add_distrib]
      linarith only [hd r,(Finset.mem_filter.mp he).2 r]
    obtain ⟨π,f,hf,eq⟩ := subsidy_assignment_exchange w k b d e ex
    obtain ⟨g',hg',hle⟩ := h b a f hf
    have hopt : W g' ≤ W e := opt g' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg'⟩)
    change W f ≤ W g' + 1 at hle
    change W π + W f = W d + W e at eq
    exact ⟨π,by linarith only [hopt,hle,eq]⟩
  obtain ⟨π,p,hp,he⟩ := (subsidy_iff_duplicate_welfare w 1).2 test
  have fiber (i : Fin n) : bundle_of (fun e => π.symm (σ e)) i = bundle_of σ (π i) := by
    ext e
    simp [bundle_of, Equiv.symm_apply_eq]
  refine ⟨fun e => π.symm (σ e),p,⟨fun i => (hp i).1,?_⟩,fun i => (hp i).2⟩
  intro i j
  rw [fiber,fiber]
  exact he i j
