import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.FiniteFunctionExistsPositivePeriod
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_rotate_for_deletion

Topic: fair_division   Node: f6a0421c6bfc

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Reuse finite_function_exists_positive_period for the rotation. This avoids accidentally assuming a stronger hypothesis in the reverse implication.

Given any nonempty set of agents, nonnegative additive utilities and a disjoint EFX assignment containing a bundle of at least two goods, there is a permutation of whole bundles preserving EFX and an agent s whose new bundle can lose an item g while covering every deletion of every original bundle in row s. Each agent still earns at least the value of g after deleting g. This g is a cheapest item of the new bundle of s in her own row.
-/

set_option maxHeartbeats 1400000
open Function Finset EfxTwin

theorem efx_rotate_for_deletion {n m : ℕ} (hn : 0 < n) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m)
    (dis : is_partial_allocation X)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (large : ∃ j, ∃ g ∈ X j, ∃ y ∈ X j, y ≠ g) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n) (g : Fin m),
      g ∈ X (p s) ∧ (∀ i j, i ≠ j → Pass (u i) (X (p i)) (X (p j))) ∧
      (∀ j, Pass (u s) ((X (p s)).erase g) (X j)) ∧
      (∀ i, u i g ≤ EfxTwin.V (u i) ((X (p i)).erase g)) ∧
      ∀ x ∈ X (p s), u s g ≤ u s x := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let D := (univ : Finset (Fin n × Fin m)).filter fun e =>
    e.2 ∈ X e.1 ∧ ∃ y ∈ X e.1, y ≠ e.2
  have dn : D.Nonempty := by
    obtain ⟨j,g,gj,y,yj,ne⟩ := large
    exact ⟨(j,g),mem_filter.mpr ⟨mem_univ _,gj,y,yj,ne⟩⟩
  have mono (i : Fin n) {A B : Bag m} (sub : A ⊆ B) :
      EfxTwin.V (u i) A ≤ EfxTwin.V (u i) B :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => hu _ _)
  have pick (i : Fin n) : ∃ j, ∃ g ∈ X j, (∃ y ∈ X j, y ≠ g) ∧
      ∀ k, Pass (u i) ((X j).erase g) (X k) := by
    obtain ⟨⟨j,g⟩,dm,top⟩ := D.exists_max_image
      (fun e => EfxTwin.V (u i) ((X e.1).erase e.2)) dn
    obtain ⟨gj,extra⟩ := (mem_filter.mp dm).2
    refine ⟨j,g,gj,extra,?_⟩
    intro k x xk
    by_cases h : ∃ y ∈ X k, y ≠ x
    · exact top (k,x) (mem_filter.mpr ⟨mem_univ _,xk,h⟩)
    exact mono i fun y hy => (h ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩).elim
  choose f a mark more best using pick
  obtain ⟨k,hk,s,hs⟩ := finite_function_exists_positive_period f
  let C := Function.ptsOfPeriod f k
  let e : Equiv.Perm C := Equiv.ofBijective
    ((Function.bijOn_ptsOfPeriod f hk).mapsTo.restrict f C C)
    (Function.bijOn_ptsOfPeriod f hk).bijective
  let p : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype e
  have onC (i) (h : i ∈ C) : p i = f i := Equiv.Perm.ofSubtype_apply_of_mem e h
  have ps := onC s hs
  have safe (i j) : Pass (u i) (X (p i)) (X j) := by
    by_cases h : i ∈ C
    · rw [onC i h]
      exact fun x hx => (best i j x hx).trans (mono i (erase_subset _ _))
    rw [show p i = i from Equiv.Perm.ofSubtype_apply_of_not_mem e h]
    by_cases ne : i = j
    · subst j
      exact fun x _ => mono i (erase_subset _ _)
    exact fair i j ne
  refine ⟨p,s,a s,by rw [ps]; exact mark s,fun i j _ => safe i (p j),by rw [ps]; exact best s,?_,?_⟩
  · intro i
    obtain ⟨y,yf,ne⟩ := more s
    have sub : {a s} ⊆ (X (f s)).erase y :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨ne.symm,mark s⟩)
    have le : u i (a s) ≤ EfxTwin.V (u i) ((X (f s)).erase y) := by
      simpa only [EfxTwin.V,additive_valuation,sum_singleton] using mono i sub
    by_cases h : i = s
    · subst i
      rw [ps]
      exact le.trans (best s (f s) y yf)
    have skip : a s ∉ X (p i) := fun t =>
      disjoint_left.mp (dis (p i) (p s) (p.injective.ne h)) t
        (show a s ∈ X (p s) by rw [ps]; exact mark s)
    rw [erase_eq_of_notMem skip]
    exact le.trans (safe i (f s) y yf)
  rw [ps]
  intro x hx
  have h := best s (f s) x hx
  have cut (b) (hb : b ∈ X (f s)) :
      EfxTwin.V (u s) ((X (f s)).erase b) + u s b = EfxTwin.V (u s) (X (f s)) :=
    sum_erase_add _ _ hb
  linarith only [cut x hx,cut _ (mark s),h]
