import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_stationary_ends

Topic: combinatorics   Node: afb842c024d6

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Project states onto one label consumed at each integer time of a reference line. See the campaign note on the stationary obstruction.

In a finite measure space let each integer translation preserve measure. At time t and integer level j observe a finite collection of sets of integers, each differing from the integers at most t by a finite set. Translating the observation by u takes the collection at time t+u and subtracts u from its labels. Assume the events that some set contains a given label, or some set omits it, are measurable. Almost surely, for every level j and label r there are arbitrarily late times when every set at j contains r and arbitrarily early times when every set there omits r.
-/

open MeasureTheory Filter Topology in
open scoped ENNReal in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_ends_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (V : Ω → Finset (Set ℤ))
    (finite : ∀ ω, ∀ T ∈ V ω, (T \ Set.Iic 0).Finite ∧ (Set.Iic 0 \ T).Finite)
    (observed : ∀ r : ℤ,
      MeasurableSet {ω | ∃ X ∈ V ω, r ∈ X} ∧ MeasurableSet {ω | ∃ X ∈ V ω, r ∉ X}) :
    let B := fun n : ℕ => {ω | ∃ X ∈ V ω, ∃ r : ℤ,
      (r ≤ -(n:ℤ) ∧ r ∉ X) ∨ ((n:ℤ) < r ∧ r ∈ X)}
    (∀ n, MeasurableSet (B n)) ∧ Tendsto (μ ∘ B) atTop (𝓝 0) := by
  classical
  intro B
  have mb (n) : MeasurableSet (B n) := by
    have eq : B n =
        (⋃ r : ℤ, ⋃ _ : r ≤ -(n:ℤ), {ω | ∃ X ∈ V ω, r ∉ X}) ∪
        (⋃ r : ℤ, ⋃ _ : (n:ℤ) < r, {ω | ∃ X ∈ V ω, r ∈ X}) := by
      ext ω
      simp only [B,Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨X,hX,r,⟨l,h⟩|⟨l,h⟩⟩
        · exact .inl ⟨r,l,X,hX,h⟩
        exact .inr ⟨r,l,X,hX,h⟩
      rintro (⟨r,l,X,hX,h⟩|⟨r,l,X,hX,h⟩)
      · exact ⟨X,hX,r,.inl ⟨l,h⟩⟩
      exact ⟨X,hX,r,.inr ⟨l,h⟩⟩
    rw [eq]
    exact (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => (observed r).2).union
      (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => (observed r).1)
  have anti : Antitone B := by
    intro n m h ω hw
    obtain ⟨X,hX,r,hr⟩ := hw
    refine ⟨X,hX,r,?_⟩
    rcases hr with ⟨l,u⟩|⟨l,u⟩
    · exact .inl ⟨by omega,u⟩
    exact .inr ⟨by omega,u⟩
  have empty : (⋂ n, B n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω h
    have bf : (⋃ X ∈ (V ω : Set (Set ℤ)), (X \ Set.Iic 0) ∪ (Set.Iic 0 \ X)).Finite :=
      (V ω).finite_toSet.biUnion fun X hX => (finite ω X hX).1.union (finite ω X hX).2
    obtain ⟨a,lo⟩ := bf.bddBelow
    obtain ⟨b,hi⟩ := bf.bddAbove
    obtain ⟨X,hX,r,hr⟩ := Set.mem_iInter.mp h ((-a).toNat+b.toNat+1)
    have mem : r ∈ ⋃ X ∈ (V ω : Set (Set ℤ)), (X \ Set.Iic 0) ∪ (Set.Iic 0 \ X) := by
      refine Set.mem_iUnion.mpr ⟨X,Set.mem_iUnion.mpr ⟨hX,?_⟩⟩
      rcases hr with ⟨l,u⟩|⟨l,u⟩
      · exact .inr ⟨Set.mem_Iic.mpr (by omega),u⟩
      exact .inl ⟨u,fun v => by have := Set.mem_Iic.mp v; omega⟩
    have lr := lo mem
    have ur := hi mem
    rcases hr with ⟨l,_⟩|⟨l,_⟩ <;> omega
  refine ⟨mb,?_⟩
  simpa only [empty,measure_empty] using tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (mb n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩

open MeasureTheory in
theorem balanced_chain_stationary_ends {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (σ : ℤ → Ω → Ω) (inv : ∀ u, MeasurePreserving (σ u) μ μ)
    (V : Ω → ℤ → ℤ → Finset (Set ℤ))
    (finite : ∀ ω t j, ∀ T ∈ V ω t j, (T \ Set.Iic t).Finite ∧ (Set.Iic t \ T).Finite)
    (shift : ∀ ω u t j (X : Set ℤ), X ∈ V (σ u ω) t j ↔
      {r : ℤ | r-u ∈ X} ∈ V ω (t+u) j)
    (observed : ∀ t j r : ℤ,
      MeasurableSet {ω | ∃ X ∈ V ω t j, r ∈ X} ∧ MeasurableSet {ω | ∃ X ∈ V ω t j, r ∉ X}) :
    ∀ᵐ ω ∂μ, ∀ j r b : ℤ,
      (∃ t ≥ b, ∀ X ∈ V ω t j, r ∈ X) ∧
      (∃ t ≤ b, ∀ X ∈ V ω t j, r ∉ X) := by
  classical
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun r => ae_all_iff.mpr fun b => ?_
  let B := fun n : ℕ => {ω | ∃ X ∈ V ω 0 j, ∃ q : ℤ,
      (q ≤ -(n:ℤ) ∧ q ∉ X) ∨ ((n:ℤ) < q ∧ q ∈ X)}
  obtain ⟨mb,vanish⟩ := balanced_chain_ends_tail μ (fun ω => V ω 0 j)
    (fun ω => finite ω 0 j) (observed 0 j)
  have bound (A : Set Ω) (h : ∀ n : ℕ, ∃ t : ℤ, A ⊆ σ t ⁻¹' B n) : μ A = 0 := by
    refine le_antisymm (ge_of_tendsto vanish (Filter.Eventually.of_forall ?_)) bot_le
    intro n
    obtain ⟨t,ht⟩ := h n
    exact (measure_mono ht).trans_eq ((inv t).measure_preimage (mb n).nullMeasurableSet)
  have center (ω) (t) (X) (hx : X ∈ V ω t j) :
      {q : ℤ | q+t ∈ X} ∈ V (σ t ω) 0 j := by
    rw [shift,zero_add]
    simpa only [Set.mem_ofPred_eq,sub_add_cancel,Set.setOf_mem_eq] using hx
  refine Filter.eventually_and.mpr ⟨?_,?_⟩
  · rw [ae_iff]
    apply bound
    intro n
    let t : ℤ := max b (r+n)
    refine ⟨t,?_⟩
    intro ω hw
    change ¬ ∃ t ≥ b, ∀ X ∈ V ω t j, r ∈ X at hw
    push Not at hw
    obtain ⟨X,hx,miss⟩ := hw t (le_max_left _ _)
    refine ⟨_,center ω t X hx,r-t,.inl ⟨?_,?_⟩⟩
    · dsimp [t]; omega
    simpa only [Set.mem_ofPred_eq,sub_add_cancel] using miss
  · rw [ae_iff]
    apply bound
    intro n
    let t : ℤ := min b (r-n-1)
    refine ⟨t,?_⟩
    intro ω hw
    change ¬ ∃ t ≤ b, ∀ X ∈ V ω t j, r ∉ X at hw
    push Not at hw
    obtain ⟨X,hx,seen⟩ := hw t (min_le_left _ _)
    refine ⟨_,center ω t X hx,r-t,.inr ⟨?_,?_⟩⟩
    · dsimp [t]; omega
    simpa only [Set.mem_ofPred_eq,sub_add_cancel] using seen
