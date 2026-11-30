import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph
import AFTD.Kb.Tcs.IsTSpanner
import AFTD.Kb.Tcs.GatherDiam
import AFTD.Kb.Tcs.M

/-!
# gather_diam_spanner_le

Topic: approximation   Node: 12818534485f

Provenance: helper lemma. arXiv:2611.30875 Theorem 4.3 proof

For an arbitrary vertex type V, an edge-weighted graph G, and a t-spanner G_t of G with t nonnegative, the diameter of any collection of subsets S : Set (Set V) satisfies gather_diam G_t S ≤ t * gather_diam G S.
-/

private lemma gather_diam_spanner_le_aux1 {ι : Sort*} {h f : ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ i, h i ≤ f i) (fle : ∀ i, f i ≤ t * h i) :
    (⨆ i, f i) ≤ t * (⨆ i, h i) ∧ (⨆ i, h i) ≤ (⨆ i, f i) := by
  constructor
  · by_cases hb : BddAbove (Set.range h)
    · by_cases hne : Nonempty ι
      · haveI := hne
        refine ciSup_le (fun i => ?_)
        calc f i ≤ t * h i := fle i
          _ ≤ t * (⨆ i, h i) := mul_le_mul_of_nonneg_left (le_ciSup hb i) ht
      · haveI : IsEmpty ι := not_nonempty_iff.mp hne
        rw [Real.iSup_of_isEmpty, Real.iSup_of_isEmpty, mul_zero]
    · have hbf : ¬ BddAbove (Set.range f) := by
        intro hbf
        apply hb
        obtain ⟨M, hM⟩ := hbf
        exact ⟨M, fun x hx => by obtain ⟨i, rfl⟩ := hx; exact le_trans (hle i) (hM (Set.mem_range_self i))⟩
      rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hbf, mul_zero]
  · by_cases hbf : BddAbove (Set.range f)
    · by_cases hne : Nonempty ι
      · haveI := hne
        refine ciSup_le (fun i => ?_)
        calc h i ≤ f i := hle i
          _ ≤ ⨆ i, f i := le_ciSup hbf i
      · haveI : IsEmpty ι := not_nonempty_iff.mp hne
        rw [Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]
    · have hbh : ¬ BddAbove (Set.range h) := by
        intro hbh
        apply hbf
        obtain ⟨M, hM⟩ := hbh
        exact ⟨t * M, fun x hx => by
          obtain ⟨i, rfl⟩ := hx
          exact le_trans (fle i) (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self i)) ht)⟩
      rw [Real.iSup_of_not_bddAbove hbf, Real.iSup_of_not_bddAbove hbh]

private lemma gather_diam_spanner_le_aux2 {ι : Sort*} {κ : ι → Sort*} {h f : ∀ i, κ i → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hle : ∀ i j, h i j ≤ f i j) (fle : ∀ i j, f i j ≤ t * h i j) :
    (⨆ i, ⨆ j, f i j) ≤ t * (⨆ i, ⨆ j, h i j) ∧
    (⨆ i, ⨆ j, h i j) ≤ (⨆ i, ⨆ j, f i j) := by
  have inner : ∀ i, ((⨆ j, h i j) ≤ (⨆ j, f i j)) ∧ ((⨆ j, f i j) ≤ t * (⨆ j, h i j)) :=
    fun i => ⟨(gather_diam_spanner_le_aux1 ht (fun j => hle i j) (fun j => fle i j)).2,
              (gather_diam_spanner_le_aux1 ht (fun j => hle i j) (fun j => fle i j)).1⟩
  exact gather_diam_spanner_le_aux1 ht (fun i => (inner i).1) (fun i => (inner i).2)

/-- The diameter of any partition in a t-spanner G_t is at most t times its diameter in G. -/
theorem gather_diam_spanner_le {V : Type*}
    (G G_t : EdgeWeightedGraph V) (t : ℝ) (S : Set (Set V))
    (ht : 0 ≤ t)
    (h_spanner : is_t_spanner G_t G t) :
    gather_diam G_t S ≤ t * gather_diam G S := by
  obtain ⟨h1, h2, h3⟩ := h_spanner
  unfold gather_diam
  refine (gather_diam_spanner_le_aux2 (ι := Set V) (κ := fun C => C ∈ S) (t := t) ht
    (h := fun C (_ : C ∈ S) => ⨆ u, ⨆ (hu : u ∈ C), ⨆ v, ⨆ (hv : v ∈ C), G.dist u v)
    (f := fun C (_ : C ∈ S) => ⨆ u, ⨆ (hu : u ∈ C), ⨆ v, ⨆ (hv : v ∈ C), G_t.dist u v) ?_ ?_).1
  · intro C hC
    refine (gather_diam_spanner_le_aux2 (ι := V) (κ := fun u => u ∈ C) (t := t) ht
      (h := fun u (_ : u ∈ C) => ⨆ v, ⨆ (hv : v ∈ C), G.dist u v)
      (f := fun u (_ : u ∈ C) => ⨆ v, ⨆ (hv : v ∈ C), G_t.dist u v) ?_ ?_).2
    · intro u hu
      exact (gather_diam_spanner_le_aux2 (ι := V) (κ := fun v => v ∈ C) (t := t) ht
        (h := fun v (_ : v ∈ C) => G.dist u v)
        (f := fun v (_ : v ∈ C) => G_t.dist u v) (fun v hv => h1 u v) (fun v hv => h2 u v)).2
    · intro u hu
      exact (gather_diam_spanner_le_aux2 (ι := V) (κ := fun v => v ∈ C) (t := t) ht
        (h := fun v (_ : v ∈ C) => G.dist u v)
        (f := fun v (_ : v ∈ C) => G_t.dist u v) (fun v hv => h1 u v) (fun v hv => h2 u v)).1
  · intro C hC
    refine (gather_diam_spanner_le_aux2 (ι := V) (κ := fun u => u ∈ C) (t := t) ht
      (h := fun u (_ : u ∈ C) => ⨆ v, ⨆ (hv : v ∈ C), G.dist u v)
      (f := fun u (_ : u ∈ C) => ⨆ v, ⨆ (hv : v ∈ C), G_t.dist u v) ?_ ?_).1
    · intro u hu
      exact (gather_diam_spanner_le_aux2 (ι := V) (κ := fun v => v ∈ C) (t := t) ht
        (h := fun v (_ : v ∈ C) => G.dist u v)
        (f := fun v (_ : v ∈ C) => G_t.dist u v) (fun v hv => h1 u v) (fun v hv => h2 u v)).2
    · intro u hu
      exact (gather_diam_spanner_le_aux2 (ι := V) (κ := fun v => v ∈ C) (t := t) ht
        (h := fun v (_ : v ∈ C) => G.dist u v)
        (f := fun v (_ : v ∈ C) => G_t.dist u v) (fun v hv => h1 u v) (fun v hv => h2 u v)).1
