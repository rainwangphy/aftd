import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_extend_site

Topic: combinatorics   Node: fde74288d877

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2, suppose a homogeneous sequence of length n ≥ d+1 has open affine halfspaces with empty intersection containing each corresponding color after at most t deletions. If a point of the sequence lies in all but possibly one halfspace, length n+r fails the tolerance t+1 guarantee.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2, suppose a homogeneous sequence of length n ≥ d+1 has open affine halfspaces with empty intersection containing each corresponding color after at most t deletions. If a point of the sequence lies in all but possibly one halfspace, length n+r fails the tolerance t+1 guarantee. -/
theorem alternating_tverberg_extend_site
    {d n r t : ℕ} (hr : 2 ≤ r) (hdn : d + 1 ≤ n)
    (p : Fin n → Fin d → ℝ) (Y : Finset (Fin n))
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hp : is_order_type_homogeneous d n p) (hY : Y.card ≤ t)
    (hne : ∀ x : Fin d → ℝ, ∃ i, L i x ≤ b i)
    (hgood : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → k ∉ Y → b i < L i (p k))
    (site : Fin n) (excluded : Fin r)
    (hs : ∀ i, i ≠ excluded → b i < L i (p site)) :
    ¬ alternating_tverberg_tolerant d r (t+1) (n+r) := by
  classical
  let σ : Fin n → Fin (n+r) := fun k =>
    ⟨if k.val < site.val then k.val else k.val + r, by split <;> omega⟩
  let π : Fin (n+r) → Fin n := fun j =>
    ⟨if j.val < site.val then j.val else max site.val (j.val - r),
      by split <;> omega⟩
  have hmono : Monotone π := by
    intro i j hij
    rw [Fin.le_def] at hij ⊢
    dsimp only [π]
    split_ifs <;> omega
  have hsurj : Function.Surjective π := by
    intro k
    refine ⟨σ k, Fin.ext ?_⟩
    dsimp only [π, σ]
    split_ifs <;> omega
  let D : Finset (Fin (n+r)) := Finset.univ.filter fun j =>
    site.val ≤ j.val ∧ j.val < site.val + r ∧ j.val % r = excluded.val
  have hD : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨_, hi₁, hi₂, hi₃⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hj₁, hj₂, hj₃⟩ := Finset.mem_filter.mp hj
    have he : Nat.ModEq r i.val j.val := hi₃.trans hj₃.symm
    exact Fin.ext (he.eq_of_abs_lt (by rw [abs_lt]; omega))
  let Z := Y.image σ ∪ D
  have hZ : Z.card ≤ t + 1 :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans hY) hD)
  have hpoint (j : Fin (n+r)) (i : Fin r) (he : j.val % r = i.val) (hj : j ∉ Z) :
      b i < L i (p (π j)) := by
    by_cases h : site.val ≤ j.val ∧ j.val < site.val + r
    · have hsite : π j = site := by
        apply Fin.ext
        dsimp only [π]
        split <;> omega
      rw [hsite]
      apply hs
      intro hix
      exact hj (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, h.1, h.2, he.trans (congrArg Fin.val hix)⟩)))
    · have hback : σ (π j) = j := by
        apply Fin.ext
        dsimp only [σ, π]
        split_ifs <;> omega
      apply hgood
      · rw [← he, ← hback, show π (σ (π j)) = π j by rw [hback]]
        dsimp only [σ]
        split <;> simp [Nat.add_mod_right]
      · intro hy
        exact hj (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨π j, hy, hback⟩)))
  let c : Fin (n+r) → Fin r := fun j => ⟨j.val % r, Nat.mod_lt _ (by omega)⟩
  let U : Fin (n+r) → Set (Fin d → ℝ) := fun j =>
    if j ∈ Z then Set.univ else {x | b (c j) < L (c j) x}
  have hopen (j : Fin (n+r)) : IsOpen (U j) := by
    dsimp only [U]
    split
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (L (c j)).continuous
  have hmem (j : Fin (n+r)) : p (π j) ∈ U j := by
    dsimp only [U]
    split
    · exact Set.mem_univ _
    · exact hpoint j (c j) rfl ‹_›
  obtain ⟨q, hq, hU⟩ := order_type_homogeneous_smoothing hdn p hp π hmono hsurj U hopen hmem
  intro ht
  obtain ⟨x, hx⟩ := ht q hq Z hZ
  obtain ⟨i, hi⟩ := hne x
  apply (not_lt_of_ge hi)
  have hc : Convex ℝ {y | b i < L i y} :=
    convex_halfSpace_gt (L i).toLinearMap.isLinear (b i)
  refine convexHull_min ?_ hc (Set.mem_iInter.mp hx i)
  rintro _ ⟨j, ⟨he, hj⟩, rfl⟩
  have hci : c j = i := Fin.ext he
  simpa only [U, if_neg hj, hci] using hU j
