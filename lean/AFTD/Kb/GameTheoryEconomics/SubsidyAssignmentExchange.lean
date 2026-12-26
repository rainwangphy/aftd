import AFTD.Prelude

/-!
# subsidy_assignment_exchange

Topic: fair_division   Node: fe8037307530

Provenance: helper lemma. OP-4525, IN-2862. Assignment reformulation for the arbitrary number of agents case.

For two assignments of n rows to n columns whose combined column multiplicities are two each except for one transfer from a to b, one can redistribute their entries into a permutation and an assignment with the same single transfer from the all-ones multiplicities. The sum of the two assignment weights for the given real matrix stays unchanged. Multiplicities are tested by summing arbitrary real functions of the column, allowing a = b.
-/

theorem subsidy_assignment_exchange {n : ℕ} (w : Fin n → Fin n → ℝ)
    (a b : Fin n) (f g : Fin n → Fin n)
    (h : ∀ r : Fin n → ℝ, (∑ i, (r (f i) + r (g i))) + r a =
      (∑ i, (r i + r i)) + r b) :
    ∃ (π : Equiv.Perm (Fin n)) (d : Fin n → Fin n),
      (∀ r : Fin n → ℝ, (∑ i, r (d i)) + r a = (∑ i, r i) + r b) ∧
      (∑ i, w i (π i)) + (∑ i, w i (d i)) =
        (∑ i, w i (f i)) + ∑ i, w i (g i) := by
  classical
  let t : Fin n → Finset (Fin n) := fun i => {f i, g i}
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion t).card := by
    let R := s.biUnion t
    let r := fun i => if i ∈ R then (1:ℝ) else 0
    have hsum : (∑ i, r i) = (R.card : ℝ) := by
      simp [r]
    have nonneg (i) : 0 ≤ r i := by unfold r; split <;> norm_num
    have one (i) : r i ≤ 1 := by unfold r; split <;> norm_num
    have hcount : (∑ i, (if i ∈ s then (2:ℝ) else 0)) = (s.card : ℝ)*2 := by
      simp
    have lower : (s.card : ℝ)*2 ≤ ∑ i, (r (f i) + r (g i)) := by
      rw [← hcount]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · have hf : f i ∈ R := Finset.mem_biUnion.mpr ⟨i,hi,by simp [t]⟩
        have hg : g i ∈ R := Finset.mem_biUnion.mpr ⟨i,hi,by simp [t]⟩
        norm_num [hi,r,hf,hg]
      · simpa [hi] using add_nonneg (nonneg (f i)) (nonneg (g i))
    have e := h r
    rw [Finset.sum_add_distrib (f := fun i => r i) (g := fun i => r i), hsum] at e
    have q : 2 * (s.card : ℝ) ≤ 2 * (R.card : ℝ) + 1 := by
      linarith only [lower,e,nonneg a,one b]
    have u : 2 * s.card ≤ 2 * R.card + 1 := by exact_mod_cast q
    change s.card ≤ R.card
    omega
  obtain ⟨m,hm,ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let π := Equiv.ofBijective m (Finite.injective_iff_bijective.mp hm)
  let d := fun i => if m i = f i then g i else f i
  have decomp (v : Fin n → Fin n → ℝ) :
      (∑ i, v i (π i)) + (∑ i, v i (d i)) =
        (∑ i, v i (f i)) + ∑ i, v i (g i) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change v i (m i) + v i (d i) = _
    unfold d
    by_cases hi : m i = f i
    · rw [if_pos hi,hi]
    · have hg : m i = g i := by simpa [t,hi] using ht i
      rw [if_neg hi,hg,add_comm]
  refine ⟨π,d,?_,decomp w⟩
  intro r
  have z := decomp (fun _ j => r j)
  rw [Equiv.sum_comp π r] at z
  have e := h r
  simp only [Finset.sum_add_distrib] at e
  linarith only [e,z]
