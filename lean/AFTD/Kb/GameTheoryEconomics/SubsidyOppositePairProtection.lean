import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions

/-!
# subsidy_opposite_pair_protection

Topic: fair_division   Node: 88dba0e53083

Provenance: helper lemma. OP-4525, IN-2862. Local simultaneous replacement inequality for the two-short residual question. The two variable columns may overlap in goods.

Consider n slots for n rows, with real scores in the fixed slots and two distinct remaining slots a,b. For three goods indexed by k let X_k be singleton score vectors and P_k the score vectors of the opposite pairs. Assume P_i is componentwise at most X_j whenever i and j are distinct. For some k, every permutation assigning rows to slots with X_k at a and P_k at b has welfare at most the welfare of some permutation with X_k at both a and b. Welfare is the sum of scores at the assigned rows.
-/

set_option maxHeartbeats 1300000

theorem subsidy_opposite_pair_protection {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (w : Fin n → Fin n → ℝ)
    (X P : Fin 3 → Fin n → ℝ)
    (h : ∀ (i j : Fin 3), i ≠ j → ∀ r, P i r ≤ X j r) :
    let W := fun (u v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) =>
      (∑ j, if j = a ∨ j = b then 0 else w j (π j)) + u (π a) + v (π b)
    ∃ k : Fin 3, ∀ π : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin n),
      W (X k) (P k) π ≤ W (X k) (X k) τ := by
  classical
  intro W
  let R (g : Fin n → Fin n) := ∑ j, if j = a ∨ j = b then 0 else w j (g j)
  let S := Finset.univ.filter fun t : Fin 3 × Fin 3 × Equiv.Perm (Fin n) =>
    t.1 ≠ t.2.1
  have ne : S.Nonempty := ⟨(0,1,Equiv.refl _),by simp [S]⟩
  obtain ⟨⟨i,j,ρ⟩,ok,top⟩ := Finset.exists_max_image S
    (fun t => W (P t.1) (P t.2.1) t.2.2) ne
  have avail : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,hi,hj⟩ := avail i j
  refine ⟨k,fun π => ?_⟩
  let f : Fin n → Fin n := fun u => if u = b then ρ a else π u
  let g : Fin n → Fin n := fun u => if u = a then π b else ρ u
  have bal (r : Fin n → ℝ) : (∑ u, (r (f u) + r (g u))) = (∑ u, r u) + ∑ u, r u := by
    have row (u : Fin n) : r (f u) + r (g u) =
        r (π u) + r (ρ u) + (if u = b then r (ρ a) - r (π b) else 0) +
          (if u = a then r (π b) - r (ρ a) else 0) := by
      by_cases ha : u = a
      · subst u
        simp [f,g,hab]
      by_cases hb : u = b
      · subst u
        simp [f,g,ha]
        ring
      simp [f,g,ha,hb]
    simp only [row,Finset.sum_add_distrib]
    rw [Equiv.sum_comp π r,Equiv.sum_comp ρ r]
    simp
    ring
  obtain ⟨τ,ψ,hta,hpa,keep⟩ := SubsidyOmit.color f g a bal
  have ha : τ a = π a := by simpa [f,hab] using hta
  have hb : ψ a = π b := by simpa [g] using hpa
  have frozen : R τ + R ψ = R π + R ρ := by
    refine (keep (fun u v => if u = a ∨ u = b then 0 else w u v)).trans ?_
    unfold R
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases ua : u = a
    · simp [ua]
    by_cases ub : u = b
    · simp [ub]
    simp [f,g,ua,ub]
  let m : Fin n → ℝ := fun r => max (P i r) (P j r)
  have pair : m (τ b) + m (ψ b) = m (ρ a) + m (ρ b) := by
    simpa [f,g,hab.symm] using keep (fun u v => if u = b then m v else 0)
  have mt : m (τ b) ≤ X k (τ b) := max_le (h i k hi.symm _) (h j k hj.symm _)
  have cap : R ψ + P k (ψ a) + m (ψ b) ≤ R ρ + P i (ρ a) + P j (ρ b) := by
    rcases max_choice (P i (ψ b)) (P j (ψ b)) with e|e
    · rw [show m (ψ b) = P i (ψ b) from e]
      exact top (k,i,ψ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    · rw [show m (ψ b) = P j (ψ b) from e]
      exact top (k,j,ψ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨τ,?_⟩
  change R π + X k (π a) + P k (π b) ≤ R τ + X k (τ a) + X k (τ b)
  rw [ha]
  rw [hb] at cap
  have l : P i (ρ a) ≤ m (ρ a) := le_max_left _ _
  have r : P j (ρ b) ≤ m (ρ b) := le_max_right _ _
  linarith only [frozen,pair,mt,cap,l,r]
