import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions

/-!
# subsidy_two_slot_exchange

Topic: fair_division   Node: 266f8a05b408

Provenance: helper lemma. OP-4525, IN-2974. Local path obstruction at a fixed set of pairs, experiments 83208 and 83213.

For a real n by n score table with distinct slots a,b, define W(u,v,π) as the sum of scores under a permutation of rows to slots after substituting columns u,v at a,b. Let H(u,v) be a score bounding all W(u,v,π) above and attained by some π for each u,v. Then for arbitrary real columns u,v,s,t, the sum H(u,v)+H(s,t) is at most the larger of H(u,s)+H(v,t) and H(u,t)+H(v,s). Columns need not be distinct.
-/

set_option maxHeartbeats 1300000

theorem subsidy_two_slot_exchange {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (w : Fin n → Fin n → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    let W := fun (u v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) =>
      (∑ j, if j = a ∨ j = b then 0 else w j (π j)) + u (π a) + v (π b)
    (∀ u v, (∀ π, W u v π ≤ H u v) ∧ ∃ π, H u v = W u v π) →
    ∀ u v s t, H u v + H s t ≤ max (H u s + H v t) (H u t + H v s) := by
  classical
  intro W hmax u v s t
  obtain ⟨π,hπ⟩ := (hmax u v).2
  obtain ⟨ρ,hρ⟩ := (hmax s t).2
  let R (g : Fin n → Fin n) := ∑ j, if j = a ∨ j = b then 0 else w j (g j)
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
  let q : Fin n → ℝ := fun r => max (s r - H u s) (t r - H u t)
  have pair : q (τ b) + q (ψ b) = q (ρ a) + q (ρ b) := by
    simpa [f,g,hab.symm] using keep (fun x y => if x = b then q y else 0)
  have left : R τ + u (τ a) + q (τ b) ≤ 0 := by
    rcases max_choice (s (τ b) - H u s) (t (τ b) - H u t) with h|h
    · have h' : R τ + u (τ a) + s (τ b) ≤ H u s := (hmax u s).1 τ
      unfold q
      rw [h]
      linarith only [h']
    · have h' : R τ + u (τ a) + t (τ b) ≤ H u t := (hmax u t).1 τ
      unfold q
      rw [h]
      linarith only [h']
  let M := max (H u s + H v t) (H u t + H v s)
  have right : R ψ + v (ψ a) + q (ψ b) + H u s + H u t ≤ M := by
    rcases max_choice (s (ψ b) - H u s) (t (ψ b) - H u t) with h|h
    · have h' : R ψ + v (ψ a) + s (ψ b) ≤ H v s := (hmax v s).1 ψ
      have bd : H u t + H v s ≤ M := le_max_right _ _
      unfold q
      rw [h]
      linarith only [h',bd]
    · have h' : R ψ + v (ψ a) + t (ψ b) ≤ H v t := (hmax v t).1 ψ
      have bd : H u s + H v t ≤ M := le_max_left _ _
      unfold q
      rw [h]
      linarith only [h',bd]
  have l : s (ρ a) - H u s ≤ q (ρ a) := le_max_left _ _
  have r : t (ρ b) - H u t ≤ q (ρ b) := le_max_right _ _
  rw [ha] at left
  rw [hb] at right
  rw [hπ,hρ]
  change R π + u (π a) + v (π b) + (R ρ + s (ρ a) + t (ρ b)) ≤ M
  linarith only [left,right,pair,frozen,l,r]
