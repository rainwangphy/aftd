import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions

/-!
# subsidy_simultaneous_pair_protection

Topic: fair_division   Node: 9fcff8e8edd6

Provenance: helper lemma. OP-4525, IN-2862. Simultaneous local replacement criterion for the eight-good residual problem, allowing overlapped columns. Generalizes subsidy_opposite_pair_protection.

There are n slots for n rows and two distinct slots a and b. Other slots have an arbitrary real score table. For each of m ≥ 2 goods there is a singleton vector X_i of row scores. Each ordered pair of distinct goods i,j has a vector P_ij componentwise at most X_i and X_j. Some ordered pair i,j of distinct goods works simultaneously for all goods k. Any permutation of rows to slots with X_k at a and P_ij at b scores at most some permutation with X_k in both slots. This includes k equal to one of the pair endpoints, with no symmetry requirement on the pairs.
-/

set_option maxHeartbeats 1300000

theorem subsidy_simultaneous_pair_protection {n m : ℕ} (hm : 2 ≤ m)
    (a b : Fin n) (hab : a ≠ b) (w : Fin n → Fin n → ℝ)
    (X : Fin m → Fin n → ℝ) (P : Fin m → Fin m → Fin n → ℝ)
    (h : ∀ i j, i ≠ j → ∀ r, P i j r ≤ X i r ∧ P i j r ≤ X j r) :
    let W := fun (u v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) =>
      (∑ j, if j = a ∨ j = b then 0 else w j (π j)) + u (π a) + v (π b)
    ∃ i j : Fin m, i ≠ j ∧ ∀ k : Fin m, ∀ π : Equiv.Perm (Fin n),
      ∃ τ : Equiv.Perm (Fin n), W (X k) (P i j) π ≤ W (X k) (X k) τ := by
  classical
  intro W
  let R (g : Fin n → Fin n) := ∑ j, if j = a ∨ j = b then 0 else w j (g j)
  have attain (k : Fin m) : ∃ ρ : Equiv.Perm (Fin n),
      ∀ ψ : Equiv.Perm (Fin n), W (X k) (X k) ψ ≤ W (X k) (X k) ρ := by
    obtain ⟨ρ,_,best⟩ := Finset.exists_max_image Finset.univ
      (W (X k) (X k)) ⟨Equiv.refl _,Finset.mem_univ _⟩
    exact ⟨ρ,fun ψ => best _ (Finset.mem_univ _)⟩
  choose σ best using attain
  let F := fun k => W (X k) (X k) (σ k)
  let S := Finset.univ.filter fun t : Fin m × Fin m × Equiv.Perm (Fin n) =>
    t.1 ≠ t.2.1
  have ne : S.Nonempty := by
    refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩,Equiv.refl _), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,?_⟩⟩
    simp
  obtain ⟨⟨i,j,ρ⟩,ok,top⟩ := Finset.exists_max_image S
    (fun t => W (X t.1) (X t.2.1) t.2.2 - F t.1 - F t.2.1) ne
  have ij : i ≠ j := (Finset.mem_filter.mp ok).2
  refine ⟨i,j,ij,?_⟩
  intro k π
  have ends (l : Fin m) (hl : l = i ∨ l = j) (r : Fin n) : P i j r ≤ X l r := by
    rcases hl with rfl|rfl
    · exact (h _ _ ij r).1
    · exact (h _ _ ij r).2
  by_cases hk : k = i ∨ k = j
  · exact ⟨π,add_le_add_right (ends _ hk _) _⟩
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
  let q : Fin n → ℝ := fun r => max (X i r - F i) (X j r - F j)
  have pick (r : Fin n) : ∃ l, (l = i ∨ l = j) ∧ q r = X l r - F l := by
    rcases max_choice (X i r - F i) (X j r - F j) with e|e
    · exact ⟨i,Or.inl rfl,e⟩
    · exact ⟨j,Or.inr rfl,e⟩
  have pair : q (τ b) + q (ψ b) = q (ρ a) + q (ρ b) := by
    simpa [f,g,hab.symm] using keep (fun u v => if u = b then q v else 0)
  have left : R τ + X k (τ a) + q (τ b) - F k ≤
      R ρ + X i (ρ a) + X j (ρ b) - F i - F j := by
    obtain ⟨l,hl,hq⟩ := pick (τ b)
    have kl : k ≠ l := by rintro rfl; exact hk hl
    rw [hq]
    have tt : R τ + X k (τ a) + X l (τ b) - F k - F l ≤
        R ρ + X i (ρ a) + X j (ρ b) - F i - F j :=
      top (k,l,τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,kl⟩)
    linarith only [tt]
  have right : R ψ + P i j (ψ a) + q (ψ b) ≤ 0 := by
    obtain ⟨l,hl,hq⟩ := pick (ψ b)
    rw [hq]
    have tt : R ψ + X l (ψ a) + X l (ψ b) ≤ F l := best l ψ
    linarith only [tt,ends l hl (ψ a)]
  have l : X i (ρ a) - F i ≤ q (ρ a) := le_max_left _ _
  have r : X j (ρ b) - F j ≤ q (ρ b) := le_max_right _ _
  rw [ha] at left
  rw [hb] at right
  refine ⟨σ k,?_⟩
  change R π + X k (π a) + P i j (π b) ≤ F k
  linarith only [left,right,pair,frozen,l,r]
