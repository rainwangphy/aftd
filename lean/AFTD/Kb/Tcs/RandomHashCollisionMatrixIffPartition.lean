import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected
import AFTD.Kb.Tcs.IsPartitionCollisionMatrix

/-!
# random_hash_collision_matrix_iff_partition

Topic: algorithms   Node: fdedabb4b694

Provenance: helper lemma. arXiv:2612.40672 Proposition 4

For any natural number n and any real matrix P on Equiv.Perm (Fin n), P is the collision matrix of a random hash function to a finite alphabet (there exist a finite type Y and a probability distribution w on functions f : Equiv.Perm (Fin n) → Y such that P(π, σ) = ∑ f, w(f) * (if f π = f σ then 1 else 0)) if and only if P is a partition collision matrix (P lies in the convex hull of deterministic partition matrices).
-/

open scoped BigOperators in
/-- A matrix on Equiv.Perm (Fin n) is the collision matrix of a random hash function to a finite alphabet iff it is a partition collision matrix. -/
theorem random_hash_collision_matrix_iff_partition (n : ℕ)
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    (∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y)
      (w : (Equiv.Perm (Fin n) → Y) → ℝ),
      (∀ f, 0 ≤ w f) ∧ (∑ f, w f = 1) ∧
      ∀ π σ, P π σ = ∑ f, w f * (if f π = f σ then (1 : ℝ) else 0)) ↔
    is_partition_collision_matrix n P := by
  classical
  constructor
  · rintro ⟨Y, hFY, hDY, w, hw0, hwsum, hP⟩
    let _ : Fintype Y := hFY
    let _ : DecidableEq Y := hDY
    let X := Equiv.Perm (Fin n)
    let ker : (X → Y) → Setoid X := fun f =>
      ⟨fun π σ => f π = f σ,
        ⟨fun π => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
    refine ⟨fun s => ∑ f with ker f = s, w f, ?_, ?_, ?_⟩
    · intro s
      exact Finset.sum_nonneg (fun f hf => hw0 f)
    · exact (Finset.sum_fiberwise Finset.univ ker w).trans hwsum
    · intro π σ
      calc
        P π σ = ∑ f : X → Y, w f * (if f π = f σ then (1 : ℝ) else 0) := hP π σ
        _ = ∑ s : Setoid X,
              ∑ f with ker f = s, w f * (if f π = f σ then (1 : ℝ) else 0) := by
              rw [← Finset.sum_fiberwise Finset.univ ker
                (fun f => w f * (if f π = f σ then (1 : ℝ) else 0))]
        _ = ∑ s : Setoid X,
              (∑ f with ker f = s, w f) * (if s.r π σ then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro s hs
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro f hf
              have hker : ker f = s := (Finset.mem_filter.mp hf).2
              have hiff : f π = f σ ↔ s.r π σ := by
                rw [← hker]
                rfl
              have hite : (if f π = f σ then (1 : ℝ) else 0) =
                  (if s.r π σ then (1 : ℝ) else 0) := by
                by_cases h : f π = f σ
                · have h' : s.r π σ := hiff.mp h
                  simp [h, h']
                · have h' : ¬ s.r π σ := fun hs => h (hiff.mpr hs)
                  simp [h, h']
              rw [hite]
  · rintro ⟨v, hv0, hvsum, hP⟩
    let X := Equiv.Perm (Fin n)
    let Y := Set X
    let fOf : Setoid X → X → Y := fun s π => {σ : X | s.r π σ}
    have hcl : ∀ (s : Setoid X) (π σ : X), fOf s π = fOf s σ ↔ s.r π σ := by
      intro s π σ
      constructor
      · intro hEq
        have hmem : π ∈ fOf s σ := by
          rw [← hEq]
          exact s.iseqv.refl π
        exact s.iseqv.symm hmem
      · intro hrel
        apply Set.ext
        intro z
        constructor
        · intro hpz
          exact s.iseqv.trans (s.iseqv.symm hrel) hpz
        · intro hsz
          exact s.iseqv.trans hrel hsz
    let W : (X → Y) → ℝ := fun f => ∑ s : Setoid X, if fOf s = f then v s else 0
    refine ⟨Y, inferInstance, inferInstance, W, ?_, ?_, ?_⟩
    · intro f
      apply Finset.sum_nonneg
      intro s hs
      split_ifs
      · exact hv0 s
      · exact le_rfl
    · calc
        ∑ f : X → Y, W f =
            ∑ f : X → Y, ∑ s : Setoid X, (if fOf s = f then v s else 0) := rfl
        _ = ∑ s : Setoid X, ∑ f : X → Y, (if fOf s = f then v s else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ s : Setoid X, v s := by
              apply Finset.sum_congr rfl
              intro s hs
              rw [Finset.sum_ite_eq]
              simp
        _ = 1 := hvsum
    · intro π σ
      let A : (X → Y) → ℝ := fun f => if f π = f σ then (1 : ℝ) else 0
      have hswap : ∑ f : X → Y, W f * A f =
          ∑ s : Setoid X, v s * A (fOf s) := by
        calc
          ∑ f : X → Y, W f * A f =
              ∑ f : X → Y,
                ∑ s : Setoid X, (if fOf s = f then v s else 0) * A f := by
            apply Finset.sum_congr rfl
            intro f hf
            dsimp only [W]
            rw [Finset.sum_mul]
          _ = ∑ s : Setoid X,
                ∑ f : X → Y, (if fOf s = f then v s else 0) * A f := by
            rw [Finset.sum_comm]
          _ = ∑ s : Setoid X, v s * A (fOf s) := by
            apply Finset.sum_congr rfl
            intro s hs
            calc
              ∑ f : X → Y, (if fOf s = f then v s else 0) * A f =
                  ∑ f : X → Y, if fOf s = f then v s * A f else 0 := by
                apply Finset.sum_congr rfl
                intro f hf
                split_ifs <;> ring
              _ = v s * A (fOf s) := by
                rw [Finset.sum_ite_eq]
                simp
      rw [hP π σ]
      calc
        ∑ s : Setoid X, v s * (if s.r π σ then (1 : ℝ) else 0) =
            ∑ s : Setoid X, v s * A (fOf s) := by
          apply Finset.sum_congr rfl
          intro s hs
          have hiff := hcl s π σ
          have hite : (if s.r π σ then (1 : ℝ) else 0) = A (fOf s) := by
            dsimp [A]
            by_cases hh : fOf s π = fOf s σ
            · have hh' : s.r π σ := hiff.mp hh
              simp [hh, hh']
            · have hh' : ¬ s.r π σ := fun hsr => hh (hiff.mpr hsr)
              simp [hh, hh']
          rw [hite]
        _ = ∑ f : X → Y, W f * A f := hswap.symm
