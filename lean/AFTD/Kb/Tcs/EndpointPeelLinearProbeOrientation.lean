import AFTD.Prelude

/-!
# endpoint_peel_linear_probe_orientation

Topic: graphs   Node: e7a804bf3e25

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

If every linear functional on a finite-dimensional space matches two arrays of row vectors up to one common exchange of the two ends, then one exchange matches every row vector simultaneously.
-/

open Finset in
theorem endpoint_peel_linear_probe_orientation {ι : Type*} [Fintype ι]
    (N : ℕ) (a b c d : ℕ → ι → ℝ)
    (h : ∀ f : ι → ℝ,
      (∀ i < N, (∑ k, f k * a i k) = ∑ k, f k * c i k) ∧
        (∀ i < N, (∑ k, f k * b i k) = ∑ k, f k * d i k) ∨
      (∀ i < N, (∑ k, f k * a i k) = ∑ k, f k * d i k) ∧
        (∀ i < N, (∑ k, f k * b i k) = ∑ k, f k * c i k)) :
    (∀ i < N, a i = c i ∧ b i = d i) ∨ (∀ i < N, a i = d i ∧ b i = c i) := by
  classical
  let D (g : ℕ → ι → ℝ) (f : ι → ℝ) : Fin N → ℝ := fun i => ∑ k, f k * g i k
  let F (g g' : ℕ → ι → ℝ) (f : ι → ℝ) := (D g f, D g' f)
  have hadd (g g' : ℕ → ι → ℝ) (f f' : ι → ℝ) :
      F g g' (f+f') = F g g' f + F g g' f' := by
    apply Prod.ext <;> funext i <;> simp [F,D,add_mul,Finset.sum_add_distrib]
  have hor (f : ι → ℝ) : F a b f = F c d f ∨ F a b f = F d c f := by
    rcases h f with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left; exact Prod.ext (funext fun i => h₁ _ i.isLt) (funext fun i => h₂ _ i.isLt)
    · right; exact Prod.ext (funext fun i => h₁ _ i.isLt) (funext fun i => h₂ _ i.isLt)
  have hu : (∀ f, F a b f = F c d f) ∨ (∀ f, F a b f = F d c f) := by
    by_contra! hn
    obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := hn
    have hf' := (hor f).resolve_left hf
    have hg' := (hor g).resolve_right hg
    rcases hor (f+g) with H|H
    · rw [hadd,hadd,hg'] at H
      exact hf (add_right_cancel H)
    · rw [hadd,hadd,hf'] at H
      exact hg (add_left_cancel H)
  have recover (x y : ℕ → ι → ℝ) (H : ∀ f, F a b f = F x y f) :
      ∀ i < N, a i = x i ∧ b i = y i := by
    intro i hi
    constructor
    · funext j
      have h' := congrArg (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 ⟨i,hi⟩)
        (H (fun k => if k=j then 1 else 0))
      simpa [F,D,ite_mul] using h'
    · funext j
      have h' := congrArg (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.2 ⟨i,hi⟩)
        (H (fun k => if k=j then 1 else 0))
      simpa [F,D,ite_mul] using h'
  exact hu.imp (recover _ _) (recover _ _)
