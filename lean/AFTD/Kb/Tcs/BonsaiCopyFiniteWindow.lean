import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiCopyFamily
import AFTD.Kb.Tcs.BonsaiCopyHookPolynomial
import AFTD.Kb.Tcs.BonsaiHookMoment

/-!
# bonsai_copy_finite_window

Topic: combinatorics   Node: 5c195ab5030f

Provenance: original. Related work: OP-3598. Finite comparison criterion for arXiv:2612.18870 Conjecture 6.9 in the moment formulation of Corollary 7.7. It reduces testing equality of moment vectors and leaves injectivity open. Experiments 66159 and 66174.

Let d and e be arbitrary natural numbers, possibly different. Let A be a family with bonsai_copy_family n A indexed by vectors a of type Fin d → ℕ, and B a family with bonsai_copy_family s B indexed by vectors b of type Fin e → ℕ. There exists a natural number K such that for each independent pair of vectors a and b the following implication holds for this pair alone. If for every natural m with 1 ≤ m and m ≤ K the mth hook moments of A a and B b agree, then for every natural m with 1 ≤ m the mth hook moments of A a and B b agree. The vertex counts n a and s b may vary independently.
-/

namespace BonsaiFiniteWindow
open MvPolynomial
open scoped Classical
noncomputable section

private theorem cutoff {ι : Type} [Finite ι] (f : ℕ → MvPolynomial ι ℚ) :
    ∃ K : ℕ, ∀ u : ι → ℚ, (∀ m : ℕ, 1 ≤ m → m ≤ K → eval u (f m) = 0) →
      ∀ m : ℕ, 1 ≤ m → eval u (f m) = 0 := by
  let R := MvPolynomial ι ℚ
  let s := f '' Set.Ici (1:ℕ)
  have fg : (Submodule.span R s).FG :=
    (isNoetherianRing_iff_ideal_fg R).mp inferInstance (Ideal.span s)
  obtain ⟨T,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp fg
  have ex (x : ↥T) : ∃ m, 1 ≤ m ∧ f m = x.val := sub x.property
  choose j hj ej using ex
  refine ⟨Finset.univ.sup j,?_⟩
  intro u h m hm
  let I : Ideal R := RingHom.ker (eval u)
  have incl : Submodule.span R s ≤ I := by
    rw [eq]
    refine Submodule.span_le.mpr ?_
    intro x hx
    let y : ↥T := ⟨x,hx⟩
    show eval u x = 0
    rw [show x = f (j y) from (ej y).symm]
    exact h _ (hj y) (Finset.le_sup (f:=j) (Finset.mem_univ y))
  exact incl (Submodule.subset_span (show f m ∈ s from ⟨m,hm,rfl⟩))

private theorem result {d e : ℕ} {n : (Fin d → ℕ) → ℕ} {s : (Fin e → ℕ) → ℕ}
    {A : ∀ a, Fin (n a) → Fin (n a) → Prop}
    {B : ∀ b, Fin (s b) → Fin (s b) → Prop}
    (ha : bonsai_copy_family n A) (hb : bonsai_copy_family s B) :
    ∃ K : ℕ, ∀ a b, (∀ m : ℕ, 1 ≤ m → m ≤ K →
        bonsai_hook_moment (A a) m = bonsai_hook_moment (B b) m) →
      ∀ m : ℕ, 1 ≤ m → bonsai_hook_moment (A a) m = bonsai_hook_moment (B b) m := by
  choose p hp using bonsai_copy_hook_polynomial ha
  choose q hq using bonsai_copy_hook_polynomial hb
  let f := fun m => rename (Sum.inl : Fin d → Fin d ⊕ Fin e) (p m) -
    rename (Sum.inr : Fin e → Fin d ⊕ Fin e) (q m)
  obtain ⟨K,t⟩ := cutoff f
  refine ⟨K,fun a b h => ?_⟩
  let u : Fin d ⊕ Fin e → ℚ := Sum.elim (fun i => (a i : ℚ)) (fun i => (b i : ℚ))
  have eq (m : ℕ) : eval u (f m) = 0 ↔ bonsai_hook_moment (A a) m = bonsai_hook_moment (B b) m := by
    unfold f
    rw [map_sub,eval_rename,eval_rename,sub_eq_zero]
    exact (congrArg₂ (· = ·) (hp m a) (hq m b)).to_iff
  exact fun m hm => (eq m).mp (t u (fun i hi hi' => (eq i).mpr (h i hi hi')) m hm)

end
end BonsaiFiniteWindow

theorem bonsai_copy_finite_window {d e : ℕ} {n : (Fin d → ℕ) → ℕ} {s : (Fin e → ℕ) → ℕ}
    {A : ∀ a, Fin (n a) → Fin (n a) → Prop}
    {B : ∀ b, Fin (s b) → Fin (s b) → Prop}
    (ha : bonsai_copy_family n A) (hb : bonsai_copy_family s B) :
    ∃ K : ℕ, ∀ a b, (∀ m : ℕ, 1 ≤ m → m ≤ K →
        bonsai_hook_moment (A a) m = bonsai_hook_moment (B b) m) →
      ∀ m : ℕ, 1 ≤ m → bonsai_hook_moment (A a) m = bonsai_hook_moment (B b) m := by
  exact BonsaiFiniteWindow.result ha hb
