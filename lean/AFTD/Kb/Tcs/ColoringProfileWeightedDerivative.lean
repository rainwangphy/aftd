import AFTD.Prelude

/-!
# coloring_profile_weighted_derivative

Topic: information   Node: ed81ea126db0

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let L ⊆ Fin q have real weights p and symmetric reflexive neighborhoods N. Suppose V(∅,s)=1 and V(T ∪ {x},s)=V(T,s)−s p(x) V(T outside N(x),s) whenever T ⊆ L and x ∈ L outside T, for all real s. For each A ⊆ L the derivative in s of V(A,s) exists and equals minus the sum of p(x) V(A outside N(x),s) over x ∈ A.
-/

open Finset in
theorem coloring_profile_weighted_derivative {q : ℕ}
    {L : Finset (Fin q)} {N : Fin q → Finset (Fin q)} {p : Fin q → ℝ}
    {V : Finset (Fin q) → ℝ → ℝ}
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hr : ∀ x, x ∈ N x)
    (hem : ∀ s, V ∅ s = 1)
    (recV : ∀ T ⊆ L, ∀ x ∈ L, x ∉ T → ∀ s : ℝ,
        V (insert x T) s = V T s - s * p x * V (T \ N x) s)
    (A : Finset (Fin q)) (ha : A ⊆ L) (s : ℝ) :
    HasDerivAt (V A) (-(∑ x ∈ A, p x * V (A \ N x) s)) s := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨y,hy⟩
    · rw [h,show V ∅ = fun _ => 1 from funext hem,sum_empty,neg_zero]
      exact hasDerivAt_const _ _
    let T := A.erase y
    have hT : T ⊂ A := erase_ssubset hy
    have hyT : y ∉ T := notMem_erase _ _
    have hL := hT.1.trans ha
    have hsub : T \ N y ⊆ T := sdiff_subset
    have hd := (ih T hT hL).sub (((hasDerivAt_id' s).mul_const (p y)).mul
      (ih _ (Finset.ssubset_of_subset_of_ssubset hsub hT) (hsub.trans hL)))
    have heq : A = insert y T := (insert_erase hy).symm
    have hfun : V A = fun a => V T a - a * p y * V (T \ N y) a := by
      rw [heq]; exact funext (recV T hL y (ha hy) hyT)
    have hdif (x) (hx : x ∈ T) :
        p x * V (A \ N x) s =
          p x * V (T \ N x) s -
          (if x ∈ N y then 0 else s*p y*(p x*V ((T \ N y) \ N x) s)) := by
      by_cases hh : x ∈ N y
      · have hyx := (hs _ _).mp hh
        have hu : A \ N x = T \ N x := by rw [heq]; ext; simp; grind
        rw [hu,if_pos hh,sub_zero]
      have hyx : y ∉ N x := mt (hs _ _).mpr hh
      have hu : A \ N x = insert y (T \ N x) := by rw [heq]; ext; simp; grind
      have comm : (T \ N x) \ N y = (T \ N y) \ N x := by ext; simp; tauto
      rw [hu,recV _ (sdiff_subset.trans hL) _ (ha hy) (fun h => hyT (mem_sdiff.mp h).1),
        comm,if_neg hh]
      ring
    have hAy : A \ N y = T \ N y := by
      have := hr y
      rw [heq]; ext; simp; grind
    have hsum : (∑ x ∈ A, p x * V (A \ N x) s) =
        p y * V (T \ N y) s + ((∑ x ∈ T, p x * V (T \ N x) s) -
          s*p y*(∑ x ∈ T \ N y, p x*V ((T \ N y) \ N x) s)) := by
      rw [← insert_erase hy]
      rw [sum_insert (notMem_erase _ _),insert_erase hy,hAy]
      change _ + (∑ x ∈ T, p x * V (A \ N x) s) = _
      rw [sum_congr rfl hdif,sum_sub_distrib, mul_sum]
      congr 2
      rw [show T \ N y = T.filter (fun x => x ∉ N y) by ext; simp, sum_filter]
      simp only [ite_not]
    rw [hfun,hsum]
    convert! hd using 1
    ring
