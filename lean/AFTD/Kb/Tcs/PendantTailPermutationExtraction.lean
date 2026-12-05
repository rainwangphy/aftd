import AFTD.Prelude
import AFTD.Kb.Tcs.PendantFinalIncrementInversion
import AFTD.Kb.Tcs.PendantOrderedTailColumn
import AFTD.Kb.Tcs.UniformPermutationOrderedPairSum
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pendant_tail_permutation_extraction

Topic: graphs   Node: 5c7b26227fc9

Provenance: helper lemma. Last-increment analysis of the general one-extra rank route for OP-2803.

Suppose a prefix-size statistic on the subsets of the labelled terminal tokens plus one extra has the displayed terminal and extra deletion increments for disjoint pendant limbs. If a signed total-zero weighting of nonterminal extra sites gives identical zero moments of the two final size increments over uniform token permutations, its combined weight is zero at every positive limb length and positive distance from the terminal. The surviving interior and the remaining graph may be arbitrary.
-/

open Finset

def pendantLastPair {I V : Type*} [Fintype I] [DecidableEq I]
    (H : V → Finset (Option I) → ℕ) (x : V) (i j : Option I) : ℕ × ℕ :=
  (H x univ-H x (univ.erase i), H x (univ.erase i)-H x ((univ.erase i).erase j))

def pendantWeightedSum {V : Type*} [Fintype V] (w : V → ℚ) : (V → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ x,w x*f x
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_left_comm,Finset.mul_sum]

open Finset SimpleGraph in
theorem pendant_tail_permutation_extraction {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V]
    (L : I → ℕ) (hL : ∀ i,0<L i) (a : V → Option I) (r : V → ℕ)
    (hr : ∀ x, a x=none → r x=0) (hi : ∀ x i, a x=some i → 0<r x ∧ r x<L i)
    (B : ℕ) (hb : ∀ i, L i ≤ B) (H : V → Finset (Option I) → ℕ)
    (hlast : ∀ x, H x univ=H x (univ.erase none))
    (hgap : ∀ x i, H x univ-H x (univ.erase (some i))=pendantMissing L a r x i)
    (hextra : ∀ x i, H x (univ.erase (some i))-H x ((univ.erase (some i)).erase none)=L i-pendantMissing L a r x i)
    (hother : ∀ x i j, j≠i → H x (univ.erase (some i))-H x ((univ.erase (some i)).erase (some j))=pendantMissing L a r x j)
    (w : V → ℚ) (hsum : ∑ x,w x=0) (i₀ : I)
    (hobs : ∀ e, 0<e → ∀ T : ℕ → ℚ, (∑ x, w x * ∑ p : Equiv.Perm (Option I),
      pendantDelta e (pendantLastPair H x (p none) (p (some i₀))).1 *
        T (pendantLastPair H x (p none) (p (some i₀))).2)=0) :
    ∀ l e, 0<e → e<l →
      (∑ x, w x*(pendantDelta l (pendantArmLength L a x)*pendantDelta e (r x)))=0 := by
  classical
  obtain ⟨c,hc,hs⟩ := uniform_permutation_ordered_pair_sum (none : Option I) (some i₀) (by simp)
  let f := pendantArmLength L a
  have ho (e) (hp : 0<e) (T : ℕ → ℚ) :
      pendantWeightedSum w (pendantFinalColumn L f r e T)=0 := by
    have expand (x : V) :
        (∑ p : Equiv.Perm (Option I), pendantDelta e (pendantLastPair H x (p none) (p (some i₀))).1 *
          T (pendantLastPair H x (p none) (p (some i₀))).2)= (c:ℚ)*pendantOrderedTail L a r e T x := by
      let F := fun i j => pendantDelta e (pendantLastPair H x i j).1 * T (pendantLastPair H x i j).2
      change (∑ p : Equiv.Perm (Option I),F (p none) (p (some i₀)))=_
      rw [hs F]
      congr 1
      rw [Fintype.sum_option]
      have zero_ (y : Option I) : F none y=0 := by
        dsimp [F,pendantLastPair]
        rw [hlast x,Nat.sub_self]
        simp [pendantDelta,show (0:ℕ)≠e by omega]
      simp only [zero_,sum_const_zero,zero_add,add_zero]
      unfold pendantOrderedTail
      apply sum_congr rfl; intro i _
      have decomp : (∑ j ∈ univ.erase (some i),F (some i) j) =
          F (some i) none + ∑ j ∈ univ.erase i,F (some i) (some j) := by
        have A := sum_erase_add (s := univ) (F (some i)) (mem_univ (some i))
        have B := sum_erase_add (s := univ) (fun j => F (some i) (some j)) (mem_univ i)
        rw [Fintype.sum_option] at A
        linarith
      rw [decomp,mul_add,mul_sum]
      congr 1
      · exact congrArg₂ (· * ·) (congrArg (pendantDelta e) (hgap x i)) (congrArg T (hextra x i))
      · apply sum_congr rfl; intro j hj
        exact congrArg₂ (· * ·) (congrArg (pendantDelta e) (hgap x i)) (congrArg T (hother x i j (ne_of_mem_erase hj)))
    have h := hobs e hp T
    simp_rw [expand,mul_left_comm (w _) (c:ℚ)] at h
    rw [←mul_sum] at h
    have hz := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hc.ne')
    rw [←pendant_ordered_tail_column L a r hr e hp T]
    exact hz
  have bound (x) : f x ≤ B := by
    rcases h : a x with _|i <;> simp [f,pendantArmLength,h,hb]
  have pos (x) : f x=0 ∧ r x=0 ∨ 0<r x ∧ r x<f x := by
    rcases h : a x with _|i
    · left; exact ⟨by simp [f,pendantArmLength,h],hr x h⟩
    · right; simpa [f,pendantArmLength,h] using hi x i h
  have tot : pendantWeightedSum w 1=0 := by simpa [pendantWeightedSum] using hsum
  exact (pendant_final_increment_inversion L hL f r B bound pos (pendantWeightedSum w) tot ho).2
