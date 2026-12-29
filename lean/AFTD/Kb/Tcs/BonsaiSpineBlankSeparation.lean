import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bonsai_spine_blank_separation

Topic: combinatorics   Node: 86783beba4f2

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

Let Z be an array on two integer indices with values in an additive commutative monoid, zero on rows lo≤up at both endpoints. At rows lo<r≤up suppose Z(r,q)=Z(r−1,q−1)+∑ᵢ bᵢ(r−aᵢ,q−r−dᵢ) over a finite set S. Each bᵢ is supported on finite Tᵢ×Dᵢ, with aᵢ+Tᵢ contained in (lo,up] and the translates dᵢ+Dᵢ pairwise disjoint. For each i in S the sum over Tᵢ in every column v is zero. Its partial sums Pᵢ(u,v) over t≤u in Tᵢ satisfy Pᵢ(u,v)=Pᵢ(u−1,v)+bᵢ(u,v) everywhere. Nonzero Pᵢ requires v in Dᵢ and x≤u<y for some x,y in Tᵢ. On the closed interval of rows Z equals the sum of the translates of Pᵢ with the same shifts as the bᵢ.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiBlank

open Finset

variable {A ι : Type*} [AddCommMonoid A]

/-- The local row coordinate is u. The local diagonal coordinate v is constant
under multiplication by ξY. Neither coordinate depends on the two cuts. -/
def part (T : Finset ℤ) (b : ℤ → ℤ → A) (u v : ℤ) : A :=
  ∑ t ∈ T, if t ≤ u then b t v else 0

lemma step {T : Finset ℤ} {b : ℤ → ℤ → A}
    (supp : ∀ u v, b u v ≠ 0 → u ∈ T) (u v : ℤ) :
    part T b u v = part T b (u-1) v + b u v := by
  have one : b u v = ∑ t ∈ T, if t = u then b t v else 0 := by
    rw [sum_ite_eq']
    by_cases h : u ∈ T
    · rw [if_pos h]
    rw [if_neg h]
    by_contra ne
    exact h (supp u v ne)
  unfold part
  rw [one, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : t = u
  · subst t
    rw [if_pos le_rfl, if_neg (by omega : ¬ u ≤ u-1), if_pos rfl, zero_add]
  rw [if_neg e, add_zero]
  by_cases h : t ≤ u
  · rw [if_pos h, if_pos (show t ≤ u-1 by omega)]
  rw [if_neg h, if_neg (show ¬ t ≤ u-1 by omega)]

lemma support {T D : Finset ℤ} {b : ℤ → ℤ → A}
    (supp : ∀ u v, b u v ≠ 0 → v ∈ D)
    (total : ∀ v, (∑ t ∈ T, b t v) = 0)
    (u v : ℤ) (ne : part T b u v ≠ 0) :
    v ∈ D ∧ ∃ x ∈ T, ∃ y ∈ T, x ≤ u ∧ u < y := by
  unfold part at ne
  obtain ⟨x,hx,nx⟩ := exists_ne_zero_of_sum_ne_zero ne
  have le : x ≤ u := by
    by_contra h
    exact nx (if_neg h)
  rw [if_pos le] at nx
  refine ⟨supp x v nx,x,hx,?_⟩
  by_contra bad
  apply ne
  refine Eq.trans ?_ (total v)
  refine sum_congr rfl fun y hy => ?_
  have hy' : y ≤ u := by
    by_contra h
    exact bad ⟨y,hy,le,by omega⟩
  exact if_pos hy'

lemma recover (S : Finset ι) (a d : ι → ℤ) (T : ι → Finset ℤ)
    (b : ι → ℤ → ℤ → A) (Z : ℤ → ℤ → A) (lo up : ℤ)
    (lower : ∀ q, Z lo q = 0)
    (supp : ∀ i ∈ S, ∀ u v, b i u v ≠ 0 → u ∈ T i)
    (inside : ∀ i ∈ S, ∀ t ∈ T i, lo < a i + t)
    (recurrence : ∀ r ∈ Ioc lo up, ∀ q, Z r q = Z (r-1) (q-1) +
      ∑ i ∈ S, b i (r-a i) (q-r-d i)) :
    ∀ r, lo ≤ r → r ≤ up → ∀ q,
      Z r q = ∑ i ∈ S, part (T i) (b i) (r-a i) (q-r-d i) := by
  intro r hr
  induction r, hr using Int.leInduction with
  | base =>
    intro _ q
    rw [lower]
    symm
    refine sum_eq_zero fun i hi => ?_
    unfold part
    refine sum_eq_zero fun t ht => ?_
    have := inside i hi t ht
    exact if_neg (show ¬ t ≤ lo-a i by omega)
  | succ r h ih =>
    intro hr q
    rw [recurrence (r+1) (mem_Ioc.mpr ⟨by omega,hr⟩), show r+1-1=r by omega,
      ih (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show q-1-r-d i=q-(r+1)-d i by omega, show r-a i=r+1-a i-1 by omega]
    exact (step (supp i hi) _ _).symm

end BonsaiBlank

open BonsaiBlank Finset in
theorem bonsai_spine_blank_separation {A ι : Type*} [AddCommMonoid A]
    (S : Finset ι) (a d : ι → ℤ) (T D : ι → Finset ℤ)
    (b : ι → ℤ → ℤ → A) (Z : ℤ → ℤ → A) (lo up : ℤ) (cuts : lo ≤ up)
    (lower : ∀ q, Z lo q = 0) (upper : ∀ q, Z up q = 0)
    (supp : ∀ i ∈ S, ∀ u v, b i u v ≠ 0 → u ∈ T i ∧ v ∈ D i)
    (inside : ∀ i ∈ S, ∀ t ∈ T i, a i + t ∈ Ioc lo up)
    (separate : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ D i, ∀ w ∈ D j, d i + v = d j + w → i = j)
    (recurrence : ∀ r ∈ Ioc lo up, ∀ q, Z r q = Z (r-1) (q-1) +
      ∑ i ∈ S, b i (r-a i) (q-r-d i)) :
    (∀ i ∈ S, ∀ v, (∑ t ∈ T i, b i t v) = 0) ∧
    (∀ i ∈ S, ∀ u v, part (T i) (b i) u v =
      part (T i) (b i) (u-1) v + b i u v) ∧
    (∀ i ∈ S, ∀ u v, part (T i) (b i) u v ≠ 0 →
      v ∈ D i ∧ ∃ x ∈ T i, ∃ y ∈ T i, x ≤ u ∧ u < y) ∧
    (∀ r ∈ Icc lo up, ∀ q,
      Z r q = ∑ i ∈ S, part (T i) (b i) (r-a i) (q-r-d i)) := by
  classical
  have read := BonsaiBlank.recover S a d T b Z lo up lower
    (fun i hi u v ne => (supp i hi u v ne).1)
    (fun i hi t ht => (mem_Ioc.mp (inside i hi t ht)).1) recurrence
  have whole (w : ℤ) : (∑ i ∈ S, ∑ t ∈ T i, b i t (w-d i)) = 0 := by
    refine Eq.trans ?_ (upper (up+w))
    rw [read up cuts le_rfl]
    refine sum_congr rfl fun i hi => ?_
    rw [show up+w-up-d i=w-d i by omega]
    unfold part
    refine sum_congr rfl fun t ht => ?_
    have := (mem_Ioc.mp (inside i hi t ht)).2
    exact (if_pos (show t ≤ up-a i by omega)).symm
  have total (i : ι) (hi : i ∈ S) (v : ℤ) : (∑ t ∈ T i, b i t v) = 0 := by
    by_cases hv : v ∈ D i
    · have h := whole (d i + v)
      rw [sum_eq_single_of_mem i hi] at h
      · rwa [show d i + v - d i = v by omega] at h
      intro j hj hji
      refine sum_eq_zero fun t _ => ?_
      by_contra ne
      exact hji (separate j hj i hi _ (supp j hj _ _ ne).2 v hv (by omega))
    refine sum_eq_zero fun t _ => ?_
    by_contra ne
    exact hv (supp i hi t v ne).2
  refine ⟨total,?_,?_,?_⟩
  · exact fun i hi => BonsaiBlank.step (fun u v ne => (supp i hi u v ne).1)
  · exact fun i hi => BonsaiBlank.support (fun u v ne => (supp i hi u v ne).2) (total i hi)
  · exact fun r hr => read r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
