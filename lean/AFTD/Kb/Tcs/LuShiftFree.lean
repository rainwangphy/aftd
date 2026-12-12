import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.C

/-!
# lu_shift_free

Topic: graphs   Node: 31e61272413a

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let n ≥ 3 and K be nonzero in a field. If the finite collection of all LUShift.State n K has size strictly greater than n times the number with deg B different from n−1, then some state has deg B = n−1 and LUShift.Free B P (n−1). This means B dividing f−Pg for deg f < a, deg g < b and a+b=n−1 forces both polynomials to vanish.
-/

namespace LUShift
open Polynomial LUCurve
variable {F : Type} [Field F] {n m a b : ℕ} {K : F} {B P f g : F[X]}

def Free (B P : F[X]) (m : ℕ) : Prop :=
  ∀ (a b : ℕ), a+b=m → ∀ (f g : F[X]), Low f a → Low g b → B ∣ f - P*g → f=0 ∧ g=0

lemma quotient_bound {Y : F[X]} (hB : B.degree = ↑m) (hY : Y ≠ 0)
    (h : B*Y = f) (hl : f.degree < ↑(m+a)) :
    Low Y a := by
  rw [← h,degree_mul,hB,degree_eq_natDegree hY,← Nat.cast_add] at hl
  have hh : m+Y.natDegree < m+a := by exact_mod_cast hl
  exact low_of_deg (by omega)

lemma advance (h : State n K B P) (hK : K ≠ 0) (hn : n = m+1)
    (hB : B.natDegree = m) (ha : a+(b+1)=m)
    (hf : Low f a) (hg : Low g (b+1)) (hd : B ∣ f-P*g)
    (next : ∀ f' g' : F[X], Low f' (a+1) → Low g' b →
      (shift n K (B,P)).1 ∣ f' - (shift n K (B,P)).2 * g' → f'=0 ∧ g'=0) :
    f=0 ∧ g=0 := by
  obtain ⟨g',eg⟩ := hd
  obtain ⟨hb,_,_,c,hc,he⟩ := h.complement hK
  let D := factor n K B P
  let A := X^n-P
  let f' := A*g'+C c*D*g
  change P*A-C K = C c * B * D at he
  have ef : B*f' = A*f-C K*g := by
    unfold f'
    linear_combination -A*eg-g*he
  have hBd : B.degree = ↑m := by rw [degree_eq_natDegree h.monic.ne_zero,hB]
  have hp := h.low
  rw [hBd] at hp
  have hf' := (degree_lt_iff_coeff_zero f a).mpr hf
  have hg' := (degree_lt_iff_coeff_zero g (b+1)).mpr hg
  have hp' : P.degree ≤ ↑(m-1) := by
    rw [degree_eq_natDegree (h.ne hK)] at hp ⊢
    have : P.natDegree < m := by exact_mod_cast hp
    exact_mod_cast (by omega : P.natDegree ≤ m-1)
  have hgf : Low g' b := by
    by_cases e : g' = 0
    · intro j hj; simp [e]
    apply quotient_bound hBd e eg.symm
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hf'.trans_le (by exact_mod_cast (by omega : a ≤ m+b))) _)
    rw [degree_mul]
    apply lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left hp' _) (WithBot.add_lt_add_left WithBot.coe_ne_bot hg'))
    rw [← Nat.cast_add]
    exact_mod_cast (by omega : m-1+(b+1) ≤ m+b)
  have hff : Low f' (a+1) := by
    by_cases e : f' = 0
    · intro j hj; simp [e]
    apply quotient_bound hBd e ef
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · have ea : A.degree ≤ ↑n := by
        apply le_trans (degree_sub_le _ _) (max_le (degree_X_pow _).le _)
        exact hp.le.trans (by exact_mod_cast (by omega : m ≤ n))
      rw [degree_mul]
      apply lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left ea _) (WithBot.add_lt_add_left WithBot.coe_ne_bot hf'))
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : n+a ≤ m+(a+1))
    · rw [degree_mul,degree_C hK,zero_add]
      exact hg'.trans_le (by exact_mod_cast (by omega : b+1 ≤ m+(a+1)))
  have hdiv : D ∣ f' - (A % D) * g' := by
    have hm := EuclideanDomain.div_add_mod A D
    refine ⟨(A/D)*g' + C c*g,?_⟩
    unfold f'
    linear_combination -g'*hm
  obtain ⟨e1,e2⟩ := next f' g' hff hgf hdiv
  have hzero : C c*D*g = 0 := by simpa [f',e2] using e1
  have hg0 := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (C_ne_zero.mpr hc) hb.ne_zero)
  exact ⟨by simpa [hg0,e2] using eg,hg0⟩
end LUShift

namespace LUShift
open Polynomial LUCurve
variable {F : Type} [Field F] {n : ℕ} {K : F} {B P : F[X]}

theorem part (hK : K ≠ 0) (a b : ℕ) (ha : a+b=n-1) (hn : 1 ≤ n)
    (h : State n K B P)
    (hgood : ∀ j ≤ b, ((shift n K)^[j] (B,P)).1.natDegree = n-1)
    (f g : F[X]) (hf : Low f a) (hg : Low g b) (hd : B ∣ f-P*g) : f=0 ∧ g=0 := by
  induction b generalizing a B P f g with
  | zero =>
    obtain rfl := hg.zero
    simp only [mul_zero,sub_zero] at hd
    refine ⟨?_,rfl⟩
    by_contra he
    have hl := degree_le_of_dvd hd he
    rw [degree_eq_natDegree h.monic.ne_zero] at hl
    have hh : B.natDegree = n-1 := hgood 0 le_rfl
    rw [hh,← ha,Nat.add_zero] at hl
    exact not_le.mpr ((degree_lt_iff_coeff_zero _ _).mpr hf) hl
  | succ b ih =>
    apply advance h hK (show n=n-1+1 by omega) (hgood 0 (by omega)) ha hf hg hd
    intro u v hu hv hd'
    apply ih (a+1) (by omega) (h.shifted hK) _ u v hu hv hd'
    intro j hj
    simpa only [Function.iterate_succ_apply] using hgood (j+1) (by omega)

theorem count {α : Type} (S : Finset α) (f : α → α) (P : α → Prop) [DecidablePred P]
    (hf : Set.InjOn f ↑S) (hs : Set.MapsTo f ↑S ↑S)
    (n : ℕ) (hc : n*(S.filter fun x => ¬P x).card < S.card) :
    ∃ s ∈ S, ∀ j < n, P (f^[j] s) := by
  classical
  let B (j : ℕ) := S.filter (fun x => ¬P (f^[j] x))
  have hb (j : ℕ) : (B j).card ≤ (S.filter fun x => ¬P x).card := by
    apply Finset.card_le_card_of_injOn (f^[j])
    · intro x hx
      obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs.iterate j hx,h⟩
    · exact (hf.iterate hs j).mono (Finset.filter_subset _ _)
  have hh : ((Finset.range n).biUnion B).card < S.card := by
    apply lt_of_le_of_lt (Finset.card_biUnion_le ..)
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hb j))
    simpa using hc
  obtain ⟨s,hss,hsb⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  refine ⟨s,hss,?_⟩
  intro j hj
  by_contra hp
  exact hsb (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨hss,hp⟩⟩)
end LUShift

open Polynomial in
theorem lu_shift_free {F : Type} [Field F] (n : ℕ) (K : F) (hn : 3 ≤ n) (hK : K ≠ 0)
    (S : Finset (F[X] × F[X])) (hs : ∀ t, t ∈ S ↔ LUShift.State n K t.1 t.2)
    (hc : n * (S.filter (fun t => t.1.natDegree ≠ n-1)).card < S.card) :
    ∃ B P : F[X], LUShift.State n K B P ∧ B.natDegree = n-1 ∧ LUShift.Free B P (n-1) := by
  have he : (S : Set (F[X] × F[X])) = {s | LUShift.State n K s.1 s.2} := Set.ext hs
  obtain ⟨hi,hm⟩ := lu_shift_injective n K hK
  rw [← he] at hi hm
  obtain ⟨⟨B,P⟩,ht,hg⟩ := LUShift.count S (LUShift.shift n K)
    (fun s => s.1.natDegree = n-1) hi hm n hc
  have hh := (hs _).mp ht
  exact ⟨B,P,hh,hg 0 (by omega),fun a b ha =>
    LUShift.part hK a b ha (by omega) hh (fun j hj => hg j (by omega))⟩
