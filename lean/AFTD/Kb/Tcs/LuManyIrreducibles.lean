import AFTD.Prelude
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_many_irreducibles

Topic: graphs   Node: 287b79280afe

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a finite field of odd characteristic and order q > 20n with n ≥ 3. There is a nonzero a in F such that for each integer j from 1 to floor(n/2), the number of monic irreducibles other than X of degree j modulo which X^(n mod 2) Y (X^floor(n/2)−Y) + a² has a polynomial root Y is at least q^j/(5j).
-/

namespace LUCount
open Polynomial Finset
open Classical
variable {F : Type} [Field F]
noncomputable section

def H (n : ℕ) (K : F) (P : F[X]) := X^(n%2) * P * (X^(n/2)-P) - C K

def small (F : Type) [Field F] [Finite F] (m : ℕ) : Finset F[X] :=
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofEquiv (Fin m → F) (degreeLTEquiv F m).symm.toEquiv
  (univ : Finset (degreeLT F m)).image Subtype.val

variable [Finite F]
lemma mem_small {f : F[X]} {m : ℕ} : f ∈ small F m ↔ f.degree < ↑m := by
  simp [small,mem_degreeLT]

def primes (F : Type) [Field F] [Finite F] (j : ℕ) : Finset F[X] :=
  (small F (j+1)).filter (fun f => f.Monic ∧ Irreducible f ∧ f.natDegree=j)

def good (n : ℕ) (K : F) (j : ℕ) : Finset F[X] :=
  (primes F j).filter (fun f => f ≠ X ∧ ∃ P : F[X], f ∣ H n K P)

lemma mem_primes {f : F[X]} {j : ℕ} :
    f ∈ primes F j ↔ f.Monic ∧ Irreducible f ∧ f.natDegree=j := by
  rw [primes,mem_filter,mem_small,and_iff_right_of_imp]
  rintro ⟨hm,_,he⟩
  rw [degree_eq_natDegree hm.ne_zero,he]
  exact_mod_cast (show j<j+1 by omega)

lemma mem_good {f : F[X]} {n j : ℕ} {K : F} :
    f ∈ good n K j ↔ f.Monic ∧ Irreducible f ∧ f.natDegree=j ∧
      f ≠ X ∧ ∃ P : F[X], f ∣ H n K P := by
  simp only [good,mem_filter,mem_primes,and_assoc]

lemma upper (F : Type) [Field F] [Finite F] (j : ℕ) (hj : 0 < j) :
    j * (primes F j).card ≤ (Nat.card F)^j := by
  have hd : (∏ f ∈ primes F j, f) ∣ (X^(Nat.card F^j)-X : F[X]) := by
    apply Finset.prod_dvd_of_coprime
    · intro f hf g hg hfg
      obtain ⟨hm,hi,_⟩ := mem_primes.mp hf
      obtain ⟨hm',hi',_⟩ := mem_primes.mp hg
      exact hi.coprime_iff_not_dvd.mpr fun hd =>
        hfg (eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd))
    · intro f hf
      obtain ⟨_,hi,he⟩ := mem_primes.mp hf
      exact hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [he])
  have he := natDegree_le_of_dvd hd
    (FiniteField.X_pow_card_pow_sub_X_ne_zero F hj.ne' Finite.one_lt_card)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hj.ne' Finite.one_lt_card,
    natDegree_prod_of_monic _ _ (fun f hf => (mem_primes.mp hf).1)] at he
  have hh := sum_congr (s₁:=primes F j) rfl
    (fun f hf => (mem_primes.mp hf).2.2)
  simpa [hh,mul_comm] using he

end
end LUCount

namespace LUCount
open Polynomial Finset
open Classical
variable {F E : Type} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]

lemma realize (F : Type) [Field F] [Finite F] [Algebra F E] (x : E)
    (h : (minpoly F x).natDegree = Module.finrank F E) (y : E) :
    ∃ p : F[X], aeval x p = y := by
  let L := IntermediateField.adjoin F ({x} : Set E)
  have hh := Algebra.IsIntegral.isIntegral (R:=F) x
  have he : Nat.card L = Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K:=F) (V:=L),
      Module.natCard_eq_pow_finrank (K:=F) (V:=E),IntermediateField.adjoin.finrank hh,h]
  let := Fintype.ofFinite L
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  have hb : Function.Bijective (Subtype.val : L → E) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,he⟩
  obtain ⟨z,rfl⟩ := hb.2 y
  have hz : z.val ∈ L.toSubalgebra := z.property
  unfold L at hz
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hh.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz
  exact hz

lemma gives (K : F) (n j : ℕ) (hj : Module.finrank F E = j)
    (x y : E) (hx : x ≠ 0) (hd : (minpoly F (x^2)).natDegree = j)
    (hy : y^2-x^n*y+algebraMap F E K=0) : minpoly F (x^2) ∈ good n K j := by
  have hh := Algebra.IsIntegral.isIntegral (R:=F) (x^2)
  refine mem_good.mpr ⟨minpoly.monic hh,minpoly.irreducible hh,hd,?_,?_⟩
  · intro e
    have he := minpoly.aeval F (x^2)
    rw [e,aeval_X] at he
    exact pow_ne_zero 2 hx he
  · obtain ⟨P,hp⟩ := realize F (x^2) (hd.trans hj.symm) (y/x^(n%2))
    have he : x^(n%2) * aeval (x^2) P = y := by rw [hp,mul_div_cancel₀ _ (pow_ne_zero _ hx)]
    have hn : (x^2)^(n/2) * x^(n%2) = x^n := by
      rw [← pow_mul,← pow_add, Nat.div_add_mod]
    refine ⟨P,minpoly.dvd F _ ?_⟩
    simp only [H,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    rw [pow_right_comm, pow_two]
    rw [← he,← hn] at hy
    linear_combination -hy

lemma abscissae (K : F) (n j : ℕ) (hj : Module.finrank F E = j)
    (S : Finset E) (hp : ∀ x ∈ S, x ≠ 0 ∧ (minpoly F (x^2)).natDegree = j ∧
      ∃ y : E, y^2-x^n*y+algebraMap F E K=0) :
    S.card ≤ 2*j*(good n K j).card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun x => minpoly F (x^2))
  · intro x hx
    obtain ⟨h1,h2,y,hy⟩ := hp x hx
    exact gives K n j hj x y h1 h2 hy
  · intro p h
    obtain ⟨hm,hi,hd,_⟩ := mem_good.mp h
    let M := p.map (algebraMap F E)
    have hne : M ≠ 0 := map_ne_zero hm.ne_zero
    have hl : M.roots.toFinset.card ≤ j :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp [M,hd]))
    apply le_trans _ (Nat.mul_le_mul_left 2 hl)
    apply card_le_mul_card_image_of_maps_to (f:=fun x => x^2)
    · intro x hx
      have he := (mem_filter.mp hx).2
      rw [Multiset.mem_toFinset,mem_roots hne]
      change (p.map (algebraMap F E)).eval (x^2) = 0
      rw [eval_map,← aeval_def,← he,minpoly.aeval]
    · intro t _
      exact poly_bound _ (by decide) t fun _ hy => (mem_filter.mp hy).2
end LUCount

namespace LUCount
open Polynomial Finset
open Classical
variable {F E : Type} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]

lemma wrong_points (F E : Type) [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
    (j : ℕ) (hj : 2 ≤ j) :
    ∃ S : Finset E, S.card ≤ j*(2*Nat.card F^(j-1)) ∧
    ∀ x : E, x ∉ S → x ≠ 0 ∧ j ≤ (minpoly F (x^2)).natDegree := by
  let := Fintype.ofFinite E
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  let L := fun i : ℕ => (univ : Finset E).filter (fun x => (x^2)^(q^i)=x^2)
  have hL (i : ℕ) (hi : i ∈ Ico 1 j) : (L i).card ≤ 2*q^(j-1) := by
    let P : E[X] := X^(q^i)-X
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hp : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E (by omega) hq
    have hl : P.roots.toFinset.card ≤ q^(j-1) := by
      apply le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans _)
      rw [show P.natDegree=q^i from FiniteField.X_pow_card_pow_sub_X_natDegree_eq E (by omega) hq]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    apply le_trans _ (Nat.mul_le_mul_left 2 hl)
    apply card_le_mul_card_image_of_maps_to (f:=fun x => x^2)
    · intro x hx
      rw [Multiset.mem_toFinset,mem_roots hp]
      simp [IsRoot,P,(mem_filter.mp hx).2]
    · intro t _
      exact poly_bound _ (by decide) t fun _ hy => (mem_filter.mp hy).2
  refine ⟨(Ico 1 j).biUnion L,?_,?_⟩
  · apply le_trans (card_biUnion_le ..) ((sum_le_sum (fun i hi => hL i hi)).trans _)
    simp only [sum_const,Nat.card_Ico,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro x hx
    constructor
    · intro e
      apply hx
      refine mem_biUnion.mpr ⟨1,mem_Ico.mpr (by omega),?_⟩
      simp [L,e,zero_pow (show q ≠ 0 by omega)]
    · by_contra! h
      have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=F) (x^2))
      have hd := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
      obtain ⟨P,hP⟩ := hd
      have e := congrArg (aeval (x^2)) hP
      simp only [map_sub,map_pow,aeval_X,map_mul,minpoly.aeval,zero_mul,sub_eq_zero] at e
      exact hx (mem_biUnion.mpr ⟨_,mem_Ico.mpr ⟨hi.natDegree_pos,h⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩)

lemma enough (K : F) (hK : K ≠ 0) (n j : ℕ) (hn : 3 ≤ n) (hj : 2 ≤ j)
    (hjn : j ≤ n/2) (hq : 20*n < Nat.card F) (h2 : (2:F) ≠ 0)
    (E : Type) [Field E] [Finite E] [Algebra F E] (hE : Module.finrank F E = j) :
    Nat.card F^j ≤ 5*j*(good n K j).card := by
  let := Fintype.ofFinite E
  have he : Fintype.card E = Nat.card F^j := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=F),hE]
  have h2' : (2:E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  have hb : 400*n^2 < Fintype.card E := by
    rw [he]
    exact lt_of_lt_of_le (by nlinarith [Nat.pow_lt_pow_left hq (by decide : (2:ℕ) ≠ 0)]) (Nat.pow_le_pow_right (by omega) hj)
  let S := (univ : Finset E).filter fun x => ∃ y : E, y^2-x^n*y+algebraMap F E K = 0
  have hc : 9*Fintype.card E ≤ 20*S.card :=
    lu_curve_points h2' n (by omega) hb _ (by simpa using (algebraMap F E).injective.ne hK)
  obtain ⟨T,ht,ht'⟩ := wrong_points F E j hj
  have hl : (S \ T).card ≤ 2*j*(good n K j).card := by
    apply abscissae K n j hE
    intro x hx
    obtain ⟨hs,htx⟩ := mem_sdiff.mp hx
    exact ⟨(ht' x htx).1,le_antisymm ((minpoly.natDegree_le _).trans hE.le) (ht' x htx).2,
      (mem_filter.mp hs).2⟩
  have hlt : 20*T.card ≤ Nat.card F^j := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ j),pow_succ]
    nlinarith [Nat.mul_le_mul_left (Nat.card F^(j-1)) (show 40*j ≤ Nat.card F by omega)]
  rw [he] at hc
  have ht' := le_trans (le_of_eq (card_sdiff_add_card_inter S T).symm) (Nat.add_le_add_left (card_le_card inter_subset_right) (S \ T).card)
  rw [mul_assoc 2] at hl
  rw [mul_assoc 5]
  omega

end LUCount

open Polynomial Finset LUCount Classical in
theorem lu_many_irreducibles (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) (hq : 20*n < Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ ∀ j : ℕ, 0 < j → j ≤ n/2 →
      Nat.card F ^ j ≤ 5*j*(good n (-(a^2)) j).card := by
  obtain ⟨a,ha,hh⟩ := LUCurve.reservoir F n ((Nat.card F-4)/2) (by omega)
  refine ⟨a,ha,?_⟩
  intro j hj hjn
  by_cases he : j = 1
  · subst j
    let := Fintype.ofFinite F
    let S := univ.filter fun x : F => x ≠ 0 ∧ ∃ y, LUCurve.Curve n (-(a^2)) x y
    have hs : (Nat.card F-4)/2 < S.card+1 := by
      by_contra! h
      obtain ⟨x,y,hx,hy⟩ := hh (insert 0 S) ((card_insert_le ..).trans h)
      simp only [mem_insert,not_or] at hx
      exact hx.2 (mem_filter.mpr ⟨mem_univ _,hx.1,y,hy⟩)
    have ht : S.card ≤ 2*1*(good n (-(a^2)) 1).card := by
      apply LUCount.abscissae _ _ _ (Module.finrank_self F)
      intro x hx
      obtain ⟨h0,y,hy⟩ := (mem_filter.mp hx).2
      have h1 := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=F) (x^2))
      have h2 := minpoly.natDegree_le (A:=F) (x^2)
      rw [Module.finrank_self] at h2
      exact ⟨h0,by omega,y,by simpa [LUCurve.Curve] using hy⟩
    rw [pow_one]
    omega
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨hj.ne'⟩
  exact LUCount.enough _ (neg_ne_zero.mpr (pow_ne_zero _ ha)) n j hn (by omega) hjn hq h2
    (FiniteField.Extension F p j) (FiniteField.finrank_extension F p j)
