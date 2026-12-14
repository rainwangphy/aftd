import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuTwistedCharacterEstimates
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_degree_prime_root_estimate

Topic: graphs   Node: fa6c80e775a5

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. Prime factor counts for the pooled prefix comparison, following lu_layer_growth and the polynomial sieve in lu_edge_divisor_mean.

For nonzero K, n>0, j≥2 and a finite field of order q with 2 nonzero, the absolute difference between j times the sum of rho n K p over all monic irreducibles of degree j and q^j is at most 2j q^floor(j/2) plus 3n q^j/q^floor(j/2).
-/

namespace LUMark
open Polynomial Finset Classical LUCount LUPoly
variable {F E : Type} [Field F] [Field E] [Finite F] [Fintype E] [Algebra F E]
variable {j n m : ℕ} {K : F} {p : F[X]} {x : E}

lemma subfields (F E : Type) [Field F] [Field E] [Finite F] [Fintype E] [Algebra F E]
    (j : ℕ) (hj : 2 ≤ j) (he : Module.finrank F E=j) :
    ∃ S : Finset E, S.card ≤ j*Nat.card F^(j/2) ∧
    ∀ x : E, x ∉ S → x ≠ 0 ∧ j ≤ (minpoly F x).natDegree := by
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  let L := fun i : ℕ => (univ : Finset E).filter (fun x => x^(q^i)=x)
  have hL (i : ℕ) (hi : i ∈ Ico 1 (j/2+1)) : (L i).card ≤ q^(j/2) := by
    let P : E[X] := X^(q^i)-X
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hp : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E (by omega) hq
    have hl : P.roots.toFinset.card ≤ q^(j/2) := by
      apply le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans _)
      rw [show P.natDegree=q^i from FiniteField.X_pow_card_pow_sub_X_natDegree_eq E (by omega) hq]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    apply le_trans (card_le_card _) hl
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hp]
    simp [IsRoot,P,(mem_filter.mp hx).2]
  refine ⟨(Ico 1 (j/2+1)).biUnion L,?_,?_⟩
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
      have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=F) x)
      have dv : (minpoly F x).natDegree ∣ j := by
        apply hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
        apply minpoly.dvd F x
        rw [map_sub,map_pow,aeval_X,←he,←Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card,
          FiniteField.pow_card,sub_self]
      have le : (minpoly F x).natDegree < j/2+1 := by
        obtain ⟨a,ha⟩ := dv
        have : 2 ≤ a := by
          by_contra! bad
          interval_cases a <;> simp at ha <;> omega
        have u := Nat.mul_le_mul_left (minpoly F x).natDegree this
        omega
      have hd := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
      obtain ⟨P,hP⟩ := hd
      have e := congrArg (aeval x) hP
      simp only [map_sub,map_pow,aeval_X,map_mul,minpoly.aeval,zero_mul,sub_eq_zero] at e
      exact hx (mem_biUnion.mpr ⟨_,mem_Ico.mpr ⟨hi.natDegree_pos,le⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩)


lemma root_error (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (n : ℕ) (hj : 2 ≤ j)
    (E : Type) [Field E] [Fintype E] [Algebra F E] (he : Module.finrank F E=j) :
    |(j:ℝ) * (∑ p ∈ primes F j, rho n K p) - (Nat.card E:ℝ) - LUChi.total n (algebraMap F E K)| ≤
      2*j*(Nat.card F:ℝ)^(j/2) := by
  have hq : Nat.card E = Nat.card F ^ j := by rw [Module.natCard_eq_pow_finrank (K:=F),he]
  have h2' : (2:E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  obtain ⟨S,hS,hs⟩ := subfields F E j hj he
  let U := (univ : Finset E) \ S
  have hd (x) (h : x ∈ U) : x ≠ 0 ∧ (minpoly F x).natDegree=j := by
    obtain ⟨hx,hx'⟩ := hs x (mem_sdiff.mp h).2
    exact ⟨hx,le_antisymm ((minpoly.natDegree_le _).trans he.le) hx'⟩
  have hr (x) (h : x ∈ U) : minpoly F x ∈ primes F j := by
    have hh := Algebra.IsIntegral.isIntegral (R:=F) x
    exact mem_primes.mpr ⟨minpoly.monic hh,minpoly.irreducible hh,(hd x h).2⟩
  have hu (p) (hp : p ∈ primes F j) : (U.filter fun x => minpoly F x=p).card ≤ j := by
    obtain ⟨hm,_,hdeg⟩ := mem_primes.mp hp
    let M := p.map (algebraMap F E)
    have hne : M ≠ 0 := map_ne_zero hm.ne_zero
    have hl : M.roots.toFinset.card ≤ j :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp [M,hdeg]))
    apply le_trans (card_le_card _) hl
    intro x hx
    have hh := (mem_filter.mp hx).2
    rw [Multiset.mem_toFinset,mem_roots hne]
    change (p.map (algebraMap F E)).eval x = 0
    rw [eval_map,← aeval_def,← hh,minpoly.aeval]
  have hv := capacity U (primes F j) (minpoly F) (linear n K) j hr (fun p hp =>
    linear_le hk n ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.1⟩) hu
  let g := LUChi.term n (algebraMap F E K)
  have hg (x) (h : x ∈ U) : linear n K (minpoly F x) = g x := by
    obtain ⟨hx,hx'⟩ := hd x h
    rw [linear,rho_char h2' _ _ _ (pow_ne_zero _ hx) (hx'.trans he.symm),add_sub_cancel_right]
    simp [g,LUChi.term,LUChi.weight,hx]
  rw [sum_congr rfl hg] at hv
  have hw : |∑ x ∈ S, g x| ≤ S.card := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s:=S) (fun x _ => LUChi.term_le n (algebraMap F E K) x)
  have hcard : (U.card:ℝ) + S.card = Nat.card E := by
    simpa [U,←Nat.cast_add,Nat.card_eq_fintype_card] using
      congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card (subset_univ S))
  have hup : (j:ℝ)*(primes F j).card ≤ Nat.card E := by
    rw [hq];exact_mod_cast upper F j (by omega)
  have hs' : (S.card:ℝ) ≤ (j:ℝ)*(Nat.card F:ℝ)^(j/2) := by exact_mod_cast hS
  have hall : LUChi.total n (algebraMap F E K) = ∑ x ∈ U, g x + ∑ x ∈ S, g x :=
    (sum_sdiff (subset_univ S) (f:=g)).symm
  have hrho : ∑ p ∈ primes F j, rho n K p = (∑ p ∈ primes F j, linear n K p) + ↑(primes F j).card := by
    rw [show ∑ p ∈ primes F j, linear n K p = (∑ p ∈ primes F j, rho n K p) - ↑(primes F j).card by
      simp [LUPoly.linear,sum_sub_distrib]]
    ring
  rw [hrho,hall,abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hw,hcard,hup,hs']

end LUMark

open Polynomial Finset LUCount LUPoly in
theorem lu_degree_prime_root_estimate {F : Type} [Field F] [Finite F]
    {K : F} {n j : ℕ} (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hj : 2 ≤ j) :
    let q : ℝ := Nat.card F
    |(j:ℝ)*(∑ p ∈ primes F j, rho n K p) - q^j| ≤
      2*j*q^(j/2) + 3*(n:ℝ)/q^(j/2)*q^j := by
  dsimp only
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨by omega⟩
  let E := FiniteField.Extension F p j
  let := Fintype.ofFinite E
  have he : Module.finrank F E=j := FiniteField.finrank_extension F p j
  have h := LUMark.root_error h2 hk n hj E he
  have h2' : (2:E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  have hk' : algebraMap F E K ≠ 0 := by simpa using (algebraMap F E).injective.ne hk
  let q : ℝ := Nat.card F
  have q0 : 0 < q := card_posR F
  have hq : (Nat.card E:ℝ) = q^j := by
    rw [Module.natCard_eq_pow_finrank (K:=F),he,Nat.cast_pow]
  have hb := LUChi.norm_bound h2' hn hk' q (q2 F) hj hq

  rw [hq] at h
  rw [abs_le] at h hb ⊢
  unfold q at *
  constructor <;> linarith only [h.1,h.2,hb.1,hb.2]
