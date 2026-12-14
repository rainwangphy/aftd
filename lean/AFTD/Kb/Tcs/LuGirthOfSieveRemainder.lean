import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthOfUncoveredModulus
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuTwistedCharacterEstimates
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.C

/-!
# lu_girth_of_sieve_remainder

Topic: graphs   Node: 031e0950aaf3

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Univariate test for the determinant remainder criterion.

For a finite field of odd order q let n≥5, k≥2 and k+4=2n or k+5=2n. Write m=compressedWidth n, Q=q^m, e=n mod 2. Suppose K≠0 and −K is a square when n is even. If X^Q−X does not divide LUNorm.screen n K, the product of the degree and quadratic character filters with all short polynomial norms from LUNorm.bad, the Lambda graph in dimension k has girth 2n.
-/

namespace LUNorm
open Polynomial Finset Classical LUCount LUCurve LUShift LUMark LUPoly LUGap
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
variable {n k m : ℕ} {K : F} {x : E} {f g Y D R : F[X]}
noncomputable section

def bad (n : ℕ) (K : F) :=
  ((small F (compressedWidth n)) ×ˢ (small F (compressedWidth n))).filter fun w =>
    short n K w.1 w.2

def screen (n : ℕ) (K : F) : F[X] :=
  let m := compressedWidth n
  let Q := Nat.card F^m
  (∏ i ∈ Ico 1 m, (X^(Nat.card F^i)-X)) *
    (1+(X^(n%2)*(X^n-C (4*K)))^(Q/2)) *
    ∏ w ∈ bad n K, form n K w.1 w.2

lemma getPoint (he : Module.finrank F E=m)
    (h : ¬ (X^(Nat.card F^m)-X) ∣ R) : ∃ x : E, aeval x R ≠ 0 := by
  let T : F[X] := X^(Nat.card F^m)-X
  have hq : Nat.card F^m=Fintype.card E := by
    rw [←he,←Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card]
  have tq : 1 < Nat.card F^m := hq.symm ▸ Fintype.one_lt_card
  have tn : T ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F tq
  let W := R%T
  have hw : W≠0 := by
    intro z
    apply h
    have v : T ∣ R-W := LUPoly.rem R T
    rwa [z,sub_zero] at v
  have lt : W.natDegree<Nat.card F^m := by
    have a : W.degree < T.degree := degree_mod_lt _ tn
    rw [degree_eq_natDegree hw,degree_eq_natDegree tn,
      show T.natDegree=Nat.card F^m from FiniteField.X_pow_card_sub_X_natDegree_eq F tq] at a
    exact_mod_cast a
  by_contra! z
  apply map_ne_zero (f:=algebraMap F E) hw
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id ?_
    (by rw [natDegree_map,←hq];exact lt)
  intro x
  have tx : aeval x T = 0 := by
    rw [show T=X^(Nat.card F^m)-X from rfl,map_sub,map_pow,aeval_X,hq,FiniteField.pow_card,sub_self]
  have u : aeval x (R-W)=0 := minpoly.dvd_iff.mp
    ((minpoly.dvd F x tx).trans (LUPoly.rem R T))
  rw [map_sub,sub_eq_zero,z] at u
  rw [id,eval_map,←aeval_def]
  exact u.symm

lemma rank (hx : (∏ i ∈ Ico 1 m, (x^(Nat.card F^i)-x)) ≠ 0)
    (he : Module.finrank F E=m) : (minpoly F x).natDegree=m := by
  refine le_antisymm ((minpoly.natDegree_le _).trans he.le) ?_
  by_contra! h
  have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=F) x)
  have v := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  have u := minpoly.dvd_iff.mp v
  rw [map_sub,map_pow,aeval_X] at u
  exact hx (prod_eq_zero (mem_Ico.mpr ⟨hi.natDegree_pos,h⟩) u)

lemma positive (h2 : (2:F)≠0) (he : Module.finrank F E=m) (hx : x≠0)
    (hd : (minpoly F x).natDegree=m)
    (hl : 1+(x^(n%2)*(x^n-algebraMap F E (4*K)))^((Nat.card F^m)/2) ≠ 0) :
    0 < rho n K (minpoly F x) := by
  have h2' : (2:E) ≠ 0 := by
    rw [←map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  let a := x^(n%2)*(x^n-4*algebraMap F E K)
  have hq : Nat.card F^m=Fintype.card E := by
    rw [←he,←Module.natCard_eq_pow_finrank,Nat.card_eq_fintype_card]
  rw [rho_char h2' _ _ _ (pow_ne_zero _ hx) (hd.trans he.symm),←LUChi.mul]
  change 0 < LUChi.chi a + 1
  by_cases ha : a=0
  · simp [ha,LUChi.at_zero]
  rcases quadraticChar_dichotomy ha with t|t
  · simp [LUChi.chi,t]
  · rw [hq,map_mul,map_ofNat] at hl
    apply False.elim
    apply hl
    change 1+a^(Fintype.card E/2)=0
    rw [←quadraticChar_eq_pow_of_char_ne_two' (LUChi.oddChar h2'),t]
    simp

lemma origin (hn : 5 ≤ n) (hk : n%2=0 → IsSquare (-K)) : 0 < rho n K (X^LUCount.c n) := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with e|e
  · obtain ⟨u,hu⟩ := hk e
    have p : n/2≠0 := by omega
    rw [show LUCount.c n=1 by unfold LUCount.c;omega,pow_one,rho]
    suffices 0 < (solutions n K X).card by exact_mod_cast this
    refine card_pos.mpr ⟨C u,(mem_sol X_ne_zero).mpr ⟨?_,?_⟩⟩
    · rw [degree_X]; exact lt_of_le_of_lt degree_C_le (by norm_num)
    · rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp only [H,e,pow_zero,one_mul,eval_sub,eval_mul,eval_pow,eval_C,eval_X,zero_pow p]
      linear_combination hu
  · rw [show LUCount.c n=0 by unfold LUCount.c;omega,pow_zero,rho_one]
    exact zero_lt_one

lemma in_bad (hn : 5 ≤ n) (hs : short n K f g) : (f,g) ∈ bad n K := by
  have bounds : f.natDegree<compressedWidth n ∧ g.natDegree<compressedWidth n := by
    have h := hs.2.2
    unfold compressedWidth LUCount.c at *
    omega
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_small.mpr
    ((natDegree_lt_iff_degree_lt hs.1).mp bounds.1),mem_small.mpr
    ((natDegree_lt_iff_degree_lt hs.2.1).mp bounds.2)⟩,hs⟩

end
end LUNorm

open Polynomial LUCount Finset LUNorm LUMark LUPoly Classical in
theorem lu_girth_of_sieve_remainder {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {n k : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n)
    {K : F} (hK : K≠0) (hs : n%2=0 → IsSquare (-K))
    (hout : ¬ (X^(Nat.card F^(compressedWidth n))-X) ∣ screen n K) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
  let m := compressedWidth n
  have hm : 2 ≤ m := by unfold m compressedWidth LUCount.c;omega
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero m := ⟨by omega⟩
  let E := FiniteField.Extension F p m
  let := Fintype.ofFinite E
  have he : Module.finrank F E=m := FiniteField.finrank_extension F p m
  obtain ⟨x,hx⟩ := getPoint he hout
  simp only [screen,map_prod,map_mul,map_add,map_one,map_sub,map_pow,aeval_X,aeval_C,
    ne_eq,mul_eq_zero,not_or] at hx
  have hd := LUNorm.rank hx.1.1 he
  have x0 : x≠0 := by
    intro z
    have u := minpoly.dvd F x (show aeval x (X:F[X])=0 by rw [aeval_X,z])
    have := natDegree_le_of_dvd u X_ne_zero
    rw [natDegree_X] at this
    omega
  have u := positive h2 he x0 hd (K:=K) (n:=n) (by simpa only [map_mul] using hx.1.2)
  have ht := Algebra.IsIntegral.isIntegral (R:=F) x
  have hi := minpoly.irreducible ht
  have hmo := minpoly.monic ht
  have hc : IsCoprime (X^LUCount.c n) (minpoly F x) := by
    apply IsCoprime.pow_left
    apply IsCoprime.symm
    apply hi.coprime_iff_not_dvd.mpr
    intro v
    have := natDegree_le_of_dvd v X_ne_zero
    rw [natDegree_X] at this
    omega
  have hp0 : 0 < rho n K (X^LUCount.c n*minpoly F x) := by
    rw [rho_mul _ _ _ _ (monic_X_pow _) hmo hc]
    exact mul_pos (origin hn hs) u
  refine lu_girth_of_uncovered_modulus h2 hk hkn hK hmo hd (card_pos.mp ?_) ?_
  · unfold rho at hp0
    exact_mod_cast hp0
  intro f g sh h
  exact hx.2 (prod_eq_zero (in_bad hn sh) (minpoly.dvd_iff.mp h))
