import AFTD.Prelude
import AFTD.Kb.Tcs.LuEvenTraceChoice
import AFTD.Kb.Tcs.LuTraceNormIncidence
import AFTD.Kb.Tcs.LuTraceDegreeFilter
import AFTD.Kb.Tcs.LuGirthOfTraceLoss
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.LuGirthOfTracePair
import AFTD.Kb.Tcs.LuPrimeFibreGcdCount
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuTwistedCharacterEstimates
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Weight

/-!
# lu_even_paired_first_mass

Topic: graphs   Node: 9c0de77665a9

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Quantitative start for the coupled prime layer. Compare the earlier AFTD large-prime majority for the one forward step in the pooled layers, and the classical trace-norm literature https://arxiv.org/abs/0706.2112.

Let F and E be finite fields with an F-algebra structure on E. Write q=Fintype.card F and Q=Fintype.card E. Let n,m be natural numbers. Assume Module.finrank F E=m, 2≤m, n=2(m+1), (2:F)≠0 and 5≤q. Assume 20000 n²≤Q and 20000 q²≤Q with both inequalities over the reals. Let S be the finset image under Prod.fst of LUMoment.both n 1 (−1:F) E, where 1 is the natural number of paired tests. Thus S counts the distinct first coordinates x of those tuples. Then Q ≤ 20 * S.card in the natural numbers.
-/

namespace LUInc
open Finset Classical Polynomial LUMark LUCount LUPoly LUCurve LUFlag LUMoment
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x w y : E} {m n : ℕ}

lemma ratio {Q q a : ℝ} (hq : 5≤q) (hq' : 20000*q^2≤Q)
    (h : (Q-1)*(q*a-Q)^2≤Q^2*q^4) : a ≤ 21*Q/100 := by
  have qp : 0<q := by linarith
  have Qp : 2≤Q := by nlinarith
  have Q0 : 0<Q := by linarith
  have t : (q*Q/100)^2*(Q/2) ≥ Q^2*q^4 := by
    have u := mul_le_mul_of_nonneg_left hq' (by positivity : 0≤q^2*Q^2)
    linarith only [u]
  by_contra! v
  have b : q*Q/100 < q*a-Q := by nlinarith
  have c := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ b (by positivity) (by decide : 2≠0))
    (by positivity : 0<Q/2)
  have d := mul_le_mul_of_nonneg_left (show Q/2≤Q-1 by linarith) (sq_nonneg (q*a-Q))
  linarith only [t,c,d,h]

lemma cutoff {Q q D n : ℝ} (hq : 5≤q) (hn : 20000*n^2 ≤ Q) (hQ : 0<Q)
    (ht : D^2≤8*n^2*Q) : -Q/50≤D := by
  have := mul_le_mul_of_nonneg_right hn hQ.le
  nlinarith

def safe (F : Type) [Field F] [Algebra F E] (n m : ℕ) (x : E) : Prop :=
  x≠0 ∧ (minpoly F x).natDegree=m ∧
  Algebra.norm F x * Algebra.trace F E x ≠ 2 ∧
  Algebra.norm F x * Algebra.trace F E x ≠ -2 ∧
  IsSquare (aeval x (LUExact.delta n (-1:F)))

lemma many (h2 : (2:F)≠0) (hq : 5≤Fintype.card F) (he : Module.finrank F E=m)
    (hm : 2≤ m) (hmn : m≤ n)
    (bound : 20000*(n:ℝ)^2≤Fintype.card E)
    (bound' : 20000*(Fintype.card F:ℝ)^2≤Fintype.card E) :
    Fintype.card E≤20*(univ.filter (safe F n m (E:=E))).card := by
  let Q := (Fintype.card E:ℝ)
  have q0 : 0<Q := by unfold Q; positivity
  have q : 5≤(Fintype.card F:ℝ) := by exact_mod_cast hq
  have h2' : (2:E) ≠ 0 := by rw [←map_ofNat (algebraMap F E) 2];simpa using (algebraMap F E).injective.ne h2
  let T := (univ : Finset E).filter (safe F n m)
  let A (b : F) := (univ : Finset E).filter fun x => Algebra.norm F x * Algebra.trace F E x=b
  have a (b : F) : ((A b).card:ℝ)≤21*Q/100 := ratio q bound' (lu_trace_norm_incidence b)
  obtain ⟨S,s,hS⟩ := LUMark.subfields F E m hm he
  have sm : (S.card:ℝ) ≤ Q/100 := by
    have t : ((S.card:ℝ))^2 ≤ (n:ℝ)^2*Q := by
      have u : S.card^2 ≤ n^2 * Fintype.card E := by
        have r := Nat.pow_le_pow_left (s.trans (Nat.mul_le_mul_right _ hmn)) 2
        rw [mul_pow,←pow_mul] at r
        have e : Nat.card F^m=Fintype.card E := by
          rw [←he,←Module.natCard_eq_pow_finrank,Nat.card_eq_fintype_card]
        rw [←e]
        exact r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.card_pos) (by omega)))
      unfold Q
      exact_mod_cast u
    have d := mul_le_mul_of_nonneg_right bound q0.le
    change 20000*(n:ℝ)^2*Q≤Q*Q at d
    nlinarith
  have lo : -Q/50≤LUChi.total n (-1:E) :=
    cutoff q bound q0 (by simpa [Nat.card_eq_fintype_card] using
      (lu_twisted_character_estimates (n:=n) h2' (by omega)).2.1 (-1:E) (by simp))
  let f (x : E) := 1+LUChi.term n (-1:E) x
  have pt (x : E) : f x ≤ (if x∈T then (2:ℝ) else 0) + (if x∈S then (2:ℝ) else 0) +
      (if x∈A 2 then (2:ℝ) else 0) + (if x∈A (-2) then (2:ℝ) else 0) := by
    have le : f x≤2 := by
      unfold f
      linarith [(le_abs_self _).trans (LUChi.term_le n (-1:E) x)]
    by_cases c : x∈S
    · split_ifs <;> linarith
    by_cases d : x∈A 2
    · split_ifs <;> linarith
    by_cases e : x∈A (-2)
    · split_ifs <;> linarith
    by_cases r : x∈T
    · split_ifs <;> linarith
    obtain ⟨nz,v⟩ := hS x c
    have hd := ((minpoly.natDegree_le x).trans he.le).antisymm v
    have u : ¬IsSquare (x^(n%2)*(x^n-4*(-1:E))) := by
      intro hu
      apply r
      exact mem_filter.mpr ⟨mem_univ _,nz,hd,fun l => d (mem_filter.mpr ⟨mem_univ _,l⟩),
        fun l => e (mem_filter.mpr ⟨mem_univ _,l⟩),by simpa [LUExact.delta,map_ofNat] using hu⟩
    rw [if_neg r,if_neg c,if_neg d,if_neg e]
    unfold f LUChi.term LUChi.weight
    rw [if_neg nz,←LUChi.mul,LUChi.chi,quadraticChar_neg_one_iff_not_isSquare.mpr u]
    norm_num
  have h := sum_le_sum (s:=univ) (fun x _ => pt x)
  have ss (U : Finset E) : ∑ x : E, (if x∈U then (2:ℝ) else 0)=U.card*2 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  simp only [f,sum_add_distrib,ss,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change Q+LUChi.total n (-1:E) ≤ (T.card:ℝ)*2+S.card*2+(A 2).card*2+(A (-2)).card*2 at h
  have v : Q≤20*(T.card:ℝ) := by linarith only [a 2,a (-2),sm,lo,h,q0]
  unfold Q T at v
  exact_mod_cast v

lemma regular_one {A : ℕ → F} (h : A 0≠0) : regular A 1 := by
  constructor
  · intro b hb
    rcases (show b=0 ∨ b=1 by omega) with e|e
    · subst b;rw [Matrix.det_fin_zero];exact one_ne_zero
    · subst b;rw [Matrix.det_fin_one];exact h
  · intro b hb
    have e : b=0 := by omega
    subst b;rw [Matrix.det_fin_zero];exact one_ne_zero

lemma start (he : Module.finrank F E=m) (hm : 2≤ m) (h2 : (2:F)≠0)
    (hn : n=2*(m+1)) (hs : safe F n m x) :
    x∈(both n 1 (-1:F) E).image Prod.fst := by
  obtain ⟨hx,hd,u,v,sol⟩ := hs
  have eq : compressedWidth n=m := by unfold compressedWidth LUCount.c;omega
  have e : LUCount.c n=1 := by unfold LUCount.c;omega
  have two : (2:E) ≠ 0 := by
    rw [←map_ofNat (algebraMap F E) 2];simpa using (algebraMap F E).injective.ne h2
  obtain ⟨y,hy⟩ := (LUExact.split two hx).mp sol
  obtain ⟨w,h⟩ := dual_exists he hd (by omega)
  obtain ⟨z,s,a,b⟩ := lu_even_trace_choice he hd (by omega) hx h2 h u v y
  have hz : origin n (-1:F) z := by
    refine ⟨by omega,fun _ => ?_⟩
    rcases s with rfl|rfl <;> simp
  refine mem_image.mpr ⟨(x,w,y,z),mem_filter.mpr ⟨mem_univ _,?_,regular_one ?_,regular_one ?_⟩,rfl⟩
  · exact ⟨hx,hd.trans eq.symm,by rw [eq];exact h,hz,hy⟩
  · simpa only [sequenceAt,moment,sample,pow_zero,mul_one,e,pow_one] using a
  · simpa only [sequenceAt,moment,sample,pow_zero,mul_one,e,pow_one,opposite,
      show n/2=m+1 by omega,map_neg,sub_neg_eq_add] using b

end
end LUInc

open Classical Finset LUMoment LUInc in
theorem lu_even_paired_first_mass {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n m : ℕ} (he : Module.finrank F E=m)
    (hm : 2≤ m) (hn : n=2*(m+1)) (h2 : (2:F)≠0) (hq : 5≤Fintype.card F)
    (bound : 20000*(n:ℝ)^2≤Fintype.card E)
    (bound' : 20000*(Fintype.card F:ℝ)^2≤Fintype.card E) :
    Fintype.card E≤20*((both n 1 (-1:F) E).image Prod.fst).card := by
  apply (many h2 hq he hm (by omega : m≤ n) bound bound').trans
  exact Nat.mul_le_mul_left _ (card_le_card fun _ h => start he hm h2 hn (mem_filter.mp h).2)
