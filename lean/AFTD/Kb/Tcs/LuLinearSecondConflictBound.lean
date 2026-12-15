import AFTD.Prelude
import AFTD.Kb.Tcs.LuQuadraticTraceNormIncidence
import AFTD.Kb.Tcs.LuSplitLinearFirstPair
import AFTD.Kb.Tcs.LuCubicChoiceConflict
import AFTD.Kb.Tcs.LuLinearPairConflict
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPrimeSubtrace
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuFullDegreePrimeSum
import AFTD.Kb.Tcs.LuQuadraticBadFraction
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_linear_second_conflict_bound

Topic: graphs   Node: d036de301663

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Coupled trace and Hankel tests on the prime part of a denominator.

Let q≥5 be odd, j≥2, q^j≥10^10 q^6 and n=2j+3. Suppose the nonzero K admits two distinct roots z and b^(j+1)−z at b in the local equation b z(b^(j+1)−z)=K. Count degree-j monic primes P having some local solution R for which every lift to (X−b)P fails at least one of the two single compressed splits at XY and X(X^(j+1)−Y). Then 50 j times the count is at most 21 q^j. This bounds conflicts at slot two for pairs with both choices left after slot one.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace LUSecond
open Polynomial Finset Classical LUCount LUPoly LUMark LUGap LUCurve LUHeads
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
  {j n : ℕ} {b z K : F} {P R B Y : F[X]} {x : E}


def pivot (j : ℕ) (B Y : F[X]) :=
  Y.coeff (j-1) - Y.coeff j * B.coeff j

lemma split (hj : 2 ≤ j) (hm : B.Monic) (hd : B.natDegree = j+1)
    (hy : Low Y (j+1)) (hp : pivot j B Y ≠ 0) :
    splitTest B (X*Y) 1 := by
  let Q := X*Y-C (Y.coeff j)*B
  have qb : B.coeff (j+1)=1 := by rw [←hd];exact hm
  have l : Low Q (j+1) := by
    have q : Low Q (j+1+1) := by
      intro r hr
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
      rw [show Q=X*Y-C (Y.coeff j)*B from rfl,coeff_sub,coeff_X_mul,hy r (by omega),
        coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree<r+1)]
      ring
    apply q.drop
    simp only [Q,coeff_sub,coeff_X_mul,coeff_C_mul,qb,mul_one,sub_self]
  apply (extension (g:=0) (LUAffine.initial hm.ne_zero (X*Y)) (by omega : j+1+0=B.natDegree)
    l (fun _ _ => coeff_zero _) ?_).mpr
  · have c : (X*Y).coeff j=Y.coeff (j-1) := by
      conv_lhs => rw [show j=j-1+1 by omega,coeff_X_mul]
    simpa only [Q,coeff_sub,c,coeff_C_mul,pivot] using hp
  · simp only [Q,pow_zero,add_zero,mul_one,sub_right_comm (X*Y),sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_left B _)

def value (j : ℕ) (b : F) (P : F[X]) :=
  (P.coeff (j-1))^2 - P.coeff (j-2) - b*P.coeff (j-1) + b^2

lemma choose {z' t L p u : F} (hb : b ≠ 0) (h : p ≠ 0) (hs : z ≠ z')
    (hh : p*t ≠ b*(z-z')) (hh' : p*t ≠ -(b*(z-z'))) :
    ∃ a : F, (a=z ∨ a=z') ∧ L+b*((a-u)/p)≠0 ∧ t-(L+b*((a-u)/p))≠0 := by
  obtain ⟨a,ha,f,g⟩ := LUAffine.select (u:=b*u-p*L) h
    (mul_right_injective₀ hb |>.ne hs) (by rw [←mul_sub];exact hh)
      (by rw [←mul_sub];exact hh')
  rcases ha with rfl|rfl
  · refine ⟨z,Or.inl rfl,?_⟩
    rw [show L+b*((z-u)/p)=(b*z-(b*u-p*L))/p by field_simp;ring]
    exact ⟨f,g⟩
  · refine ⟨z',Or.inr rfl,?_⟩
    rw [show L+b*((z'-u)/p)=(b*z'-(b*u-p*L))/p by field_simp;ring]
    exact ⟨f,g⟩

lemma lift (hn : n=2*j+3) (hj : 2≤j) (hm : P.Monic) (hd : P.natDegree=j)
    (hc : IsCoprime (X-C b) P) (hr : Low R j) (hp : P ∣ H n K R) (hz : b*z*(b^(j+1)-z)=K)
    (he : P.eval b ≠ 0)
    (ht : R.coeff (j-1)+b*((z-R.eval b)/P.eval b) ≠ 0)
    (hu : value j b P - (R.coeff (j-1)+b*((z-R.eval b)/P.eval b)) ≠ 0) :
    ∃ Y ∈ solutions n K ((X-C b)*P), P ∣ Y-R ∧
        splitTest ((X-C b)*P) (X*Y) 1 ∧
        splitTest ((X-C b)*P) (X*(X^(j+1)-Y)) 1 := by
  let B := (X-C b)*P
  have mb : B.Monic := (monic_X_sub_C b).mul hm
  have db : B.natDegree=j+1 := by
    rw [show B=(X-C b)*P from rfl,natDegree_mul (monic_X_sub_C _).ne_zero hm.ne_zero,
      natDegree_X_sub_C,hd,add_comm]
  let t := (z-R.eval b)/P.eval b
  let Y := R+C t*P
  have pc : P.coeff j=1 := by rw [←hd];exact hm
  have py : Low Y (j+1) := by
    refine add_low (hr.mono (by omega)) ?_
    intro i hi
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  have yt : Y.coeff j=t := by simp [Y,coeff_add,hr _ le_rfl,coeff_C_mul,pc]
  have ee : n%2=1 := by omega
  have ev : Y.eval b=z := by
    rw [show Y=R+C t*P from rfl,eval_add,eval_mul,eval_C,
      show t=(z-R.eval b)/P.eval b from rfl,div_mul_cancel₀ _ he]
    ring
  have sol : B ∣ H n K Y := by
    refine hc.mul_dvd ?_ (H_dvd hp ?_)
    · rw [dvd_iff_isRoot,IsRoot,H,eval_sub,eval_mul,eval_mul,eval_X_pow,ee,pow_one,
        eval_sub,eval_X_pow,show n/2=j+1 by omega,ev,hz,eval_C,sub_self]
    · simp [Y]
  have vb : B.coeff j=P.coeff (j-1)-b := by
    have xx : (X*P).coeff j=P.coeff (j-1) := by
      conv_lhs => rw [mul_comm,show j=j-1+1 by omega,coeff_mul_X]
    rw [show B=(X-C b)*P from rfl,sub_mul,coeff_sub,xx,coeff_C_mul,pc,mul_one]
  have vb' : B.coeff (j-1)=P.coeff (j-2)-b*P.coeff (j-1) := by
    have xx : (X*P).coeff (j-1)=P.coeff (j-2) := by
      conv_lhs => rw [mul_comm,show j-1=j-2+1 by omega,coeff_mul_X]
    rw [show B=(X-C b)*P from rfl,sub_mul,coeff_sub,xx,coeff_C_mul]
  have pyv : pivot j B Y = R.coeff (j-1)+b*t := by
    rw [pivot,yt,vb,show Y=R+C t*P from rfl,coeff_add,coeff_C_mul]
    ring
  refine ⟨Y,(mem_sol mb.ne_zero).mpr ⟨?_,sol⟩,by simp [Y],
    split hj mb db py (pyv.trans_ne ht),?_⟩
  · rw [degree_eq_natDegree mb.ne_zero,db,degree_lt_iff_coeff_zero]
    exact py
  let U := X^(j+1)-Y-B
  have hu' : Low U (j+1) := by
    have e : B.coeff (j+1)=1 := by rw [←db];exact mb
    have q : Low U (j+1+1) := sub_low (sub_low (low_of_deg (by rw [natDegree_X_pow];omega))
      (py.mono (by omega))) (low_of_deg (by omega))
    exact q.drop (by rw [show U=X^(j+1)-Y-B from rfl,coeff_sub,coeff_sub,coeff_X_pow_self,
      py _ le_rfl,e];ring)
  have hpu : pivot j B U = value j b P - (R.coeff (j-1)+b*t) := by
    rw [←pyv,pivot,pivot,value,show U=X^(j+1)-Y-B from rfl,
      coeff_sub,coeff_sub,coeff_X_pow,if_neg (by omega),vb',coeff_sub,coeff_sub,
      coeff_X_pow,if_neg (by omega),vb]
    ring
  have r := split hj mb db hu' (hpu.trans_ne hu)
  refine ⟨r.1,?_⟩
  intro a d ha hd' f g hf hg dv
  apply r.2 a d ha hd' f g hf hg
  rw [show f-X*U*g=f-X*(X^(j+1)-Y)*g+B*(X*g) by unfold U;ring]
  exact dvd_add dv (dvd_mul_right _ _)

lemma eval_ne (hp : P ∈ primes F j) (hj : 2≤j) (b : F) :
    IsCoprime (X-C b) P ∧ P.eval b ≠ 0 := by
  have hc : IsCoprime (X-C b) P := by
    simpa using LUFlag.coprime hp hj (X_sub_C_ne_zero b) (by rw [natDegree_X_sub_C];omega) 0
  refine ⟨hc,?_⟩
  intro e
  obtain ⟨A,B,h⟩ := hc
  have u := congrArg (eval b) h
  simp [e] at u

lemma fail {R : F[X]} (hj : 2 ≤ j) (hk : K≠0)
    (hz : b*z*(b^(j+1)-z)=K) (hs : z≠b^(j+1)-z)
    (pp : P ∈ primes F j) (hr : R ∈ solutions (2*j+3) K P)
    (no : ¬∃ Y ∈ solutions (2*j+3) K ((X-C b)*P), P ∣ Y-R ∧
        splitTest ((X-C b)*P) (X*Y) 1 ∧
        splitTest ((X-C b)*P) (X*(X^(j+1)-Y)) 1) :
    P.eval b * value j b P = b*(z-(b^(j+1)-z)) ∨
      P.eval b * value j b P = -(b*(z-(b^(j+1)-z))) := by
  obtain ⟨hm,_,hd⟩ := mem_primes.mp pp
  obtain ⟨hc,ep⟩ := eval_ne pp hj b
  have hb : b≠0 := by intro e;apply hk;rw [←hz,e,zero_mul,zero_mul]
  obtain ⟨hr,hp⟩ := (mem_sol hm.ne_zero).mp hr
  have l : Low R j := by
    rw [degree_eq_natDegree hm.ne_zero,hd,degree_lt_iff_coeff_zero] at hr
    exact hr
  by_contra! u
  obtain ⟨a,ha,f,g⟩ := choose (L:=R.coeff (j-1)) (u:=R.eval b) hb ep hs u.1 u.2
  apply no
  refine lift rfl hj hm hd hc l hp (z:=a) ?_ ep f g
  rcases ha with rfl|rfl
  · exact hz
  · rw [sub_sub_cancel,←hz]
    ring


def target (j : ℕ) (b d t v : F) :=
  2*(((-1:F)^j*d)/v)-t^2-2*((j:F)+2)*b*t-((j:F)+1)*((j:F)+2)*b^2

lemma trace_shift (he : Module.finrank F E = j) (u : E) (b : F) :
    Algebra.trace F E ((u+algebraMap F E b)^2)=
    Algebra.trace F E (u^2)+2*b*Algebra.trace F E u+(j:F)*b^2 := by
  have e : (u+algebraMap F E b)^2 =
      u^2 + (2*b) • u + algebraMap F E (b^2) := by
    rw [Algebra.smul_def,map_mul,map_ofNat,map_pow]
    ring
  rw [e,map_add,map_add,map_smul,Algebra.trace_algebraMap,he,nsmul_eq_mul,smul_eq_mul]

lemma target_eq (he : Module.finrank F E = j) (hj : 2≤j)
    (hd : (minpoly F x).natDegree=j) (d : F)
    (bad : (minpoly F x).eval b*value j b (minpoly F x)=d) :
    let u := x-algebraMap F E b
    Algebra.trace F E (u^2)=target j b d (Algebra.trace F E u) (Algebra.norm F u) := by
  dsimp only
  have hi := Algebra.IsIntegral.isIntegral (R:=F) x
  have ha : Algebra.adjoin F ({x}:Set E)=⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact top_unique fun u _ => LUCount.realize F x (hd.trans he.symm) u
  have ht := (PowerBasis.ofAdjoinEqTop hi ha).trace_gen_eq_nextCoeff_minpoly
  rw [PowerBasis.ofAdjoinEqTop_gen,nextCoeff_of_natDegree_pos (hd.symm ▸ (by omega : 0<j)),hd] at ht
  have pp : minpoly F x ∈ primes F j := mem_primes.mpr ⟨minpoly.monic hi,minpoly.irreducible hi,hd⟩
  have ep := (eval_ne pp hj b).2
  have quot : ((-1:F)^j*d)/Algebra.norm F (x-algebraMap F E b)=value j b (minpoly F x) := by
    rw [LUAffine.translate_norm he hd,←bad,
      div_eq_iff (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ep)]
    ring
  have e := trace_shift he (x-algebraMap F E b) b
  rw [sub_add_cancel,lu_prime_subtrace he hd hj,map_sub,Algebra.trace_algebraMap,he,nsmul_eq_mul,ht] at e
  rw [target,quot,value,map_sub,Algebra.trace_algebraMap,he,nsmul_eq_mul,ht]
  linear_combination -e

def test (j : ℕ) (b d : F) (x : E) : Prop :=
  let u := x-algebraMap F E b
  Algebra.trace F E (u^2)=target j b d (Algebra.trace F E u) (Algebra.norm F u)

lemma small (h2 : (2:F)≠0) (hq : 5≤Fintype.card F)
    (bound : 10^10*(Fintype.card F:ℝ)^6≤Fintype.card E) (j : ℕ) (b d : F) :
    100*(univ.filter (test (E:=E) j b d)).card ≤ 21*Fintype.card E := by
  have eq : (univ.filter (test (E:=E) j b d)).card =
      (univ.filter fun u : E => Algebra.trace F E (u^2)=
        target j b d (Algebra.trace F E u) (Algebra.norm F u)).card := by
    refine card_equiv (Equiv.subRight (algebraMap F E b)) ?_
    intro x
    simp only [mem_filter,mem_univ,true_and,test,Equiv.subRight_apply]
  rw [eq]
  exact lu_quadratic_bad_fraction h2 hq bound _

lemma count (h2 : (2:F)≠0) (hq : 5≤Fintype.card F) (hj : 2≤j)
    (he : Module.finrank F E = j)
    (bound : 10^10*(Fintype.card F:ℝ)^6≤Fintype.card E)
    (b d : F) (S : Finset F[X]) (hs : S ⊆ primes F j)
    (hh : ∀ P ∈ S, P.eval b*value j b P=d ∨ P.eval b*value j b P= -d) :
    50*j*S.card ≤ 21*Fintype.card E := by
  let T := (univ : Finset E).filter fun x => (minpoly F x).natDegree=j
  let U := T.filter fun x => minpoly F x ∈ S
  have eq : U.card = j * S.card := by
    have h := lu_full_degree_prime_sum he (fun P => if P ∈ S then 1 else 0)
    rw [←sum_filter,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
    simpa [U,T] using h
  have le : U ⊆ (univ.filter (test (E:=E) j b d)) ∪ (univ.filter (test (E:=E) j b (-d))) := by
    intro x hx
    obtain ⟨ht,hx⟩ := mem_filter.mp hx
    have hd := (mem_filter.mp ht).2
    rcases hh _ hx with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,target_eq he hj hd d h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,target_eq he hj hd (-d) h⟩))
  have h := (card_le_card le).trans (card_union_le _ _)
  rw [mul_assoc,←eq]
  have p := small h2 hq bound j b d
  have m := small h2 hq bound j b (-d)
  omega

end
end LUSecond

open Polynomial Finset Classical LUCount LUPoly LUMark LUGap in
theorem lu_linear_second_conflict_bound {F : Type} [Field F] [Fintype F] {j : ℕ}
    (h2 : (2:F)≠0) (hq : 5≤Fintype.card F) (hj : 2≤j)
    (bound : 10^10*(Fintype.card F:ℝ)^6≤(Fintype.card F:ℝ)^j)
    {b z K : F} (hk : K≠0) (hz : b*z*(b^(j+1)-z)=K) (hs : z≠b^(j+1)-z) :
    let n := 2*j+3
    let failed := (primes F j).filter fun P =>
      ∃ R ∈ solutions n K P, ¬∃ Y ∈ solutions n K ((X-C b)*P), P ∣ Y-R ∧
        splitTest ((X-C b)*P) (X*Y) 1 ∧
        splitTest ((X-C b)*P) (X*(X^(j+1)-Y)) 1
    50*j*failed.card ≤ 21*(Fintype.card F)^j := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨by omega⟩
  let E := FiniteField.Extension F p j
  let := Fintype.ofFinite E
  have he : Module.finrank F E=j := FiniteField.finrank_extension F p j
  have eq : Fintype.card E=Fintype.card F^j := by
    rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=F),he,Nat.card_eq_fintype_card]
  have bound' : 10^10*(Fintype.card F:ℝ)^6≤Fintype.card E := by
    rw [eq,Nat.cast_pow]
    exact bound
  dsimp only
  rw [←eq]
  apply LUSecond.count h2 hq hj he bound' b (b*(z-(b^(j+1)-z))) _ (filter_subset _ _)
  intro P hp
  obtain ⟨pp,R,hr,no⟩ := mem_filter.mp hp
  exact LUSecond.fail hj hk hz hs pp hr no
