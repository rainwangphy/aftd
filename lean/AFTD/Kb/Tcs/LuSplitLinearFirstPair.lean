import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftedTraceNormIncidence
import AFTD.Kb.Tcs.LuEvenPairedFirstMass
import AFTD.Kb.Tcs.LuTraceNormIncidence
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuTwistedCharacterEstimates
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuPrimeFibreGcdCount
import AFTD.Kb.Tcs.LuCofactorDeterminantIff
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuSieveFibreBound
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_split_linear_first_pair

Topic: graphs   Node: 952008e9d15e

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Coupled trace and Hankel tests on the prime part of a denominator.

For n=2j+3, j≥2, take an odd field of order q≥5 with q^j≥20000 max(n²,q²), K≠0 and a linear factor X−b with two distinct roots z and b^(j+1)−z of b z(b^(j+1)−z)=K. At least q^j/(20j) degree-j monic primes P admit a root Y modulo (X−b)P passing the first split simultaneously for Y and the complementary root X^(j+1)−Y.
-/

namespace LUAffine
open LUInc
open Finset Classical Polynomial LUMark LUCount LUPoly LUCurve LUFlag LUMoment
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {x w y : E} {m n : ℕ}


lemma shift (b d : F) :
    let A := (univ.filter fun x : E => Algebra.norm F (x-algebraMap F E b) *
      (Algebra.trace F E x+b) = d).card
    ((Fintype.card E:ℝ)-1)*((Fintype.card F:ℝ)*A-Fintype.card E)^2 ≤
      (Fintype.card E:ℝ)^2*(Fintype.card F:ℝ)^4 := by
  let t := algebraMap F E b
  dsimp only
  have e : (univ.filter fun x : E => Algebra.norm F (x-t) * (Algebra.trace F E x+b) = d).card =
      (univ.filter fun u : E => Algebra.norm F u *
        (Algebra.trace F E u+(Algebra.trace F E t+b)) = d).card := by
    refine card_equiv (Equiv.subRight t) ?_
    intro x
    simp only [mem_filter,mem_univ,true_and,Equiv.subRight_apply,map_sub,←add_assoc,sub_add_cancel]
  rw [e]
  exact lu_shifted_trace_norm_incidence _ _

def safe (K b r : F) (n m : ℕ) (x : E) : Prop :=
  x≠0 ∧ (minpoly F x).natDegree=m ∧
  Algebra.norm F (x-algebraMap F E b) * (Algebra.trace F E x+b) ≠ r ∧
  Algebra.norm F (x-algebraMap F E b) * (Algebra.trace F E x+b) ≠ -r ∧
  IsSquare (aeval x (LUExact.delta n K))

lemma many {K : F} (hk : K≠0) (b r : F) (h2 : (2:F)≠0) (hq : 5≤Fintype.card F) (he : Module.finrank F E=m)
    (hm : 2≤ m) (hmn : m≤ n)
    (bound : 20000*(n:ℝ)^2≤Fintype.card E)
    (bound' : 20000*(Fintype.card F:ℝ)^2≤Fintype.card E) :
    Fintype.card E≤20*(univ.filter (safe K b r n m (E:=E))).card := by
  let Q := (Fintype.card E:ℝ)
  have q0 : 0<Q := by unfold Q; positivity
  have q : 5≤(Fintype.card F:ℝ) := by exact_mod_cast hq
  have h2' : (2:E) ≠ 0 := by rw [←map_ofNat (algebraMap F E) 2];simpa using (algebraMap F E).injective.ne h2
  let T := (univ : Finset E).filter (safe K b r n m)
  let A (a : F) := (univ : Finset E).filter fun x => Algebra.norm F (x-algebraMap F E b) * (Algebra.trace F E x+b)=a
  have a (d : F) : ((A d).card:ℝ)≤21*Q/100 := ratio q bound' (shift b d)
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
  have lo : -Q/50≤LUChi.total n (algebraMap F E K) :=
    cutoff q bound q0 (by simpa [Nat.card_eq_fintype_card] using
      (lu_twisted_character_estimates (n:=n) h2' (by omega)).2.1 (algebraMap F E K) (by simpa using (algebraMap F E).injective.ne hk))
  let f (x : E) := 1+LUChi.term n (algebraMap F E K) x
  have pt (x : E) : f x ≤ (if x∈T then (2:ℝ) else 0) + (if x∈S then (2:ℝ) else 0) +
      (if x∈A r then (2:ℝ) else 0) + (if x∈A (-r) then (2:ℝ) else 0) := by
    have le : f x≤2 := by
      unfold f
      linarith [(le_abs_self _).trans (LUChi.term_le n (algebraMap F E K) x)]
    by_cases c : x∈S
    · split_ifs <;> linarith
    by_cases d : x∈A r
    · split_ifs <;> linarith
    by_cases e : x∈A (-r)
    · split_ifs <;> linarith
    by_cases rt : x∈T
    · split_ifs <;> linarith
    obtain ⟨nz,v⟩ := hS x c
    have hd := ((minpoly.natDegree_le x).trans he.le).antisymm v
    have u : ¬IsSquare (x^(n%2)*(x^n-4*(algebraMap F E K))) := by
      intro hu
      apply rt
      exact mem_filter.mpr ⟨mem_univ _,nz,hd,fun l => d (mem_filter.mpr ⟨mem_univ _,l⟩),
        fun l => e (mem_filter.mpr ⟨mem_univ _,l⟩),by simpa [LUExact.delta,map_ofNat] using hu⟩
    rw [if_neg rt,if_neg c,if_neg d,if_neg e]
    unfold f LUChi.term LUChi.weight
    rw [if_neg nz,←LUChi.mul,LUChi.chi,quadraticChar_neg_one_iff_not_isSquare.mpr u]
    norm_num
  have h := sum_le_sum (s:=univ) (fun x _ => pt x)
  have ss (U : Finset E) : ∑ x : E, (if x∈U then (2:ℝ) else 0)=U.card*2 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  simp only [f,sum_add_distrib,ss,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change Q+LUChi.total n (algebraMap F E K) ≤ (T.card:ℝ)*2+S.card*2+(A r).card*2+(A (-r)).card*2 at h
  have v : Q≤20*(T.card:ℝ) := by linarith only [a r,a (-r),sm,lo,h,q0]
  unfold Q T at v
  exact_mod_cast v

end
end LUAffine

namespace LUAffine
noncomputable section
open Polynomial Finset Classical LUCount LUPoly LUGap LUCurve LUMark LUHeads
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {n j : ℕ} {x : E} {b z K : F} {B P R : F[X]}

lemma translate_norm (he : Module.finrank F E=j) (hx : (minpoly F x).natDegree=j) (b : F) :
    Algebra.norm F (x-algebraMap F E b) = (-1:F)^j * (minpoly F x).eval b := by
  let t := x - algebraMap F E b
  have hd : (minpoly F t).natDegree=j := by
    rw [show t = x-algebraMap F E b from rfl,minpoly.sub_algebraMap,natDegree_comp,natDegree_X_add_C,hx,mul_one]
  have hi := Algebra.IsIntegral.isIntegral (R:=F) t
  have ha : Algebra.adjoin F ({t}:Set E)=⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact top_unique fun u _ => LUCount.realize F t (hd.trans he.symm) u
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (PowerBasis.ofAdjoinEqTop hi ha)
  rw [PowerBasis.ofAdjoinEqTop_gen,PowerBasis.ofAdjoinEqTop_dim,hd,coeff_zero_eq_eval_zero] at h
  unfold t at h
  rw [minpoly.sub_algebraMap,eval_comp,eval_add,eval_X,eval_C,zero_add] at h
  exact h

lemma select {z z' p u t : F} (hp : p≠0) (hz : z≠z')
    (h : p*t≠z-z') (h' : p*t≠-(z-z')) :
    ∃ a : F, (a=z ∨ a=z') ∧ (a-u)/p≠0 ∧ t-(a-u)/p≠0 := by
  by_cases v : (z-u)/p≠0 ∧ t-(z-u)/p≠0
  · exact ⟨z,.inl rfl,v⟩
  refine ⟨z',.inr rfl,?_⟩
  by_contra w
  have A : z-u=0 ∨ p*t=z-u := by
    by_cases e : z-u=0
    · exact .inl e
    · exact .inr (by rw [mul_comm];exact (eq_div_iff hp).mp (sub_eq_zero.mp
        (not_not.mp fun k => v ⟨div_ne_zero e hp,k⟩)))
  have B : z'-u=0 ∨ p*t=z'-u := by
    by_cases e : z'-u=0
    · exact .inl e
    · exact .inr (by rw [mul_comm];exact (eq_div_iff hp).mp (sub_eq_zero.mp
        (not_not.mp fun k => w ⟨div_ne_zero e hp,k⟩)))
  rcases A with a|a <;> rcases B with c|c
  · exact hz (by linear_combination a-c)
  · exact h' (by linear_combination c+a)
  · exact h (by linear_combination a+c)
  · exact hz (by linear_combination c-a)

lemma initial (hB : B≠0) (P : F[X]) : splitTest B P 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro a i ha hi f g hf hg dv
  have v := (hg.mono hi).zero
  rw [v,mul_zero,sub_zero] at dv
  exact ⟨from_low (hf.mono (by omega)) (degree_eq_natDegree hB) dv,v⟩

lemma first (hB : B≠0) (hb : B.natDegree=j+1)
    (hf : Low R (j+1)) (hv : B ∣ R-P) (ht : R.coeff j≠0) :
    splitTest (subst2 0 B) (subst2 1 P) 1 := by
  apply (lu_parity_split_iff (by decide : 1+0=1) hB).mpr
  rw [pow_zero,one_mul]
  refine ⟨?_,initial hB _⟩
  exact (extension (g:=0) (initial hB P) (by omega : j+1+0=B.natDegree)
    hf (fun _ _ => coeff_zero _) (by simpa using hv)).mpr ht

lemma lift (hn : n=2*j+3) (hj : 2≤j) (hm : P.Monic) (hd : P.natDegree=j)
    (hc : IsCoprime (X-C b) P) (hr : Low R j) (hp : P ∣ H n K R) (hz : b*z*(b^(j+1)-z)=K)
    (he : P.eval b ≠ 0)
    (ht : (z-R.eval b)/P.eval b≠0)
    (hu : -P.coeff (j-1)+b-(z-R.eval b)/P.eval b≠0) :
    ∃ Y ∈ cutRoots n K 1 ((X-C b)*P),
        splitTest (subst2 0 ((X-C b)*P)) (subst2 1 (X^(j+1)-Y)) 1 := by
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
  have e0 : LUCount.c n=0 := by unfold LUCount.c;omega
  have ev : Y.eval b=z := by
    rw [show Y=R+C t*P from rfl,eval_add,eval_mul,eval_C,
      show t=(z-R.eval b)/P.eval b from rfl,div_mul_cancel₀ _ he]
    ring
  have sol : B ∣ H n K Y := by
    refine hc.mul_dvd ?_ (H_dvd hp ?_)
    · rw [dvd_iff_isRoot,IsRoot,H,eval_sub,eval_mul,eval_mul,eval_X_pow,ee,pow_one,
        eval_sub,eval_X_pow,show n/2=j+1 by omega,ev,hz,eval_C,sub_self]
    · simp [Y]
  refine ⟨Y,mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · rw [e0,pow_zero,one_mul]
    refine (mem_sol mb.ne_zero).mpr ⟨?_,sol⟩
    change Y.degree < B.degree
    rw [degree_eq_natDegree mb.ne_zero,db,degree_lt_iff_coeff_zero]
    exact py
  · change splitTest (subst2 _ B) (subst2 _ Y) 1
    rw [e0,ee]
    exact first mb.ne_zero db py (by simp) (yt.trans_ne ht)
  let U := X^(j+1)-Y-B
  have hu' : Low U (j+1) := by
    have e : B.coeff (j+1)=1 := by rw [←db];exact mb
    have q : Low U (j+1+1) := sub_low (sub_low (low_of_deg (by rw [natDegree_X_pow];omega))
      (py.mono (by omega))) (low_of_deg (by omega))
    exact q.drop (by rw [show U=X^(j+1)-Y-B from rfl,coeff_sub,coeff_sub,coeff_X_pow_self,
      py _ le_rfl,e];ring)
  refine first mb.ne_zero db hu' (by simp [U,B]) ?_
  have vb : B.coeff j=P.coeff (j-1)-b := by
    have xx : (X*P).coeff j=P.coeff (j-1) := by
      conv_lhs => rw [mul_comm,show j=j-1+1 by omega,coeff_mul_X]
    rw [show B=(X-C b)*P from rfl,sub_mul,coeff_sub,xx,coeff_C_mul,pc,mul_one]
  rw [show U=X^(j+1)-Y-B from rfl,coeff_sub,coeff_sub,coeff_X_pow,if_neg (by omega),yt,vb]
  exact (show (0:F)-t-(P.coeff (j-1)-b)= -P.coeff (j-1)+b-t by ring).trans_ne hu

def accepts (n j : ℕ) (K b : F) (P : F[X]) : Prop :=
      ∃ Y ∈ cutRoots n K 1 ((X-C b)*P),
        splitTest (subst2 0 ((X-C b)*P)) (subst2 1 (X^(j+1)-Y)) 1

lemma prime (h2 : (2:F)≠0) (he : Module.finrank F E=j)
    (hj : 2≤j) (hn : n=2*j+3)
    (hz : b*z*(b^(j+1)-z)=K) (hs : z≠b^(j+1)-z)
    (hx : safe K b (z-(b^(j+1)-z)) n j x) :
    minpoly F x ∈ (primes F j).filter (LUAffine.accepts n j K b) := by
  obtain ⟨h0,hd,a,c,sol⟩ := hx
  let P := minpoly F x
  have hi := Algebra.IsIntegral.isIntegral (R:=F) x
  have hm : P.Monic := minpoly.monic hi
  have pp : P∈primes F j := mem_primes.mpr ⟨hm,minpoly.irreducible hi,hd⟩
  have hc : IsCoprime (X-C b) P := by
    simpa using LUFlag.coprime pp hj (X_sub_C_ne_zero b) (by rw [natDegree_X_sub_C];omega) 0
  have ep : P.eval b≠0 := by
    intro e
    obtain ⟨A,B,h⟩ := hc
    have u := congrArg (eval b) h
    simp [e] at u
  have ha : Algebra.adjoin F ({x}:Set E)=⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact top_unique fun u _ => LUCount.realize F x (hd.trans he.symm) u
  have ht := (PowerBasis.ofAdjoinEqTop hi ha).trace_gen_eq_nextCoeff_minpoly
  rw [PowerBasis.ofAdjoinEqTop_gen,nextCoeff_of_natDegree_pos (hd.symm ▸ (by omega : 0<j)),hd] at ht
  rw [translate_norm he hd,ht] at a c
  have plus : P.eval b*(-P.coeff (j-1)+b) ≠ z-(b^(j+1)-z) := by
    intro e
    rcases neg_one_pow_eq_or F j with r|r
    · exact a (by rw [r,one_mul];exact e)
    · exact c (by rw [r,neg_one_mul,neg_mul];exact congrArg Neg.neg e)
  have minus : P.eval b*(-P.coeff (j-1)+b) ≠ -(z-(b^(j+1)-z)) := by
    intro e
    rcases neg_one_pow_eq_or F j with r|r
    · exact c (by rw [r,one_mul];exact e)
    · exact a (by rw [r,neg_one_mul,neg_mul];exact (congrArg Neg.neg e).trans (neg_neg _))
  have two : (2:E) ≠ 0 := by
    rw [←map_ofNat (algebraMap F E) 2];simpa using (algebraMap F E).injective.ne h2
  obtain ⟨y,hy⟩ := (LUExact.split two h0).mp sol
  obtain ⟨R,hR,ev⟩ := realize_small F x (hd.trans he.symm) y
  have lr : Low R j := by
    rw [degree_eq_natDegree hm.ne_zero,hd,degree_lt_iff_coeff_zero] at hR
    exact hR
  have hr : P ∣ H n K R := by
    apply minpoly.dvd
    rw [H,map_sub,map_mul,map_mul,map_pow,aeval_X,ev,map_sub,map_pow,aeval_X,aeval_C,ev,hy,sub_self]
  obtain ⟨t,u,d,v⟩ := select (u:=R.eval b) ep hs plus minus
  rw [mem_filter]
  refine ⟨pp,lift hn hj hm hd hc lr hr (z:=t) ?_ ep d v⟩
  rcases u with rfl|rfl
  · exact hz
  · rw [sub_sub_cancel,←hz]
    ring

end
end LUAffine

open Polynomial Finset Classical LUCount LUPoly LUMark LUGap in
theorem lu_split_linear_first_pair {F : Type} [Field F] [Fintype F] {n j : ℕ}
    (h2 : (2:F)≠0) (hq : 5≤Fintype.card F) (hj : 2≤j) (hn : n=2*j+3)
    (bound : 20000*(n:ℝ)^2≤(Fintype.card F:ℝ)^j)
    (bound' : 20000*(Fintype.card F:ℝ)^2≤(Fintype.card F:ℝ)^j)
    {b z K : F} (hk : K≠0) (hz : b*z*(b^(j+1)-z)=K) (hs : z≠b^(j+1)-z) :
    (Fintype.card F)^j ≤ 20*j*((primes F j).filter (LUAffine.accepts n j K b)).card := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨by omega⟩
  let E := FiniteField.Extension F p j
  let := Fintype.ofFinite E
  have he : Module.finrank F E=j := FiniteField.finrank_extension F p j
  have eq : Fintype.card E=Fintype.card F^j := by
    rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=F),he,Nat.card_eq_fintype_card]
  have h := LUAffine.many hk b (z-(b^(j+1)-z)) h2 hq he hj (by omega : j≤n)
    (by rw [eq,Nat.cast_pow];exact bound)
    (by rw [eq,Nat.cast_pow];exact bound')
  rw [eq] at h
  rw [mul_assoc]
  refine h.trans (Nat.mul_le_mul_left _ (card_le_mul_card_image_of_maps_to
    (f:=minpoly F) (fun x hx => LUAffine.prime h2 he hj hn hz hs (mem_filter.mp hx).2) j ?_))
  intro P hP
  rw [mem_filter] at hP
  obtain ⟨hm,_,hdeg⟩ := mem_primes.mp hP.1
  let M := P.map (algebraMap F E)
  have hne : M ≠ 0 := map_ne_zero hm.ne_zero
  have hl : M.roots.toFinset.card ≤ j :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp [M,hdeg]))
  apply le_trans (card_le_card _) hl
  intro x hx
  have hh := (mem_filter.mp hx).2
  rw [Multiset.mem_toFinset,mem_roots hne]
  change (P.map (algebraMap F E)).eval x = 0
  rw [eval_map,← aeval_def,← hh,minpoly.aeval]
