import AFTD.Prelude
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuCurvePoints
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuTwistedCharacterEstimates
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_sieve_fibre_bound

Topic: graphs   Node: 4d6cc2c1496e

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

At positive degree r at most m at most n, the normalized partial root-count product away from X differs from one plus the normalized degree-one character sum by at most the stated exponential times the square of that sum plus 500n/q, for nonzero K in odd characteristic.
-/

set_option maxHeartbeats 2800000

namespace LUPoly
open Polynomial Finset Classical LUCount
variable {F E : Type} [Field F] [Field E] [Finite F] [Fintype E] [Algebra F E]
variable {j n m : ℕ} {K : F} {p : F[X]} {x : E}
noncomputable section


theorem realize_small (F : Type) [Field F] [Finite F] [Algebra F E] (x : E)
    (hd : (minpoly F x).natDegree=Module.finrank F E) (z : E) :
    ∃ P : F[X], P.degree < (minpoly F x).degree ∧ aeval x P = z := by
  obtain ⟨P,hp⟩ := realize F x hd z
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)
  refine ⟨_,EuclideanDomain.mod_lt P hm.ne_zero,?_⟩
  have hh := minpoly.dvd_iff.mp (rem P (minpoly F x))
  rwa [map_sub,hp,sub_eq_zero,eq_comm] at hh

theorem rho_char (h2 : (2:E) ≠ 0) (K : F) (n : ℕ) (x : E)
    (hx : x^(n%2) ≠ 0) (hd : (minpoly F x).natDegree=Module.finrank F E) :
    rho n K (minpoly F x) = LUChi.chi (x^(n%2)) * LUChi.chi (x^n-4*algebraMap F E K)+1 := by
  let d := x^(n%2)*(x^n-4*algebraMap F E K)
  let g (P : F[X]) : E := x^(n%2)*(x^(n/2)-2*aeval x P)
  have h (P : F[X]) : minpoly F x ∣ H n K P ↔ g P ^2 = d := by
    rw [minpoly.dvd_iff]
    conv_rhs => rw [←sub_eq_zero]
    have he : g P ^ 2 - d = -(4*x^(n%2))*aeval x (H n K P) := by
      have hn : x^n = x^(n%2)*(x^(n/2))^2 := by
        rw [← pow_mul,← pow_add,mul_comm (n/2),add_comm,Nat.div_add_mod]
      simp only [g,d,H,map_sub,map_mul,map_pow,aeval_X,aeval_C,hn]
      ring
    rw [he,mul_eq_zero,or_iff_right (neg_ne_zero.mpr (mul_ne_zero (LUChi.four h2) hx))]
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=F) x)
  have hb : (solutions n K (minpoly F x)).card = ({y : E | y^2=d} : Set E).toFinset.card := by
    refine card_bij (fun P _ => g P) ?_ ?_ ?_
    · intro P hP
      exact Set.mem_toFinset.mpr ((h P).mp ((mem_sol hm.ne_zero).mp hP).2)
    · intro P hP Q hQ he
      have e : aeval x P = aeval x Q :=
        mul_left_cancel₀ h2 (sub_right_inj.mp (mul_left_cancel₀ hx he))
      exact short_eq hm.ne_zero ((mem_sol hm.ne_zero).mp hP).1 ((mem_sol hm.ne_zero).mp hQ).1
        (minpoly.dvd F _ (by rw [map_sub,e,sub_self]))
    · intro y hy
      obtain ⟨P,hP,he⟩ := realize_small F x hd ((x^(n/2)-y/x^(n%2))/2)
      have e : g P=y := by
        dsimp [g]
        rw [he,mul_div_cancel₀ _ h2,sub_sub_cancel,mul_div_cancel₀ _ hx]
      refine ⟨P,(mem_sol hm.ne_zero).mpr ⟨hP,(h P).mpr ?_⟩,e⟩
      rw [e]
      simpa using hy
  rw [rho,hb,←LUChi.mul]
  unfold LUChi.chi
  exact_mod_cast quadraticChar_card_sqrts (LUChi.oddChar h2) d

theorem x_bound (h2 : (2:F) ≠ 0) (hn : 0 < n) (hk : K ≠ 0) (l : ℕ) :
    rho n K (X^(l+1)) ≤ 2 := by
  have hx : ¬X ∣ X^n-C (4*K) := by
    intro hh
    have h : X ∣ C (4*K) := (dvd_sub_right (dvd_pow_self X hn.ne')).mp hh
    exact irreducible_X.not_isUnit (isUnit_of_dvd_unit h
      ((isUnit_iff_ne_zero.mpr (mul_ne_zero (LUChi.four h2) hk)).map C))
  simpa using (rho_bound ⟨monic_X,irreducible_X⟩ hk (Nat.succ_pos l) le_rfl (Or.inr hx))

def linear (n : ℕ) (K : F) (p : F[X]) := rho n K p - 1

theorem linear_le (hk : K ≠ 0) (n : ℕ) (hp : p.Monic ∧ Irreducible p) :
    |linear n K p| ≤ 1 := by
  have e := rho_bound (n:=n) hp hk (l:=1) (b:=1) (by decide) le_rfl (Or.inl (by decide))
  rw [pow_one,tsub_self,pow_zero,mul_one] at e
  rw [linear,abs_le]
  constructor <;> linarith [rho_pos n K p]

theorem wrong (F E : Type) [Field F] [Field E] [Finite F] [Fintype E] [Algebra F E]
    (j : ℕ) (hj : 2 ≤ j) :
    ∃ S : Finset E, S.card ≤ j*Nat.card F^(j-1) ∧
    ∀ x : E, x ∉ S → x ≠ 0 ∧ j ≤ (minpoly F x).natDegree := by
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  let L := fun i : ℕ => (univ : Finset E).filter (fun x => x^(q^i)=x)
  have hL (i : ℕ) (hi : i ∈ Ico 1 j) : (L i).card ≤ q^(j-1) := by
    let P : E[X] := X^(q^i)-X
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hp : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E (by omega) hq
    have hl : P.roots.toFinset.card ≤ q^(j-1) := by
      apply le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans _)
      rw [show P.natDegree=q^i from FiniteField.X_pow_card_pow_sub_X_natDegree_eq E (by omega) hq]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    apply le_trans (card_le_card _) hl
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hp]
    simp [IsRoot,P,(mem_filter.mp hx).2]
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
      have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=F) x)
      have hd := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
      obtain ⟨P,hP⟩ := hd
      have e := congrArg (aeval x) hP
      simp only [map_sub,map_pow,aeval_X,map_mul,minpoly.aeval,zero_mul,sub_eq_zero] at e
      exact hx (mem_biUnion.mpr ⟨_,mem_Ico.mpr ⟨hi.natDegree_pos,h⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩)


theorem capacity {A B : Type} [DecidableEq B] (S : Finset A) (T : Finset B)
    (f : A → B) (g : B → ℝ) (j : ℕ) (hs : ∀ x ∈ S, f x ∈ T)
    (hb : ∀ p ∈ T, |g p| ≤ 1) (ht : ∀ p ∈ T, (S.filter fun x => f x=p).card ≤ j) :
    |(j:ℝ) * (∑ p ∈ T, g p) - (∑ x ∈ S, g (f x))| ≤ (j:ℝ)*T.card - S.card := by
  have he : (S.card:ℝ) = ∑ p ∈ T, ((S.filter fun x => f x=p).card:ℝ) := by
    simpa using (sum_fiberwise_of_maps_to hs (fun _ => (1:ℝ))).symm
  rw [he,←sum_fiberwise_of_maps_to hs (fun x => g (f x)),mul_sum,←sum_sub_distrib]
  have hconst : (j:ℝ)*T.card = ∑ _p ∈ T, (j:ℝ) := by simp [mul_comm]
  rw [hconst,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  have h := sum_congr (s₁:=S.filter fun x => f x=p) rfl
    (fun x hx => congrArg g (mem_filter.mp hx).2)
  rw [h,sum_const,nsmul_eq_mul,←sub_mul,abs_mul]
  have hl : ((S.filter fun x => f x=p).card:ℝ) ≤ j := by exact_mod_cast ht p hp
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hl) (hb p hp)

theorem compare (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (n : ℕ) (hj : 2 ≤ j)
    (E : Type) [Field E] [Fintype E] [Algebra F E] (he : Module.finrank F E=j) :
    |(j:ℝ) * (∑ p ∈ primes F j, linear n K p) - LUChi.total n (algebraMap F E K)| ≤
      2*j*(Nat.card F:ℝ)^(j-1) := by
  have hq : Nat.card E = Nat.card F ^ j := by rw [Module.natCard_eq_pow_finrank (K:=F),he]
  have h2' : (2:E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  obtain ⟨S,hS,hs⟩ := wrong F E j hj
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
  have hs' : (S.card:ℝ) ≤ (j:ℝ)*(Nat.card F:ℝ)^(j-1) := by exact_mod_cast hS
  have hall : LUChi.total n (algebraMap F E K) = ∑ x ∈ U, g x + ∑ x ∈ S, g x :=
    (sum_sdiff (subset_univ S) (f:=g)).symm
  rw [hall,←sub_sub,abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp hw,hcard,hup,hs']

theorem sum_primes (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hj : 2 ≤ j) :
    |(∑ p ∈ primes F j, linear n K p) / (Nat.card F:ℝ)^j| ≤
      2/(Nat.card F:ℝ) + 3*n/(Nat.card F:ℝ)^(j/2) := by
  obtain ⟨p,hp⟩ := CharP.exists F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨by omega⟩
  let E := FiniteField.Extension F p j
  let := Fintype.ofFinite E
  have he : Module.finrank F E=j := FiniteField.finrank_extension F p j
  have h := compare h2 hk n hj E he
  have h2' : (2:E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    simpa using (algebraMap F E).injective.ne h2
  have hk' : algebraMap F E K ≠ 0 := by simpa using (algebraMap F E).injective.ne hk
  let q : ℝ := Nat.card F
  have q0 : 0 < q := card_posR F
  have hq : (Nat.card E:ℝ) = q^j := by
    rw [Module.natCard_eq_pow_finrank (K:=F),he,Nat.cast_pow]
  have hb := LUChi.norm_bound h2' hn hk' q (q2 F) hj hq
  have jt : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hh : 0 ≤ 3*(n:ℝ)/q^(j/2)*q^j := by positivity
  have hp1 : 2/q*q^j=2*q^(j-1) := by
    conv_lhs => rhs;rw [← Nat.sub_add_cancel (by omega : 1 ≤ j),pow_succ]
    field_simp
  rw [abs_div,abs_of_pos (pow_pos (card_posR F) j),div_le_iff₀ (pow_pos (card_posR F) j),add_mul]
  change _ ≤ 2/q*q^j + _
  rw [hp1]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (j:ℝ))
  rw [←abs_of_pos (show 0 < (j:ℝ) by linarith),←abs_mul,abs_of_pos (show 0 < (j:ℝ) by linarith)]
  change |(j:ℝ) * _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp hb,mul_le_mul_of_nonneg_right jt hh]


end
end LUPoly


namespace LUPoly
open Polynomial Finset Classical LUCount
variable {F : Type} [Field F] [Fintype F] {n j m r : ℕ} {K : F}
noncomputable section


def incl (F : Type) [Field F] [Finite F] (m : ℕ) : Finset F[X] := (allP F m).erase X

def bias (n : ℕ) (K : F) (m j : ℕ) :=
  LUSieve.bias natDegree (fun p => jump (rho n K) p 0) (incl F m) j

def avg0 (n : ℕ) (K : F) (m : ℕ) := avg (rho n K) (incl F m)

theorem bias_group (n : ℕ) (K : F) (hj : j ≤ m) :
    bias n K m j = (∑ p ∈ (primes F j).erase X, linear n K p)/(Nat.card F:ℝ)^j := by
  have he : ((incl F m).filter fun p => p.natDegree=j)=(primes F j).erase X := by
    rw [←group F m j hj]
    ext p;simp [incl,and_assoc,and_left_comm,and_comm]
  rw [bias,LUSieve.bias,←sum_filter,he,sum_div]
  apply sum_congr rfl
  intro p hp
  simp [linear,jump,rho_one,level,(mem_primes.mp (mem_of_mem_erase hp)).2.2]

theorem bias0 (n : ℕ) (K : F) (m : ℕ) : bias n K m 0 = 0 := by
  unfold bias LUSieve.bias
  apply sum_eq_zero
  intro p hp
  exact if_neg (allP_set F m p (mem_of_mem_erase hp)).2.natDegree_pos.ne'

theorem MP (x : F) : minpoly F x ∈ primes F 1 := by
  have h := Algebra.IsIntegral.isIntegral (R:=F) x
  exact mem_primes.mpr ⟨minpoly.monic h,minpoly.irreducible h,by rw [minpoly.eq_X_sub_C',natDegree_X_sub_C]⟩

theorem bias1 (h2 : (2:F) ≠ 0) (hm : 0 < m) (n : ℕ) (K : F) :
    bias n K m 1 = LUChi.total n K / Nat.card F := by
  have ne : Function.Injective (minpoly F : F → F[X]) := by
    intro x y e
    rw [minpoly.eq_X_sub_C',minpoly.eq_X_sub_C'] at e
    exact C_injective (sub_right_inj.mp e)
  have hset : (univ : Finset F).image (minpoly F) = primes F 1 := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun x _ => MP x)
    · rw [card_image_of_injective _ ne,card_univ,←Nat.card_eq_fintype_card]
      simpa using upper F 1 (by decide)
  have hx (x : F) : minpoly F x = X ↔ x=0 := by
    have h0 : minpoly F (0:F)=X := by simp [minpoly.eq_X_sub_C']
    rw [←h0]
    exact ne.eq_iff
  have he : (primes F 1).erase X = (primes F 1).filter (fun p => p ≠ X) := by
    ext p;simp [and_comm]
  rw [bias_group n K hm,he,sum_filter,←hset,sum_image ne.injOn,pow_one]
  unfold LUChi.total
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : x=0
  · simp [h,hx,LUChi.term,LUChi.weight]
  have hd := (mem_primes.mp (MP x)).2.2.trans (Module.finrank_self F).symm
  rw [if_pos (mt (hx x).mp h),linear,rho_char h2 _ _ _ (pow_ne_zero _ h) hd]
  simp [LUChi.term,LUChi.weight,h]

theorem higher (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hj : 2 ≤ j) (hjm : j ≤ m) :
    |bias n K m j| ≤ 2/(Nat.card F:ℝ) + 3*n/(Nat.card F:ℝ)^(j/2) := by
  have he : (X:F[X]) ∉ primes F j := by
    intro h
    have := (mem_primes.mp h).2.2
    rw [natDegree_X] at this
    omega
  rw [bias_group n K hjm,erase_eq_of_notMem he]
  exact sum_primes h2 hk hn hj

theorem bias_sum (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) :
    (∑ j ∈ range (m+1), |bias n K m j|) ≤ |bias n K m 1| + 14*n/(Nat.card F:ℝ) := by
  let q : ℝ := Nat.card F
  have hq : 2 ≤ q := q2 F
  have h0 : 0 < q := by linarith
  have h (l : ℕ) (hl : l ∈ range (m-1)) :
      |bias n K m (l+1+1)| ≤ 2/q + 3*n/q*(1/q^(l/2)) := by
    have hle := mem_range.mp hl
    apply (higher h2 hk hn (by omega : 2 ≤ l+1+1) (by omega : l+1+1 ≤ m)).trans
    dsimp [q] at *
    rw [show (l+1+1)/2=l/2+1 by omega,pow_succ]
    exact le_of_eq (by field_simp)
  have he := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] at he
  have ht : ((m-1:ℕ):ℝ) ≤ n := by exact_mod_cast (show m-1 ≤ n by omega)
  have hh := he.trans (add_le_add (mul_le_mul_of_nonneg_right ht (by positivity))
    (mul_le_mul_of_nonneg_left (geometric _ hq) (by positivity)))
  rw [sum_range_succ',bias0,abs_zero,add_zero]
  conv_lhs =>
    arg 1
    rw [show m=m-1+1 by omega]
  rw [sum_range_succ',zero_add]
  apply (add_le_add_left hh _).trans
  dsimp [q]
  exact le_of_eq (by ring)

theorem price_upper (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) :
    LUSieve.price m natDegree (fun p => jump (rho n K) p 0) (cost n K) (incl F m)
      ≤ |bias n K m 1| + 500*n/(Nat.card F:ℝ) := by
  have hcost : (∑ p ∈ incl F m, cost n K p) ≤ 16*n/(Nat.card F:ℝ) := by
    apply le_trans _ (sum_cost hn K hmn)
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun p _ _ =>
      (show 0 ≤ 8/level p^2 by unfold level;positivity).trans (cost_lo n K p))
  unfold LUSieve.price
  apply (add_le_add (bias_sum h2 hk hn hm hmn) (mul_le_mul_of_nonneg_left hcost
    (by norm_num : (0:ℝ) ≤ 30))).trans
  simp only [div_eq_mul_inv]
  linarith only [show (0:ℝ) ≤ (n:ℝ)*(Nat.card F:ℝ)⁻¹ by positivity]

theorem avg0_error (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (hmn : m ≤ n) (hr : 0 < r) (hrm : r ≤ m) :
    |avg0 n K m r - 1 - LUChi.total n K/Nat.card F| ≤
    Real.exp (|LUChi.total n K/Nat.card F|+500*n/(Nat.card F:ℝ)) *
      ((LUChi.total n K/Nat.card F)^2+500*n/(Nat.card F:ℝ)) := by
  rw [←bias1 h2 hm]
  exact LUSieve.error hm ((all_data hk n m).sub (erase_subset _ _))
    (price_upper h2 hk hn hm hmn) _ hr hrm


end
end LUPoly

theorem lu_sieve_fibre_bound {F : Type} [Field F] [Fintype F] {K : F} {n m r : ℕ}
    (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (hmn : m ≤ n) (hr : 0 < r) (hrm : r ≤ m) :
    |LUPoly.avg0 n K m r - 1 - LUChi.total n K/Nat.card F| ≤
    Real.exp (|LUChi.total n K/Nat.card F|+500*n/(Nat.card F:ℝ)) *
      ((LUChi.total n K/Nat.card F)^2+500*n/(Nat.card F:ℝ)) := by
  exact LUPoly.avg0_error h2 hk hn hm hmn hr hrm
