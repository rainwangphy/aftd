import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.BonsaiFiniteTransportPrefixes
import AFTD.Kb.GameTheoryEconomics.Ell
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_omission_integral_ray

Topic: combinatorics   Node: 6b79debc34ee

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for the uniform high hook window when branch orders are bounded. Experiments 66613 and 66649.

Fix finitely many rational polynomials F_l(t,Y) with positive integer sizes d_l bounding Y degree. Each equals one at t=0 and its Y degree at row j is at most j. Consider two sequences of exponent vectors a_i,b_i of common weighted size n_i−1 with n_i strictly increasing and greater than i. If the omission integrals with parameter n_i of their products agree through t^i, there are indices u<v with both vectors ordered coordinatewise. For every natural m, extrapolate the two vectors and n by taking their values at u plus m times their increments from u to v. The resulting omission integrals with extrapolated parameter N agree at every index below N.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiJet
open Finset Polynomial
noncomputable section
local notation "R" => Polynomial ℚ
local notation "S" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))

variable {r : ℕ}

def coords (n : ℕ) (a b : Fin r → ℕ) : Idx r → ℚ :=
  fun u => vec n a b u

def checkRow (F : Fin r → S) (W : S) (j : ℕ) : (Idx r → ℚ) →ₗ[ℚ] R :=
  Fintype.linearCombination ℚ (Sum.elim (fun _ : Unit => ell j (σ W))
    (Sum.elim (fun _ : Unit => -ell j (σ (jac W)))
      (Sum.elim (fun i => ell j (σ (F i))) (fun i => -ell j (sub (F i) W)))))

lemma test (F : Fin r → S) (W : S) (j n : ℕ) (a b : Fin r → ℕ) :
    checkRow F W j (coords n a b) =
    (((n+1:ℕ):R)*ell j (σ W) + ∑ i, (a i:R)*ell j (σ (F i))) -
      (ell j (σ (jac W)) + ∑ i, (b i:R)*ell j (sub (F i) W)) := by
  simp only [coords,vec,checkRow,Fintype.linearCombination_apply,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Nat.cast_one,one_smul,smul_neg,sum_neg_distrib,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_neg]
  ring

lemma criterion (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (W : S) (o : (σ W).eval 0 = 1) (n k : ℕ) (a b : Fin r → ℕ) :
    agree F n k a b W ↔ ∀ j < k, checkRow F W j (coords n a b) = 0 := by
  constructor
  · intro e j hj
    rw [test,sub_eq_zero]
    exact equation F hF e j hj o W (by simp)
  intro pass
  let P := σ (W^(n+1) * ∏ i, (F i)^(a i))
  let Q := σ (jac W * ∏ i, ((F i).comp (X*W))^(b i))
  have p : P = (σ W)^(n+1) * ∏ i, (σ (F i))^(a i) := by simp only [P,map_mul,map_pow,map_prod]
  have q : Q = σ (jac W) * ∏ i, (sub (F i) W)^(b i) := by simp only [Q,sub,map_mul,map_pow,map_prod]
  have zf (i) : (σ (F i)).eval 0 = 1 := by rw [const,hF]
  have zg (i) : (sub (F i) W).eval 0 = 1 := subConst _ _ (hF i)
  have l : (∏ i, (σ (F i))^(a i)).eval 0 = 1 := by simp [eval_prod,zf]
  have s : (∏ i, (sub (F i) W)^(b i)).eval 0 = 1 := by simp [eval_prod,zg]
  have po : ((σ W)^(n+1)).eval 0 = 1 := by simp [o]
  have jo := jac_zero _ o
  have p0 : P.eval 0 = 1 := by rw [p,eval_mul,po,l,one_mul]
  have q0 : Q.eval 0 = 1 := by rw [q,eval_mul,jo,s,one_mul]
  change ∀ i ≤ k, P.coeff i = Q.coeff i
  intro i hi
  induction i using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,p0,q0]
    | succ j =>
      have d : X^(j+1) ∣ P-Q := by
        apply X_pow_dvd_iff.mpr
        intro t ht
        rw [coeff_sub,ih t ht (by omega),sub_self]
      have w := pass j hi
      rw [test] at w
      have eq := ellSub j P Q p0 q0 d
      rw [p,q,ellMul _ _ _ po l,ellMul _ _ _ jo s,ellPow _ _ o,
        ellProd j _ zf,ellProd j _ zg,w] at eq
      have nz : (j:R)+1 ≠ 0 := by
        intro z
        have t := congrArg (eval 0) z
        simp only [eval_add,eval_natCast,eval_one,eval_zero] at t
        linarith
      have e := (mul_eq_zero.mp eq.symm).resolve_right nz
      rw [←p,←q,coeff_sub,sub_eq_zero] at e
      exact e

lemma stable {ι : Type} [Fintype ι] (x : ℕ → ι → ℚ) :
    ∃ U : Set ℕ, U.Infinite ∧ ∀ V : Set ℕ, V ⊆ U → V.Infinite →
      Submodule.span ℚ (x '' U) = Submodule.span ℚ (x '' V) := by
  classical
  let d := fun U : Set ℕ => Module.finrank ℚ (Submodule.span ℚ (x '' U))
  have ex : ∃ m, ∃ U : Set ℕ, U.Infinite ∧ d U = m := ⟨_,Set.univ,Set.infinite_univ,rfl⟩
  obtain ⟨U,u,du⟩ := Nat.find_spec ex
  refine ⟨U,u,?_⟩
  intro V vu v
  have h : Submodule.span ℚ (x '' V) ≤ Submodule.span ℚ (x '' U) := Submodule.span_mono (Set.image_mono (f := x) vu)
  exact (Submodule.eq_of_le_of_finrank_eq h
    (le_antisymm (Submodule.finrank_mono h) (by change d U ≤ d V; rw [du]; exact Nat.find_min' ex ⟨V,v,rfl⟩))).symm

lemma shared (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (n : ℕ → ℕ) (a b : ℕ → Fin r → ℕ)
    (cover : ∀ k i : ℕ, k ≤ i → k < n i ∧ (∀ l, a i l ≤ n i) ∧ (∀ l, b i l ≤ n i) ∧
      ∃ W ∈ valid F k, agree F (n i) k (a i) (b i) W) :
    ∃ U : Set ℕ, U.Infinite ∧ ∀ k : ℕ, ∃ W ∈ valid F k, ∀ i ∈ U,
      agree F (n i) k (a i) (b i) W := by
  let x := fun i => coords (n i) (a i) (b i)
  obtain ⟨U,hU,stab⟩ := stable x
  refine ⟨U,hU,?_⟩
  intro k
  let fiber := fun W => {i | i ∈ U ∧ agree F (n i) k (a i) (b i) W}
  have ex : ∃ W ∈ valid F k, (fiber W).Infinite := by
    by_contra! bad
    have fin := (finite F hF k).biUnion (t := fiber) (fun W h => by simpa using bad W h)
    apply (hU.sdiff (Set.finite_Iio k))
    apply fin.subset
    intro i hi
    obtain ⟨_,_,_,W,v,w⟩ := cover k i (le_of_not_gt hi.2)
    exact Set.mem_iUnion₂.mpr ⟨W,v,hi.1,w⟩
  obtain ⟨W,hW,inf⟩ := ex
  have o : (σ W).eval 0 = 1 := by rw [←coeff_zero_eq_eval_zero,hW.2.1]
  have st := stab (fiber W) (fun _ h => h.1) inf
  refine ⟨W,hW,?_⟩
  intro i hi
  rw [criterion F hF W o]
  intro j hj
  have sub : Submodule.span ℚ (x '' fiber W) ≤ LinearMap.ker (checkRow F W j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact (criterion F hF W o _ _ _ _).mp hl.2 j hj
  rw [←st] at sub
  exact sub (Submodule.subset_span (Set.mem_image_of_mem _ hi))
lemma extrapolate (F : Fin r → S) (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (W : S) (o : (σ W).eval 0 = 1)
    {u v k : ℕ} {a b c d : Fin r → ℕ} (hu : agree F u k a b W)
    (hv : agree F v k c d W) (uv : u ≤ v) (ac : a ≤ c) (bd : b ≤ d) (m : ℕ) :
    agree F (u+m*(v-u)) k (fun i => a i + m*(c i-a i)) (fun i => b i + m*(d i-b i)) W := by
  rw [criterion F hF W o] at hu hv ⊢
  have e : coords (u+m*(v-u)) (fun i => a i + m*(c i-a i)) (fun i => b i + m*(d i-b i)) =
      coords u a b + (m:ℚ) • (coords v c d - coords u a b) := by
    funext i
    rcases i with (_|_|i|i) <;>
      simp [coords,vec,Nat.cast_sub uv,Nat.cast_sub (ac _),Nat.cast_sub (bd _)]
    <;> ring
  intro j hj
  rw [e,map_add,map_smul,map_sub,hu j hj,hv j hj,sub_zero,smul_zero,add_zero]
end
end BonsaiJet
theorem bonsai_transport_extract_ray {r : ℕ}
    (F : Fin r → Polynomial (Polynomial ℚ))
    (hF : ∀ i, (F i).map (Polynomial.evalRingHom (0:ℚ)) = 1)
    (n : ℕ → ℕ) (inc : StrictMono n) (a b : ℕ → Fin r → ℕ)
    (size : ∀ i, i < n i ∧ (∀ j, a i j ≤ n i) ∧ (∀ j, b i j ≤ n i)) :
    let ok := fun (k : ℕ) (W : Polynomial (Polynomial ℚ)) =>
      (Polynomial.Bivariate.swap W).natDegree ≤ k ∧
      (Polynomial.Bivariate.swap W).coeff 0 = 1 ∧
      (∀ j ≤ k, ((Polynomial.Bivariate.swap W).coeff j).natDegree ≤ j) ∧ W.eval 1 = 1
    let test := fun (k : ℕ) (W : Polynomial (Polynomial ℚ)) (N : ℕ) (c d : Fin r → ℕ) =>
      ∀ j ≤ k, (Polynomial.Bivariate.swap
          (W^(N+1) * ∏ l, (F l)^(c l))).coeff j =
        (Polynomial.Bivariate.swap
          ((W + Polynomial.X * Polynomial.derivative W) *
            ∏ l, ((F l).comp (Polynomial.X * W))^(d l))).coeff j
    (∀ i, ∀ k ≤ i, ∃ W, ok k W ∧ test k W (n i) (a i) (b i)) →
    ∃ u v : ℕ, u < v ∧ a u ≤ a v ∧ b u ≤ b v ∧ ∀ k : ℕ, ∃ W, ok k W ∧ ∀ m : ℕ,
      test k W (n u + m*(n v-n u)) (fun i => a u i + m*(a v i-a u i))
        (fun i => b u i + m*(b v i-b u i)) := by
  classical
  intro ok test pass
  have cover : ∀ k i : ℕ, k ≤ i → k < n i ∧ (∀ l, a i l ≤ n i) ∧ (∀ l, b i l ≤ n i) ∧
      ∃ W ∈ BonsaiJet.valid F k, BonsaiJet.agree F (n i) k (a i) (b i) W := by
    intro k i ki
    obtain ⟨W,⟨deg,o,bd,w1⟩,e⟩ := pass i k ki
    obtain ⟨l,x,y⟩ := size i
    exact ⟨ki.trans_lt l,x,y,W,⟨deg,o,bd,w1,n i,ki.trans_lt l,a i,b i,x,y,e⟩,e⟩
  obtain ⟨U,hu,common⟩ := BonsaiJet.shared F hF n a b cover
  let g := Nat.nth (fun i => i ∈ U)
  have hg : StrictMono g := Nat.nth_strictMono hu
  have mem : ∀ i, g i ∈ U := Nat.nth_mem_of_infinite hu
  obtain ⟨l,t,lt,h⟩ := wellQuasiOrdered_le (fun i => (a (g i),b (g i)))
  refine ⟨g l,g t,hg lt,h.1,h.2,?_⟩
  intro k
  obtain ⟨W,⟨deg,o,bd,w1,_⟩,e⟩ := common k
  refine ⟨W,⟨deg,o,bd,w1⟩,?_⟩
  exact BonsaiJet.extrapolate F hF W (by rw [←Polynomial.coeff_zero_eq_eval_zero,o])
    (e _ (mem l)) (e _ (mem t)) (inc (hg lt)).le h.1 h.2
namespace BonsaiJet
open Finset Polynomial
noncomputable section
local notation "R" => Polynomial ℚ
local notation "S" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
def triangle (p : S) (k : ℕ) := ∀ i ≤ k, ((σ p).coeff i).natDegree ≤ i
variable {p q W V A B : S} {k n : ℕ}
lemma triangle.one (k : ℕ) : triangle 1 k := by
  intro j _
  rw [map_one,coeff_one]
  split <;> simp

lemma triangle.mul (hp : triangle p k) (hq : triangle q k) : triangle (p*q) k := by
  intro j hj
  rw [map_mul,coeff_mul]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨a,b⟩ h
  have e : a+b=j := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  exact natDegree_mul_le.trans ((Nat.add_le_add (hp a (by omega)) (hq b (by omega))).trans e.le)

lemma triangle.sub (hp : triangle p k) (hq : triangle q k) : triangle (p-q) k := by
  intro i hi
  rw [map_sub,coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i hi) (hq i hi))

lemma triangle.pow (hp : triangle p k) (n : ℕ) : triangle (p^n) k := by
  induction n with
  | zero => rw [pow_zero]; exact triangle.one k
  | succ n ih => rw [pow_succ]; exact ih.mul hp

lemma triangle.comp (hp : triangle p k) (hw : triangle W k) :
    triangle (p.comp (X*W)) k := by
  have e : p.comp (X*W) = ∑ i ∈ range (p.natDegree+1),
      monomial i (p.coeff i) * W^i := by
    conv => lhs; rw [p.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,←mul_assoc,C_mul_X_pow_eq_monomial]
  rw [e]
  intro j hj
  rw [map_sum,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i _
  have t : triangle (monomial i (p.coeff i)) k := by
    intro l hl
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map]
    by_cases hi : i ≤ l
    · exact (natDegree_C_mul_le _ _).trans (by simpa using hi)
    have z := coeff_eq_zero_of_natDegree_lt ((hp l hl).trans_lt (not_le.mp hi))
    rw [transpose] at z
    simp [z]
  exact (t.mul (hw.pow i)) j hj

def res (A B W : S) (n : ℕ) := W^n*A - B.comp (X*W)
def dens (A : S) (n : ℕ) := (n:S)*A - X*derivative A
def err (A B W : S) (n : ℕ) :=
  W^(n+1) * dens A n - jac W * (dens B n).comp (X*W)

lemma chain (A B W : S) (n : ℕ) :
    err A B W n = W * dens (res A B W n) n + (n:S) * X * derivative W * res A B W n := by
  unfold err dens res jac
  cases n with
  | zero =>
    simp only [pow_zero,pow_one,derivative_mul,map_sub,derivative_comp,derivative_X,
      derivative_one,sub_comp,mul_comp,X_comp,Nat.cast_zero,zero_comp]
    ring
  | succ n =>
    rw [map_sub,derivative_mul,derivative_pow_succ,derivative_comp,derivative_mul,derivative_X,
      sub_comp,mul_comp,natCast_comp,mul_comp,X_comp,map_add,map_one,C_eq_natCast,Nat.cast_succ]
    ring

lemma dens_coeff (p : S) (n j i : ℕ) :
    ((σ (dens p n)).coeff j).coeff i = ((n:ℚ)-i) * ((σ p).coeff j).coeff i := by
  have e : dens p n = (n:S)*p+p-jac p := by unfold dens jac; ring
  rw [e,map_sub,map_add,map_mul,map_natCast,coeff_sub,coeff_add,coeff_natCast_mul,
    coeff_sub,coeff_add,coeff_natCast_mul,jac_row]
  ring

lemma dens_dvd (h : X^k ∣ σ p) (n : ℕ) : X^k ∣ σ (dens p n) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [dens_coeff,X_pow_dvd_iff.mp h j hj,coeff_zero,mul_zero]

lemma first_err (o : (σ W).eval 0 = 1) (h : X^k ∣ σ (res A B W n)) :
    (σ (err A B W n)).coeff k = (σ (dens (res A B W n) n)).coeff k := by
  have u : X ∣ σ W - 1 := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,o,eval_one,sub_self]
  have v : X ∣ σ ((n:S)*X*derivative W) := by
    rw [show (n:S)*X*derivative W = (n:S)*(jac W-W) by unfold jac; ring,
        map_mul,map_sub,X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_sub,jac_zero _ o,o,
        sub_self,mul_zero]
  have z := dvd_add (mul_dvd_mul (dens_dvd h n) u) (mul_dvd_mul h v)
  rw [←pow_succ, mul_comm _ (σ W-1),mul_comm (σ (res A B W n))] at z
  rw [chain,map_add,map_mul,map_mul]
  rw [←sub_eq_zero,←coeff_sub]
  apply X_pow_dvd_iff.mp _ k (Nat.lt_succ_self _)
  convert z using 1
  ring

lemma equiv_err (o : (σ W).eval 0 = 1) (hn : k < n) (d : triangle (res A B W n) k) :
    (X^(k+1) ∣ σ (err A B W n)) ↔ (X^(k+1) ∣ σ (res A B W n)) := by
  constructor
  · intro h
    apply X_pow_dvd_iff.mpr
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have u : X^j ∣ σ (res A B W n) :=
        X_pow_dvd_iff.mpr (fun l hl => ih l hl (by omega))
      have w := X_pow_dvd_iff.mp h j hj
      rw [first_err o u] at w
      apply Polynomial.ext
      intro i
      rw [coeff_zero]
      by_cases ij : i ≤ j
      · have e := dens_coeff (res A B W n) n j i
        rw [w,coeff_zero] at e
        exact (mul_eq_zero.mp e.symm).resolve_left
          (sub_ne_zero.mpr (by exact_mod_cast (show n ≠ i by omega)))
      exact coeff_eq_zero_of_natDegree_lt ((d j (by omega)).trans_lt (not_le.mp ij))
  intro h
  rw [chain,map_add,map_mul,map_mul]
  exact dvd_add ((dens_dvd h n).mul_left _) (h.mul_left _)
lemma difference (p q : S) (n k : ℕ) (po : p.eval 0 = 1) (qo : q.eval 0 = 1)
    (d : X^k ∣ p-q) : X^(k+1) ∣ p^n-q^n - (n:S)*(p-q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : X ∣ q^n-1+(n:S)*(p-1) := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp [po,qo]
    have h := dvd_add (ih.mul_left p) (mul_dvd_mul d e)
    convert h using 1
    rw [Nat.cast_succ]; ring

lemma lift (hn : 0 < n) (a : A.map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹))
    (b : B.map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹)) (o : (σ W).eval 0 = 1)
    (u : (σ V).eval 0 = 1) (h : X^(k+1) ∣ σ W - σ V) :
    X^(k+2) ∣ σ (res A B W n) - σ (res A B V n) - (σ W - σ V) := by
  have one : X ∣ (n:S)*σ A-1 := by
    have nz : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,const,a,eval_natCast,eval_one,
      ←C_eq_natCast,←map_mul,mul_inv_cancel₀ nz,map_one,sub_self]
  have eq : (B+1-C (C ((n:ℚ)⁻¹))).map (evalRingHom (0:ℚ)) = 1 := by
    rw [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_one,b,map_C]
    simp
  have z := delta _ W V k eq h
  simp only [sub_comp,add_comp,one_comp,C_comp,map_sub,map_add] at z
  rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at z
  have v := dvd_sub (dvd_add ((difference _ _ n _ o u h).mul_right (σ A))
    (mul_dvd_mul h one)) z
  simp only [res,map_sub,map_mul,map_pow]
  convert v using 1
  ring

lemma build (hn : k < n) (a : A.map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹))
    (b : B.map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹)) (da : triangle A k) (db : triangle B k)
    (m : ∀ j ≤ k, (A.eval 1).coeff j = (B.eval 1).coeff j) :
    ∃ W : S, (σ W).natDegree ≤ k ∧ (σ W).coeff 0 = 1 ∧ triangle W k ∧ W.eval 1 = 1 ∧
      X^(k+1) ∣ σ (res A B W n) := by
  induction k with
  | zero =>
    refine ⟨1,by simp,by simp,triangle.one _,eval_one,?_⟩
    rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,const,res,one_pow,one_mul,mul_one,comp_X,
      Polynomial.map_sub,a,b,sub_self]
  | succ k ih =>
    obtain ⟨V,deg,o,t,v1,rv⟩ := ih (by omega) (fun i hi => da i (by omega))
      (fun i hi => db i (by omega)) (fun i hi => m i (by omega))
    have vt : triangle V (k+1) := by
      intro i hi
      by_cases l : i ≤ k
      · exact t i l
      rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt (not_le.mp l)),natDegree_zero]
      exact Nat.zero_le _
    let r := (σ (res A B V n)).coeff (k+1)
    have rdeg : r.natDegree ≤ k+1 := (((vt.pow n).mul da).sub (db.comp vt)) _ le_rfl
    have rz : r.eval 1 = 0 := by
      unfold r
      rw [ev,res,eval_sub,eval_mul,eval_pow,v1,one_pow,one_mul,
        eval_comp,eval_mul,eval_X,v1,one_mul,coeff_sub,m _ le_rfl,sub_self]
    let W := V-σ (Polynomial.monomial (k+1) r)
    have eq : σ W = σ V - Polynomial.monomial (k+1) r := by unfold W; rw [map_sub,Bivariate.swap_swap_apply]
    have wo : (σ W).coeff 0 = 1 := by rw [eq,coeff_sub,o,coeff_monomial,if_neg (by omega),sub_zero]
    have wt : triangle W (k+1) := by
      intro i hi
      rw [eq,coeff_sub]
      refine (natDegree_sub_le _ _).trans (max_le (vt i hi) ?_)
      rw [coeff_monomial]
      split
      · subst i; exact rdeg
      simp
    refine ⟨W,?_,wo,wt,?_,?_⟩
    · rw [eq]
      exact (natDegree_sub_le _ _).trans (max_le (by omega) (natDegree_monomial_le _))
    · apply Polynomial.ext
      intro i
      rw [←ev,eq,coeff_sub,eval_sub,ev,v1,coeff_monomial]
      split <;> simp [rz]
    have sub : σ W - σ V = -Polynomial.monomial (k+1) r := by rw [eq]; abel
    have dv : X^(k+1) ∣ σ W - σ V := by
      rw [sub,←C_mul_X_pow_eq_monomial]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have l := lift (by omega) a b (by rw [←coeff_zero_eq_eval_zero,wo])
      (by rw [←coeff_zero_eq_eval_zero,o]) dv
    rw [sub,sub_neg_eq_add] at l
    have y : X^(k+2) ∣ σ (res A B V n) - Polynomial.monomial (k+1) r := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [coeff_sub,coeff_monomial]
      split
      · subst i; exact sub_self _
      rw [X_pow_dvd_iff.mp rv i (by omega),sub_zero]
    convert dvd_add l y using 1
    abel

lemma criterion_primitive (hn : k < n) (a : A.map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹))
    (b : B.map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹)) (da : triangle A k) (db : triangle B k) :
    (∀ j ≤ k, (A.eval 1).coeff j = (B.eval 1).coeff j) ↔
      ∃ W : S, (σ W).natDegree ≤ k ∧ (σ W).coeff 0 = 1 ∧ triangle W k ∧ W.eval 1 = 1 ∧
        ∀ j ≤ k, (σ (W^(n+1)*dens A n)).coeff j =
        (σ (jac W * (dens B n).comp (X*W))).coeff j := by
  have e (W : S) (o : (σ W).coeff 0 = 1) (d : triangle W k) :
      (∀ j ≤ k, (σ (W^(n+1)*dens A n)).coeff j =
        (σ (jac W * (dens B n).comp (X*W))).coeff j) ↔ X^(k+1) ∣ σ (res A B W n) := by
    rw [←equiv_err (by rw [←coeff_zero_eq_eval_zero,o]) hn
      (((d.pow n).mul da).sub (db.comp d)),err,map_sub,X_pow_dvd_iff]
    simp only [Nat.lt_succ_iff,coeff_sub,sub_eq_zero]
  constructor
  · intro h
    obtain ⟨W,g,o,d,w,r⟩ := build hn a b da db h
    exact ⟨W,g,o,d,w,(e W o d).mpr r⟩
  rintro ⟨W,g,o,d,w,r⟩ j hj
  have s := X_pow_dvd_iff.mp ((e W o d).mp r) j (by omega)
  have t := congrArg (eval 1) s
  rw [ev,eval_zero,res,eval_sub,eval_mul,eval_pow,w,one_pow,one_mul,
    eval_comp,eval_mul,eval_X,w,one_mul,coeff_sub,sub_eq_zero] at t
  exact t
end
end BonsaiJet
namespace BonsaiJet
open Finset Polynomial
noncomputable section
local notation "R" => Polynomial ℚ
local notation "S" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
def anti (n : ℕ) (p : S) : S :=
  ∑ i ∈ range n, monomial i (p.coeff i * C (((n:ℚ) - i)⁻¹))
variable {n k r : ℕ} {p : S}

lemma anti_eval (n : ℕ) (p : S) : (anti n p).eval 1 = bonsai_omission_integral n p := by
  simp [anti,eval_finsetSum,eval_monomial,bonsai_omission_integral]

lemma anti_coeff (h : p.natDegree < n) (j i : ℕ) :
    ((σ (anti n p)).coeff j).coeff i = ((σ p).coeff j).coeff i * ((n:ℚ)-i)⁻¹ := by
  rw [transpose,transpose,anti,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_monomial,if_pos rfl,coeff_mul_C]
  · intro b _ e; rw [coeff_monomial,if_neg e]
  intro e
  have t := not_lt.mp (mt mem_range.mpr e)
  rw [coeff_eq_zero_of_natDegree_lt (h.trans_le t),zero_mul,map_zero,coeff_zero]

lemma anti_info (h : p.natDegree < n) (z : p.map (evalRingHom (0:ℚ)) = 1) (t : triangle p k) :
    (anti n p).map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹) ∧
    triangle (anti n p) k ∧ dens (anti n p) n = p := by
  refine ⟨?_,?_,?_⟩
  · rw [←const,←coeff_zero_eq_eval_zero]
    apply Polynomial.ext
    intro i
    rw [anti_coeff h,coeff_zero_eq_eval_zero,const,z,coeff_one,coeff_C]
    split
    · subst i; simp
    exact zero_mul _
  · intro j hj
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [anti_coeff h,coeff_eq_zero_of_natDegree_lt ((t j hj).trans_lt hi),zero_mul]
  apply (σ).injective
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  rw [dens_coeff,anti_coeff h]
  by_cases u : i < n
  · have ne : (n:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast u.ne')
    field_simp
  rw [transpose,coeff_eq_zero_of_natDegree_lt (h.trans_le (not_lt.mp u)),coeff_zero,
    zero_mul,mul_zero]

def block (F : Fin r → S) (a : Fin r → ℕ) := ∏ i, (F i)^(a i)
def weight (d a : Fin r → ℕ) := ∑ i, a i*d i

lemma info (F : Fin r → S) (d : Fin r → ℕ)
    (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i) (tr : ∀ i, triangle (F i) k)
    (a : Fin r → ℕ) (w : weight d a < n) :
    (anti n (block F a)).map (evalRingHom (0:ℚ)) = C ((n:ℚ)⁻¹) ∧
    triangle (anti n (block F a)) k ∧ dens (anti n (block F a)) n = block F a := by
  apply anti_info
  · refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)) w
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (de _))
  · simp [block,Polynomial.map_prod,Polynomial.map_pow,hF]
  unfold block
  suffices ∀ s : Finset (Fin r), triangle (∏ i ∈ s, (F i)^(a i)) k from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact triangle.one _
  | @insert i s hi ih => rw [prod_insert hi]; exact ((tr i).pow _).mul ih

lemma read (F : Fin r → S) (d : Fin r → ℕ)
    (hF : ∀ i, (F i).map (evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i) (tr : ∀ i, triangle (F i) k)
    (a b : Fin r → ℕ) (u : weight d a < n) (v : weight d b < n) (hk : k < n) :
    (∀ j ≤ k, (bonsai_omission_integral n (block F a)).coeff j =
      (bonsai_omission_integral n (block F b)).coeff j) ↔
    ∃ W : S, ((σ W).natDegree ≤ k ∧ (σ W).coeff 0 = 1 ∧ triangle W k ∧ W.eval 1 = 1) ∧
      agree F n k a b W := by
  obtain ⟨o,t,e⟩ := info F d hF de tr a u
  obtain ⟨p,q,f⟩ := info F d hF de tr b v
  have z := criterion_primitive hk o p t q
  simp only [anti_eval,e,f] at z
  simp only [block,Polynomial.prod_comp,pow_comp] at z
  simpa only [block,agree,and_assoc] using z

lemma vector_limit (d a : Fin r → ℕ) (h : ∀ i, 0 < d i) (w : weight d a < n) (i : Fin r) :
    a i ≤ n := by
  have v : a i*d i ≤ weight d a :=
    single_le_sum (f := fun j => a j*d j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (Nat.le_mul_of_pos_right _ (h i)).trans (v.trans w.le)

lemma weight_line (d a b : Fin r → ℕ) (h : a ≤ b) (m : ℕ) :
    weight d (fun i => a i + m*(b i-a i)) = weight d a + m*(weight d b - weight d a) := by
  simp only [weight,add_mul,sum_add_distrib]
  have e : (∑ i, b i*d i) - ∑ i, a i*d i = ∑ i, (b i-a i)*d i := by
    simp_rw [Nat.sub_mul]
    exact (sum_tsub_distrib _ (fun i _ => Nat.mul_le_mul_right _ (h i))).symm
  rw [e,mul_sum]
  simp_rw [mul_assoc]
end
end BonsaiJet

theorem bonsai_omission_integral_ray {r : ℕ} (F : Fin r → Polynomial (Polynomial ℚ))
    (d : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (hF : ∀ i, (F i).map (Polynomial.evalRingHom (0:ℚ)) = 1)
    (de : ∀ i, (F i).natDegree ≤ d i)
    (tr : ∀ i j, ((Polynomial.Bivariate.swap (F i)).coeff j).natDegree ≤ j)
    (n : ℕ → ℕ) (inc : StrictMono n) (a b : ℕ → Fin r → ℕ)
    (size : ∀ i, i < n i ∧ (∑ l, a i l * d l) + 1 = n i ∧ (∑ l, b i l * d l) + 1 = n i)
    (matchesAt : ∀ i j, j ≤ i →
        (bonsai_omission_integral (n i) (∏ l, (F l)^(a i l))).coeff j =
        (bonsai_omission_integral (n i) (∏ l, (F l)^(b i l))).coeff j) :
    ∃ u v : ℕ, u < v ∧ a u ≤ a v ∧ b u ≤ b v ∧ ∀ m : ℕ,
      let N := n u + m*(n v-n u)
      ∀ j < N, (bonsai_omission_integral N
        (∏ l, (F l)^(a u l + m*(a v l-a u l)))).coeff j =
        (bonsai_omission_integral N (∏ l, (F l)^(b u l + m*(b v l-b u l)))).coeff j := by
  have sa (i) : BonsaiJet.weight d (a i) + 1 = n i := (size i).2.1
  have sb (i) : BonsaiJet.weight d (b i) + 1 = n i := (size i).2.2
  have h := bonsai_transport_extract_ray F hF n inc a b (fun i => ⟨(size i).1,
    BonsaiJet.vector_limit d _ hd (sa i).le, BonsaiJet.vector_limit d _ hd (sb i).le⟩)
  obtain ⟨u,v,uv,ha,hb,z⟩ := h (fun i k ki => (BonsaiJet.read F d hF de (fun l j _ => tr l j)
    (a i) (b i) (sa i).le (sb i).le (ki.trans_lt (size i).1)).mp
    (fun j hj => matchesAt i j (hj.trans ki)))
  refine ⟨u,v,uv,ha,hb,?_⟩
  intro m N j hj
  obtain ⟨W,ok,all⟩ := z j
  apply (BonsaiJet.read F d hF de (fun l i _ => tr l i) (fun l => a u l + m*(a v l-a u l))
    (fun l => b u l + m*(b v l-b u l)) _ _ hj).mpr ⟨W,ok,all m⟩ j le_rfl
  · rw [BonsaiJet.weight_line _ _ _ ha]
    unfold N; rw [←sa u,←sa v,Nat.add_sub_add_right]; omega
  · rw [BonsaiJet.weight_line _ _ _ hb]
    unfold N; rw [←sb u,←sb v,Nat.add_sub_add_right]; omega
