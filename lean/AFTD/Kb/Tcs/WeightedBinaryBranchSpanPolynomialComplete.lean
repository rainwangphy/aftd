import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# weighted_binary_branch_span_polynomial_complete

Topic: graphs   Node: c7f729cdab4b

Provenance: formalization of a published result. Source: Formalization of the binary positive-integer-length case of rooted span polynomial reconstruction in arXiv:2612.02091v1, Section 2.3, via arXiv:2302.08394v3, Theorem 9 and Proposition 11. Intended for the rooted exterior of an identifiable cherry.

For any a,b of the concrete inductive type WeightedBinaryBranch.Branch with constructors tip n and fork n left right, if a.code equals b.code then a.Same b. Here n encodes positive incoming length L=n+1. Branch.code is the recursive polynomial in the ring (ℚ[Z])[Y], equal to 1+Z^L(Y−1) at a tip and 1+Z^L(left.code*right.code−1) at a fork. Branch.Same is the inductive relation matching the lengths and matching the children directly or after swapping them.
-/

open Polynomial

namespace WeightedBinaryBranch

abbrev BP := (ℚ[X])[X]

private noncomputable def specialize : ℚ[X] →+* ℚ := evalRingHom 1

private theorem factor_root {F A B : BP} {n : ℕ} (hn : F.natDegree=n)
    (hmap : F.map specialize=X^n) (hone : F.eval 1=1) (heq : F=A*B)
    (hA : ¬ IsUnit A) : (A.eval 0).eval 1=0 := by
  have hprod : A.map specialize * B.map specialize = X^n := by rw [← Polynomial.map_mul,← heq,hmap]
  have hne : A.map specialize * B.map specialize ≠ 0 := hprod ▸ pow_ne_zero _ X_ne_zero
  have hna := left_ne_zero_of_mul hne
  have hnb := right_ne_zero_of_mul hne
  have ha : A ≠ 0 := fun h => hna (by simp [h])
  have hb : B ≠ 0 := fun h => hnb (by simp [h])
  have hdeg := congrArg Polynomial.natDegree hprod
  rw [natDegree_mul hna hnb,natDegree_X_pow] at hdeg
  rw [heq,natDegree_mul ha hb] at hn
  have hda := natDegree_map_le (f := specialize) (p := A)
  have hdb := natDegree_map_le (f := specialize) (p := B)
  have hnz : 0 < (A.map specialize).natDegree := by
    by_contra h
    have h0 : A.natDegree=0 := by omega
    have he := eq_C_of_natDegree_eq_zero h0
    have hunit : IsUnit (A.eval 1) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨B.eval 1,?_⟩
      rwa [←eval_mul,←heq]
    rw [he,eval_C] at hunit
    exact hA (he ▸ hunit.map C)
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow (prime_X (R := ℚ)) n).mp
    (show A.map specialize ∣ X^n from ⟨B.map specialize,hprod.symm⟩)
  have hip : 0 < i := by
    by_contra h
    have : i=0 := by omega
    rw [this,pow_zero,associated_one_iff_isUnit] at hi
    exact (Nat.ne_of_gt hnz) (natDegree_eq_zero_of_isUnit hi)
  have hdvd : X ∣ A.map specialize := (dvd_pow_self X (by omega : i ≠ 0)).trans hi.symm.dvd
  obtain ⟨p,hp⟩ := hdvd
  have zero_ := congrArg (fun f : ℚ[X] => f.eval 0) hp
  have hroot : (A.map specialize).eval 0=0 := by simpa using zero_
  have h := eval_map_apply (f := specialize) (p := A) (0 : ℚ[X])
  rw [map_zero,hroot] at h
  exact h.symm

private theorem prime_of_simple_root (F : BP) (n : ℕ) (hn : 0<n)
    (hdeg : F.natDegree=n) (hmap : F.map specialize=X^n)
    (hone : F.eval 1=1) (hder : (F.eval 0).derivative.eval 1 ≠ 0) : Prime F := by
  apply Irreducible.prime
  constructor
  · intro h
    have h0 := natDegree_eq_zero_of_isUnit h
    omega
  · intro A B h
    by_contra hh
    push_neg at hh
    have h1 := factor_root hdeg hmap hone h hh.1
    have h2 := factor_root hdeg hmap hone (h.trans (mul_comm ..)) hh.2
    apply hder
    rw [h,eval_mul,derivative_mul,eval_add,eval_mul,eval_mul,h1,h2]
    ring

inductive Branch where
  | tip (shorter : ℕ)
  | fork (shorter : ℕ) (left right : Branch)
deriving Repr, DecidableEq

def Branch.length : Branch → ℕ
  | .tip n => n+1
  | .fork n _ _ => n+1

def Branch.leaves : Branch → ℕ
  | .tip _ => 1
  | .fork _ a b => a.leaves+b.leaves

theorem leaves_pos (a : Branch) : 0<a.leaves := by
  induction a with
  | tip _ => simp [Branch.leaves]
  | fork n a b ha hb => simp only [Branch.leaves]; omega

noncomputable def stem (n : ℕ) (P : BP) : BP :=
    1+C ((X : ℚ[X])^(n+1))*(P-1)

noncomputable def Branch.code : Branch → BP
  | .tip n => stem n X
  | .fork n a b => stem n (a.code*b.code)

private theorem stem_deg_le (n : ℕ) (P : BP) : (stem n P).natDegree ≤ P.natDegree := by
  unfold stem
  apply (natDegree_add_le ..).trans
  apply max_le
  · simp
  · apply (natDegree_mul_le ..).trans
    rw [natDegree_C,zero_add]
    exact (natDegree_sub_le ..).trans (by simp)

private theorem map_code (a : Branch) : a.code.map specialize = X^a.leaves := by
  induction a with
  | tip n => simp [Branch.code,stem,Branch.leaves,specialize]
  | fork n a b ha hb =>
    simp only [Branch.code,stem,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      map_one,map_C,Polynomial.map_one,ha,hb,Branch.leaves,pow_add]
    simp [specialize]

theorem degree_code (a : Branch) : a.code.natDegree=a.leaves := by
  apply le_antisymm
  · induction a with
    | tip n => exact (stem_deg_le n X).trans (by simp [Branch.leaves])
    | fork n a b ha hb =>
      exact (stem_deg_le n _).trans ((natDegree_mul_le ..).trans (Nat.add_le_add ha hb))
  · have h := natDegree_map_le (f := specialize) (p := a.code)
    rwa [map_code,natDegree_X_pow] at h

theorem code_at_one (a : Branch) : a.code.eval 1=1 := by
  induction a with
  | tip n => simp [Branch.code,stem]
  | fork n a b ha hb => simp [Branch.code,stem,ha,hb]

theorem zero_at_one (a : Branch) : (a.code.eval 0).eval 1=0 := by
  have h := eval_map_apply (f := specialize) (p := a.code) (0 : ℚ[X])
  rw [map_zero,map_code,eval_pow,eval_X,zero_pow (leaves_pos a).ne'] at h
  exact h.symm

private theorem stem_derivative (n : ℕ) (P : BP) (hz : (P.eval 0).eval 1=0)
    (hd : (P.eval 0).derivative.eval 1=0) :
    ((stem n P).eval 0).derivative.eval 1=-(↑(n+1 : ℕ) : ℚ) := by
  simp [stem,derivative_add,derivative_sub,derivative_mul,derivative_pow,
    eval_add,eval_sub,eval_mul,hz,hd]

theorem code_derivative (a : Branch) :
    (a.code.eval 0).derivative.eval 1=-(↑a.length : ℚ) := by
  cases a with
  | tip n => exact stem_derivative _ X (by simp) (by simp)
  | fork n a b =>
    apply stem_derivative
    · simp [zero_at_one]
    · simp [derivative_mul,zero_at_one]

theorem code_prime (a : Branch) : Prime a.code := by
  apply prime_of_simple_root _ a.leaves (leaves_pos a) (degree_code a) (map_code a) (code_at_one a)
  rw [code_derivative]
  cases a <;> simp only [Branch.length,neg_ne_zero] <;> positivity

theorem equal_of_dvd (a b : Branch) (h : a.code ∣ b.code) : a.code=b.code := by
  obtain ⟨u,hu⟩ := ((code_prime a).irreducible.dvd_irreducible_iff_associated (code_prime b).irreducible).mp h
  have h0 := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have he := congrArg (fun F : BP => F.eval 1) hu
  simp only [eval_mul,code_at_one,one_mul] at he
  rw [h0,eval_C] at he
  have hu1 : (u : BP) = 1 := h0.trans (by rw [he,C_1])
  rwa [hu1,mul_one] at hu

inductive Branch.Same : Branch → Branch → Prop
  | tip (n : ℕ) : Same (.tip n) (.tip n)
  | fork (n : ℕ) {a b c d : Branch} : Same a c → Same b d → Same (.fork n a b) (.fork n c d)
  | swap (n : ℕ) {a b c d : Branch} : Same a d → Same b c → Same (.fork n a b) (.fork n c d)

end WeightedBinaryBranch

open Polynomial WeightedBinaryBranch in
theorem weighted_binary_branch_span_polynomial_complete (a b : Branch) (h : a.code=b.code) :
    a.Same b := by
  have lengths {t u : Branch} (he : t.code=u.code) : t.length=u.length := by
    have hh := congrArg (fun F : BP => (F.eval 0).derivative.eval 1) he
    simp only [code_derivative,neg_inj] at hh
    exact_mod_cast hh
  have counts {t u : Branch} (he : t.code=u.code) : t.leaves=u.leaves := by
    simpa only [←degree_code] using congrArg Polynomial.natDegree he
  induction a generalizing b with
  | tip n =>
    cases b with
    | tip k =>
      have hh := lengths h; simp only [Branch.length,Nat.add_left_inj] at hh
      subst k; exact Branch.Same.tip _
    | fork k c d =>
      have hh := counts h; simp only [Branch.leaves] at hh
      have hc := leaves_pos c; have hd := leaves_pos d; omega
  | fork n l r ha hb =>
    cases b with
    | tip k =>
      have hh := counts h; simp only [Branch.leaves] at hh
      have h1 := leaves_pos l; have h2 := leaves_pos r; omega
    | fork m c d =>
      have hh := lengths h; simp only [Branch.length,Nat.add_left_inj] at hh
      subst m
      simp only [Branch.code,stem,add_right_inj] at h
      have hn : (C ((X : ℚ[X])^(n+1)) : BP) ≠ 0 := by simp
      have hp : l.code*r.code=c.code*d.code := sub_left_inj.mp (mul_left_cancel₀ hn h)
      have hdvd : l.code ∣ c.code*d.code := hp ▸ dvd_mul_right _ _
      rcases (code_prime l).dvd_mul.mp hdvd with h1|h2
      · have e := equal_of_dvd _ _ h1
        have f : r.code=d.code := mul_left_cancel₀ (code_prime c).ne_zero (by simpa only [e] using hp)
        exact Branch.Same.fork n (ha _ e) (hb _ f)
      · have e := equal_of_dvd _ _ h2
        rw [mul_comm c.code d.code] at hp
        have f : r.code=c.code := mul_left_cancel₀ (code_prime d).ne_zero (by simpa only [e] using hp)
        exact Branch.Same.swap n (ha _ e) (hb _ f)
