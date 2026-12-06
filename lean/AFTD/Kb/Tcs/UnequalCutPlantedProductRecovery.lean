import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unequal_cut_planted_product_recovery

Topic: graphs   Node: ca687e2e515f

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

Over a characteristic-zero integral domain, two pairs of nonempty planted polynomials vanishing at activity one have equal products and proportional large-side factors if they have the same unequal degree pair, matching product above the larger degree, and equal products of derivatives.
-/

open Polynomial in
theorem unequal_cut_planted_product_recovery {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (A B C D : K[X])
    (q p : ℕ) (hq : 0<q) (hp : q<p)
    (a : A.natDegree=p) (b : B.natDegree=q) (c : C.natDegree=p) (d : D.natDegree=q)
    (za : A.eval 1=0) (zb : B.eval 1=0) (zc : C.eval 1=0) (zd : D.eval 1=0)
    (lo : (A*B-C*D).natDegree≤p) (dd : A.derivative*B.derivative=C.derivative*D.derivative) :
    A*B=C*D ∧ Polynomial.C C.leadingCoeff*A=Polynomial.C A.leadingCoeff*C := by
  let α:=A.leadingCoeff
  let γ:=C.leadingCoeff
  have anz : A≠0 := fun h => by simp [h] at a; omega
  have bnz : B≠0 := fun h => by simp [h] at b; omega
  have cnz : C≠0 := fun h => by simp [h] at c; omega
  have nzγ : γ≠0 := leadingCoeff_ne_zero.mpr cnz
  have tops : α*B.leadingCoeff=γ*D.leadingCoeff := by
    have h := coeff_eq_zero_of_natDegree_lt (p:=A*B-C*D) (n:=p+q) (by omega)
    simp only [coeff_sub,sub_eq_zero] at h
    have h₁ := coeff_mul_degree_add_degree A B
    have h₂ := coeff_mul_degree_add_degree C D
    rw [a,b] at h₁
    rw [c,d] at h₂
    exact h₁.symm.trans (h.trans h₂)
  let E:=Polynomial.C γ*A-Polynomial.C α*C
  let J:=Polynomial.C γ*D-Polynomial.C α*B
  have hj : J.natDegree<q := by
    suffices J.natDegree≤q-1 by omega
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [J,coeff_sub,coeff_C_mul]
    by_cases e : i=q
    · subst i
      have db : D.coeff q=D.leadingCoeff := d ▸ coeff_natDegree
      have bb : B.coeff q=B.leadingCoeff := b ▸ coeff_natDegree
      rw [db,bb,tops,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (p:=D) (by omega),coeff_eq_zero_of_natDegree_lt (p:=B) (by omega)]
      simp
  have heq : E.derivative*B.derivative=C.derivative*J.derivative := by
    simp only [E,J,derivative_sub,derivative_C_mul]
    linear_combination Polynomial.C γ * dd
  have delta : E*B-C*J=Polynomial.C γ*(A*B-C*D) := by dsimp [E,J]; ring
  have high : (E*B-C*J).natDegree≤p := by
    rw [delta,natDegree_C_mul nzγ]; exact lo
  have ze : E.eval 1=0 := by simp [E,za,zc]
  have zj : J.eval 1=0 := by simp [J,zb,zd]
  have positive (F : K[X]) (h₁ : F.eval 1=0) (h₂ : F≠0) : 0<F.natDegree := by
    by_contra! h
    have hh := eq_C_of_natDegree_eq_zero (p:=F) (Nat.eq_zero_of_le_zero h)
    rw [hh,eval_C] at h₁
    exact h₂ (by rw [hh,h₁,map_zero])
  have cb : C.derivative≠0 := derivative_ne_zero.mpr (by omega)
  have bb : B.derivative≠0 := derivative_ne_zero.mpr (by omega)
  by_cases j0 : J=0
  · have deb : E.derivative*B.derivative=0 := by simpa [j0] using heq
    have e0 : E=0 := by
      by_contra h
      exact (derivative_ne_zero.mpr (positive E ze h).ne') ((mul_eq_zero.mp deb).resolve_right bb)
    have hh : Polynomial.C γ*(A*B-C*D)=0 := by rw [←delta,e0,j0]; simp
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (Polynomial.C_ne_zero.mpr nzγ)),sub_eq_zero.mp e0⟩
  have jpos := positive J zj j0
  have jd : J.derivative≠0 := derivative_ne_zero.mpr jpos.ne'
  have ed : E.derivative≠0 := by
    intro h
    simp only [h,zero_mul] at heq
    exact mul_ne_zero cb jd heq.symm
  have epos : 0<E.natDegree := Nat.pos_of_ne_zero (derivative_ne_zero.mp ed)
  have de := congrArg natDegree heq
  rw [natDegree_mul ed bb,natDegree_mul cb jd] at de
  simp only [natDegree_derivative,b,c] at de
  have same : E.natDegree+B.natDegree=C.natDegree+J.natDegree := by omega
  let k:=C.natDegree+J.natDegree
  have lead : E.leadingCoeff*B.leadingCoeff=C.leadingCoeff*J.leadingCoeff := by
    have z := coeff_eq_zero_of_natDegree_lt (p:=E*B-C*J) (n:=k) (by dsimp [k]; omega)
    rw [coeff_sub,show k=E.natDegree+B.natDegree from same.symm,coeff_mul_degree_add_degree,
      same,coeff_mul_degree_add_degree,sub_eq_zero] at z
    exact z
  have ll := congrArg leadingCoeff heq
  simp only [leadingCoeff_mul,leadingCoeff_derivative,b,c] at ll
  have jne := mul_ne_zero (leadingCoeff_ne_zero.mpr cnz) (leadingCoeff_ne_zero.mpr j0)
  have eq : (E.natDegree : K)*(q:K)=(p:K)*(J.natDegree:K) := by
    apply mul_right_cancel₀ jne
    calc
      _ = (E.natDegree : K)*q*(E.leadingCoeff*B.leadingCoeff) := by rw [lead]
      _ = _ := by linear_combination ll
  have eqn : E.natDegree*q=p*J.natDegree := by exact_mod_cast eq
  have es : E.natDegree=(p-q)+J.natDegree := by omega
  have pq : p=(p-q)+q := by omega
  have contra : (p-q)*q=(p-q)*J.natDegree := by
    nlinarith only [eqn,es,pq]
  exact False.elim ((Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left hj (by omega : 0<p-q))) contra)
