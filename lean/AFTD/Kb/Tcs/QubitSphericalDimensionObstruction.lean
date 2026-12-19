import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# qubit_spherical_dimension_obstruction

Topic: quantum   Node: a906a27aff25

Provenance: original. Related work: OP-3544 and arXiv:2612.14414 equation (3). The arXiv:2002.05010 identity for the four-sphere in Section 3.2, (76)–(78), gives a flat family on four levels. Experiments 67164 and 67180 suggest asking for a sharp lower bound on the commutator energy of general such families.

For m Hermitian complex matrices A of size r suppose that for every column x the sum of the squared expectations xᴴ Aᵢ x equals c times the squared quantity xᴴx, where c is a positive real number. Suppose two standard basis vectors have distinct real expectation vectors. Then r+1 ≤ m and 2r ≤ m+3.
-/

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {m r : ℕ}

def D (A : Fam r m) (x : Fin r) (a : Fin m) := (A a x x).re
def anchor (A : Fam r m) (x : Fin r) := ∑ a, (D A x a:ℂ) • A a
lemma cv {A : Fam r m} (ha : ∀ i, (A i).IsHermitian) (i : Fin m) (j k : Fin r) :
    conj (A i k j) = A i j k := congrFun (congrFun (ha i).eq j) k
lemma de {A : Fam r m} (ha : ∀ i, (A i).IsHermitian) (x : Fin r) (a : Fin m) :
    (D A x a:ℂ) = A a x x := by
  have h := congrArg Complex.im (cv ha a x x)
  apply Complex.ext
  · rfl
  rw [conj_im] at h
  rw [ofReal_im]; linarith

lemma diagD {A : Fam r m} {c : ℝ} (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (x : Fin r) :
    ∑ a, D A x a ^2 = c := by
  have p := h (e x)
  apply Complex.ofReal_injective
  simpa [val,ofReal_sum,de ha] using p

lemma diffD {A : Fam r m} {c : ℝ} (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (x y : Fin r) :
    (∑ a, (D A x a - D A y a)^2) = 2*c-2*∑ a, D A x a*D A y a := by
  simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,diagD h ha]
  ring

lemma sameD {A : Fam r m} {c : ℝ} (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (x y : Fin r)
    (e : ∑ a, D A x a*D A y a = c) : D A x = D A y := by
  have t := diffD h ha x y
  rw [e,sub_self] at t
  funext a
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (D A x i-D A y i))).mp t a (mem_univ _)))

lemma adapt {A : Fam r m} {c : ℝ} (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (x : Fin r) :
    ∃ (U : Mat r) (y : Fin r), Uᴴ*U=1 ∧
      ∀ j k, j≠k → dot (move A U) y y j k = 0 := by
  let M := anchor A x
  have hm : M.IsHermitian := by
    change Mᴴ=M
    simp [M,anchor,conjTranspose_sum,fun i => (ha i).eq]
  let U : Mat r := hm.eigenvectorUnitary
  let d := hm.eigenvalues
  let T : Mat r := diagonal fun i => (d i:ℂ)
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hm.eigenvectorUnitary
  have uh := mul_eq_one_comm.mp hu
  have ev : M = U*T*Uᴴ := by
    simpa [U,T,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using hm.spectral_theorem
  have ut : Uᴴ*M*U=T := by
    rw [ev,Matrix.mul_assoc Uᴴ,Matrix.mul_assoc (U*T) Uᴴ U,hu,Matrix.mul_one,← Matrix.mul_assoc,hu,Matrix.one_mul]
  let Z := move A U
  have hz : flat Z c := moving h U hu
  have hh : ∀ i, (Z i).IsHermitian := by
    intro i
    change (Z i)ᴴ=Z i
    simp [Z,move,(ha i).eq,Matrix.mul_assoc]
  have ds (i j : Fin r) : ∑ a, (D A x a:ℂ) * Z a i j = T i j := by
    rw [← ut]
    simp [Z,M,anchor,move,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Matrix.mul_smul,
      Matrix.smul_mul]
  have ux (j : Fin r) : M x j = (c:ℂ)*kd x j := by
    have g := polar h x x x j
    have t : dot A x x x j = dot A x j x x := sum_congr rfl (fun _ _ => mul_comm _ _)
    change (∑ a, (D A x a:ℂ) • A a) x j = _
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,de ha]
    change dot A x x x j = _
    rw [← t,show kd x x=1 by simp [kd]] at g
    linear_combination g/2
  have nz : ∃ y, U x y ≠ 0 := by
    by_contra! w
    have p := congrArg (fun Q : Mat r => Q x x) uh
    simp [Matrix.mul_apply,w] at p
  obtain ⟨y,hy⟩ := nz
  have td : T y y = (c:ℂ) := by
    have p : M*U=U*T := by rw [ev,Matrix.mul_assoc,hu,Matrix.mul_one]
    have l : (M*U) x y = (c:ℂ)*U x y := by
      simp [Matrix.mul_apply,ux,kd,mul_ite,ite_mul]
    rw [p] at l
    apply mul_left_cancel₀ hy
    rw [mul_comm _ (c:ℂ)]
    simpa [T] using l
  have v : ∑ a, D A x a * D Z y a = c := by
    apply Complex.ofReal_injective
    simpa only [ofReal_sum,ofReal_mul,de hh] using (ds y y).trans td
  have dxy : D A x = D Z y := by
    have t : ∑ a, (D A x a - D Z y a)^2 = 0 := by
      simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,v,
        diagD h ha,diagD hz hh]
      ring
    funext a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (D A x i-D Z y i))).mp t a (mem_univ _)))
  refine ⟨U,y,hu,?_⟩
  intro j k hjk
  have p := ds j k
  rw [dxy] at p
  simp only [de hh,T, Matrix.diagonal_apply_ne _ hjk] at p
  exact p
end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {m r : ℕ} {A : Fam r m} {c : ℝ}

def weight (A : Fam r m) (i j : Fin r) := ∑ a, normSq (A a i j)
lemma dot_adj (ha : ∀ i, (A i).IsHermitian) (i j : Fin r) :
    dot A i j j i = (weight A i j:ℂ) := by
  simp only [dot,weight,ofReal_sum,normSq_eq_conj_mul_self,cv ha]
  exact sum_congr rfl fun _ _ => mul_comm _ _
lemma diag_dot (ha : ∀ i, (A i).IsHermitian) (i j : Fin r) :
    dot A i i j j = (↑(∑ a, D A i a * D A j a):ℂ) := by
  simp only [dot,ofReal_sum,ofReal_mul,de ha]
lemma off (h : flat A c) (ha : ∀ i, (A i).IsHermitian) {i j : Fin r} (d : i≠j) :
    weight A i j = c - ∑ a, D A i a * D A j a := by
  apply Complex.ofReal_injective
  have v := polar h i j j i
  rw [dot_adj ha,diag_dot ha] at v
  simp only [kd,if_neg d,if_neg (Ne.symm d),if_true] at v
  rw [ofReal_sub]
  linear_combination v
lemma off_zero (h : flat A c) (ha : ∀ i, (A i).IsHermitian) {i j : Fin r} (d : i≠j)
    (hh : D A i = D A j) (a : Fin m) : A a i j = 0 := by
  have g : weight A i j = 0 := by
    rw [off h ha d,hh]
    simp only [← pow_two,diagD h ha,sub_self]
  have y := (sum_eq_zero_iff_of_nonneg (fun k _ => normSq_nonneg (A k i j))).mp g a (mem_univ _)
  simpa using y

abbrev Class (A : Fam r m) (i : Fin r) := {j : Fin r // D A j = D A i}
abbrev Extra (A : Fam r m) (i : Fin r) := {j : Fin r // D A j ≠ D A i}
noncomputable instance instClass (A : Fam r m) (i : Fin r) : Fintype (Class A i) := by
  classical
  unfold Class
  infer_instance
noncomputable instance instExtra (A : Fam r m) (i : Fin r) : Fintype (Extra A i) := by
  classical
  unfold Extra
  infer_instance
lemma sum_st (x : Fin r) :
    Fintype.card (Class A x) + Fintype.card (Extra A x) = r := by
  classical
  unfold Class Extra
  simpa using Fintype.sum_subtype_add_sum_subtype (fun j => D A j = D A x) (fun _ => (1:ℕ))
lemma balance (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (p : 0< c) (x : Fin r) :
    Fintype.card (Class A x) ≤ Fintype.card (Extra A x) := by
  classical
  let f := fun j => ∑ a, D A x a * D A j a
  have mass : ∑ j, f j = 0 := by
    have t (i : Fin m) : ∑ j, D A j i = 0 := by
      simpa [D,Matrix.trace] using congrArg Complex.re (ht i)
    unfold f
    rw [sum_comm]
    simp [← mul_sum,t]
  have p1 (j : Class A x) : f j = c := by
    unfold f
    rw [j.property]
    simp only [← sq,diagD h ha]
  have p2 (j : Extra A x) : -c ≤ f j := by
    have g := sum_nonneg (s:=univ) (fun a _ => sq_nonneg (D A x a + D A j a))
    simp only [add_sq,mul_assoc,sum_add_distrib,← mul_sum,diagD h ha] at g
    unfold f
    linarith
  have eq : (∑ j : Class A x, f j) + (∑ j : Extra A x, f j) = 0 := by
    rw [← mass]
    exact Fintype.sum_subtype_add_sum_subtype (fun j => D A j = D A x) f
  have q := sum_le_sum (s:=univ) (fun j _ => p2 j)
  simp only [p1,sum_const,card_univ,nsmul_eq_mul] at eq q
  have rr : (Fintype.card (Class A x):ℝ) ≤ Fintype.card (Extra A x) := by
    apply le_of_mul_le_mul_right _ p
    linarith only [eq,q]
  exact_mod_cast rr

lemma positive (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (x : Fin r) (j : Class A x) (k : Extra A x) : weight A j k ≠ 0 := by
  have ne : (j:Fin r)≠k := by
    intro e
    exact k.property (by rw [← e,j.property])
  rw [off h ha ne]
  intro e
  exact k.property ((sameD h ha _ _ (sub_eq_zero.mp e).symm).symm.trans j.property)

lemma dEqual (ha : ∀ i, (A i).IsHermitian) (x : Fin r) (j : Class A x) (a : Fin m) :
    A a j j = A a x x := by
  rw [← de ha,← de ha,j.property]

lemma dOrth (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (x : Fin r) (hd : ∀ j k, j≠k → dot A x x j k = 0) (i : Class A x) (j : Extra A x) :
    dot A x x i j = 0 := hd i j (fun q => j.property (by rw [← q,i.property]))

lemma cross (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (x : Fin r) (hd : ∀ j k, j≠k → dot A x x j k = 0)
    (i k : Class A x) (j l : Extra A x) (hij : i≠k ∨ j≠l) : dot A i j l k = 0 := by
  have ij : (i:Fin r) ≠ j := fun q => j.property (by rw [← q,i.property])
  have lk : (l:Fin r) ≠ k := fun q => l.property (by rw [q,k.property])
  have p := polar h i j l k
  simp only [kd,if_neg ij,if_neg lk,zero_mul,zero_add] at p
  by_cases w : i=k
  · subst k
    have v : (l:Fin r) ≠ j := fun q => hij.resolve_left (by simp) (Subtype.ext q.symm)
    have t : dot A i i l j = 0 := by
      unfold dot
      simp only [dEqual ha x i]
      exact hd l j v
    rw [t,if_neg v,mul_zero,mul_zero,add_zero] at p
    exact p
  · have u : (i:Fin r) ≠ k := fun e => w (Subtype.ext e)
    have t : dot A i k l j = 0 := by
      simp [dot,off_zero h ha u (i.property.trans k.property.symm)]
    rw [t,if_neg u,zero_mul,mul_zero,add_zero] at p
    exact p

lemma two (h : flat A c) (x : Fin r) (j l : Extra A x) : dot A x j x l = 0 := by
  have v : x≠(j:Fin r) := fun q => j.property (congrArg (D A) q.symm)
  have u : x≠(l:Fin r) := fun q => l.property (congrArg (D A) q.symm)
  have p := polar h x j x l
  have e : dot A x l x j = dot A x j x l := sum_congr rfl fun _ _ => mul_comm _ _
  rw [e] at p
  simp only [kd,if_neg v,if_neg u,zero_mul,add_zero,mul_zero] at p
  linear_combination p/2
end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {m r : ℕ} {A : Fam r m} {c : ℝ}

lemma count {K : Type} [Fintype K] (V : K → Fin m → ℂ)
    (nonzero : ∀ k, ∑ i, V k i * conj (V k i) ≠ 0)
    (orth : ∀ k l, k≠l → ∑ i, V k i * conj (V l i) = 0) :
    Fintype.card K ≤ m := by
  classical
  have z : LinearIndependent ℂ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    have r := congrArg (fun x : Fin m → ℂ => ∑ i, x i * conj (V j i)) ha
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc,Pi.zero_apply,
      zero_mul,sum_const_zero] at r
    rw [sum_comm,sum_eq_single j] at r
    · rw [← mul_sum] at r
      exact (mul_eq_zero.mp r).resolve_right (nonzero j)
    · intro k _ h; rw [← mul_sum,orth k j h,mul_zero]
    · simp
  simpa using z.fintype_card_le_finrank

lemma pack {K : Type} [Fintype K] (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (p : 0< c) (x : Fin r) (hd : ∀ j k, j≠k → dot A x x j k = 0)
    (u v : K → Fin r)
    (hyp : ∀ k, D A (u k) ≠ D A (v k))
    (orth : ∀ k l, k≠l → dot A (u k) (v k) (v l) (u l) = 0) :
    Fintype.card K+1 ≤ m := by
  let g : Option K → Fin r := (Option.elim · x u)
  let t : Option K → Fin r := (Option.elim · x v)
  let V : Option K → Fin m → ℂ := fun k a => A a (g k) (t k)
  have ds (k l : Option K) :
      ∑ a, V k a*conj (V l a) = dot A (g k) (t k) (t l) (g l) := by
    simp only [V,cv ha,dot]
  rw [← Fintype.card_option]
  apply count V
  · intro k; rw [ds]
    cases k with
    | none =>
      change dot A x x x x ≠ 0
      rw [diag_dot ha]
      simp only [← sq,diagD h ha]
      exact_mod_cast p.ne'
    | some k =>
      change dot A (u k) (v k) (v k) (u k) ≠ 0
      have e : u k ≠ v k := fun e => hyp k (congrArg _ e)
      rw [dot_adj ha]
      have g : weight A (u k) (v k) ≠ 0 := by
        rw [off h ha e]
        exact fun l => hyp k (sameD h ha _ _ (sub_eq_zero.mp l).symm)
      exact_mod_cast g
  · intro k l e
    rw [ds]
    cases k with
    | none =>
      cases l with
      | none => exact False.elim (e rfl)
      | some l => exact hd _ _ (fun h => hyp l (congrArg _ h.symm))
    | some k =>
      cases l with
      | none =>
        change dot A (u k) (v k) x x = 0
        rw [show dot A (u k) (v k) x x = dot A x x (u k) (v k) from
          sum_congr rfl fun _ _ => mul_comm _ _]
        exact hd _ _ (fun q => hyp k (congrArg _ q))
      | some l => exact orth k l (fun q => e (congrArg _ q))

lemma dims (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (p : 0< c)
    (x : Fin r) (hd : ∀ j k, j≠k → dot A x x j k = 0) :
    Fintype.card (Class A x) * Fintype.card (Extra A x) + 1 ≤ m ∧
    2 * Fintype.card (Extra A x) + 1 ≤ m := by
  constructor
  · rw [← Fintype.card_prod]
    refine pack h ha p x hd (fun s => s.1) (fun s => s.2) ?_ ?_
    · exact fun s e => s.2.property (e.symm.trans s.1.property)
    · intro i j e
      exact cross h ha x hd _ _ _ _ (by
        by_contra! u
        exact e (Prod.ext u.1 u.2))
  · rw [two_mul,← Fintype.card_sum]
    let u : Extra A x ⊕ Extra A x → Fin r := Sum.elim (fun _ => x) Subtype.val
    let v : Extra A x ⊕ Extra A x → Fin r := Sum.elim Subtype.val (fun _ => x)
    refine pack h ha p x hd u v ?_ ?_
    · rintro (i|i)
      · exact Ne.symm i.property
      · exact i.property
    rintro (i|i) (j|j) e
    · exact cross h ha x hd ⟨x,rfl⟩ ⟨x,rfl⟩ i j (Or.inr (fun q => e (congrArg _ q)))
    · exact two h x i j
    · have z := congrArg (starRingEnd ℂ) (two h x i j)
      simpa only [u,v,Sum.elim_inr,Sum.elim_inl,dot,map_sum,map_mul,cv ha,map_zero] using z
    · have z := congrArg (starRingEnd ℂ) (cross h ha x hd ⟨x,rfl⟩ ⟨x,rfl⟩ i j
        (Or.inr (fun q => e (congrArg _ q))))
      simpa only [u,v,Sum.elim_inr,Sum.elim_inl,dot,map_sum,map_mul,cv ha,map_zero] using z

lemma numeric {s t m : ℕ} (e : s ≤ t) (a : s*t+1≤ m) (b : 2*t+1≤ m) :
    3*(s+t) ≤ 2*(m+1) := by
  by_cases h : s≤2
  · omega
  · have l : 3 ≤ s := by omega
    nlinarith [Nat.mul_le_mul_right t l]

lemma dimension (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (p : 0< c) : 3*r ≤ 2*(m+1) := by
  by_cases z : r=0
  · omega
  obtain ⟨U,x,hu,hd⟩ := adapt h ha ⟨0,Nat.pos_of_ne_zero z⟩
  have hz := moving h U hu
  have hh : ∀ i, (move A U i).IsHermitian := by
    intro i
    change (move A U i)ᴴ=move A U i
    simp [move,(ha i).eq,Matrix.mul_assoc]
  have tr (i : Fin m) : (move A U i).trace=0 := by
    rw [move,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hu,Matrix.one_mul,ht]
  obtain ⟨a,b⟩ := dims hz hh p x hd
  have d := numeric (balance hz hh tr p x) a b
  rw [sum_st] at d
  exact d
end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
variable {m r n : ℕ} {A : Fam r m} {c : ℝ}
lemma row_cancel (h : flat A c) {j k x : Fin r} (u : x≠j) (v : x≠k) :
    dot A x j x k = 0 := by
  have p := polar h x j x k
  have e : dot A x k x j = dot A x j x k := sum_congr rfl fun _ _ => mul_comm _ _
  rw [e] at p
  simp only [kd,if_neg u,if_neg v,zero_mul,add_zero,mul_zero] at p
  linear_combination p/2

lemma other_dim (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (p : 0< c)
    (x : Fin r) (hd : ∀ j k, j≠k → dot A x x j k = 0) (y : Extra A x) :
    2 * Fintype.card (Class A x) + 1 ≤ m := by
  have dj (j : Class A x) : D A y ≠ D A j := fun w => y.property (w.trans j.property)
  have ne (j : Class A x) : (y:Fin r) ≠ j := fun w => dj j (congrArg _ w)
  rw [two_mul,← Fintype.card_sum]
  let u : Class A x ⊕ Class A x → Fin r := Sum.elim Subtype.val (fun _ => y)
  let v : Class A x ⊕ Class A x → Fin r := Sum.elim (fun _ => y) Subtype.val
  refine pack h ha p x hd u v ?_ ?_
  · rintro (i|i)
    · exact Ne.symm (dj i)
    · exact dj i
  rintro (i|i) (j|j) e
  · exact cross h ha x hd i j y y (Or.inl (fun q => e (congrArg _ q)))
  · have z := congrArg (starRingEnd ℂ) (row_cancel h (ne i) (ne j))
    simpa only [u,v,Sum.elim_inr,Sum.elim_inl,dot,map_sum,map_mul,cv ha,map_zero] using z
  · exact row_cancel h (ne i) (ne j)
  · have z := congrArg (starRingEnd ℂ) (cross h ha x hd i j y y
      (Or.inl (fun q => e (congrArg _ q))))
    simpa only [u,v,Sum.elim_inr,Sum.elim_inl,dot,map_sum,map_mul,cv ha,map_zero] using z

lemma nonconstant_dim (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (p : 0< c)
    (diverse : ¬ ∀ i j : Fin r, D A i = D A j) :
    r+1≤ m ∧ 2*r ≤ m+3 := by
  classical
  have hr : 0< r := by
    by_contra! p
    apply diverse
    intro i; exact False.elim (by have g := i.isLt; omega)
  obtain ⟨U,x,hu,hd⟩ := adapt h ha ⟨0,hr⟩
  let Z := move A U
  have hz : flat Z c := moving h U hu
  have hh : ∀ i, (Z i).IsHermitian := by
    intro i
    change (Z i)ᴴ=Z i
    simp [Z,move,(ha i).eq,Matrix.mul_assoc]
  have mex : Nonempty (Extra Z x) := by
    by_contra q
    have d (i : Fin r) : D Z i = D Z x := by
      by_contra u
      exact q ⟨⟨i,u⟩⟩
    have b (a : Fin m) : Z a = Z a x x • (1:Mat r) := by
      ext i j
      by_cases e : i=j
      · subst j; simpa using dEqual hh x ⟨i,d i⟩ a
      · simp [Matrix.one_apply,e,off_zero hz hh e ((d i).trans (d j).symm)]
    have u := mul_eq_one_comm.mp hu
    have g (a : Fin m) : A a = Z a x x • (1:Mat r) := by
      calc
        _ = U * Z a * Uᴴ := by
          rw [show Z a = Uᴴ * A a * U from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul,
            Matrix.mul_assoc,u,Matrix.mul_one]
        _ = _ := by rw [b a,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,u]; simp
    apply diverse
    intro i j; funext a
    simp [D,g a]
  obtain ⟨y⟩ := mex
  have d := other_dim hz hh p x hd y
  obtain ⟨a,b⟩ := dims hz hh p x hd
  have s := sum_st (A:=Z) x
  constructor
  · omega
  · by_cases l : Fintype.card (Class Z x) ≤ 1
    · omega
    by_cases q : Fintype.card (Extra Z x) ≤ 1
    · omega
    have l1 : 2 ≤ Fintype.card (Class Z x) := by omega
    have l2 : 2 ≤ Fintype.card (Extra Z x) := by omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le l1
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le l2
    rw [hi,hj] at a s
    nlinarith
end
end QUniform

theorem qubit_spherical_dimension_obstruction {r m : ℕ} {A : QUniform.Fam r m} {c : ℝ} (h : QUniform.flat A c)
    (ha : ∀ i, (A i).IsHermitian) (p : 0 < c)
    (diverse : ¬ ∀ i j : Fin r, QUniform.D A i = QUniform.D A j) :
    r+1 ≤ m ∧ 2*r ≤ m+3 := by exact QUniform.nonconstant_dim h ha p diverse
