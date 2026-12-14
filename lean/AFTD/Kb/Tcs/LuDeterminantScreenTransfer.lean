import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthOfSieveRemainder
import AFTD.Kb.Tcs.LuGirthOfUncoveredModulus
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# lu_determinant_screen_transfer

Topic: graphs   Node: 74d73b6bd5bc

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Compression of the norm sieve. Compare the classical Moore determinant, https://ems.press/journals/rsmup/articles/13549914.

For n≥5 and a finite field F of order q equipped with an extension of degree m=compressedWidth n, take K,k in F with k²=−K if n is even. If X^(q^m)−X does not divide LUDet.certificate K k n, then it does not divide LUNorm.screen n K.
-/

namespace LUDet
open Polynomial Finset Classical LUCount LUMark LUNorm
noncomputable section

variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
variable {K : F} {n m a b : ℕ} {x y : E} {f g : F[X]}

abbrev Quad (n : ℕ) (K : F) :=
  QuadraticAlgebra F[X] (-(C K)*X^(n%2)) (X^(n/2+n%2))

def ev (x y : E) (h : y^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*y) :
    Quad n K →+* E where
  toFun z := aeval x z.re + aeval x z.im*y
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' _ _ := by simp;ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,map_pow,
      aeval_C,aeval_X,map_neg]
    linear_combination -aeval x z.im * aeval x w.im * h

lemma ev_scalar (h : y^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*y)
    (P : F[X]) : ev x y h (algebraMap F[X] (Quad n K) P)=aeval x P := by simp [ev]

lemma ev_omega (h : y^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*y) :
    ev x y h QuadraticAlgebra.omega = y := by simp [ev]

lemma norm_vanish (h : y^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*y)
    {z : Quad n K} (hz : ev x y h z = 0) : aeval x z.norm = 0 := by
  change aeval x z.re+aeval x z.im*y=0 at hz
  simp only [QuadraticAlgebra.norm_def,map_add,map_sub,map_mul,map_pow,map_neg,aeval_C,aeval_X]
  linear_combination (aeval x z.re + (x^(n/2+n%2)-y)*aeval x z.im)*hz +
    (aeval x z.im)^2*h

lemma frob_sum {ι : Type} [Fintype ι] (v : ι → E) (u : ι → F)
    (h : ∑ l, v l * algebraMap F E (u l) = 0) (i : ℕ) :
    ∑ l, v l ^ (Nat.card F^i) * algebraMap F E (u l) = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have a := congrArg (FiniteField.frobeniusAlgHom F E) ih
    rw [map_sum,map_zero] at a
    simp only [map_mul,AlgHom.commutes,FiniteField.coe_frobeniusAlgHom,←pow_mul] at a
    rw [pow_succ,Nat.card_eq_fintype_card]
    rwa [Nat.card_eq_fintype_card] at a

lemma from_sum (x : E) (hf : f.natDegree<a) :
    (∑ i : Fin a, x^(i:ℕ)*algebraMap F E (f.coeff i))=aeval x f := by
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' hf,map_sum,←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [map_mul,map_pow,aeval_X,aeval_C,mul_comm]

def matrix (K : F) (n m a b : ℕ) (k : F) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) (Quad n K) :=
  let incl := algebraMap F[X] (Quad n K)
  let v : Fin a ⊕ Fin b → Quad n K := Sum.elim
    (fun j => incl (X^(n%2)*X^(j:ℕ))) (fun j => -QuadraticAlgebra.omega*incl (X^(j:ℕ)))
  let c : Fin a ⊕ Fin b → Quad n K := Sum.elim
    (fun j => if (j:ℕ)=0 then 1 else 0) (fun j => if (j:ℕ)=0 then -incl (C k) else 0)
  fun i j => if (finSumFinEquiv i).val=m then c j else v j ^ (Nat.card F^(finSumFinEquiv i).val)

lemma vanishes (K k : F) (hn : y^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*y)
    (hf : f.natDegree<a) (hg : g.natDegree<b) (ng : g≠0)
    (rel : x^(n%2)*aeval x f=y*aeval x g)
    (at0 : m<a+b → f.coeff 0=k*g.coeff 0) :
    aeval x (matrix K n m a b k).det.norm=0 := by
  let φ := ev x y hn
  apply norm_vanish hn
  rw [RingHom.map_det]
  let w : Fin a ⊕ Fin b → F :=
    Sum.elim (fun j => f.coeff j) (fun j => g.coeff j)
  let z := fun i => algebraMap F E (w i)
  have nz : z ≠ 0 := by
    intro hz
    let j : Fin b := ⟨g.natDegree,hg⟩
    have t := congrFun hz (Sum.inr j)
    apply leadingCoeff_ne_zero.mpr ng
    exact (algebraMap F E).injective (show algebraMap F E (g.coeff g.natDegree)=_
      from t.trans (map_zero _).symm)
  let v : Fin a ⊕ Fin b → E :=
    Sum.elim (fun j => x^(n%2)*x^(j:ℕ)) (fun j => -y*x^(j:ℕ))
  have sum0 : ∑ l, v l*algebraMap F E (w l)=0 := by
    rw [Fintype.sum_sum_type]
    simp only [v,w,Sum.elim_inl,Sum.elim_inr,mul_assoc,←Finset.mul_sum]
    rw [from_sum x hf,from_sum x hg,rel,neg_mul,add_neg_cancel]
  let M := (matrix K n m a b k).map φ
  have ker : M.mulVec z=0 := by
    ext i
    rw [Matrix.mulVec,dotProduct,Pi.zero_apply]
    change ∑ j, ev x y hn (matrix K n m a b k i j) * z j = 0
    by_cases eq : (finSumFinEquiv i).val=m
    · have hz := at0 (eq ▸ (finSumFinEquiv i).isLt)
      let A : Fin a := ⟨0,by omega⟩
      let B : Fin b := ⟨0,by omega⟩
      rw [Fintype.sum_sum_type]
      simp only [matrix,eq,if_true,
        Sum.elim_inl,Sum.elim_inr,z,w,apply_ite (ev x y hn),map_zero,map_one,
        map_neg,ev_scalar,aeval_C,ite_mul,one_mul,zero_mul]
      simp only [show ∀ i : Fin a, (i:ℕ)=0 ↔ i=A from fun i => ⟨fun t => Fin.ext t,fun t => by rw [t]⟩,
        show ∀ i : Fin b, (i:ℕ)=0 ↔ i=B from fun i => ⟨fun t => Fin.ext t,fun t => by rw [t]⟩,
        sum_ite_eq',mem_univ,if_true]
      simp [A,B,hz]
    · refine (sum_congr rfl ?_).trans (frob_sum v w sum0 (finSumFinEquiv i).val)
      rintro (l|l) hl <;>
        simp only [matrix,eq,if_false,Sum.elim_inl,Sum.elim_inr,z,w,v,map_pow,ev_scalar,
          map_mul,map_neg,aeval_X,ev_omega]
  by_contra ne
  apply nz
  apply Matrix.mulVec_injective_of_det_ne_zero ne
  rw [Matrix.mulVec_zero]
  exact ker

def panel (K k : F) (n : ℕ) : F[X] :=
  let m := compressedWidth n
  (∏ a ∈ Ico 1 m, (matrix K n m a (m-a) 0).det.norm) *
  (if n%2=0 then
    ∏ a ∈ Icc 1 m, ((matrix K n m a (m+1-a) k).det.norm *
      (matrix K n m a (m+1-a) (-k)).det.norm)
   else 1)

lemma root (hd : (minpoly F x).natDegree=compressedWidth n)
    (h : short n K f g) (hit : minpoly F x ∣ form n K f g) :
    ∃ y : E, y^2= -(algebraMap F E K)*x^(n%2)+x^(n/2+n%2)*y ∧
      x^(n%2)*aeval x f=y*aeval x g := by
  have dg : g.natDegree < compressedWidth n := by
    have := h.2.2
    unfold compressedWidth LUCount.c at *
    omega
  have gv : aeval x g ≠ 0 := by
    intro u
    exact dg.not_ge (hd ▸ natDegree_le_of_dvd (minpoly.dvd F x u) h.2.1)
  have v := minpoly.dvd_iff.mp hit
  simp only [form,map_sub,map_mul,map_pow,aeval_X,aeval_C] at v
  refine ⟨x^(n%2)*aeval x f / aeval x g,?_,(div_mul_cancel₀ _ gv).symm⟩
  rw [pow_add]
  field_simp
  linear_combination -x^(n%2)*v

lemma lost (hd : (minpoly F x).natDegree=compressedWidth n)
    (hn : 5 ≤ n) (k : F) (hk : n%2=0 → k*k= -K)
    (h : short n K f g) (hit : minpoly F x ∣ form n K f g) :
    aeval x (panel K k n)=0 := by
  obtain ⟨y,hy,rel⟩ := root hd h hit
  let m := compressedWidth n
  let a := f.natDegree+1
  have hf : f.natDegree<a := Nat.lt_succ_self _
  have e : m=n/2-(1-n%2) := rfl
  have ha : 1 ≤ a := Nat.le_add_left .. 
  have h' := h.2.2
  change (f.natDegree+g.natDegree+2 ≤ m ∨ _) at h'
  unfold panel
  rw [map_mul,mul_eq_zero]
  by_cases q : f.natDegree+g.natDegree+2 ≤ m
  · left
    rw [map_prod]
    have hm : a ∈ Ico 1 (compressedWidth n) := mem_Ico.mpr ⟨ha,show a < m by unfold a;omega⟩
    apply prod_eq_zero hm
    exact vanishes K 0 hy hf (show g.natDegree < m-a by unfold a;omega) h.2.1 rel (by omega)
  right
  obtain ⟨u,v⟩ := h'.resolve_left q
  have n0 : n%2=0 := by omega
  rw [if_pos n0,map_prod]
  have hm : a ∈ Icc 1 (compressedWidth n) := mem_Icc.mpr ⟨ha,show a ≤ m by unfold a;omega⟩
  apply prod_eq_zero hm
  rw [map_mul,mul_eq_zero]
  have z := X_dvd_iff.mp v
  have np : n/2≠0 := by omega
  rw [coeff_zero_eq_eval_zero] at z
  simp only [form,n0,pow_zero,one_mul,eval_sub,eval_mul,eval_X,eval_pow,eval_C,
    zero_pow np,zero_mul,zero_sub,←coeff_zero_eq_eval_zero] at z
  have s : (f.coeff 0-k*g.coeff 0)*(f.coeff 0-(-k)*g.coeff 0)=0 := by
    linear_combination -z - (g.coeff 0)^2*hk n0
  have hg : g.natDegree < m+1-a := by unfold a;omega
  rcases mul_eq_zero.mp s with t|t
  · exact .inl (vanishes K k hy hf hg h.2.1 rel fun _ => sub_eq_zero.mp t)
  · exact .inr (vanishes K (-k) hy hf hg h.2.1 rel fun _ => sub_eq_zero.mp t)

def certificate (K k : F) (n : ℕ) : F[X] :=
  let m := compressedWidth n
  let Q := Nat.card F^m
  (∏ i ∈ Ico 1 m, (X^(Nat.card F^i)-X)) *
    (1+(X^(n%2)*(X^n-C (4*K)))^(Q/2)) * panel K k n


end
end LUDet

open Polynomial LUCount Finset Classical LUMark LUDet LUNorm in
theorem lu_determinant_screen_transfer {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {K : F} {n : ℕ} (hn : 5 ≤ n) (k : F) (hk : n%2=0 → k*k= -K)
    (he : Module.finrank F E=compressedWidth n)
    (h : ¬ (X^(Nat.card F^(compressedWidth n))-X) ∣ certificate K k n) :
    ¬ (X^(Nat.card F^(compressedWidth n))-X) ∣ screen n K := by
  obtain ⟨x,hx⟩ := getPoint he h
  simp only [certificate,map_prod,map_mul,map_add,map_one,map_sub,map_pow,aeval_X,aeval_C,
    ne_eq,mul_eq_zero,not_or] at hx
  have hd := LUNorm.rank hx.1.1 he
  intro d
  have v : aeval x (screen n K)=0 := by
    have z : aeval x (X^(Nat.card F^(compressedWidth n))-X : F[X])=0 := by
      rw [map_sub,map_pow,aeval_X,←he,←Module.natCard_eq_pow_finrank,
        Nat.card_eq_fintype_card,FiniteField.pow_card,sub_self]
    exact minpoly.dvd_iff.mp ((minpoly.dvd F x z).trans d)
  have l : aeval x (screen n K)≠0 := by
    simp only [screen,map_prod,map_mul,map_add,map_one,map_sub,map_pow,aeval_X,aeval_C,
      ne_eq,mul_eq_zero,not_or]
    refine ⟨hx.1,prod_ne_zero_iff.mpr ?_⟩
    intro w hw hw0
    exact hx.2 (lost hd hn k hk (mem_filter.mp hw).2 (minpoly.dvd_iff.mpr hw0))
  exact l v
