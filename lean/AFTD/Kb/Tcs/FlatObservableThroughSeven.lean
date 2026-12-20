import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableThroughSix
import AFTD.Kb.Tcs.FlatObservableCubicBound
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibCCSActCoSymm
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Delta

/-!
# flat_observable_through_seven

Topic: quantum   Node: 381c2615cc64

Provenance: original. Related work: OP-4066 motivated by arXiv:2610.36076 Theorem 2. Experiments 70166, 70171 and 70178 give a candidate positive combination of nine squared norms in the first odd gap. Experiment 70186 expresses it by short trace identities.

Let r and m be natural numbers with 2 ≤ r ≤ 7 and m ≥ 1. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose c is a positive real number and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Then r(r+1)² ≤ (m+r+1)².
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

abbrev L := Fin 6
abbrev W := List L
abbrev Dg := List W
abbrev V (m : ℕ) := L → Fin m
def word (A : Fam r m) (v : V m) (w : W) := (w.map (fun i => A (v i))).prod
def val (A : Fam r m) (v : V m) (D : Dg) := (D.map (fun w => (word A v w).trace)).prod
def z (A : Fam r m) (D : Dg) := ∑ v, val A v D
def F (A : Fam r m) (D : Dg) := (z A D).re
variable (A) (v : V m) (a : L) (u w : W) (D : Dg)
lemma cons : word A v (a::w) = A (v a) * word A v w := by simp [word]
lemma app : word A v (u++w) = word A v u * word A v w := by simp [word]
lemma step : val A v (w::D) = (word A v w).trace * val A v D := by simp [val]
lemma uw (i : Fin m) (h : a ∉ w) : word A (Function.update v a i) w = word A v w := by
  unfold word
  congr 1
  exact List.map_congr_left fun j hj => by
    rw [Function.update_of_ne (show j≠a from fun e => h (e ▸ hj))]
lemma ud (i : Fin m) (h : a ∉ D.flatten) :
    val A (Function.update v a i) D = val A v D := by
  unfold val
  congr 1
  refine List.map_congr_left fun w hw => ?_
  rw [uw A v a w i (fun t => h (List.mem_flatten.mpr ⟨w,hw,t⟩))]

def exchange (a : L) : (V m × Fin m) ≃ V m × Fin m where
  toFun s := (Function.update s.1 a s.2,s.1 a)
  invFun s := (Function.update s.1 a s.2,s.1 a)
  left_inv s := by simp
  right_inv s := by simp
lemma reshuffle (f : V m → ℂ) :
    ∑ v : V m, ∑ i, f (Function.update v a i) = m * ∑ v, f v := by
  have e := Equiv.sum_comp (exchange a) (fun p : V m × Fin m => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa [exchange,← Finset.mul_sum] using e
lemma zu : m*z A D = ∑ v, ∑ i, val A (Function.update v a i) D := (reshuffle a _).symm
lemma blank : F A [] = (m:ℝ)^6 := by
  simp [F,z,val,V,L,Fintype.card_fun]
  norm_cast
lemma loop : F A ([]::D) = (r:ℝ)*F A D := by
  simp only [F,z,step,word,List.map_nil,List.prod_nil,trace_one,Fintype.card_fin,
    ← Finset.mul_sum]
  simp [Complex.mul_re]
variable {A}
lemma one (ht : ∀ i,(A i).trace=0) : F A ([a]::D) = 0 := by
  simp [F,z,step,word,ht]

lemma delta (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (b : L) (hne : a≠b) :
    (m:ℝ)*F A ([a,b]::D) = F A (D.map fun t => t.map (fun j => if j=a then b else j)) := by
  have h (v : V m) : val A (Function.update v a (v b)) D =
      val A v (D.map fun t => t.map (fun j => if j=a then b else j)) := by
    simp only [val,word,List.map_map,Function.comp_def]
    have e : Function.update v a (v b) = fun j => v (if j=a then b else j) := by
      funext j
      by_cases h : j=a <;> simp [h]
    simp only [e]
  have e : m*z A ([a,b]::D) = z A (D.map fun t => t.map (fun j => if j=a then b else j)) := by
    rw [zu A a]
    refine sum_congr rfl fun v _ => ?_
    simp only [step,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Matrix.mul_one,Function.update_self,Function.update_of_ne hne.symm,hg,ite_mul,
      one_mul,zero_mul]
    simp [h]
  simpa [F,Complex.mul_re] using congrArg Complex.re e

lemma diag (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) :
    F A ([a,a]::D) = F A D := by
  simp [F,z,step,word,hg]

lemma bridge (h : flat A c) (X Y : Mat r) :
    (∑ i, ((A i * X * A i * Y).trace + (A i * X).trace * (A i * Y).trace)) =
    (c:ℂ)*((X*Y).trace+X.trace*Y.trace) := by
  have e := congrArg (fun Z : Mat r => (Z * Y).trace) (channel h X)
  simpa only [QUniform.avg,part,Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_add,trace_smul,trace_sum,smul_eq_mul,sum_add_distrib] using e

lemma splice (h : flat A c) (hu : a ∉ u) (hw : a ∉ w) (hd : a ∉ D.flatten) :
    (m:ℝ)*(F A ((a::(u++(a::w)))::D)+F A ((a::u)::(a::w)::D)) =
      c*(F A ((u++w)::D)+F A (u::w::D)) := by
  have e : m*(z A ((a::(u++(a::w)))::D)+z A ((a::u)::(a::w)::D)) =
      (c:ℂ)*(z A ((u++w)::D)+z A (u::w::D)) := by
    rw [mul_add,zu A a,zu A a,← sum_add_distrib,z,z,← sum_add_distrib,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    simpa only [step,app,cons,Function.update_self,uw A v a u _ hu,uw A v a w _ hw,
      ud A v a D _ hd,← Matrix.mul_assoc,← mul_assoc,← add_mul,← sum_mul] using
      congrArg (fun t : ℂ => t * val A v D) (bridge h (word A v u) (word A v w))
  simpa [F,Complex.mul_re] using congrArg Complex.re e
end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def ren (p : W) (i : L) : L := p[i.val]?.getD i
def turn (k : ℕ) (u : W) := (u.drop k) ++ (u.take k)
def shift : Dg → List ℕ → Dg
 | [], _ => []
 | u::D, [] => u::D
 | u::D, k::ks => turn k u :: shift D ks
def twist (p : W) (s : Bool) (D : Dg) :=
  D.map (fun w => (if s then w.reverse else w).map (ren p))
lemma starW (ha : ∀ i, (A i).IsHermitian) (v : V m) (u : W) :
    word A v u.reverse = (word A v u)ᴴ := by
  induction u with
  | nil => simp [word]
  | cons a w ih =>
    rw [List.reverse_cons,app,cons A v a w,conjTranspose_mul,ih,(ha _).eq]
    simp [word]
lemma twistF (ha : ∀ i, (A i).IsHermitian) (D : Dg) (p : W) (s : Bool)
    (hp : ∀ j : L, ∃ i : L, ren p i = j) :
    F A (twist p s D) = F A D := by
  have h : Function.Surjective (ren p) := hp
  let P : L ≃ L := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp h)
  let e : V m ≃ V m := Equiv.arrowCongr P.symm (Equiv.refl (Fin m))
  have eq (v : V m) : val A v (twist p s D) =
      if s then star (val A (e v) D) else val A (e v) D := by
    have f (w : W) : word A v (w.map (ren p)) = word A (e v) w := by
      simp only [word,List.map_map]
      rfl
    induction D with
    | nil => simp [val,twist]
    | cons w D ih =>
      cases s <;> simp only [twist,List.map_cons,step,f,starW ha,trace_conjTranspose,star_mul',
        Bool.false_eq_true,if_false,if_true] at ih ⊢ <;> simp_all [mul_comm]
  simp only [F,z,eq]
  cases s <;> simp [← star_sum,Equiv.sum_comp e (fun v => val A v D)]
  exact Equiv.sum_comp e (fun v => (val A v D).re)
lemma cycleF (A : Fam r m) (D : Dg) (ks : List ℕ) :
    F A (shift D ks) = F A D := by
  have eq (v : V m) : val A v (shift D ks) = val A v D := by
    induction D generalizing ks with
    | nil => rfl
    | cons w D ih =>
      cases ks with
      | nil => rfl
      | cons k ks =>
        rw [shift,step,step A v w,ih,turn,app,trace_mul_comm,← app,List.take_append_drop]
  simp only [F,z,eq]
lemma equivF (ha : ∀ i, (A i).IsHermitian) {D B : Dg} (p : W) (s : Bool) (ks : List ℕ)
    (hp : ∀ j : L, ∃ i : L, ren p i = j)
    (h : List.Perm (shift (twist p s D) ks) B) :
    F A D = F A B := by
  rw [← twistF ha D p s hp,← cycleF A _ ks]
  unfold F z
  congr 1
  refine sum_congr rfl fun v _ => ?_
  exact (h.map _).prod_eq
lemma double (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (a : L) (w : W) (D : Dg) (hw : a ∉ w) (hd : a ∉ D.flatten) :
    (m:ℝ)*F A ((a::a::w)::D) = c*(r+1)*F A (w::D) := by
  have e := splice a [] w D h (by simp) hw hd
  have eq : F A ([a]::(a::w)::D) = 0 := one a _ ht
  rw [eq,loop] at e
  simp only [List.nil_append,add_zero] at e
  linarith
lemma short (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (a b : L) (w : W) (D : Dg) (hne : a≠b) (hw : a ∉ w) (hd : a ∉ D.flatten) :
    (m:ℝ)*F A ((a::b::a::w)::D) = (c-1)*F A ((b::w)::D) := by
  have ee : m*z A ((a::b::a::w)::D) = ((c:ℂ)-1)*z A ((b::w)::D) := by
    rw [zu A a,z,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [step,cons,ud A v a D _ hd,uw A v a w _ hw,Function.update_self,
      Function.update_of_ne hne.symm,← Matrix.mul_assoc,← sum_mul,← trace_sum,← Matrix.sum_mul,
      ← mul_assoc]
    rw [← QUniform.avg,diff h ht hg,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_assoc]
  simpa [F,Complex.mul_re] using congrArg Complex.re ee
end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

abbrev Atom := W × Dg
def op (A : Fam r m) (v : V m) (t : Atom) :=
  val A v t.2 • word A v t.1
def cut (a : L) (t : Atom) : Atom :=
  (t.1.map fun i => if i=4 then a else i, t.2.map fun w => w.map fun i => if i=4 then a else i)
def shiftVal (v : V m) (i : Fin m) (j : Fin m) :=
  Function.update (Function.update v (4:L) i) (5:L) j
def pair (t u : Atom) : Dg := (t.2.map List.reverse) ++ (cut 5 u).2 ++ [t.1.reverse ++ (cut 5 u).1]
lemma cutval (A : Fam r m) (v : V m) (t : Atom) (h : (5:L) ∉ t.1 ++ t.2.flatten) (i j : Fin m) :
    op A (shiftVal v i j) (cut 5 t) = op A (Function.update v (4:L) j) t := by
  have f (w : W) (a : (5:L) ∉ w) :
      word A (shiftVal v i j) (w.map fun k => if k=4 then 5 else k) =
      word A (Function.update v (4:L) j) w := by
    unfold word
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    have n : k≠5 := by rintro rfl; contradiction
    by_cases b : k=4 <;> simp [shiftVal,b,n]
  simp only [List.mem_append,not_or] at h
  simp only [op,cut,f _ h.1]
  congr 1
  unfold val
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,f w (fun a => h.2 (List.mem_flatten.mpr ⟨w,hw,a⟩))]

lemma opval (A : Fam r m) (v : V m) (t : Atom) (h : (5:L) ∉ t.1 ++ t.2.flatten) (i j : Fin m) :
    op A (shiftVal v i j) t = op A (Function.update v (4:L) i) t := by
  simp only [List.mem_append,not_or] at h
  simp only [op,shiftVal,uw A _ _ _ _ h.1,ud A _ _ _ _ h.2]

lemma glue (ha : ∀ i,(A i).IsHermitian) (v : V m) (t u : Atom) :
    val A v (pair t u) = ((op A v t)ᴴ * op A v (cut 5 u)).trace := by
  have e (D : Dg) : val A v (D.map List.reverse) = star (val A v D) := by
    induction D with
    | nil => simp [val]
    | cons w D ih =>
      rw [List.map_cons,step,step A v w,ih,starW ha,trace_conjTranspose,star_mul']
  have f (D B : Dg) : val A v (D++B) = val A v D * val A v B := by
    simp [val]
  rw [pair,f,f,e,step,app,starW ha,op,op,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  simp [val,mul_assoc]
end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

abbrev U := Fin 24
abbrev I := Fin 6
abbrev J := Fin 9
def act (p : W) (b : Atom) : Atom := (b.1.map (ren p), b.2.map (fun u => u.map (ren p)))
structure Plan where
  letters : U → W
  mul : U → U → U
  base : I → Atom
  onto : ∀ a j, ∃ i, ren (letters a) i = j
  fix4 : ∀ a, ren (letters a) 4 = 4
  fix5 : ∀ a, ren (letters a) 5 = 5
  no4 : ∀ a i, ren (letters a) i = 4 → i = 4
  compose : ∀ a b i, ren (letters a) (ren (letters b) i) = ren (letters (mul a b)) i
  left : ∀ a j, ∃ i, mul a i = j
  good : ∀ i a, (5:L) ∉ (act (letters a) (base i)).1 ++ (act (letters a) (base i)).2.flatten
def row (P : Plan) (i : I) (a : U) := act (P.letters a) (P.base i)
def G (A : Fam r m) (P : Plan) (i j : I) (q : U) :=
  F A (pair (P.base i) (row P j q))

lemma relative (ha : ∀ i,(A i).IsHermitian) (P : Plan) (i j : I) (a b : U) :
    F A (pair (row P i a) (row P j (P.mul a b))) = G A P i j b := by
  have e : row P j (P.mul a b) = act (P.letters a) (row P j b) := by
    simp only [row,act,List.map_map,Function.comp_def,P.compose]
  have t (x : L) : (if ren (P.letters a) x=4 then (5:L) else ren (P.letters a) x) =
      ren (P.letters a) (if x=4 then (5:L) else x) := by
    by_cases h : x=4
    · simp [h,P.fix4,P.fix5]
    rw [if_neg (mt (P.no4 a x) h),if_neg h]
  rw [e,G,← twistF ha (pair (P.base i) (row P j b)) _ false (P.onto a)]
  simp only [twist,pair,act,row,cut,List.map_cons,List.map_nil,List.map_reverse,
    List.map_map,List.map_append,Function.comp_def,t,Bool.false_eq_true,if_false]

def orbit (A : Fam r m) (P : Plan) (w : I → U → ℤ) (v : V m) :=
  ∑ i, ∑ a, (w i a:ℂ) • op A v (row P i a)
def orbit' (A : Fam r m) (P : Plan) (w : I → U → ℤ) (v : V m) :=
  ∑ i, ∑ a, (w i a:ℂ) • op A v (cut 5 (row P i a))
def corr (P : Plan) (w : I → U → ℤ) (i j : I) (b : U) :=
  ∑ a, w i a * w j (P.mul a b)
lemma orbit_pos (A : Fam r m) (P : Plan) (w : I → U → ℤ)
    (hm : 0 < m) :
    0 ≤ (∑ v, ((orbit A P w v)ᴴ * orbit' A P w v).trace).re := by
  let g (v : V m) := ((orbit A P w v)ᴴ * orbit' A P w v).trace
  have f (v : V m) :
      (∑ i, ∑ j, g (shiftVal v i j)) =
       (let B := ∑ i, orbit A P w (Function.update v (4:L) i); (Bᴴ*B).trace) := by
    have e (i j : Fin m) : orbit A P w (shiftVal v i j) =
        orbit A P w (Function.update v (4:L) i) := by
      unfold orbit
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
        rw [opval A v (row P b a) (P.good b a)]
    have d (i j : Fin m) : orbit' A P w (shiftVal v i j) =
        orbit A P w (Function.update v (4:L) j) := by
      unfold orbit orbit'
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
        rw [cutval A v (row P b a) (P.good b a)]
    simp only [g,e,d,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
    exact sum_comm
  have h : 0 ≤ (∑ v, ∑ i, ∑ j, g (shiftVal v i j)).re := by
    rw [Complex.re_sum]
    refine sum_nonneg fun v _ => ?_
    rw [f]
    open scoped ComplexOrder in
      exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have q : ∑ v, ∑ i, ∑ j, g (shiftVal v i j) = (m:ℂ) * ((m:ℂ) * ∑ v,g v) := by
    rw [← reshuffle 5 g,← reshuffle 4 (fun v => ∑ j, g (Function.update v (5:L) j))]
    rfl
  rw [q] at h
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by positivity)) (by positivity)

lemma form (ha : ∀ i,(A i).IsHermitian) (P : Plan) (w : I → U → ℤ) (hm : 0 < m) :
    0 ≤ ∑ i, ∑ j, ∑ b, (corr P w i j b:ℝ) * G A P i j b := by
  have h := orbit_pos A P w hm
  have g (i : I) (a : U) (j : I) (b : U) (v : V m) :
      (((w i a:ℂ) • op A v (row P i a))ᴴ * ((w j b:ℂ) • op A v (cut 5 (row P j b)))).trace =
      ((w i a * w j b:ℤ):ℂ) * val A v (pair (row P i a) (row P j b)) := by
    rw [glue ha]
    simp [Matrix.smul_mul,Matrix.mul_smul,trace_smul,mul_assoc,mul_left_comm]
  simp only [orbit,orbit',conjTranspose_sum,Matrix.sum_mul] at h
  simp only [Matrix.mul_sum,trace_sum,g] at h
  refine h.trans_eq ?_
  rw [sum_comm,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,Complex.re_sum]
  simp_rw [show ∀ a : U, ∑ v, ∑ j, ∑ b,
      ((w i a * w j b:ℤ):ℂ) * val A v (pair (row P i a) (row P j b)) =
      ∑ j, ∑ v, ∑ b, ((w i a * w j b:ℤ):ℂ) * val A v (pair (row P i a) (row P j b))
      from fun _ => sum_comm,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [corr,Int.cast_sum,Finset.sum_mul]
  rw [sum_comm (f:=fun b a => ((w i a * w j (P.mul a b):ℤ):ℝ) * G A P i j b)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  let p : U ≃ U := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (P.left a))
  rw [← Equiv.sum_comp p]
  refine sum_congr rfl fun b _ => ?_
  change (∑ v, (((w i a * w j (P.mul a b):ℤ):ℂ) * val A v (pair (row P i a) (row P j (P.mul a b)))).re) = _
  rw [← Complex.re_sum,← Finset.mul_sum,← relative ha P i j a b,F]
  simp [Complex.mul_re,z]

end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

abbrev Terms (α : Type) := List (α × ℤ)
def evalTerms {α : Type} (f : α → ℝ) (x : Terms α) :=
  (x.map fun t => (t.2:ℝ)*f t.1).sum
lemma enil {α : Type} (f : α → ℝ) : evalTerms f [] = 0 := rfl
lemma econs {α : Type} (f : α → ℝ) (a : α × ℤ) (x : Terms α) :
    evalTerms f (a::x) = (a.2:ℝ)*f a.1 + evalTerms f x := by simp [evalTerms]
lemma eapp {α : Type} (f : α → ℝ) (x y : Terms α) :
    evalTerms f (x++y) = evalTerms f x + evalTerms f y := by simp [evalTerms]
def times {α : Type} (z : ℤ) (x : Terms α) : Terms α :=
  x.map fun t => (t.1,z*t.2)
lemma etimes {α : Type} (f : α → ℝ) (z : ℤ) (x : Terms α) :
    evalTerms f (times z x) = (z:ℝ)*evalTerms f x := by
  induction x with
  | nil => simp [times,evalTerms]
  | cons a x ih =>
    rw [show times z (a::x) = (a.1,z*a.2)::times z x from rfl,econs,econs,ih]
    simp [mul_add,mul_assoc]

abbrev Tag := ℕ × W × Bool × List ℕ
def slot (ds : Dg) (ix : ℕ) := ds[ix]?.getD []
def pick (ds : List Dg) (ix : ℕ) := ds[ix]?.getD []
def tagOK (ds : List Dg) (t : Tag) (d : Dg) : Bool :=
  decide ((∀ j : L, ∃ i : L, ren t.2.1 i = j) ∧
    List.Perm (shift (twist t.2.1 t.2.2.1 d) t.2.2.2) (pick ds t.1))
def valid (ds : List Dg) : List Tag → Terms Dg → Bool
  | [], [] => true
  | t::ts, x::xs => tagOK ds t x.1 && valid ds ts xs
  | _, _ => false
def collect : List Tag → Terms Dg → Terms ℕ
  | t::ts, x::xs => (t.1,x.2) :: collect ts xs
  | _, _ => []
lemma collect_ok (ha : ∀ i,(A i).IsHermitian) (ds : List Dg) (ts : List Tag) (xs : Terms Dg)
    (h : valid ds ts xs = true) :
    evalTerms (F A ∘ pick ds) (collect ts xs) = evalTerms (F A) xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp_all [valid,collect,enil]
  | cons t ts ih =>
    cases xs with
    | nil => simp [valid] at h
    | cons a xs =>
      simp only [valid,tagOK,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [collect,econs,econs,ih _ h.2, equivF ha _ _ _ h.1.1 h.1.2]
      rfl

def tally (z : ℤ) : ℕ → List ℤ → List ℤ
  | 0, [] => [z]
  | 0, y::ys => (z+y)::ys
  | i+1, [] => 0 :: tally z i []
  | i+1, y::ys => y :: tally z i ys
def dense : Terms ℕ → List ℤ
  | [] => []
  | (i,z)::xs => tally z i (dense xs)
def dot (g : ℕ → ℝ) : List ℤ → ℝ
  | [] => 0
  | z :: zs => z * g 0 + dot (fun j => g (j+1)) zs
lemma dot_tally (i : ℕ) (z : ℤ) (l : List ℤ) (g : ℕ → ℝ) :
    dot g (tally z i l) = (z:ℝ)*g i + dot g l := by
  induction i generalizing l g with
  | zero => cases l <;> simp [tally,dot,add_mul,add_assoc]
  | succ i ih => cases l <;> simp [tally,dot,ih,add_comm,add_left_comm,add_assoc]
lemma dense_ok (xs : Terms ℕ) (g : ℕ → ℝ) : dot g (dense xs) = evalTerms g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [dense,dot_tally,ih,econs]
lemma zeros (n : ℕ) (g : ℕ → ℝ) : dot g (List.replicate n 0) = 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,dot,ih]


end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

inductive Move where
  | loop (D : Dg)
  | diag (a : L) (D : Dg)
  | delta (a b : L) (D : Dg)
  | double (a : L) (w : W) (D : Dg)
  | short (a b : L) (w : W) (D : Dg)
  | splice (a : L) (u w : W) (D : Dg)

def allowed : Move → Bool
  | .delta a b _ => decide (a ≠ b)
  | .double a w D => decide (a ∉ w ∧ a ∉ D.flatten)
  | .short a b w D => decide (a ≠ b ∧ a ∉ w ∧ a ∉ D.flatten)
  | .splice a u w D => decide (a ∉ u ∧ a ∉ w ∧ a ∉ D.flatten)
  | _ => true
def rule : Move → Terms Dg
  | .loop D => [([]::D,1),(D,-7)]
  | .diag a D => [([a,a]::D,1),(D,-1)]
  | .delta a b D => [([a,b]::D,13),(D.map (fun t => t.map fun j => if j=a then b else j),-1)]
  | .double a w D => [((a::a::w)::D,7),(w::D,-1)]
  | .short a b w D => [((a::b::a::w)::D,728),((b::w)::D,43)]
  | .splice a u w D => [((a::(u++(a::w)))::D,56),((a::u)::(a::w)::D,56),
                        ((u++w)::D,-1),(u::w::D,-1)]

structure Conditions (A : Fam 7 13) : Prop where
  herm : ∀ i,(A i).IsHermitian
  tr : ∀ i,(A i).trace=0
  gram : ∀ i j,(A i*A j).trace=if i=j then 1 else 0
  flatness : flat A (13/56)
variable {B : Fam 7 13}

lemma rule_ok (h : Conditions B) (s : Move) (hs : allowed s = true) :
    evalTerms (F B) (rule s) = 0 := by
  cases s with
  | loop D => simp [rule,econs,enil,loop]
  | diag a D => simp [rule,econs,enil,diag a D h.gram]
  | delta a b D =>
    have e := delta a D h.gram b (of_decide_eq_true hs)
    norm_num at e
    simp [rule,econs,enil,e]
  | double a w D =>
    simp only [allowed,decide_eq_true_eq] at hs
    have e := double h.flatness h.tr a w D hs.1 hs.2
    norm_num at e
    norm_num [rule,econs,enil]
    linarith
  | short a b w D =>
    simp only [allowed,decide_eq_true_eq] at hs
    have e := short h.flatness h.tr h.gram a b w D hs.1 hs.2.1 hs.2.2
    norm_num at e
    norm_num [rule,econs,enil]
    linarith
  | splice a u w D =>
    simp only [allowed,decide_eq_true_eq] at hs
    have e := splice a u w D h.flatness hs.1 hs.2.1 hs.2.2
    norm_num at e
    norm_num [rule,econs,enil]
    linarith

abbrev Step := ℤ × Move × List Tag
def checkStep (ds : List Dg) (s : Step) : Bool :=
  allowed s.2.1 && valid ds s.2.2 (rule s.2.1)
def path (s : Step) := times s.1 (collect s.2.2 (rule s.2.1))
lemma path_ok (h : Conditions B) (ds : List Dg) (ss : List Step)
    (hs : ss.all (checkStep ds) = true) :
    evalTerms (F B ∘ pick ds) (ss.flatMap path) = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons,checkStep,Bool.and_eq_true] at hs
    rw [List.flatMap_cons,eapp,ih hs.2,path,etimes,collect_ok h.herm _ _ _ hs.1.2,
      rule_ok h _ hs.1.1,mul_zero,add_zero]

end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def listTotal {n : ℕ} (g : Fin n → ℤ) := (List.ofFn g).sum
lemma listTotal_sum {n : ℕ} (g : Fin n → ℤ) : listTotal g = ∑ i, g i := List.sum_ofFn
abbrev Co := I → I → U → ℤ
abbrev Rows := J → I → U → ℤ
def comb (P : Plan) (w : Rows) (y : J → ℕ) (i j : I) (b : U) : ℤ :=
  listTotal fun k => (y k:ℤ) * listTotal fun a => w k i a * w k j (P.mul a b)
def entry (P : Plan) (C : Co) (i j : I) (b : U) : Dg × ℤ :=
  (pair (P.base i) (row P j b),C i j b)
def series {n : ℕ} (f : Fin n → Terms Dg) : Terms Dg := (List.ofFn f).flatten
def line (P : Plan) (C : Co) (i j : I) : Terms Dg :=
  List.ofFn (entry P C i j)
def gramList (P : Plan) (C : Co) : Terms Dg :=
  series fun i => series fun j => line P C i j

lemma eval_series {n : ℕ} (f : Fin n → Terms Dg) (g : Dg → ℝ) :
    evalTerms g (series f) = ∑ i, evalTerms g (f i) := by
  have e (l : List (Terms Dg)) :
      evalTerms g l.flatten = (l.map (evalTerms g)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatten_cons,eapp,ih,List.map_cons,List.sum_cons]
  rw [series,e,List.map_ofFn,List.sum_ofFn]
  rfl

lemma fusion (ha : ∀ i,(A i).IsHermitian) (hm : 0 < m)
    (P : Plan) (w : Rows) (y : J → ℕ) (C : Co) (hc : ∀ i j b, comb P w y i j b = C i j b) :
    0 ≤ evalTerms (F A) (gramList P C) := by
  have h : 0 ≤ ∑ k, (y k:ℝ)*(∑ i, ∑ j, ∑ b, (corr P (w k) i j b:ℝ) * G A P i j b) :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (form ha P _ hm)
  refine h.trans_eq ?_
  simp only [gramList,eval_series,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,line,evalTerms,List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun b _ => ?_
  change _ = (C i j b:ℝ)*G A P i j b
  rw [← hc]
  simp only [comb,listTotal_sum,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,
    corr,mul_assoc,Finset.mul_sum]

lemma finish {B : Fam 7 13} (h : Conditions B)
    (P : Plan) (w : Rows) (y : J → ℕ) (C : Co) (hc : ∀ i j b, comb P w y i j b = C i j b)
    (ds : List Dg) (hd : pick ds 0 = [])
    (ts : List Tag) (ht : valid ds ts (gramList P C) = true)
    (ss : List Step) (hs : ss.all (checkStep ds) = true)
    (n scale : ℕ) (z : ℤ) (hz : z < 0)
    (hcw : dense (times scale (collect ts (gramList P C)) ++ ss.flatMap path) =
      z :: List.replicate n 0) : False := by
  have f := congrArg (dot (F B ∘ pick ds)) hcw
  rw [dense_ok,eapp,etimes,collect_ok h.herm _ _ _ ht,path_ok h _ _ hs,
    add_zero,dot,zeros,add_zero,Function.comp_apply,hd,blank] at f
  have e := mul_nonneg (show (0:ℝ) ≤ ((scale:ℤ):ℝ) by positivity) (fusion h.herm (by decide) P w y C hc)
  exact (mul_neg_of_neg_of_pos (show (z:ℝ) < 0 by exact_mod_cast hz)
    (show (0:ℝ)<(↑(13:ℕ):ℝ)^6 by positivity)).not_ge (f ▸ e)

end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def perms : List W := [
    [0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],
    [0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],
    [1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
    [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],
    [2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],
    [3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
def products : List (List U) := [
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
    [1,0,4,5,2,3,7,6,10,11,8,9,18,19,20,21,22,23,12,13,14,15,16,17],
    [2,3,0,1,5,4,12,13,14,15,16,17,6,7,8,9,10,11,19,18,22,23,20,21],
    [3,2,5,4,0,1,13,12,16,17,14,15,19,18,22,23,20,21,6,7,8,9,10,11],
    [4,5,1,0,3,2,18,19,20,21,22,23,7,6,10,11,8,9,13,12,16,17,14,15],
    [5,4,3,2,1,0,19,18,22,23,20,21,13,12,16,17,14,15,7,6,10,11,8,9],
    [6,7,8,9,10,11,0,1,2,3,4,5,14,15,12,13,17,16,20,21,18,19,23,22],
    [7,6,10,11,8,9,1,0,4,5,2,3,20,21,18,19,23,22,14,15,12,13,17,16],
    [8,9,6,7,11,10,14,15,12,13,17,16,0,1,2,3,4,5,21,20,23,22,18,19],
    [9,8,11,10,6,7,15,14,17,16,12,13,21,20,23,22,18,19,0,1,2,3,4,5],
    [10,11,7,6,9,8,20,21,18,19,23,22,1,0,4,5,2,3,15,14,17,16,12,13],
    [11,10,9,8,7,6,21,20,23,22,18,19,15,14,17,16,12,13,1,0,4,5,2,3],
    [12,13,14,15,16,17,2,3,0,1,5,4,8,9,6,7,11,10,22,23,19,18,21,20],
    [13,12,16,17,14,15,3,2,5,4,0,1,22,23,19,18,21,20,8,9,6,7,11,10],
    [14,15,12,13,17,16,8,9,6,7,11,10,2,3,0,1,5,4,23,22,21,20,19,18],
    [15,14,17,16,12,13,9,8,11,10,6,7,23,22,21,20,19,18,2,3,0,1,5,4],
    [16,17,13,12,15,14,22,23,19,18,21,20,3,2,5,4,0,1,9,8,11,10,6,7],
    [17,16,15,14,13,12,23,22,21,20,19,18,9,8,11,10,6,7,3,2,5,4,0,1],
    [18,19,20,21,22,23,4,5,1,0,3,2,10,11,7,6,9,8,16,17,13,12,15,14],
    [19,18,22,23,20,21,5,4,3,2,1,0,16,17,13,12,15,14,10,11,7,6,9,8],
    [20,21,18,19,23,22,10,11,7,6,9,8,4,5,1,0,3,2,17,16,15,14,13,12],
    [21,20,23,22,18,19,11,10,9,8,7,6,17,16,15,14,13,12,4,5,1,0,3,2],
    [22,23,19,18,21,20,16,17,13,12,15,14,5,4,3,2,1,0,11,10,9,8,7,6],
    [23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]]
def bases : List Atom := [
    ([0,1,2,3],[]),
    ([4,0],[[1,2,3,4]]),
    ([0,4],[[1,2,3,4]]),
    ([],[[0,1,2,3]]),
    ([2,3],[[0,1]]),
    ([],[[0,1],[2,3]])]
def perm (a : U) : W := perms[a.val]?.getD []
def prodIdx (a b : U) : U := ((products[a.val]?.getD [])[b.val]?).getD 0
def baseAt (i : I) : Atom := bases[i.val]?.getD ([],[])
def plan : Plan where
  letters := perm
  mul := prodIdx
  base := baseAt
  onto := by decide +kernel
  fix4 := by decide +kernel
  fix5 := by decide +kernel
  no4 := by decide +kernel
  compose := by decide +kernel
  left := by decide +kernel
  good := by decide +kernel
def ws : List (List (List ℤ)) := [
    [
    [8,-8,-5,-5,5,5,8,-8,-8,8,8,-8,5,5,-8,8,-5,-5,-5,-5,8,-8,5,5],
    [-702,702,-1495,-3315,1495,3315,-2522,2522,2522,-2522,-2522,2522,1495,3315,702,-702,-3315,-1495,-1495,-3315,-702,702,3315,1495],
    [3328,-3328,1456,689,-1456,-689,2561,-2561,-2561,2561,2561,-2561,-1456,-689,-3328,3328,689,1456,1456,689,3328,-3328,-689,-1456],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [
    [6,-6,5,22,-5,-22,23,-23,-23,23,23,-23,-5,-22,-6,6,22,5,5,22,6,-6,-22,-5],
    [-3328,3328,-1053,-2639,1053,2639,-4914,4914,4914,-4914,-4914,4914,1053,2639,3328,-3328,-2639,-1053,-1053,-2639,-3328,3328,2639,1053],
    [-2652,2652,-1053,-3328,1053,3328,-4927,4927,4927,-4927,-4927,4927,1053,3328,2652,-2652,-3328,-1053,-1053,-3328,-2652,2652,3328,1053],
    [126,-126,0,0,0,0,126,-126,-126,126,126,-126,0,0,-126,126,0,0,0,0,126,-126,0,0],
    [18,-18,0,0,0,0,18,-18,-18,18,18,-18,0,0,-18,18,0,0,0,0,18,-18,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [
    [-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108,-108],
    [-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328],
    [-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328],
    [51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51],
    [128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128],
    [-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11,-11]],
    [
    [1,-60,1,-60,-59,-59,60,-1,61,-61,1,-60,60,-1,61,-61,1,-60,59,59,60,-1,60,-1],
    [2977,3172,2977,3172,2145,2145,832,1027,-195,195,-1027,-832,832,1027,-195,195,-1027,-832,-2145,-2145,-3172,-2977,-3172,-2977],
    [2314,3328,2314,3328,3107,3107,-793,221,-1014,1014,-221,793,-793,221,-1014,1014,-221,793,-3107,-3107,-3328,-2314,-3328,-2314],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [47,50,47,50,0,0,47,50,-3,3,-50,-47,47,50,-3,3,-50,-47,0,0,-50,-47,-50,-47],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [
    [256,175,81,-81,-175,-256,175,256,-175,-256,81,-81,-81,81,-256,-175,256,175,-256,-175,-81,81,175,256],
    [1170,1677,-507,507,-1677,-1170,1677,1170,-1677,-1170,-507,507,507,-507,-1170,-1677,1170,1677,-1170,-1677,507,-507,1677,1170],
    [-1014,533,-1547,1547,-533,1014,533,-1014,-533,1014,-1547,1547,1547,-1547,1014,-533,-1014,533,1014,-533,1547,-1547,533,-1014],
    [0,-30,30,-30,30,0,-30,0,30,0,30,-30,-30,30,0,30,0,-30,0,30,-30,30,-30,0],
    [-84,-84,0,0,84,84,-84,-84,84,84,0,0,0,0,84,84,-84,-84,84,84,0,0,-84,-84],
    [12,12,0,0,-12,-12,12,12,-12,-12,0,0,0,0,-12,-12,12,12,-12,-12,0,0,12,12]],
    [
    [-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42,-42],
    [-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328],
    [-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328,-3328],
    [58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    [111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111],
    [-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12]],
    [
    [1,-33,1,-33,-33,-33,34,0,34,-34,0,-34,34,0,34,-34,0,-34,33,33,33,-1,33,-1],
    [2340,3328,2340,3328,2184,2184,156,1144,-988,988,-1144,-156,156,1144,-988,988,-1144,-156,-2184,-2184,-3328,-2340,-3328,-2340],
    [2158,3302,2158,3302,2301,2301,-143,1001,-1144,1144,-1001,143,-143,1001,-1144,1144,-1001,143,-2301,-2301,-3302,-2158,-3302,-2158],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [52,51,52,51,0,0,52,51,1,-1,-51,-52,52,51,1,-1,-51,-52,0,0,-51,-52,-51,-52],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [
    [-256,-195,-61,61,195,256,-195,-256,195,256,-61,61,61,-61,256,195,-256,-195,256,195,61,-61,-195,-256],
    [-1716,-1313,-403,403,1313,1716,-1313,-1716,1313,1716,-403,403,403,-403,1716,1313,-1716,-1313,1716,1313,403,-403,-1313,-1716],
    [1547,442,1105,-1105,-442,-1547,442,1547,-442,-1547,1105,-1105,-1105,1105,-1547,-442,1547,442,-1547,-442,-1105,1105,442,1547],
    [0,18,-18,18,-18,0,18,0,-18,0,-18,18,18,-18,0,-18,0,18,0,-18,18,-18,18,0],
    [64,64,0,0,-64,-64,64,64,-64,-64,0,0,0,0,-64,-64,64,64,-64,-64,0,0,64,64],
    [-9,-9,0,0,9,9,-9,-9,9,9,0,0,0,0,9,9,-9,-9,9,9,0,0,-9,-9]],
    [
    [18,-18,18,39,-18,-39,39,-39,-39,39,39,-39,-18,-39,-18,18,39,18,18,39,18,-18,-39,-18],
    [-3328,3328,-2860,-2080,2860,2080,-2548,2548,2548,-2548,-2548,2548,2860,2080,3328,-3328,-2080,-2860,-2860,-2080,-3328,3328,2080,2860],
    [-2080,2080,-2860,-3328,2860,3328,-2548,2548,2548,-2548,-2548,2548,2860,3328,2080,-2080,-3328,-2860,-2860,-3328,-2080,2080,3328,2860],
    [110,-110,0,0,0,0,110,-110,-110,110,110,-110,0,0,-110,110,0,0,0,0,110,-110,0,0],
    [16,-16,0,0,0,0,16,-16,-16,16,16,-16,0,0,-16,16,0,0,0,0,16,-16,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def ys : List ℕ := [39984601937931965417408259085230815892340330557440,134763038386521025695422086198037111478159001436160,236628559718386850058555435283056592553654891852992,2141505970477821982833762143713876272022867919502336,3161936433568912131680451532828141170231521045531136,242104628114546402694186790973142074658070341526928,355046603406498494822465849395578207312693830931456,2361131638694318114777847451355040946808128335114240,1220683969631028685301173177385205063284923070916736]
def drows : Rows := fun k i a =>
  (((ws[k.val]?.getD [])[i.val]?.getD [])[a.val]?).getD 0
def dy (k : J) := ys[k.val]?.getD 0

end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def ds : List Dg := [
    [],[],[[0,0]],[[0,0],[1,1]],
    [[0,0,1,1]],[[0,1],[0,1]],[[0,1,0,1]],[[0,0],[1,2],[1,2]],
    [[0,0,1,1],[2,2]],[[0,0,1,1,2,2]],[[0,0,1,2],[1,2]],[[0,0,1,2,1,2]],
    [[0,0,1,2,2,1]],[[0,1],[0,2],[1,2]],[[0,1,0,1],[2,2]],[[0,1,0,2],[1,2]],
    [[0,1,0,2,1,2]],[[0,1,2],[0,1,2]],[[0,1,2],[0,2,1]],[[0,1,2,0,1,2]],
    [[0,0,1,1],[2,3],[2,3]],[[0,0,1,1,2,3],[2,3]],[[0,0,1,2],[1,2,3,3]],[[0,0,1,2],[1,3],[2,3]],
    [[0,0,1,2],[1,3,2,3]],[[0,0,1,2],[1,3,3,2]],[[0,0,1,2,1,3],[2,3]],[[0,0,1,2,3],[1,2,3]],
    [[0,0,1,2,3],[1,3,2]],[[0,0,1,2,3,1],[2,3]],[[0,0,1,2,3,1,2,3]],[[0,0,1,2,3,1,3,2]],
    [[0,0,1,2,3,2,3,1]],[[0,0,1,2,3,3,1,2]],[[0,0,1,2,3,3,2,1]],[[0,1],[0,1],[2,3],[2,3]],
    [[0,1],[0,1],[2,3],[2,3],[]],[[0,1],[0,2],[1,3],[2,3]],[[0,1],[0,2],[1,3],[2,3],[]],[[0,1,0,1],[2,3],[2,3]],
    [[0,1,0,1,2,3],[2,3]],[[0,1,0,1,2,3,2,3]],[[0,1,0,2],[1,3],[2,3]],[[0,1,0,2],[1,3,2,3]],
    [[0,1,0,2,1,3],[2,3]],[[0,1,0,2,1,3,2,3]],[[0,1,0,2,3],[1,2,3]],[[0,1,0,2,3],[1,3,2]],
    [[0,1,0,2,3,1,2,3]],[[0,1,0,2,3,1,3,2]],[[0,1,0,2,3,2],[1,3]],[[0,1,2],[0,1,3],[2,3]],
    [[0,1,2],[0,2,3],[1,3]],[[0,1,2,0,1,3],[2,3]],[[0,1,2,0,3,1,2,3]],[[0,1,2,0,3,2,1,3]],
    [[0,1,2,3],[0,1],[2,3]],[[0,1,2,3],[0,1],[2,3],[]],[[0,1,2,3],[0,1,2,3]],[[0,1,2,3],[0,1,2,3],[]],
    [[0,1,2,3],[0,1,3,2]],[[0,1,2,3],[0,1,3,2],[]],[[0,1,2,3],[0,2],[1,3]],[[0,1,2,3],[0,2],[1,3],[]],
    [[0,1,2,3],[0,3,2,1]],[[0,1,2,3],[0,3,2,1],[]],[[0,1,2,3,0,1,2,3]],[[0,0,1,2],[1,2,3,4],[3,4]],
    [[0,0,1,2],[1,3,2,4],[3,4]],[[0,0,1,2],[1,3,4,2],[3,4]],[[0,0,1,2,3,4],[1,2,3,4]],[[0,0,1,2,3,4],[1,2,4,3]],
    [[0,0,1,2,3,4],[1,3,2,4]],[[0,0,1,2,3,4],[1,4,2,3]],[[0,0,1,2,3,4],[1,4,3,2]],[[0,1,0,2],[1,2,3,4],[3,4]],
    [[0,1,0,2],[1,3,2,4],[3,4]],[[0,1,0,2,1,3,4],[2,3,4]],[[0,1,0,2,1,3,4],[2,4,3]],[[0,1,0,2,3,1,4,2,3,4]],
    [[0,1,0,2,3,1,4,3,2,4]],[[0,1,0,2,3,4],[1,2,3,4]],[[0,1,0,2,3,4],[1,2,4,3]],[[0,1,0,2,3,4],[1,3,4,2]],
    [[0,1,0,2,3,4],[1,4,3,2]],[[0,1,2,0,3,4],[1,2,3,4]],[[0,1,2,0,3,4],[1,2,4,3]],[[0,1,2,0,3,4],[1,3,2,4]],
    [[0,1,2,0,3,4],[1,4,3,2]],[[0,1,2,3],[0,1],[2,4],[3,4]],[[0,1,2,3],[0,1,2,4],[3,4]],[[0,1,2,3],[0,1,3,4],[2,4]],
    [[0,1,2,3],[0,1,4],[2,3,4]],[[0,1,2,3],[0,1,4],[2,4,3]],[[0,1,2,3],[0,2],[1,4],[3,4]],[[0,1,2,3],[0,2,1,4],[3,4]],
    [[0,1,2,3],[0,2,4],[1,3,4]],[[0,1,2,3],[0,3,2,4],[1,4]],[[0,1,2,3],[0,3,4],[1,4,2]],[[0,0,1,2],[1,3,4,5],[2,3,4,5]],
    [[0,0,1,2],[1,3,4,5],[2,3,5,4]],[[0,0,1,2],[1,3,4,5],[2,4,5,3]],[[0,0,1,2],[1,3,4,5],[2,5,3,4]],[[0,0,1,2],[1,3,4,5],[2,5,4,3]],
    [[0,1,0,2],[1,3,4,5],[2,3,4,5]],[[0,1,0,2],[1,3,4,5],[2,3,5,4]],[[0,1,0,2],[1,3,4,5],[2,4,5,3]],[[0,1,0,2],[1,3,4,5],[2,5,4,3]],
    [[0,1,0,2,3,1,4,5],[2,3,4,5]],[[0,1,0,2,3,1,4,5],[2,3,5,4]],[[0,1,0,2,3,1,4,5],[2,4,3,5]],[[0,1,0,2,3,1,4,5],[2,5,4,3]],
    [[0,1,2,3],[0,1,4,5],[2,3,4,5]],[[0,1,2,3],[0,1,4,5],[2,3,5,4]],[[0,1,2,3],[0,1,4,5],[2,4,3,5]],[[0,1,2,3],[0,1,4,5],[2,5,4,3]],
    [[0,1,2,3],[0,2,4,5],[1,3,5,4]],[[0,1,2,3],[0,2,4,5],[1,4,3,5]],[[0,1,2,3],[0,2,4,5],[1,5,3,4]],[[0,1,2,3],[0,3,4,5],[1,5,4,2]],
    [[0,1,2,3],[0,4,2,5],[1,4,3,5]],[[0,1,2,3,0,4,2,5],[1,3,5,4]]]
def steps : List Step := [
    (-204901988970747906678221033868142834615626466827555901735006371840,.double 0 [1,2] [[1,3,4,5],[2,5,4,3]],[(103,[0,1,2,3,4,5],false,[0,0,0]),(97,[5,1,4,2,3,0],false,[0,3,1])]),
    (-115621403318117539819959721195591691372004887321897558148975820800,.double 0 [1,2] [[1,3,4,5],[2,5,3,4]],[(102,[0,1,2,3,4,5],false,[0,0,0]),(91,[5,4,2,0,1,3],false,[1,1,2])]),
    (-70218678229019525244626180693984961139739773959131644179537199104,.double 0 [1,2] [[1,3,4,5],[2,4,5,3]],[(101,[0,1,2,3,4,5],false,[0,0,0]),(91,[5,2,4,3,0,1],false,[0,2,1])]),
    (-131096858282408908051065423565852815529637561591341677431107092480,.double 0 [1,2] [[1,3,4,5],[2,3,5,4]],[(100,[0,1,2,3,4,5],false,[0,0,0]),(95,[5,3,4,0,1,2],false,[0,1,1])]),
    (-14967666760168810169768443174665762814056765426953794379023515648,.double 0 [1,2] [[1,3,4,5],[2,3,4,5]],[(99,[0,1,2,3,4,5],false,[0,0,0]),(90,[5,3,4,0,1,2],false,[0,1,1])]),
    (-24916515930822129412751999771587707174194624858633509080668749824,.splice 4 [5,0,2] [1,3,5] [[0,1,2,3]],[(110,[2,4,3,5,1,0],false,[7,0]),(116,[0,1,2,3,4,5],false,[2,1,0]),(72,[1,3,2,4,5,0],false,[5,0]),(96,[0,1,2,3,5,4],false,[1,0,0])]),
    (1916655071601702262519384597814439013399586527587193006205288448,.short 0 1 [2,3,1,4,5] [[2,4,3,5]],[(110,[0,1,2,3,4,5],false,[0,0]),(87,[5,0,1,2,3,4],false,[0,0])]),
    (-540355119824536515154649810178854252101927292090551224832180224,.splice 2 [3,0,4] [5,0,1] [[1,3,5,4]],[(121,[0,1,2,3,4,5],false,[6,0]),(120,[2,5,0,1,3,4],false,[0,0,1]),(86,[0,1,5,2,3,4],false,[4,0]),(96,[4,1,5,2,0,3],false,[2,2,3])]),
    (540355119824536515154649810178854252101927292090551224832180224,.splice 1 [2,3,0] [4,3,5] [[0,2,4,5]],[(121,[5,0,4,2,1,3],false,[4,2]),(117,[0,1,2,3,4,5],false,[3,0,0]),(87,[3,5,2,0,4,1],false,[4,3]),(93,[0,5,1,4,2,3],false,[2,0,0])]),
    (-1297017083367190368988708924897088323555436499913625526030237696,.short 0 1 [2] [[1,3,4,5],[2,5,4,3]],[(107,[0,1,2,3,4,5],false,[0,0,0]),(97,[5,1,4,2,3,0],false,[0,3,1])]),
    (-1199808877440785474674381910849900770414814506605040917362638848,.short 0 1 [2] [[1,3,4,5],[2,4,5,3]],[(106,[0,1,2,3,4,5],false,[0,0,0]),(91,[5,2,4,3,0,1],false,[0,2,1])]),
    (-1902297451407627329324931458693355457288318504671876674948677632,.short 0 1 [2] [[1,3,4,5],[2,3,5,4]],[(105,[0,1,2,3,4,5],false,[0,0,0]),(95,[5,3,4,0,1,2],false,[0,1,1])]),
    (-758254823011002435931306152339254626657238868176802938254245888,.short 0 1 [2] [[1,3,4,5],[2,3,4,5]],[(104,[0,1,2,3,4,5],false,[0,0,0]),(90,[5,3,4,0,1,2],false,[0,1,1])]),
    (-9929403976028830533272493569657695306924166562764572879512846336,.splice 2 [3,0,1] [5,4,3] [[0,1,4,5]],[(109,[2,3,1,0,5,4],false,[7,0]),(115,[0,1,2,3,4,5],false,[2,0,0]),(71,[1,2,5,0,4,3],false,[5,0]),(93,[0,1,5,4,2,3],false,[1,1,0])]),
    (763800305848371579482499505358284254378782043289582529193295872,.short 0 1 [2,3,1,4,5] [[2,3,5,4]],[(109,[0,1,2,3,4,5],false,[0,0]),(86,[5,0,1,2,3,4],false,[0,0])]),
    (-237695319105708511295271828441526274628849659144901924205658112,.splice 4 [5,0,1] [2,3,5] [[0,1,2,3]],[(108,[2,3,4,5,1,0],false,[7,0]),(113,[0,1,2,3,4,5],false,[2,1,0]),(70,[1,2,3,4,5,0],false,[5,0]),(92,[0,1,2,3,5,4],false,[1,0,0])]),
    (18284255315823731638097832957040482663757666088069378785050624,.short 0 1 [2,3,1,4,5] [[2,3,4,5]],[(108,[0,1,2,3,4,5],false,[0,0]),(85,[5,0,1,2,3,4],false,[0,0])]),
    (-18645399889202742103908550177645956454596621142268167353691963392,.splice 0 [1,2,3] [3,4,5] [[1,5,4,2]],[(111,[1,4,5,0,2,3],false,[3,2]),(119,[0,1,2,3,4,5],false,[0,0,0]),(74,[5,3,4,0,1,2],false,[2,2]),(98,[5,0,3,4,2,1],false,[0,2,0])]),
    (1434261529938672469531426936741996650353586241712935950283997184,.short 0 1 [2,3,1,4,5] [[2,5,4,3]],[(111,[0,1,2,3,4,5],false,[0,0]),(88,[5,0,1,2,3,4],false,[0,0])]),
    (-115217588413592170015530324512657253354242741292349672706420736,.short 0 1 [2,3,4] [[1,4,3,2]],[(84,[0,1,2,3,4,5],false,[0,0]),(64,[4,0,1,2,3,5],false,[0,0])]),
    (9395521444307654908595920376614411442898633712057258301878272,.short 0 1 [2,3,4] [[1,3,4,2]],[(83,[0,1,2,3,4,5],false,[0,0]),(60,[4,2,3,0,1,5],false,[2,1])]),
    (14936786387729003351261477253389045950805522805130614487584768,.short 0 1 [2,3,4] [[1,2,4,3]],[(82,[0,1,2,3,4,5],false,[0,0]),(60,[4,0,1,2,3,5],false,[0,0])]),
    (-71067909158485980971565866888780105107312913640821724300496896,.short 0 1 [2,3,4] [[1,2,3,4]],[(81,[0,1,2,3,4,5],false,[0,0]),(58,[4,0,1,2,3,5],false,[0,0])]),
    (-3094085594068711846560779178679555165252538987183076178983628800,.splice 1 [2,0,3,4,0] [4,3,2] [],[(80,[4,1,0,2,3,5],true,[8]),(88,[0,3,4,1,2,5],false,[2,2]),(31,[1,4,0,2,3,5],false,[7]),(47,[0,4,1,2,3,5],false,[4,2])]),
    (238006584159131680504675321436888858865579922091005859921817600,.short 0 1 [2,3,1,4,3,2,4] [],[(80,[0,1,2,3,4,5],false,[0]),(55,[4,0,1,2,3,5],false,[0])]),
    (-1843365298871779296338070095917975459747946505752588567942541312,.splice 3 [4,0,1,2,0] [1,2,4] [],[(79,[4,3,2,1,0,5],true,[8]),(86,[0,1,2,3,4,5],false,[2,1]),(30,[1,2,3,4,0,5],false,[7]),(46,[0,2,3,4,1,5],false,[4,2])]),
    (141797330682444561256774622762921189211380500442506812918657024,.short 0 1 [2,3,1,4,2,3,4] [],[(79,[0,1,2,3,4,5],false,[0]),(54,[4,0,1,2,3,5],false,[0])]),
    (-454586983047261891569761599674402882612438431262929648312516608,.splice 0 [1,2] [3,4] [[1,3,2,4]],[(87,[0,1,2,3,4,5],false,[0,0]),(96,[4,0,2,1,3,5],false,[1,1,0]),(60,[4,1,2,3,0,5],false,[3,3]),(62,[4,0,2,1,3,5],false,[0,0,0])]),
    (-4244559269744794844558425507884397761229458199016105789386752,.splice 0 [1,2] [3,4] [[1,2,3,4]],[(85,[0,1,2,3,4,5],false,[0,0]),(92,[4,0,1,2,3,5],false,[1,1,0]),(58,[4,0,1,2,3,5],false,[0,0]),(56,[4,0,1,2,3,5],false,[0,0,0])]),
    (8681114023646441840720268745790321820409141035102961579566956544,.double 0 [1,2,3,4] [[1,4,3,2]],[(74,[0,1,2,3,4,5],false,[0,0]),(64,[4,0,1,2,3,5],false,[0,0])]),
    (13846706771828114306729664201656363269612975390211629940534329344,.double 0 [1,2,3,4] [[1,2,4,3]],[(71,[0,1,2,3,4,5],false,[0,0]),(60,[4,0,1,2,3,5],false,[0,0])]),
    (2144483841347968060491760524476717113426763923151119434547200000,.double 0 [1,2,3,4] [[1,4,2,3]],[(73,[0,1,2,3,4,5],false,[0,0]),(60,[4,3,0,1,2,5],false,[1,2])]),
    (-17455141019743908510741043070328028226726025380763520946445828096,.double 0 [1,2,3,4] [[1,3,2,4]],[(72,[0,1,2,3,4,5],false,[0,0]),(60,[4,1,2,3,0,5],false,[3,3])]),
    (-13969135477037224163465069271848147233385891268279737733028577280,.double 0 [1,2,3,4] [[1,2,3,4]],[(70,[0,1,2,3,4,5],false,[0,0]),(58,[4,0,1,2,3,5],false,[0,0])]),
    (-2512581493783335586609398486739086231583101553227374150733987840,.delta 1 4 [[0,1,2,3],[0,3,2,4]],[(97,[0,1,2,3,4,5],false,[0,0,0]),(64,[0,4,2,3,1,5],false,[0,0])]),
    (-10717053037266323786323621174873787518009257430551283185182834688,.delta 2 4 [[0,1,2,3],[0,1,3,4]],[(91,[0,1,2,3,4,5],false,[0,0,0]),(60,[0,1,4,3,2,5],false,[0,0])]),
    (2961311472426347548199091598357661712256038884063782479270395904,.delta 3 4 [[0,1,2,3],[0,2,1,4]],[(95,[0,1,2,3,4,5],false,[0,0,0]),(60,[1,2,3,4,0,5],false,[3,3])]),
    (5100463298576863691979643275711253618373885491483247486742577152,.delta 3 4 [[0,1,2,3],[0,1,2,4]],[(90,[0,1,2,3,4,5],false,[0,0,0]),(58,[0,1,2,4,3,5],false,[0,0])]),
    (11033719934098527705523846366156914525291952031685583308480577536,.delta 3 4 [[0,1,0,2],[1,2,3,4]],[(75,[0,1,2,3,4,5],false,[0,0,0]),(24,[3,1,2,4,0,5],false,[1,2])]),
    (2198294990427975639449581349261950550239277155300261273682313216,.delta 3 4 [[0,0,1,2],[1,2,3,4]],[(67,[0,1,2,3,4,5],false,[0,0,0]),(22,[0,1,2,4,3,5],false,[0,0])]),
    (576959805358701040627377878123121751017602971684506651455913984,.delta 3 4 [[0,1,0,2],[1,3,2,4]],[(76,[0,1,2,3,4,5],false,[0,0,0]),(43,[0,1,2,4,3,5],false,[0,0])]),
    (415701293243459115385606920442682547533946885100328571476901888,.delta 3 4 [[0,0,1,2],[1,3,2,4]],[(68,[0,1,2,3,4,5],false,[0,0,0]),(24,[0,1,2,4,3,5],false,[0,0])]),
    (9009214248622483798839175648174688435295642836514397789456171008,.delta 3 4 [[0,0,1,2],[1,3,4,2]],[(69,[0,1,2,3,4,5],false,[0,0,0]),(25,[0,1,2,4,3,5],false,[0,0])]),
    (-3520711431880249191584927652225682949964793958483623088712843264,.delta 3 4 [[0,1,2,3],[0,1],[2,4]],[(89,[0,1,2,3,4,5],false,[0,0,0,0]),(56,[0,1,2,4,3,5],false,[0,0,0])]),
    (722723252334649705437687758215708628186778873405693606406127616,.delta 3 4 [[0,1,2,3],[0,2],[1,4]],[(94,[0,1,2,3,4,5],false,[0,0,0,0]),(62,[0,1,2,4,3,5],false,[0,0,0])]),
    (-167661586717933821752104352847836447407539986976321815262154752,.splice 2 [3,0,1] [4,3] [[0,1,4]],[(77,[4,3,1,0,2,5],true,[5,0]),(93,[0,1,2,3,4,5],false,[2,0,0]),(27,[1,2,4,0,3,5],false,[4,0]),(51,[0,1,4,2,3,5],false,[1,1,0])]),
    (12897045132148755519392642526756649800579998998178601174011904,.short 0 1 [2,1,3,4] [[2,3,4]],[(77,[0,1,2,3,4,5],false,[0,0]),(46,[4,0,1,2,3,5],false,[0,0])]),
    (-332953569450048966141224110315106365260653948969074417030213632,.splice 0 [1,2,3] [3,4] [[1,4,2]],[(78,[1,3,4,0,2,5],false,[3,1]),(98,[0,1,2,3,4,5],false,[0,0,0]),(28,[4,2,3,0,1,5],false,[2,1]),(52,[4,2,0,1,3,5],false,[1,0,2])]),
    (25611813034619151241632623870392797327742611459159570540785664,.short 0 1 [2,1,3,4] [[2,4,3]],[(78,[0,1,2,3,4,5],false,[0,0]),(47,[4,0,1,2,3,5],false,[0,0])]),
    (-666754438661754293731285492393052591672493107536057163114643456,.loop [[0,1,2,3],[0,3,2,1]],[(65,[0,1,2,3,4,5],false,[0,0,0]),(64,[0,1,2,3,4,5],false,[0,0])]),
    (-74848839191544921798589575379657054658097702690546940070068224,.loop [[0,1,2,3],[0,1,3,2]],[(61,[0,1,2,3,4,5],false,[0,0,0]),(60,[0,1,2,3,4,5],false,[0,0])]),
    (32274516338796717773946373446779533359227438445430516402520064,.loop [[0,1,2,3],[0,1,2,3]],[(59,[0,1,2,3,4,5],false,[0,0,0]),(58,[0,1,2,3,4,5],false,[0,0])]),
    (534551020927369099857603004784652766270445554198858681215221760,.loop [[0,1,2,3],[0,1],[2,3]],[(57,[0,1,2,3,4,5],false,[0,0,0,0]),(56,[0,1,2,3,4,5],false,[0,0,0])]),
    (-235668427895210356993885567866324429599816786265449351714242560,.loop [[0,1,2,3],[0,2],[1,3]],[(63,[0,1,2,3,4,5],false,[0,0,0,0]),(62,[0,1,2,3,4,5],false,[0,0,0])]),
    (-81775017579155902373105733166879362194007212273714682616381440,.loop [[0,1],[0,1],[2,3],[2,3]],[(36,[0,1,2,3,4,5],false,[0,0,0,0,0]),(35,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (50277308273819565460989164396449194679834455382820187186069504,.loop [[0,1],[0,2],[1,3],[2,3]],[(38,[0,1,2,3,4,5],false,[0,0,0,0,0]),(37,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (-597818589058632643821646169778030555087501278722728941546299392,.double 0 [1,2,3,3,2,1] [],[(34,[0,1,2,3,4,5],false,[0]),(12,[3,2,1,0,4,5],false,[2])]),
    (-981583158643055132159122076334378569846594384016790941393162240,.double 0 [1,2,3,2,3,1] [],[(32,[0,1,2,3,4,5],false,[0]),(11,[3,0,1,2,4,5],false,[5])]),
    (-41085457325554695141663502144454263668222192747382237655089152,.double 0 [1,2,3,3,1,2] [],[(33,[0,1,2,3,4,5],false,[0]),(11,[3,1,2,0,4,5],false,[2])]),
    (653851308868672485605708632871423949497530300591338194531536896,.double 0 [1,2,3,1,3,2] [],[(31,[0,1,2,3,4,5],false,[0]),(16,[3,1,2,0,4,5],false,[2])]),
    (723398890237412850517994109585407865098768624697016604943654912,.double 0 [1,2,3,1,2,3] [],[(30,[0,1,2,3,4,5],false,[0]),(19,[3,0,1,2,4,5],false,[0])]),
    (-5383335427452685921659595427161751937565522633231286460830208,.short 0 1 [1,2,3,2,3] [],[(41,[0,1,2,3,4,5],false,[0]),(11,[3,0,1,2,4,5],false,[0])]),
    (-569855322561224557002229621884318671806387805215013179253760,.short 0 1 [2,3,1,3,2] [],[(49,[0,1,2,3,4,5],false,[0]),(16,[3,1,2,0,4,5],false,[2])]),
    (-219737150015218924987896432577348343786538567531702097966080,.short 0 1 [2,1,3,2,3] [],[(45,[0,1,2,3,4,5],false,[0]),(16,[3,0,1,2,4,5],false,[0])]),
    (26562114926063997468293987447460788962369783161042512170484736,.short 0 1 [2,3,1,2,3] [],[(48,[0,1,2,3,4,5],false,[0]),(19,[3,0,1,2,4,5],false,[0])]),
    (-253384418927535755851763994463323281304448102634232038807433216,.splice 0 [1,2] [3,2,1,3] [],[(55,[0,1,2,3,4,5],false,[0]),(47,[1,3,2,0,4,5],false,[0,4]),(16,[3,2,0,1,4,5],false,[1]),(10,[3,2,1,0,4,5],false,[1,3])]),
    (13728205913989927167235991325329200965252228664272055578267648,.short 0 1 [2,3] [[1,3,2]],[(47,[0,1,2,3,4,5],false,[0,0]),(18,[3,0,1,2,4,5],false,[0,0])]),
    (-237489547147986407069627251026553941445752903966441341483821056,.splice 0 [1,2] [3,1,2,3] [],[(54,[0,1,2,3,4,5],false,[0]),(46,[1,2,3,0,4,5],false,[0,4]),(19,[3,0,1,2,4,5],false,[0]),(10,[3,1,2,0,4,5],false,[0,3])]),
    (14974555495512449192619742215547402911798456262975888330589184,.short 0 1 [2,3] [[1,2,3]],[(46,[0,1,2,3,4,5],false,[0,0]),(17,[3,0,1,2,4,5],false,[0,0])]),
    (-73868166226496849999316691213472676485052601314846087466248192,.splice 0 [1,2,3] [1,2,3] [],[(66,[0,1,2,3,4,5],false,[0]),(58,[0,1,2,3,4,5],false,[0,0]),(19,[3,0,1,2,4,5],false,[0]),(17,[3,0,1,2,4,5],false,[0,0])]),
    (129249448178537425358068049010789704529679952496684067075825152,.splice 0 [1,2,3] [3,2,1] [],[(49,[1,3,2,0,4,5],false,[3]),(64,[0,1,2,3,4,5],false,[0,0]),(12,[3,2,1,0,4,5],false,[2]),(18,[3,0,1,2,4,5],false,[0,2])]),
    (-207198408610198912801354691483177396659194720618402156353071104,.splice 2 [3,0,1] [0,1,3] [],[(48,[2,3,1,0,4,5],false,[7]),(60,[0,1,2,3,4,5],false,[2,1]),(11,[1,2,3,0,4,5],false,[5]),(17,[1,2,3,0,4,5],false,[0,2])]),
    (826547545209719231880940369134271334343904696399889194593828864,.delta 2 3 [[0,0,1,2,3,1]],[(29,[0,1,2,3,4,5],false,[0,0]),(12,[0,1,3,2,4,5],false,[0])]),
    (540494605320077165874586472504135700550051863417362565429092352,.delta 2 3 [[0,1,0,1,2,3]],[(40,[0,1,2,3,4,5],false,[0,0]),(11,[1,2,3,0,4,5],false,[4])]),
    (-134309889748060619703364493224135928307147655745634852349132800,.delta 2 3 [[0,0,1,2,1,3]],[(26,[0,1,2,3,4,5],false,[0,0]),(11,[0,1,3,2,4,5],false,[0])]),
    (-137179120980074896082681003179907951713668927385922935285334016,.delta 2 3 [[0,1,0,2,1,3]],[(44,[0,1,2,3,4,5],false,[0,0]),(16,[0,1,3,2,4,5],false,[0])]),
    (-236910056833716426589877645824713276461724389906132696409956352,.delta 1 3 [[0,1,0,2,3,2]],[(50,[0,1,2,3,4,5],false,[0,0]),(16,[0,3,2,1,4,5],false,[0])]),
    (-231691396563476653308279412289060433853586239012622883766001664,.delta 2 3 [[0,1,2,0,1,3]],[(53,[0,1,2,3,4,5],false,[0,0]),(19,[0,1,3,2,4,5],false,[0])]),
    (-291165654329762054994572593816426584179714404755053965337026560,.delta 2 3 [[0,0,1,1,2,3]],[(21,[0,1,2,3,4,5],false,[0,0]),(9,[0,1,3,2,4,5],false,[0])]),
    (-551253004119018163784084647255066864703502653212500310884114432,.delta 2 3 [[0,1,2,3],[0,1]],[(56,[0,1,2,3,4,5],false,[0,0,0]),(10,[1,2,3,0,4,5],false,[2,0])]),
    (40179844591427326064713923888827910409201214352368909978468352,.delta 1 3 [[0,1,2,3],[0,2]],[(62,[0,1,2,3,4,5],false,[0,0,0]),(15,[2,3,1,0,4,5],false,[1,1])]),
    (-102875452128305426303508125883370197180312683129955306954921984,.delta 2 3 [[0,0,1,1],[2,3]],[(20,[0,1,2,3,4,5],false,[0,0,0]),(8,[0,1,3,2,4,5],false,[0,0])]),
    (-101701291483311064747694466702895494123681505603309325216225280,.delta 2 3 [[0,1,0,1],[2,3]],[(39,[0,1,2,3,4,5],false,[0,0,0]),(14,[0,1,3,2,4,5],false,[0,0])]),
    (49434544942087847049047920335859506130745092626715363808747520,.delta 2 3 [[0,0,1,2],[1,3]],[(23,[0,1,2,3,4,5],false,[0,0,0]),(10,[0,1,3,2,4,5],false,[0,0])]),
    (47252669158041191965421106088581980995722582683988810109919232,.delta 2 3 [[0,1,0,2],[1,3]],[(42,[0,1,2,3,4,5],false,[0,0,0]),(15,[0,1,3,2,4,5],false,[0,0])]),
    (49765618699549926585769084140964325324528138704230939275132928,.delta 2 3 [[0,1],[0,1],[2,3]],[(35,[2,3,0,1,4,5],false,[0,0,0,0]),(7,[1,2,3,0,4,5],false,[0,0,0])]),
    (-16687739670216475011666086096452330898061756621014211682959360,.delta 2 3 [[0,1],[0,2],[1,3]],[(37,[2,3,0,1,4,5],false,[0,0,1,1]),(13,[0,1,3,2,4,5],false,[0,0,0])]),
    (15727226960634597281469029239834611363771839171409219615326208,.short 3 2 [1] [[0,0,1,2]],[(24,[0,1,2,3,4,5],false,[3,0]),(10,[0,1,2,3,4,5],false,[1,0])]),
    (314042141489710805635654478465992935748468165042894467668901888,.double 3 [1,2] [[0,0,1,2]],[(22,[3,1,2,0,4,5],false,[0,2]),(10,[0,1,2,3,4,5],false,[0,0])]),
    (792527205163050879982661920498793614035168917149047598153728,.short 3 2 [1] [[0,1,0,2]],[(43,[3,2,1,0,4,5],false,[0,3]),(15,[0,1,2,3,4,5],false,[1,0])]),
    (1287030606946069114119882235453526919327948976644913969922310144,.double 3 [2,1] [[0,0,1,2]],[(25,[3,2,1,0,4,5],false,[0,3]),(10,[0,1,2,3,4,5],false,[1,0])]),
    (-23951655245419117393157764692548063915362855282331687894593536,.double 0 [1,2,3] [[1,2,3]],[(27,[0,1,2,3,4,5],false,[0,0]),(17,[3,0,1,2,4,5],false,[0,0])]),
    (-12897045132148755519392642526756649800579998998178601174011904,.delta 2 3 [[0,1,2],[0,1,3]],[(51,[0,1,2,3,4,5],false,[0,0,0]),(17,[0,1,3,2,4,5],false,[0,0])]),
    (-47564795635721280877317730045015195037236278424153488147173376,.double 0 [1,2,3] [[1,3,2]],[(28,[0,1,2,3,4,5],false,[0,0]),(18,[3,0,1,2,4,5],false,[0,0])]),
    (-25611813034619151241632623870392797327742611459159570540785664,.delta 1 3 [[0,1,2],[0,2,3]],[(52,[0,1,2,3,4,5],false,[0,0,0]),(18,[0,3,2,1,4,5],false,[0,0])]),
    (51139772047089144773908892623861497683726195739120617160479232,.double 0 [1,2,2,1] [],[(12,[0,1,2,3,4,5],false,[0]),(4,[2,1,0,3,4,5],false,[1])]),
    (-84599840803760957042793669616293589230827088068843186357952000,.double 0 [1,2,1,2] [],[(11,[0,1,2,3,4,5],false,[0]),(6,[2,0,1,3,4,5],false,[0])]),
    (816717312144920812855757337416353092073254786598195964872128,.short 0 1 [2,1,2] [],[(16,[0,1,2,3,4,5],false,[0]),(6,[2,0,1,3,4,5],false,[0])]),
    (-17175377884308909839211976878294519858348639205745030912558208,.splice 0 [1,2] [1,2] [],[(19,[0,1,2,3,4,5],false,[0]),(17,[0,1,2,3,4,5],false,[0,0]),(6,[2,0,1,3,4,5],false,[0]),(5,[2,0,1,3,4,5],false,[0,0])]),
    (-5222341240304634077235347369419462683748500759172794864187392,.delta 1 2 [[0,0,1,2]],[(10,[0,1,2,3,4,5],false,[0,0]),(4,[0,2,1,3,4,5],false,[0])]),
    (-9540000264167319195571963069531677309663299463398703240672192,.splice 0 [1,2] [2,1] [],[(16,[1,2,0,3,4,5],false,[2]),(18,[0,1,2,3,4,5],false,[0,0]),(4,[2,1,0,3,4,5],false,[1]),(5,[2,0,1,3,4,5],false,[0,1])]),
    (-41595093475680293570653227688060940597102057822150566476718080,.double 0 [1,1,2,2] [],[(9,[0,1,2,3,4,5],false,[0]),(4,[2,0,1,3,4,5],false,[0])]),
    (4104141840573640783913889799689366615493194892226821028290560,.delta 1 2 [[0,1,0,2]],[(15,[0,1,2,3,4,5],false,[0,0]),(6,[0,2,1,3,4,5],false,[0])]),
    (-102875452128305426303508125883370197180312683129955306954921984,.diag 2 [[0,0,1,1]],[(8,[0,1,2,3,4,5],false,[0,0]),(4,[0,1,2,3,4,5],false,[0])]),
    (-101701291483311064747694466702895494123681505603309325216225280,.diag 2 [[0,1,0,1]],[(14,[0,1,2,3,4,5],false,[0,0]),(6,[0,1,2,3,4,5],false,[0])]),
    (3828124515349994352751468010843409640348318361863918405779456,.delta 1 2 [[0,0],[1,2]],[(7,[0,1,2,3,4,5],false,[0,0,0]),(3,[0,2,1,3,4,5],false,[0,0])]),
    (-1283672282324344231666622007419410069081673586231862437150720,.delta 1 2 [[0,1],[0,2]],[(13,[2,0,1,3,4,5],false,[0,1,1]),(5,[0,2,1,3,4,5],false,[0,0])]),
    (-15441873580195504053294253055217254298157192205079536339431488,.double 0 [1,1] [],[(4,[0,1,2,3,4,5],false,[0]),(2,[1,0,2,3,4,5],false,[0])]),
    (-322103314221207260712340369377331620269936804683232346082344,.short 0 1 [1] [],[(6,[0,1,2,3,4,5],false,[0]),(2,[1,0,2,3,4,5],false,[0])]),
    (-2153773110061582558957735535018892864391816327336584353106240,.delta 0 1 [[0,1]],[(5,[0,1,2,3,4,5],false,[0,0]),(2,[1,0,2,3,4,5],false,[0])]),
    (3828124515349994352751468010843409640348318361863918405779456,.diag 1 [[0,0]],[(3,[1,0,2,3,4,5],false,[0,0]),(2,[0,1,2,3,4,5],false,[0])]),
    (82920336604819951130115303832522149406592430826788594782520,.diag 0 [],[(2,[0,1,2,3,4,5],false,[0]),(0,[0,1,2,3,4,5],false,[])])]
def tags : List Tag := [
    (34,[0,1,2,3,4,5],false,[3]),(32,[0,1,3,2,4,5],false,[3]),(33,[0,2,1,3,4,5],false,[3]),(31,[0,1,2,3,4,5],true,[3]),
    (31,[0,2,3,1,4,5],false,[3]),(30,[0,3,2,1,4,5],false,[3]),(32,[3,2,1,0,4,5],false,[7]),(41,[1,0,3,2,4,5],false,[2]),
    (31,[1,3,2,0,4,5],true,[7]),(49,[1,0,2,3,4,5],false,[2]),(45,[1,0,3,2,4,5],false,[2]),(48,[1,0,3,2,4,5],false,[2]),
    (31,[3,2,1,0,4,5],false,[7]),(45,[3,1,2,0,4,5],false,[6]),(30,[3,2,1,0,4,5],false,[7]),(48,[1,3,2,0,4,5],false,[6]),
    (55,[2,1,0,3,4,5],false,[1]),(54,[2,1,0,3,4,5],false,[1]),(49,[0,2,3,1,4,5],false,[3]),(48,[0,3,2,1,4,5],false,[3]),
    (48,[3,2,0,1,4,5],false,[7]),(54,[1,0,3,2,4,5],false,[2]),(54,[0,3,2,1,4,5],false,[3]),(66,[3,2,1,0,4,5],false,[0]),
    (84,[0,4,3,2,5,1],false,[3,3]),(83,[0,2,3,4,5,1],true,[0,0]),(83,[0,4,3,2,5,1],false,[3,3]),(82,[0,2,3,4,5,1],true,[0,0]),
    (82,[0,4,3,2,5,1],false,[3,3]),(81,[0,4,3,2,5,1],false,[3,3]),(88,[1,0,4,3,5,2],false,[0,2]),(86,[3,0,2,1,5,4],false,[1,5]),
    (87,[1,0,4,3,5,2],false,[1,2]),(86,[1,0,4,3,5,2],false,[2,2]),(87,[3,0,2,1,5,4],false,[0,5]),(85,[1,0,4,3,5,2],false,[2,2]),
    (84,[3,2,0,1,5,4],false,[2,5]),(82,[3,2,0,1,5,4],false,[1,5]),(83,[3,4,0,1,5,2],true,[1,4]),(83,[3,2,0,1,5,4],false,[1,5]),
    (82,[3,4,0,1,5,2],true,[3,4]),(81,[3,2,0,1,5,4],false,[0,5]),(74,[3,2,1,0,5,4],false,[2,5]),(71,[3,2,1,0,5,4],false,[1,5]),
    (73,[3,2,1,0,5,4],false,[2,5]),(71,[2,3,4,0,5,1],true,[0,5]),(72,[3,2,1,0,5,4],false,[0,5]),(70,[3,2,1,0,5,4],false,[0,5]),
    (74,[0,4,3,2,5,1],false,[3,3]),(73,[0,4,3,2,5,1],false,[3,3]),(71,[0,1,2,3,5,4],true,[2,1]),(72,[0,4,3,2,5,1],false,[3,3]),
    (71,[0,4,3,2,5,1],false,[3,3]),(70,[0,4,3,2,5,1],false,[3,3]),(84,[1,0,4,3,5,2],false,[0,2]),(83,[1,0,4,3,5,2],false,[0,2]),
    (82,[1,0,2,3,5,4],true,[2,1]),(82,[1,0,4,3,5,2],false,[2,2]),(83,[1,0,2,3,5,4],true,[2,1]),(81,[1,0,4,3,5,2],false,[2,2]),
    (88,[2,1,0,4,5,3],false,[1,1]),(87,[2,1,0,4,5,3],false,[2,1]),(86,[2,1,0,4,5,3],false,[0,1]),(87,[4,3,0,2,5,1],false,[3,4]),
    (86,[4,3,0,2,5,1],false,[3,4]),(85,[2,1,0,4,5,3],false,[1,1]),(84,[4,3,2,0,5,1],false,[3,4]),(83,[2,3,4,0,5,1],true,[0,5]),
    (83,[4,3,2,0,5,1],false,[3,4]),(82,[2,3,4,0,5,1],true,[0,5]),(82,[4,3,2,0,5,1],false,[3,4]),(81,[4,3,2,0,5,1],false,[3,4]),
    (64,[0,1,2,3,4,5],false,[0,3]),(60,[2,3,1,0,4,5],false,[2,0]),(60,[3,1,0,2,4,5],false,[1,1]),(60,[1,0,2,3,4,5],false,[3,2]),
    (60,[0,2,3,1,4,5],false,[0,3]),(58,[0,3,2,1,4,5],false,[0,3]),(60,[1,0,2,3,4,5],false,[0,2]),(58,[1,0,3,2,4,5],false,[0,2]),
    (60,[0,2,3,1,4,5],false,[2,3]),(64,[3,0,1,2,4,5],false,[0,2]),(60,[3,1,0,2,4,5],false,[3,1]),(60,[2,3,1,0,4,5],false,[1,0]),
    (60,[2,3,1,0,4,5],false,[3,0]),(60,[0,2,3,1,4,5],false,[1,3]),(58,[2,1,0,3,4,5],false,[0,1]),(60,[3,1,0,2,4,5],false,[0,1]),
    (64,[2,3,0,1,4,5],false,[0,1]),(60,[1,0,2,3,4,5],false,[2,2]),(64,[1,2,3,0,4,5],false,[0,0]),(60,[3,1,0,2,4,5],false,[2,1]),
    (60,[1,0,2,3,4,5],false,[1,2]),(60,[0,2,3,1,4,5],false,[3,3]),(60,[2,3,1,0,4,5],false,[0,0]),(58,[3,2,1,0,4,5],false,[0,0]),
    (29,[3,2,1,0,4,5],false,[1,5]),(40,[3,2,1,0,4,5],false,[1,4]),(26,[2,1,3,0,4,5],true,[1,5]),(44,[3,1,2,0,4,5],false,[1,4]),
    (50,[1,0,2,3,4,5],false,[0,2]),(53,[2,1,0,3,4,5],false,[0,1]),(29,[3,2,1,0,4,5],false,[0,5]),(40,[3,2,1,0,4,5],false,[0,4]),
    (21,[0,3,2,1,4,5],false,[1,3]),(40,[0,3,2,1,4,5],false,[1,3]),(26,[0,3,1,2,4,5],false,[1,3]),(44,[0,3,1,2,4,5],false,[1,3]),
    (26,[2,1,3,0,4,5],true,[0,5]),(44,[3,1,2,0,4,5],false,[0,4]),(21,[0,3,2,1,4,5],false,[0,3]),(40,[0,3,2,1,4,5],false,[0,3]),
    (29,[0,1,3,2,4,5],false,[1,3]),(40,[1,0,3,2,4,5],false,[1,2]),(50,[1,0,2,3,4,5],false,[1,2]),(53,[2,1,0,3,4,5],false,[1,1]),
    (26,[0,3,1,2,4,5],false,[0,3]),(44,[0,3,1,2,4,5],false,[0,3]),(29,[0,1,3,2,4,5],false,[0,3]),(40,[1,0,3,2,4,5],false,[0,2]),
    (56,[3,2,1,0,4,5],false,[1,1,0]),(56,[3,2,1,0,4,5],false,[1,0,0]),(62,[3,2,1,0,4,5],false,[1,1,0]),(62,[3,2,1,0,4,5],false,[1,0,0]),
    (56,[2,1,0,3,4,5],false,[0,1,1]),(56,[2,1,0,3,4,5],false,[0,0,1]),(56,[3,2,1,0,4,5],false,[0,1,0]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (56,[2,1,0,3,4,5],false,[1,0,1]),(56,[2,1,0,3,4,5],false,[1,1,1]),(62,[3,2,1,0,4,5],false,[1,1,0]),(62,[3,2,1,0,4,5],false,[1,0,0]),
    (62,[3,2,1,0,4,5],false,[0,1,0]),(62,[3,2,1,0,4,5],false,[0,0,0]),(56,[2,1,0,3,4,5],false,[0,0,1]),(56,[2,1,0,3,4,5],false,[0,1,1]),
    (56,[3,2,1,0,4,5],false,[1,1,0]),(56,[3,2,1,0,4,5],false,[1,0,0]),(56,[2,1,0,3,4,5],false,[1,1,1]),(56,[2,1,0,3,4,5],false,[1,0,1]),
    (62,[3,2,1,0,4,5],false,[0,1,0]),(62,[3,2,1,0,4,5],false,[0,0,0]),(56,[3,2,1,0,4,5],false,[0,1,0]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (84,[0,2,3,4,1,5],false,[0,0]),(83,[0,2,4,3,1,5],false,[0,0]),(83,[0,3,4,2,1,5],true,[3,3]),(82,[0,2,4,3,1,5],true,[3,3]),
    (82,[0,3,4,2,1,5],false,[0,0]),(81,[0,4,3,2,1,5],false,[0,0]),(88,[0,2,3,4,1,5],false,[0,0]),(86,[0,4,2,1,3,5],false,[1,3]),
    (84,[0,3,4,1,2,5],false,[1,4]),(74,[0,2,3,4,1,5],false,[0,5]),(82,[0,3,1,2,4,5],true,[1,5]),(71,[0,3,1,2,4,5],true,[1,5]),
    (87,[0,1,4,2,3,5],false,[3,3]),(87,[0,4,2,3,1,5],false,[0,0]),(83,[0,4,3,1,2,5],false,[1,4]),(73,[0,3,2,4,1,5],false,[0,5]),
    (82,[0,1,3,4,2,5],false,[3,4]),(72,[0,4,2,3,1,5],false,[0,5]),(86,[0,3,4,2,1,5],false,[0,0]),(85,[0,4,3,2,1,5],false,[0,0]),
    (83,[0,2,1,3,4,5],true,[1,5]),(71,[0,3,4,2,1,5],false,[0,5]),(81,[0,1,4,3,2,5],false,[3,4]),(70,[0,4,3,2,1,5],false,[0,5]),
    (103,[0,5,4,3,1,2],false,[0,3,3]),(102,[0,5,4,3,1,2],false,[0,3,3]),(101,[0,5,4,3,1,2],false,[0,3,3]),(100,[0,3,5,4,2,1],true,[3,0,3]),
    (100,[0,5,4,3,1,2],false,[0,3,3]),(99,[0,5,4,3,1,2],false,[0,3,3]),(116,[2,1,4,5,3,0],false,[3,3,2]),(114,[3,4,1,0,5,2],false,[1,1,2]),
    (117,[3,4,2,0,5,1],false,[1,2,2]),(116,[1,0,5,4,2,3],false,[3,2,3]),(118,[1,4,2,0,5,3],false,[1,0,0]),(114,[4,2,1,0,3,5],false,[1,0,3]),
    (117,[5,0,3,2,1,4],false,[3,1,1]),(118,[5,2,1,0,3,4],false,[1,1,3]),(120,[5,3,2,1,0,4],false,[0,2,1]),(118,[4,0,3,2,1,5],false,[3,0,1]),
    (120,[4,2,1,0,3,5],false,[1,0,3]),(117,[4,2,1,0,3,5],false,[1,0,3]),(116,[3,5,4,2,0,1],false,[0,3,1]),(114,[5,1,0,3,2,4],false,[2,1,1]),
    (118,[3,2,0,5,4,1],false,[2,2,2]),(116,[0,4,5,3,1,2],false,[0,2,0]),(117,[1,2,0,5,4,3],false,[2,0,0]),(114,[2,1,0,5,4,3],false,[2,0,0]),
    (107,[0,5,4,3,1,2],false,[0,3,0]),(106,[0,3,5,4,2,1],false,[0,3,2]),(106,[0,5,4,3,1,2],false,[0,3,0]),(105,[0,3,4,5,1,2],true,[3,0,1]),
    (105,[0,5,4,3,1,2],false,[0,3,0]),(104,[0,5,4,3,1,2],false,[0,3,0]),(115,[1,5,2,3,4,0],false,[2,3,3]),(113,[3,4,1,0,5,2],false,[1,1,3]),
    (116,[3,4,2,0,5,1],false,[1,2,3]),(119,[5,3,2,1,0,4],false,[0,1,1]),(116,[2,5,3,1,4,0],false,[1,3,3]),(115,[4,2,1,0,3,5],false,[1,0,2]),
    (114,[1,2,5,3,4,0],false,[3,3,3]),(114,[1,5,3,4,2,0],false,[0,3,3]),(117,[5,3,2,1,0,4],false,[0,2,1]),(116,[4,0,3,2,1,5],false,[3,0,1]),
    (118,[5,3,2,1,0,4],false,[0,0,1]),(116,[5,3,2,1,0,4],false,[0,0,1]),(113,[3,5,4,1,0,2],false,[0,3,1]),(112,[5,3,2,1,0,4],false,[0,1,1]),
    (114,[5,3,2,1,0,4],false,[0,2,1]),(115,[5,3,2,1,0,4],false,[0,1,1]),(114,[3,5,4,1,0,2],false,[0,3,1]),(113,[5,3,2,1,0,4],false,[0,0,1]),
    (97,[4,0,3,2,1,5],false,[3,1,1]),(91,[2,3,1,0,4,5],false,[1,2,0]),(91,[4,1,0,3,2,5],false,[2,1,1]),(95,[4,0,1,2,3,5],true,[0,0,0]),
    (95,[4,2,1,0,3,5],false,[1,1,1]),(90,[4,2,1,0,3,5],false,[1,1,1]),(95,[4,0,1,2,3,5],true,[0,3,0]),(90,[4,2,1,0,3,5],false,[1,2,1]),
    (95,[4,2,1,0,3,5],false,[1,3,1]),(97,[4,0,3,2,1,5],false,[3,0,1]),(91,[4,1,0,3,2,5],false,[2,3,1]),(91,[2,3,1,0,4,5],false,[1,1,0]),
    (91,[2,3,1,0,4,5],false,[1,3,0]),(95,[4,2,1,0,3,5],false,[1,2,1]),(90,[4,2,1,0,3,5],false,[1,3,1]),(91,[4,1,0,3,2,5],false,[2,0,1]),
    (97,[4,0,3,2,1,5],false,[3,3,1]),(95,[4,0,1,2,3,5],true,[0,1,0]),(97,[4,0,3,2,1,5],false,[3,2,1]),(91,[4,1,0,3,2,5],false,[2,2,1]),
    (95,[4,0,1,2,3,5],true,[0,2,0]),(95,[4,2,1,0,3,5],false,[1,0,1]),(91,[2,3,1,0,4,5],false,[1,0,0]),(90,[4,2,1,0,3,5],false,[1,0,1]),
    (95,[4,3,2,1,0,5],false,[0,1,1]),(90,[4,3,2,1,0,5],false,[0,1,1]),(95,[4,2,3,0,1,5],true,[2,0,0]),(91,[4,3,2,1,0,5],false,[0,1,1]),
    (97,[4,3,2,1,0,5],false,[0,1,1]),(91,[2,1,0,4,3,5],false,[2,0,2]),(95,[4,3,2,1,0,5],false,[0,0,1]),(90,[4,3,2,1,0,5],false,[0,0,1]),
    (75,[0,4,3,2,1,5],false,[0,1,0]),(67,[0,4,3,2,1,5],false,[0,1,3]),(76,[0,4,2,3,1,5],false,[0,1,0]),(68,[0,4,2,3,1,5],false,[0,1,3]),
    (95,[4,2,3,0,1,5],true,[2,1,0]),(91,[4,3,2,1,0,5],false,[0,0,1]),(75,[0,4,3,2,1,5],false,[0,0,0]),(67,[0,4,3,2,1,5],false,[0,0,3]),
    (75,[0,1,4,3,2,5],false,[3,1,2]),(69,[0,2,4,3,1,5],false,[0,1,3]),(97,[4,3,2,1,0,5],false,[0,0,1]),(91,[2,1,0,4,3,5],false,[2,1,2]),
    (76,[0,4,2,3,1,5],false,[0,0,0]),(68,[0,4,2,3,1,5],false,[0,0,3]),(75,[0,1,4,3,2,5],false,[3,0,2]),(69,[0,2,4,3,1,5],false,[0,0,3]),
    (89,[4,2,1,0,3,5],false,[1,1,1,1]),(89,[4,2,1,0,3,5],false,[1,1,0,1]),(94,[4,2,1,0,3,5],false,[1,1,1,1]),(94,[4,2,1,0,3,5],false,[1,1,0,1]),
    (89,[4,1,0,3,2,5],false,[2,1,1,1]),(89,[4,1,0,3,2,5],false,[2,1,0,1]),(89,[4,2,1,0,3,5],false,[1,0,1,1]),(89,[4,2,1,0,3,5],false,[1,0,0,1]),
    (89,[4,1,0,3,2,5],false,[2,1,1,1]),(89,[4,1,0,3,2,5],false,[2,1,0,1]),(94,[4,2,1,0,3,5],false,[1,1,1,1]),(94,[4,2,1,0,3,5],false,[1,1,0,1]),
    (94,[4,2,1,0,3,5],false,[1,0,1,1]),(94,[4,2,1,0,3,5],false,[1,0,0,1]),(89,[4,1,0,3,2,5],false,[2,0,1,1]),(89,[4,1,0,3,2,5],false,[2,0,0,1]),
    (89,[4,2,1,0,3,5],false,[1,1,1,1]),(89,[4,2,1,0,3,5],false,[1,1,0,1]),(89,[4,1,0,3,2,5],false,[2,0,1,1]),(89,[4,1,0,3,2,5],false,[2,0,0,1]),
    (94,[4,2,1,0,3,5],false,[1,0,1,1]),(94,[4,2,1,0,3,5],false,[1,0,0,1]),(89,[4,2,1,0,3,5],false,[1,0,1,1]),(89,[4,2,1,0,3,5],false,[1,0,0,1]),
    (74,[0,1,2,3,4,5],false,[3,1]),(73,[0,1,3,2,4,5],false,[3,1]),(71,[0,2,1,3,4,5],false,[2,1]),(71,[0,2,4,3,1,5],true,[3,3]),
    (72,[0,2,3,1,4,5],false,[1,1]),(70,[0,3,2,1,4,5],false,[1,1]),(84,[0,1,2,3,4,5],false,[3,1]),(83,[0,1,3,4,2,5],true,[0,2]),
    (88,[0,1,2,3,4,5],false,[3,1]),(84,[0,2,3,4,1,5],false,[0,5]),(87,[0,3,1,4,2,5],false,[2,4]),(83,[0,2,4,3,1,5],false,[0,5]),
    (82,[0,2,1,3,4,5],false,[2,1]),(83,[0,3,1,2,4,5],false,[2,1]),(86,[0,2,1,3,4,5],false,[2,1]),(83,[0,3,4,2,1,5],true,[3,4]),
    (86,[0,1,3,4,2,5],false,[3,4]),(82,[0,2,4,3,1,5],true,[3,4]),(82,[0,4,3,1,2,5],true,[2,2]),(81,[0,3,2,1,4,5],false,[1,1]),
    (87,[0,2,3,1,4,5],false,[1,1]),(82,[0,3,4,2,1,5],false,[0,5]),(85,[0,3,2,1,4,5],false,[1,1]),(81,[0,4,3,2,1,5],false,[0,5]),
    (107,[0,3,4,5,2,1],false,[0,3,1]),(106,[0,3,5,4,2,1],false,[0,3,1]),(106,[0,5,4,3,1,2],false,[0,3,3]),(105,[0,3,5,4,2,1],true,[3,0,0]),
    (105,[0,4,5,3,2,1],false,[0,3,1]),(104,[0,5,4,3,2,1],false,[0,3,1]),(115,[4,0,3,2,1,5],false,[3,2,3]),(113,[5,2,1,0,3,4],false,[1,1,3]),
    (114,[2,0,5,4,1,3],false,[3,1,3]),(113,[0,2,4,5,3,1],false,[3,2,1]),(114,[4,0,3,2,1,5],false,[3,0,3]),(112,[4,2,1,0,3,5],false,[1,0,3]),
    (116,[4,1,0,3,2,5],false,[2,1,3]),(116,[5,2,1,0,3,4],false,[1,1,3]),(117,[4,1,0,3,2,5],false,[2,0,3]),(114,[0,4,2,5,3,1],false,[2,2,1]),
    (118,[4,1,0,3,2,5],false,[2,2,3]),(114,[0,3,4,2,5,1],false,[1,2,1]),(119,[4,2,1,0,3,5],false,[1,2,3]),(115,[5,1,0,3,2,4],false,[2,1,0]),
    (116,[0,3,1,4,5,2],false,[2,1,1]),(115,[0,2,3,4,5,1],false,[3,2,1]),(116,[1,2,0,5,4,3],false,[2,0,1]),(113,[2,1,0,5,4,3],false,[2,0,1]),
    (103,[0,3,4,5,2,1],false,[0,3,1]),(101,[0,3,5,4,2,1],false,[0,3,1]),(102,[0,4,3,5,2,1],false,[0,3,1]),(100,[0,3,4,5,1,2],true,[3,0,1]),
    (100,[0,4,5,3,2,1],false,[0,3,1]),(99,[0,5,4,3,2,1],false,[0,3,1]),(116,[3,0,5,4,2,1],false,[3,3,2]),(114,[5,2,1,0,3,4],false,[1,1,2]),
    (118,[3,4,2,0,5,1],false,[1,2,3]),(116,[0,1,4,5,3,2],false,[3,2,1]),(117,[1,4,2,0,5,3],false,[1,0,1]),(114,[2,4,1,0,5,3],false,[1,0,1]),
    (118,[5,0,3,2,1,4],false,[3,1,0]),(117,[5,2,1,0,3,4],false,[1,1,2]),(120,[5,2,1,0,3,4],false,[1,2,2]),(117,[4,0,3,2,1,5],false,[3,0,0]),
    (120,[4,3,2,1,0,5],false,[0,0,0]),(118,[4,2,1,0,3,5],false,[1,0,2]),(116,[2,4,5,3,1,0],false,[0,3,3]),(114,[3,1,0,5,4,2],false,[2,1,3]),
    (117,[3,2,0,5,4,1],false,[2,2,3]),(116,[1,5,4,2,0,3],false,[0,2,0]),(118,[1,2,0,5,4,3],false,[2,0,1]),(114,[4,1,0,3,2,5],false,[2,0,0]),
    (97,[4,0,3,2,1,5],false,[3,1,0]),(91,[2,3,1,0,4,5],false,[1,2,1]),(91,[4,1,0,3,2,5],false,[2,1,0]),(95,[4,0,1,2,3,5],true,[0,0,1]),
    (95,[4,2,1,0,3,5],false,[1,1,0]),(90,[4,2,1,0,3,5],false,[1,1,0]),(95,[4,0,1,2,3,5],true,[0,3,1]),(90,[4,2,1,0,3,5],false,[1,2,0]),
    (95,[4,2,1,0,3,5],false,[1,3,0]),(97,[4,0,3,2,1,5],false,[3,0,0]),(91,[4,1,0,3,2,5],false,[2,3,0]),(91,[2,3,1,0,4,5],false,[1,1,1]),
    (91,[2,3,1,0,4,5],false,[1,3,1]),(95,[4,2,1,0,3,5],false,[1,2,0]),(90,[4,2,1,0,3,5],false,[1,3,0]),(91,[4,1,0,3,2,5],false,[2,0,0]),
    (97,[4,0,3,2,1,5],false,[3,3,0]),(95,[4,0,1,2,3,5],true,[0,1,1]),(97,[4,0,3,2,1,5],false,[3,2,0]),(91,[4,1,0,3,2,5],false,[2,2,0]),
    (95,[4,0,1,2,3,5],true,[0,2,1]),(95,[4,2,1,0,3,5],false,[1,0,0]),(91,[2,3,1,0,4,5],false,[1,0,1]),(90,[4,2,1,0,3,5],false,[1,0,0]),
    (97,[4,1,0,3,2,5],false,[2,1,2]),(91,[4,2,1,0,3,5],false,[1,1,2]),(95,[4,0,3,2,1,5],false,[3,1,2]),(91,[2,0,4,3,1,5],false,[3,0,3]),
    (95,[4,1,2,3,0,5],true,[3,0,3]),(90,[4,1,0,3,2,5],false,[2,1,2]),(97,[4,1,0,3,2,5],false,[2,0,2]),(91,[4,2,1,0,3,5],false,[1,0,2]),
    (69,[0,4,3,1,2,5],false,[1,1,1]),(75,[0,4,3,2,1,5],false,[0,1,3]),(68,[0,3,1,4,2,5],false,[2,0,1]),(76,[0,3,1,4,2,5],false,[2,0,1]),
    (95,[4,0,3,2,1,5],false,[3,0,2]),(91,[2,0,4,3,1,5],false,[3,1,3]),(69,[0,4,3,1,2,5],false,[1,0,1]),(75,[0,4,3,2,1,5],false,[0,0,3]),
    (67,[0,1,4,3,2,5],false,[3,1,1]),(75,[0,1,4,3,2,5],false,[3,1,1]),(95,[4,1,2,3,0,5],true,[3,1,3]),(90,[4,1,0,3,2,5],false,[2,0,2]),
    (68,[0,3,1,4,2,5],false,[2,1,1]),(76,[0,3,1,4,2,5],false,[2,1,1]),(67,[0,1,4,3,2,5],false,[3,0,1]),(75,[0,1,4,3,2,5],false,[3,0,1]),
    (89,[4,2,1,0,3,5],false,[1,1,1,0]),(89,[4,2,1,0,3,5],false,[1,1,0,0]),(94,[4,2,1,0,3,5],false,[1,1,1,0]),(94,[4,2,1,0,3,5],false,[1,1,0,0]),
    (89,[4,1,0,3,2,5],false,[2,1,1,0]),(89,[4,1,0,3,2,5],false,[2,1,0,0]),(89,[4,2,1,0,3,5],false,[1,0,1,0]),(89,[4,2,1,0,3,5],false,[1,0,0,0]),
    (89,[4,1,0,3,2,5],false,[2,1,1,0]),(89,[4,1,0,3,2,5],false,[2,1,0,0]),(94,[4,2,1,0,3,5],false,[1,1,1,0]),(94,[4,2,1,0,3,5],false,[1,1,0,0]),
    (94,[4,2,1,0,3,5],false,[1,0,1,0]),(94,[4,2,1,0,3,5],false,[1,0,0,0]),(89,[4,1,0,3,2,5],false,[2,0,1,0]),(89,[4,1,0,3,2,5],false,[2,0,0,0]),
    (89,[4,2,1,0,3,5],false,[1,1,1,0]),(89,[4,2,1,0,3,5],false,[1,1,0,0]),(89,[4,1,0,3,2,5],false,[2,0,1,0]),(89,[4,1,0,3,2,5],false,[2,0,0,0]),
    (94,[4,2,1,0,3,5],false,[1,0,1,0]),(94,[4,2,1,0,3,5],false,[1,0,0,0]),(89,[4,2,1,0,3,5],false,[1,0,1,0]),(89,[4,2,1,0,3,5],false,[1,0,0,0]),
    (64,[3,2,1,0,4,5],false,[0,3]),(60,[3,2,1,0,4,5],false,[0,2]),(60,[2,1,0,3,4,5],false,[1,1]),(60,[1,0,3,2,4,5],false,[2,3]),
    (60,[0,3,2,1,4,5],false,[3,0]),(58,[3,2,1,0,4,5],false,[0,1]),(60,[1,0,3,2,4,5],false,[2,0]),(58,[3,2,1,0,4,5],false,[0,2]),
    (60,[0,3,2,1,4,5],false,[3,2]),(64,[3,2,1,0,4,5],false,[0,2]),(60,[2,1,0,3,4,5],false,[1,3]),(60,[3,2,1,0,4,5],false,[0,1]),
    (60,[3,2,1,0,4,5],false,[0,3]),(60,[0,3,2,1,4,5],false,[3,1]),(58,[3,2,1,0,4,5],false,[0,3]),(60,[2,1,0,3,4,5],false,[1,0]),
    (64,[3,2,1,0,4,5],false,[0,1]),(60,[1,0,3,2,4,5],false,[2,2]),(64,[3,2,1,0,4,5],false,[0,0]),(60,[2,1,0,3,4,5],false,[1,2]),
    (60,[1,0,3,2,4,5],false,[2,1]),(60,[0,3,2,1,4,5],false,[3,3]),(60,[3,2,1,0,4,5],false,[0,0]),(58,[3,2,1,0,4,5],false,[0,0]),
    (97,[1,0,3,2,5,4],false,[2,0,1]),(91,[4,3,1,0,5,2],false,[0,1,0]),(91,[2,1,0,3,5,4],false,[1,0,1]),(95,[3,0,1,2,5,4],true,[1,1,0]),
    (95,[3,2,1,0,5,4],false,[0,0,1]),(90,[3,2,1,0,5,4],false,[0,0,1]),(95,[0,3,2,1,5,4],false,[3,0,1]),(90,[0,3,2,1,5,4],false,[3,0,1]),
    (91,[0,4,3,1,5,2],false,[3,1,0]),(97,[2,1,0,3,5,4],false,[1,0,1]),(95,[2,3,0,1,5,4],true,[2,1,0]),(91,[3,2,1,0,5,4],false,[0,0,1]),
    (95,[1,2,3,0,5,4],true,[3,1,0]),(91,[0,3,2,1,5,4],false,[3,0,1]),(90,[1,0,3,2,5,4],false,[2,0,1]),(95,[1,0,3,2,5,4],false,[2,0,1]),
    (97,[3,2,1,0,5,4],false,[0,0,1]),(91,[1,0,4,3,5,2],false,[2,1,0]),(97,[0,3,2,1,5,4],false,[3,0,1]),(91,[3,1,0,4,5,2],false,[1,1,0]),
    (91,[1,0,3,2,5,4],false,[2,0,1]),(95,[0,1,2,3,5,4],true,[0,1,0]),(95,[2,1,0,3,5,4],false,[1,0,1]),(90,[2,1,0,3,5,4],false,[1,0,1]),
    (97,[1,0,3,2,5,4],false,[2,0,0]),(91,[4,3,1,0,5,2],false,[0,1,1]),(91,[2,1,0,3,5,4],false,[1,0,0]),(95,[3,0,1,2,5,4],true,[1,1,1]),
    (95,[3,2,1,0,5,4],false,[0,0,0]),(90,[3,2,1,0,5,4],false,[0,0,0]),(95,[0,3,2,1,5,4],false,[3,0,0]),(90,[0,3,2,1,5,4],false,[3,0,0]),
    (91,[0,4,3,1,5,2],false,[3,1,1]),(97,[2,1,0,3,5,4],false,[1,0,0]),(95,[2,3,0,1,5,4],true,[2,1,1]),(91,[3,2,1,0,5,4],false,[0,0,0]),
    (95,[1,2,3,0,5,4],true,[3,1,1]),(91,[0,3,2,1,5,4],false,[3,0,0]),(90,[1,0,3,2,5,4],false,[2,0,0]),(95,[1,0,3,2,5,4],false,[2,0,0]),
    (97,[3,2,1,0,5,4],false,[0,0,0]),(91,[1,0,4,3,5,2],false,[2,1,1]),(97,[0,3,2,1,5,4],false,[3,0,0]),(91,[3,1,0,4,5,2],false,[1,1,1]),
    (91,[1,0,3,2,5,4],false,[2,0,0]),(95,[0,1,2,3,5,4],true,[0,1,1]),(95,[2,1,0,3,5,4],false,[1,0,0]),(90,[2,1,0,3,5,4],false,[1,0,0]),
    (65,[3,2,1,0,4,5],false,[0,3,0]),(61,[3,2,1,0,4,5],false,[0,2,0]),(61,[2,1,0,3,4,5],false,[1,1,0]),(61,[1,0,3,2,4,5],false,[2,3,0]),
    (61,[0,3,2,1,4,5],false,[3,0,0]),(59,[3,2,1,0,4,5],false,[0,1,0]),(61,[1,0,3,2,4,5],false,[2,0,0]),(59,[3,2,1,0,4,5],false,[0,2,0]),
    (61,[0,3,2,1,4,5],false,[3,2,0]),(65,[3,2,1,0,4,5],false,[0,2,0]),(61,[2,1,0,3,4,5],false,[1,3,0]),(61,[3,2,1,0,4,5],false,[0,1,0]),
    (61,[3,2,1,0,4,5],false,[0,3,0]),(61,[0,3,2,1,4,5],false,[3,1,0]),(59,[3,2,1,0,4,5],false,[0,3,0]),(61,[2,1,0,3,4,5],false,[1,0,0]),
    (65,[3,2,1,0,4,5],false,[0,1,0]),(61,[1,0,3,2,4,5],false,[2,2,0]),(65,[3,2,1,0,4,5],false,[0,0,0]),(61,[2,1,0,3,4,5],false,[1,2,0]),
    (61,[1,0,3,2,4,5],false,[2,1,0]),(61,[0,3,2,1,4,5],false,[3,3,0]),(61,[3,2,1,0,4,5],false,[0,0,0]),(59,[3,2,1,0,4,5],false,[0,0,0]),
    (56,[3,2,1,0,4,5],false,[0,1,1]),(56,[3,2,1,0,4,5],false,[0,1,0]),(62,[3,2,1,0,4,5],false,[0,1,1]),(62,[3,2,1,0,4,5],false,[0,1,0]),
    (56,[2,1,0,3,4,5],false,[1,0,1]),(56,[2,1,0,3,4,5],false,[1,0,0]),(56,[3,2,1,0,4,5],false,[0,0,1]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (56,[2,1,0,3,4,5],false,[1,1,0]),(56,[2,1,0,3,4,5],false,[1,1,1]),(62,[3,2,1,0,4,5],false,[0,1,1]),(62,[3,2,1,0,4,5],false,[0,1,0]),
    (62,[3,2,1,0,4,5],false,[0,0,1]),(62,[3,2,1,0,4,5],false,[0,0,0]),(56,[2,1,0,3,4,5],false,[1,0,0]),(56,[2,1,0,3,4,5],false,[1,0,1]),
    (56,[3,2,1,0,4,5],false,[0,1,1]),(56,[3,2,1,0,4,5],false,[0,1,0]),(56,[2,1,0,3,4,5],false,[1,1,1]),(56,[2,1,0,3,4,5],false,[1,1,0]),
    (62,[3,2,1,0,4,5],false,[0,0,1]),(62,[3,2,1,0,4,5],false,[0,0,0]),(56,[3,2,1,0,4,5],false,[0,0,1]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (57,[3,2,1,0,4,5],false,[0,1,1,0]),(57,[3,2,1,0,4,5],false,[0,1,0,0]),(63,[3,2,1,0,4,5],false,[0,1,1,0]),(63,[3,2,1,0,4,5],false,[0,1,0,0]),
    (57,[2,1,0,3,4,5],false,[1,0,1,0]),(57,[2,1,0,3,4,5],false,[1,0,0,0]),(57,[3,2,1,0,4,5],false,[0,0,1,0]),(57,[3,2,1,0,4,5],false,[0,0,0,0]),
    (57,[2,1,0,3,4,5],false,[1,1,0,0]),(57,[2,1,0,3,4,5],false,[1,1,1,0]),(63,[3,2,1,0,4,5],false,[0,1,1,0]),(63,[3,2,1,0,4,5],false,[0,1,0,0]),
    (63,[3,2,1,0,4,5],false,[0,0,1,0]),(63,[3,2,1,0,4,5],false,[0,0,0,0]),(57,[2,1,0,3,4,5],false,[1,0,0,0]),(57,[2,1,0,3,4,5],false,[1,0,1,0]),
    (57,[3,2,1,0,4,5],false,[0,1,1,0]),(57,[3,2,1,0,4,5],false,[0,1,0,0]),(57,[2,1,0,3,4,5],false,[1,1,1,0]),(57,[2,1,0,3,4,5],false,[1,1,0,0]),
    (63,[3,2,1,0,4,5],false,[0,0,1,0]),(63,[3,2,1,0,4,5],false,[0,0,0,0]),(57,[3,2,1,0,4,5],false,[0,0,1,0]),(57,[3,2,1,0,4,5],false,[0,0,0,0]),
    (29,[2,3,1,0,4,5],false,[1,5]),(40,[2,3,1,0,4,5],false,[1,4]),(26,[2,3,1,0,4,5],false,[1,5]),(50,[1,3,0,2,4,5],false,[1,1]),
    (44,[2,3,0,1,4,5],false,[1,5]),(53,[2,3,1,0,4,5],false,[1,0]),(29,[3,2,1,0,4,5],false,[0,5]),(40,[3,2,1,0,4,5],false,[0,4]),
    (26,[3,2,1,0,4,5],false,[0,5]),(50,[3,1,0,2,4,5],false,[0,1]),(44,[3,2,0,1,4,5],false,[0,5]),(53,[3,2,1,0,4,5],false,[0,0]),
    (21,[2,3,1,0,4,5],false,[1,5]),(26,[3,2,0,1,4,5],true,[1,3]),(21,[3,2,1,0,4,5],false,[0,5]),(26,[2,3,0,1,4,5],true,[0,3]),
    (29,[2,3,0,1,4,5],false,[1,1]),(29,[3,2,0,1,4,5],false,[0,1]),(40,[2,3,0,1,4,5],false,[1,5]),(44,[2,3,1,0,4,5],false,[1,0]),
    (40,[3,2,0,1,4,5],false,[0,5]),(44,[3,2,1,0,4,5],false,[0,0]),(40,[2,3,1,0,4,5],false,[1,0]),(40,[3,2,1,0,4,5],false,[0,0]),
    (95,[4,3,2,1,5,0],true,[1,0,1]),(90,[4,3,1,0,5,2],false,[0,1,0]),(95,[4,3,2,0,5,1],false,[0,2,0]),(97,[4,1,3,0,5,2],false,[0,1,0]),
    (91,[2,4,0,3,5,1],false,[1,2,1]),(91,[4,2,1,0,5,3],false,[0,0,0]),(95,[3,4,2,1,5,0],true,[0,0,1]),(90,[3,4,1,0,5,2],false,[1,1,0]),
    (95,[3,4,2,0,5,1],false,[1,2,0]),(97,[1,4,3,0,5,2],false,[1,1,0]),(91,[4,2,0,3,5,1],false,[0,2,1]),(91,[2,4,1,0,5,3],false,[1,0,0]),
    (75,[3,4,0,1,5,2],false,[1,2,3]),(76,[3,4,0,2,5,1],false,[1,3,1]),(75,[4,3,0,1,5,2],false,[0,2,3]),(76,[4,3,0,2,5,1],false,[0,3,1]),
    (75,[3,4,0,2,5,1],false,[1,3,1]),(75,[4,3,0,2,5,1],false,[0,3,1]),(67,[3,4,1,0,5,2],false,[1,2,3]),(68,[4,3,1,0,5,2],false,[0,1,3]),
    (67,[4,3,1,0,5,2],false,[0,2,3]),(68,[3,4,1,0,5,2],false,[1,1,3]),(69,[3,4,1,0,5,2],false,[1,0,3]),(69,[4,3,1,0,5,2],false,[0,0,3]),
    (97,[4,1,2,3,5,0],false,[0,3,3]),(91,[2,4,1,0,5,3],false,[1,1,0]),(95,[4,3,0,2,5,1],true,[1,3,2]),(95,[4,3,1,2,5,0],false,[0,3,3]),
    (91,[4,2,3,1,5,0],false,[0,3,3]),(90,[4,3,2,1,5,0],false,[0,3,3]),(97,[1,4,2,3,5,0],false,[1,3,3]),(91,[4,2,1,0,5,3],false,[0,1,0]),
    (95,[3,4,0,2,5,1],true,[0,3,2]),(95,[3,4,1,2,5,0],false,[1,3,3]),(91,[2,4,3,1,5,0],false,[1,3,3]),(90,[3,4,2,1,5,0],false,[1,3,3]),
    (69,[3,4,0,2,5,1],false,[1,3,1]),(68,[3,4,0,2,5,1],false,[1,3,1]),(69,[4,3,0,2,5,1],false,[0,3,1]),(68,[4,3,0,2,5,1],false,[0,3,1]),
    (67,[3,4,0,2,5,1],false,[1,3,1]),(67,[4,3,0,2,5,1],false,[0,3,1]),(75,[3,4,1,0,5,2],false,[1,2,0]),(76,[4,3,1,0,5,2],false,[0,1,0]),
    (75,[4,3,1,0,5,2],false,[0,2,0]),(76,[3,4,1,0,5,2],false,[1,1,0]),(75,[3,4,2,0,5,1],false,[1,3,2]),(75,[4,3,2,0,5,1],false,[0,3,2]),
    (56,[0,1,2,3,4,5],false,[1,0,1]),(56,[0,1,3,2,4,5],false,[1,0,0]),(62,[0,2,1,3,4,5],false,[1,0,1]),(56,[3,2,0,1,4,5],false,[0,1,1]),
    (62,[0,2,3,1,4,5],false,[1,0,0]),(56,[3,2,1,0,4,5],false,[0,1,0]),(56,[1,0,2,3,4,5],false,[0,0,1]),(56,[1,0,3,2,4,5],false,[0,0,0]),
    (62,[2,0,1,3,4,5],false,[0,0,1]),(56,[2,3,0,1,4,5],false,[1,1,1]),(62,[2,0,3,1,4,5],false,[0,0,0]),(56,[2,3,1,0,4,5],false,[1,1,0]),
    (56,[0,1,3,2,4,5],false,[1,1,0]),(62,[1,3,0,2,4,5],false,[1,0,1]),(56,[1,0,3,2,4,5],false,[0,1,0]),(62,[3,1,0,2,4,5],false,[0,0,1]),
    (56,[2,3,0,1,4,5],false,[1,0,1]),(56,[3,2,0,1,4,5],false,[0,0,1]),(56,[0,1,2,3,4,5],false,[1,1,1]),(62,[1,3,2,0,4,5],false,[1,0,0]),
    (56,[1,0,2,3,4,5],false,[0,1,1]),(62,[3,1,2,0,4,5],false,[0,0,0]),(56,[2,3,1,0,4,5],false,[1,0,0]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (20,[3,2,0,1,4,5],false,[0,1,1]),(39,[3,2,1,0,4,5],false,[0,1,0]),(23,[3,2,1,0,4,5],false,[0,1,3]),(42,[3,2,1,0,4,5],false,[0,1,0]),
    (42,[3,1,0,2,4,5],false,[0,1,1]),(23,[3,1,0,2,4,5],false,[0,1,1]),(20,[3,2,0,1,4,5],false,[0,0,1]),(39,[3,2,1,0,4,5],false,[0,0,0]),
    (23,[2,3,1,0,4,5],false,[1,1,3]),(42,[2,3,1,0,4,5],false,[1,1,0]),(42,[1,3,0,2,4,5],false,[1,1,1]),(23,[1,3,0,2,4,5],false,[1,1,1]),
    (23,[3,2,1,0,4,5],false,[0,0,3]),(42,[3,2,1,0,4,5],false,[0,0,0]),(23,[2,3,1,0,4,5],false,[1,0,3]),(42,[2,3,1,0,4,5],false,[1,0,0]),
    (56,[2,3,1,0,4,5],false,[1,1,0]),(56,[3,2,1,0,4,5],false,[0,1,0]),(42,[3,1,0,2,4,5],false,[0,0,1]),(23,[3,1,0,2,4,5],false,[0,0,1]),
    (42,[1,3,0,2,4,5],false,[1,0,1]),(23,[1,3,0,2,4,5],false,[1,0,1]),(56,[2,3,1,0,4,5],false,[1,0,0]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (35,[1,0,2,3,4,5],false,[0,1,0,1]),(35,[1,0,3,2,4,5],false,[0,1,0,0]),(37,[1,0,3,2,4,5],false,[0,0,0,0]),(37,[1,0,3,2,4,5],false,[0,0,1,0]),
    (37,[1,0,2,3,4,5],false,[0,0,0,1]),(37,[1,0,2,3,4,5],false,[0,0,1,1]),(35,[1,0,2,3,4,5],false,[0,0,0,1]),(35,[1,0,3,2,4,5],false,[0,0,0,0]),
    (37,[1,0,2,3,4,5],false,[0,0,0,1]),(37,[1,0,2,3,4,5],false,[0,0,1,1]),(37,[1,0,3,2,4,5],false,[0,0,0,0]),(37,[1,0,3,2,4,5],false,[0,0,1,0]),
    (37,[1,0,3,2,4,5],false,[0,1,0,0]),(37,[1,0,3,2,4,5],false,[0,1,1,0]),(37,[1,0,2,3,4,5],false,[0,1,0,1]),(37,[1,0,2,3,4,5],false,[0,1,1,1]),
    (35,[1,0,2,3,4,5],false,[0,0,1,1]),(35,[1,0,2,3,4,5],false,[0,0,0,1]),(37,[1,0,2,3,4,5],false,[0,1,0,1]),(37,[1,0,2,3,4,5],false,[0,1,1,1]),
    (37,[1,0,3,2,4,5],false,[0,1,0,0]),(37,[1,0,3,2,4,5],false,[0,1,1,0]),(35,[1,0,3,2,4,5],false,[0,0,1,0]),(35,[1,0,3,2,4,5],false,[0,0,0,0]),
    (56,[0,1,2,3,4,5],false,[1,1,0]),(56,[0,1,3,2,4,5],false,[1,0,0]),(62,[0,2,1,3,4,5],false,[1,1,0]),(56,[3,2,0,1,4,5],false,[0,1,1]),
    (62,[0,2,3,1,4,5],false,[1,0,0]),(56,[3,2,1,0,4,5],false,[0,0,1]),(56,[1,0,2,3,4,5],false,[0,1,0]),(56,[1,0,3,2,4,5],false,[0,0,0]),
    (62,[2,0,1,3,4,5],false,[0,1,0]),(56,[2,3,0,1,4,5],false,[1,1,1]),(62,[2,0,3,1,4,5],false,[0,0,0]),(56,[2,3,1,0,4,5],false,[1,0,1]),
    (56,[0,1,3,2,4,5],false,[1,0,1]),(62,[1,3,0,2,4,5],false,[1,1,0]),(56,[1,0,3,2,4,5],false,[0,0,1]),(62,[3,1,0,2,4,5],false,[0,1,0]),
    (56,[2,3,0,1,4,5],false,[1,1,0]),(56,[3,2,0,1,4,5],false,[0,1,0]),(56,[0,1,2,3,4,5],false,[1,1,1]),(62,[1,3,2,0,4,5],false,[1,0,0]),
    (56,[1,0,2,3,4,5],false,[0,1,1]),(62,[3,1,2,0,4,5],false,[0,0,0]),(56,[2,3,1,0,4,5],false,[1,0,0]),(56,[3,2,1,0,4,5],false,[0,0,0]),
    (89,[4,3,0,1,5,2],false,[0,1,1,0]),(89,[4,3,1,0,5,2],false,[0,0,1,0]),(94,[4,1,0,2,5,3],false,[0,1,0,0]),(89,[4,2,0,1,5,3],false,[0,1,0,0]),
    (94,[4,1,2,0,5,3],false,[0,0,0,0]),(89,[4,2,1,0,5,3],false,[0,0,0,0]),(89,[3,4,0,1,5,2],false,[1,1,1,0]),(89,[3,4,1,0,5,2],false,[1,0,1,0]),
    (94,[1,4,0,2,5,3],false,[1,1,0,0]),(89,[2,4,0,1,5,3],false,[1,1,0,0]),(94,[1,4,2,0,5,3],false,[1,0,0,0]),(89,[2,4,1,0,5,3],false,[1,0,0,0]),
    (89,[0,1,4,2,5,3],false,[1,0,0,0]),(94,[0,2,4,1,5,3],false,[1,0,0,0]),(89,[1,0,4,2,5,3],false,[0,0,0,0]),(94,[2,0,4,1,5,3],false,[0,0,0,0]),
    (89,[0,1,4,3,5,2],false,[1,0,1,0]),(89,[1,0,4,3,5,2],false,[0,0,1,0]),(89,[0,1,2,4,5,3],false,[1,1,0,0]),(94,[0,2,1,4,5,3],false,[1,1,0,0]),
    (89,[1,0,2,4,5,3],false,[0,1,0,0]),(94,[2,0,1,4,5,3],false,[0,1,0,0]),(89,[0,1,3,4,5,2],false,[1,1,1,0]),(89,[1,0,3,4,5,2],false,[0,1,1,0]),
    (89,[4,3,0,1,5,2],false,[0,1,1,1]),(89,[4,3,1,0,5,2],false,[0,0,1,1]),(94,[4,1,0,2,5,3],false,[0,1,0,1]),(89,[4,2,0,1,5,3],false,[0,1,0,1]),
    (94,[4,1,2,0,5,3],false,[0,0,0,1]),(89,[4,2,1,0,5,3],false,[0,0,0,1]),(89,[3,4,0,1,5,2],false,[1,1,1,1]),(89,[3,4,1,0,5,2],false,[1,0,1,1]),
    (94,[1,4,0,2,5,3],false,[1,1,0,1]),(89,[2,4,0,1,5,3],false,[1,1,0,1]),(94,[1,4,2,0,5,3],false,[1,0,0,1]),(89,[2,4,1,0,5,3],false,[1,0,0,1]),
    (89,[0,1,4,2,5,3],false,[1,0,0,1]),(94,[0,2,4,1,5,3],false,[1,0,0,1]),(89,[1,0,4,2,5,3],false,[0,0,0,1]),(94,[2,0,4,1,5,3],false,[0,0,0,1]),
    (89,[0,1,4,3,5,2],false,[1,0,1,1]),(89,[1,0,4,3,5,2],false,[0,0,1,1]),(89,[0,1,2,4,5,3],false,[1,1,0,1]),(94,[0,2,1,4,5,3],false,[1,1,0,1]),
    (89,[1,0,2,4,5,3],false,[0,1,0,1]),(94,[2,0,1,4,5,3],false,[0,1,0,1]),(89,[0,1,3,4,5,2],false,[1,1,1,1]),(89,[1,0,3,4,5,2],false,[0,1,1,1]),
    (57,[0,1,2,3,4,5],false,[1,1,0,0]),(57,[0,1,3,2,4,5],false,[1,0,0,0]),(63,[0,2,1,3,4,5],false,[1,1,0,0]),(57,[3,2,0,1,4,5],false,[0,1,1,0]),
    (63,[0,2,3,1,4,5],false,[1,0,0,0]),(57,[3,2,1,0,4,5],false,[0,0,1,0]),(57,[1,0,2,3,4,5],false,[0,1,0,0]),(57,[1,0,3,2,4,5],false,[0,0,0,0]),
    (63,[2,0,1,3,4,5],false,[0,1,0,0]),(57,[2,3,0,1,4,5],false,[1,1,1,0]),(63,[2,0,3,1,4,5],false,[0,0,0,0]),(57,[2,3,1,0,4,5],false,[1,0,1,0]),
    (57,[0,1,3,2,4,5],false,[1,0,1,0]),(63,[1,3,0,2,4,5],false,[1,1,0,0]),(57,[1,0,3,2,4,5],false,[0,0,1,0]),(63,[3,1,0,2,4,5],false,[0,1,0,0]),
    (57,[2,3,0,1,4,5],false,[1,1,0,0]),(57,[3,2,0,1,4,5],false,[0,1,0,0]),(57,[0,1,2,3,4,5],false,[1,1,1,0]),(63,[1,3,2,0,4,5],false,[1,0,0,0]),
    (57,[1,0,2,3,4,5],false,[0,1,1,0]),(63,[3,1,2,0,4,5],false,[0,0,0,0]),(57,[2,3,1,0,4,5],false,[1,0,0,0]),(57,[3,2,1,0,4,5],false,[0,0,0,0]),
    (35,[1,0,3,2,4,5],false,[0,0,1,1]),(35,[1,0,3,2,4,5],false,[0,0,1,0]),(37,[1,0,3,2,4,5],false,[0,0,0,0]),(37,[1,0,3,2,4,5],false,[0,0,0,1]),
    (37,[1,0,2,3,4,5],false,[0,1,0,0]),(37,[1,0,2,3,4,5],false,[0,1,0,1]),(35,[1,0,3,2,4,5],false,[0,0,0,1]),(35,[1,0,3,2,4,5],false,[0,0,0,0]),
    (37,[1,0,2,3,4,5],false,[0,1,0,0]),(37,[1,0,2,3,4,5],false,[0,1,0,1]),(37,[1,0,3,2,4,5],false,[0,0,0,0]),(37,[1,0,3,2,4,5],false,[0,0,0,1]),
    (37,[1,0,3,2,4,5],false,[0,0,1,0]),(37,[1,0,3,2,4,5],false,[0,0,1,1]),(37,[1,0,2,3,4,5],false,[0,1,1,0]),(37,[1,0,2,3,4,5],false,[0,1,1,1]),
    (35,[1,0,3,2,4,5],false,[0,0,1,1]),(35,[1,0,3,2,4,5],false,[0,0,1,0]),(37,[1,0,2,3,4,5],false,[0,1,1,0]),(37,[1,0,2,3,4,5],false,[0,1,1,1]),
    (37,[1,0,3,2,4,5],false,[0,0,1,0]),(37,[1,0,3,2,4,5],false,[0,0,1,1]),(35,[1,0,3,2,4,5],false,[0,0,0,1]),(35,[1,0,3,2,4,5],false,[0,0,0,0]),
    (36,[1,0,3,2,4,5],false,[0,0,1,1,0]),(36,[1,0,3,2,4,5],false,[0,0,1,0,0]),(38,[1,0,3,2,4,5],false,[0,0,0,0,0]),(38,[1,0,3,2,4,5],false,[0,0,0,1,0]),
    (38,[1,0,2,3,4,5],false,[0,1,0,0,0]),(38,[1,0,2,3,4,5],false,[0,1,0,1,0]),(36,[1,0,3,2,4,5],false,[0,0,0,1,0]),(36,[1,0,3,2,4,5],false,[0,0,0,0,0]),
    (38,[1,0,2,3,4,5],false,[0,1,0,0,0]),(38,[1,0,2,3,4,5],false,[0,1,0,1,0]),(38,[1,0,3,2,4,5],false,[0,0,0,0,0]),(38,[1,0,3,2,4,5],false,[0,0,0,1,0]),
    (38,[1,0,3,2,4,5],false,[0,0,1,0,0]),(38,[1,0,3,2,4,5],false,[0,0,1,1,0]),(38,[1,0,2,3,4,5],false,[0,1,1,0,0]),(38,[1,0,2,3,4,5],false,[0,1,1,1,0]),
    (36,[1,0,3,2,4,5],false,[0,0,1,1,0]),(36,[1,0,3,2,4,5],false,[0,0,1,0,0]),(38,[1,0,2,3,4,5],false,[0,1,1,0,0]),(38,[1,0,2,3,4,5],false,[0,1,1,1,0]),
    (38,[1,0,3,2,4,5],false,[0,0,1,0,0]),(38,[1,0,3,2,4,5],false,[0,0,1,1,0]),(36,[1,0,3,2,4,5],false,[0,0,0,1,0]),(36,[1,0,3,2,4,5],false,[0,0,0,0,0])]
def coef : Co := comb plan drows dy
end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 75000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma mov : steps.all (checkStep ds) = true := by decide +kernel
lemma glues : valid ds tags (gramList plan coef) = true := by decide +kernel
lemma norm : dense (times 861224 (collect tags (gramList plan coef)) ++ steps.flatMap path) =
    (-82920336604819951130115303832522149406592430826788594782520) :: List.replicate 121 0 := by decide +kernel

end
end FlatMoment
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma impossible {B : Fam 7 13} (h : Conditions B) :
    False :=
  finish h plan drows dy coef (fun _ _ _ => rfl) ds rfl tags glues steps mov 121 861224 (-82920336604819951130115303832522149406592430826788594782520) (by decide) norm

end
end FlatMoment

theorem flat_observable_through_seven {r m : ℕ} (hr : 2 ≤ r) (hs : r ≤ 7) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  by_cases h : r ≤ 6
  · exact flat_observable_through_six hr h hm A c p ha ht hg hf
  have eq7 : r = 7 := by omega
  subst r
  have q := (flat_observable_cubic_bound hr hm A ha ht hg hf).1
  by_cases hl : 14 ≤ m
  · nlinarith
  have eq13 : m = 13 := by
    by_contra he
    have hu : m ≤ 12 := by omega
    nlinarith
  subst m
  have hflat : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  have hc := QUniform.scale hflat ht hg
  norm_num at hc
  have ec : c = 13/56 := by linarith
  subst c
  exact (FlatMoment.impossible (B:=A) ⟨ha,ht,hg,hflat⟩).elim
