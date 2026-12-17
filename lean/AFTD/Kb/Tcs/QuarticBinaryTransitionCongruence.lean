import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Wt

/-!
# quartic_binary_transition_congruence

Topic: graphs   Node: fdc57a7cf02f

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. For every assignment of local lines count a transition when exactly two words satisfy it. At a root the three numbers of words are h,h,2h, with h a power of two. Sum over the root choices modulo four. Group the result by the unique nonzero word. A word missing one or two sites contributes an even residue equal to the count of compatible words zero at either of those sites, while larger defects vanish. Translating one word by another shows each double constraint has the same residue as a single constraint. Sum over singleton sites and unordered pairs.

Let a self-dual binary additive code of length n≥5 have two coordinates per site, with the sum of their local determinants as the alternating form. Two words are compatible if all local determinants vanish. The number of words nonzero at every site and compatible with exactly two words equals modulo four the binomial coefficient (n+1 choose 2) times the number of ordered compatible pairs both vanishing at any fixed site.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3800
namespace Q3798Plane
open Q3798Fourier
open scoped Classical
noncomputable section
abbrev D := ZMod 4

variable {V W I : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I]

lemma kernel_size (f : V → W) (h : ∀ x y, f (x+y)=f x+f y) :
    ∃ d : ℕ, (∑ x : V, if f x=0 then (1:ℕ) else 0) = 2^d ∧
      Fintype.card V ≤ 2^d * Fintype.card W := by
  classical
  have z : f 0=0 := by have e := h 0 0; rw [zero_add,dbl] at e;exact e
  let g : V →ₗ[F] W := {
    toFun := f
    map_add' := h
    map_smul' := by
      intro a x
      rcases (by decide : ∀ c : F, c=0 ∨ c=1) a with rfl|rfl <;> simp [z]}
  let K := LinearMap.ker g
  have eq : (∑ x : V, if f x=0 then (1:ℕ) else 0) = Fintype.card K := by
    rw [sum_boole,Nat.cast_id]
    exact (Fintype.card_subtype (fun x => f x=0)).symm.trans
      (Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
        change (f x=0) ↔ x ∈ LinearMap.ker g
        rw [LinearMap.mem_ker];rfl))
  refine ⟨Module.finrank F K,eq.trans (count K),?_⟩
  have dim : Module.finrank F V ≤ Module.finrank F K + Module.finrank F W := by
    have d := LinearMap.finrank_range_add_finrank_ker g
    have m := Submodule.finrank_le (LinearMap.range g)
    unfold K
    omega
  rw [count V,count W,←pow_add]
  exact Nat.pow_le_pow_right (by decide) dim

lemma ker4 (f : V → W) (h : ∀ x y, f (x+y)=f x+f y)
    (size : 4*Fintype.card W ≤ Fintype.card V) :
    ∑ x : V, (if f x=0 then (1:D) else 0)=0 := by
  obtain ⟨d,e,le⟩ := kernel_size f h
  have p : 4 ≤ (2:ℕ)^d := Nat.le_of_mul_le_mul_right (size.trans le) Fintype.card_pos
  have b : 2 ≤ d := by by_contra! lt;interval_cases d <;> norm_num at p
  have cast := congrArg (Nat.cast (R:=D)) e
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat] at cast
  rw [cast,show d=2+(d-2) by omega,pow_add,show (2:D)^2=0 by decide,zero_mul]

lemma ker2 (f : V → W) (h : ∀ x y, f (x+y)=f x+f y)
    (size : 2*Fintype.card W ≤ Fintype.card V) :
    2*(∑ x : V, (if f x=0 then (1:D) else 0))=0 := by
  obtain ⟨d,e,le⟩ := kernel_size f h
  have p : 2 ≤ (2:ℕ)^d := Nat.le_of_mul_le_mul_right (size.trans le) Fintype.card_pos
  have b : 1 ≤ d := by by_contra! lt;interval_cases d <;> norm_num at p
  have cast := congrArg (Nat.cast (R:=D)) e
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat] at cast
  rw [cast,show d=1+(d-1) by omega,pow_add,pow_one,←mul_assoc,show (2:D)*2=0 by decide,zero_mul]

structure Code (I V : Type*) [Fintype I] [AddCommGroup V] [Module F V] [Fintype V] where
  X : V → I → P
  ad : ∀ x y, X (x+y)=X x+X y
  inj : Function.Injective X
  size : Fintype.card V=2^Fintype.card I
  iso : ∀ x y, form (X x) (X y)=0

variable (C : Code I V)

def onLines (t : I → Fin 3) (z : I → P) := ∀ i, hit (t i) (z i)
def total (t : I → Fin 3) := ∑ x, if onLines t (C.X x) then (1:ℕ) else 0
def rcount (v : I) (t : I → Fin 3) := ∑ x, if off v t (C.X x) ∧ C.X x v=0 then (1:ℕ) else 0
def wt (t : I → Fin 3) : D := if total C t=2 then 1 else 0

lemma root_power (v : I) (t : I → Fin 3) : ∃ d : ℕ, rcount C v t=2^d := by
  let f (x : V) : P × (I → F) :=
    (C.X x v, fun i => if i=v then 0 else det (C.X x i) (line (t i)))
  have a (x y) : f (x+y)=f x+f y := by
    apply Prod.ext
    · simp [f,C.ad]
    funext i
    simp only [f,C.ad,Prod.snd_add,Pi.add_apply,add_det]
    split <;> simp
  obtain ⟨d,e,_⟩ := kernel_size f a
  refine ⟨d,?_⟩
  rw [←e]
  refine sum_congr rfl fun x _ => ?_
  apply if_congr _ rfl rfl
  change _ ↔ f x=0
  constructor
  · rintro ⟨h,g⟩
    apply Prod.ext
    · exact g
    funext i
    change (if i=v then 0 else det (C.X x i) (line (t i)))=0
    split
    · rfl
    next ne => exact h i ne
  intro e
  refine ⟨fun i hi => ?_,congrArg Prod.fst e⟩
  have p := congrFun (congrArg Prod.snd e) i
  change (if i=v then 0 else det (C.X x i) (line (t i)))=0 at p
  rwa [if_neg hi] at p

lemma off_det (v : I) (t : I → Fin 3) (x y : V)
    (a : off v t (C.X x)) (b : off v t (C.X y)) :
    det (C.X x v) (C.X y v)=0 := by
  have e := C.iso x y
  unfold form at e
  rw [sum_eq_single v] at e
  · exact e
  · exact fun i _ ne => hit_parallel _ _ _ (a i ne) (b i ne)
  · simp

lemma one_root (v : I) (t : I → Fin 3) :
    (∑ j : Fin 3, wt C (Function.update t v j))=(rcount C v t:D) := by
  have root := quartic_self_dual_line_count C.X C.ad C.inj C.size C.iso v t
  change _ = 2 * rcount C v t at root
  obtain ⟨d,hd⟩ := root_power C v t
  obtain ⟨x,hx,nx⟩ : ∃ x, off v t (C.X x) ∧ C.X x v≠0 := by
    by_contra! no
    have e : (∑ x, if off v t (C.X x) then (1:ℕ) else 0)=rcount C v t := by
      refine sum_congr rfl fun y _ => ?_
      exact if_congr ⟨fun h => ⟨h,no y h⟩,And.left⟩ rfl rfl
    have : 0 < rcount C v t := hd.symm ▸ by positivity
    omega
  have byline (j : Fin 3) :
      total C (Function.update t v j) =
      if hit j (C.X x v) then 2 * rcount C v t else rcount C v t := by
    have e (y : V) : onLines (Function.update t v j) (C.X y) ↔
        off v t (C.X y) ∧ hit j (C.X y v) := by
      constructor
      · intro h
        exact ⟨fun i hi => by simpa [hi] using h i,by simpa using h v⟩
      rintro ⟨q,r⟩ i
      by_cases hi : i=v
      · simpa [hi] using r
      simpa [hi] using q i hi
    unfold total
    by_cases h : hit j (C.X x v)
    · rw [if_pos h,←root]
      refine sum_congr rfl fun y _ => if_congr ((e y).trans ?_) rfl rfl
      exact ⟨And.left,fun p => ⟨p,
        (by decide : ∀ i : Fin 3, ∀ a b : P, a≠0 → hit i a → det a b=0 → hit i b)
          j _ _ nx h (off_det C v t x y hx p)⟩⟩
    rw [if_neg h]
    refine sum_congr rfl fun y _ => if_congr ((e y).trans ?_) rfl rfl
    exact ⟨fun p => ⟨p.1,
      (by decide : ∀ i : Fin 3, ∀ a b : P, ¬hit i a → hit i b → det a b=0 → b=0)
        j _ _ h p.2 (off_det C v t x y hx p.1)⟩,
      fun p => ⟨p.1,by rw [p.2];exact hit_zero _⟩⟩
  have aux (p : P) (np : p≠0) (d : ℕ) :
      (∑ j : Fin 3, if (if hit j p then 2*2^d else 2^d : ℕ)=2 then (1:D) else 0) =
        ((2^d:ℕ):D) := by
    by_cases a : d<2
    · interval_cases d <;> revert np p <;> decide
    have g : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d)
    rw [sum_eq_zero]
    · push_cast
      rw [show d=2+(d-2) by omega,pow_add,show (2:D)^2=0 by decide,zero_mul]
    intro i _
    apply if_neg
    split <;> omega
  simp only [wt,byline,hd]
  exact aux _ nx d

lemma update_sum (v : I) (f : (I → Fin 3) → D) :
    ∑ t : I → Fin 3, ∑ j : Fin 3, f (Function.update t v j) = 3*∑ t, f t := by
  let e : ((I → Fin 3) × Fin 3) ≃ ((I → Fin 3) × Fin 3) :=
    ⟨fun p => (Function.update p.1 v p.2,p.1 v),
     fun p => (Function.update p.1 v p.2,p.1 v),
     by intro p;simp,by intro p;simp⟩
  rw [←Fintype.sum_prod_type' (fun t j => f (Function.update t v j))]
  apply (Fintype.sum_equiv e _ (fun p => f p.1) (fun p => rfl)).trans
  rw [Fintype.sum_prod_type]
  simp [mul_sum]

end
end Q3798Plane

open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 3700
namespace Q3798Plane
open Q3798Fourier
open scoped Classical
noncomputable section
variable {V I : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype I] [DecidableEq I]

def compat (x y : I → P) := ∀ i, det (x i) (y i)=0
def zeros (x y : I → P) := univ.filter fun i => x i=0 ∧ y i=0

lemma weight3 (k : ℕ) : (3:D)^k = 1+2*(k:D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    exact (by decide : ∀ x : D, (1+2*x)*3=1+2*(x+1)) _

lemma common (x y : I → P) :
    (∑ t, if onLines t x ∧ onLines t y then (1:D) else 0) =
      if compat x y then 1+2*((zeros x y).card:D) else 0 := by
  have p (t : I → Fin 3) :
      (if onLines t x ∧ onLines t y then (1:D) else 0) =
        ∏ i, if hit (t i) (x i) ∧ hit (t i) (y i) then (1:D) else 0 := by
    split
    · next h => symm;exact prod_eq_one fun i _ => if_pos ⟨h.1 i,h.2 i⟩
    next h =>
      have ex : ∃ i, ¬(hit (t i) (x i) ∧ hit (t i) (y i)) := by
        by_contra! ne
        exact h ⟨fun i => (ne i).1,fun i => (ne i).2⟩
      obtain ⟨i,e⟩ := ex
      exact (prod_eq_zero (mem_univ i) (if_neg e)).symm
  simp_rw [p]
  rw [←Fintype.prod_sum (fun i j => if hit j (x i) ∧ hit j (y i) then (1:D) else 0)]
  have q (i) : (∑ j : Fin 3, if hit j (x i) ∧ hit j (y i) then (1:D) else 0) =
      if det (x i) (y i)=0 then (if x i=0 ∧ y i=0 then (3:D) else 1) else 0 := by
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using
      congrArg (Nat.cast (R:=D)) (joint (x i) (y i))
  simp_rw [q]
  split
  · next h =>
    unfold compat at h
    simp only [h,if_true]
    rw [←prod_filter,prod_const,weight3]
    rfl
  next h =>
    unfold compat at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

variable (C : Code I V)

lemma line_sum (z : I → P) :
    (∑ t, if onLines t z then (1:D) else 0)=
      1+2*(((univ.filter fun i => z i=0).card):D) := by
  have h : compat z z := fun i => det_self _
  simpa only [and_self,if_pos h,zeros] using common z z

lemma vzero (v : I) (n : 5 ≤ Fintype.card I) :
    (∑ x, if C.X x v=0 then (1:D) else 0)=0 := by
  apply ker4 (fun x => C.X x v) (fun x y => by simp [C.ad])
  rw [C.size,Fintype.card_prod,ZMod.card]
  exact (show 4*(2*2) ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide) n)

lemma tzero (v i : I) (n : 5 ≤ Fintype.card I) :
    2*(∑ x, if C.X x v=0 ∧ C.X x i=0 then (1:D) else 0)=0 := by
  have k := ker2 (fun x => (C.X x v,C.X x i)) (fun x y => by simp [C.ad,Prod.mk_add_mk]) (by
    simp only [C.size,Fintype.card_prod,ZMod.card]
    exact (show 2*(2*2*(2*2)) ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide) n))
  simpa only [Prod.mk_eq_zero] using k

lemma transition_zero (v : I) (n : 5 ≤ Fintype.card I) :
    ∑ t, wt C t=0 := by
  have eq (t) : (rcount C v t:D)=∑ x, if C.X x v=0 then
      (if onLines t (C.X x) then (1:D) else 0) else 0 := by
    unfold rcount
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    refine sum_congr rfl fun x _ => ?_
    by_cases z : C.X x v=0
    · rw [if_pos z]
      apply if_congr _ rfl rfl
      exact ⟨fun h i => by
        by_cases a : i=v
        · rw [a,z];exact hit_zero _
        exact h.1 i a,fun h => ⟨fun i _ => h i,z⟩⟩
    simp [z]
  have term (x : V) :
      (∑ t, if C.X x v=0 then (if onLines t (C.X x) then (1:D) else 0) else 0) =
      (if C.X x v=0 then (1:D) else 0)+
      2*∑ i, if C.X x v=0 ∧ C.X x i=0 then (1:D) else 0 := by
    by_cases z : C.X x v=0
    · simp only [z,if_true,true_and]
      rw [line_sum,sum_boole]
    simp [z]
  have h : 3*(∑ t, wt C t)=0 := by
    rw [←update_sum v]
    simp_rw [one_root C v,eq]
    rw [sum_comm]
    simp_rw [term]
    rw [sum_add_distrib,vzero C v n,zero_add,←mul_sum,sum_comm,mul_sum]
    exact sum_eq_zero fun i _ => tzero C v i n
  exact (by decide : ∀ x : D, 3*x=0 → x=0) _ h

def mark (x : V) : D := ∑ t, if onLines t (C.X x) then wt C t else 0
def bucket (v : I) (x : V) : D :=
  ∑ y, if C.X y v=0 ∧ compat (C.X x) (C.X y) then (1:D) else 0

lemma mark_at_zero (x : V) (nx : x≠0) (v : I) (z : C.X x v=0) :
    mark C x=bucket C v x := by
  have eq (t : I → Fin 3) (j) : onLines (Function.update t v j) (C.X x) ↔
      onLines t (C.X x) := by
    constructor <;> intro h i <;> by_cases e : i=v
    · rw [e,z];apply hit_zero
    · simpa [e] using h i
    · rw [e,z];apply hit_zero
    · simpa [e] using h i
  have wtup (t) : (∑ j, if onLines (Function.update t v j) (C.X x) then
      wt C (Function.update t v j) else 0) =
      ∑ y, if C.X y v=0 then
        (if onLines t (C.X x) ∧ onLines t (C.X y) then (1:D) else 0) else 0 := by
    simp only [eq]
    by_cases h : onLines t (C.X x)
    swap
    · simp [h]
    simp only [h,if_true,true_and,one_root C v t]
    unfold rcount
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : C.X y v=0
    · rw [if_pos hy]
      apply if_congr _ rfl rfl
      exact ⟨fun g i => by
        by_cases a : i=v
        · rw [a,hy];exact hit_zero _
        exact g.1 i a,fun g => ⟨fun i _ => g i,hy⟩⟩
    simp [hy]
  let f (y : V) := if C.X y v=0 ∧ compat (C.X x) (C.X y) then
      2*((zeros (C.X x) (C.X y)).card:D) else 0
  have cancel (g : V → D) (tr : ∀ y, g (y+x)=g y) (sm : ∀ y, 2*g y=0) :
      ∑ y, g y=0 := by
    apply sum_involution (fun y _ => y+x)
    · intro y _;rw [tr,←two_mul,sm]
    · intro y _ _ e;exact nx (add_left_cancel (e.trans (add_zero y).symm))
    · exact fun _ _ => mem_univ _
    · intro y _;rw [add_assoc,dbl,add_zero]
  have ce (y : V) : compat (C.X x) (C.X (y+x)) ↔ compat (C.X x) (C.X y) := by
    simp only [compat,C.ad,Pi.add_apply,det_add,det_self,add_zero]
  have add (y : V) : C.X (y+x) v= C.X y v := by simp [C.ad,z]
  have cf : ∑ y, f y=0 := by
    apply cancel
    · intro y
      have e : zeros (C.X x) (C.X (y+x))=zeros (C.X x) (C.X y) := by
        ext i
        by_cases u : C.X x i=0 <;> simp [zeros,C.ad,u]
      simp only [f,e,ce,add]
    intro y
    unfold f; split
    · exact (by decide : ∀ a : D, 2*(2*a)=0) _
    rw [mul_zero]
  have small : 2*bucket C v x=0 := by
    unfold bucket
    rw [mul_sum]
    apply cancel
    · intro y;simp only [ce,add]
    intro y;split <;> decide
  have r (y : V) :
      (∑ t, if C.X y v=0 then
        (if onLines t (C.X x) ∧ onLines t (C.X y) then (1:D) else 0) else 0) =
        (if C.X y v=0 ∧ compat (C.X x) (C.X y) then (1:D) else 0)+f y := by
    by_cases a : C.X y v=0
    · simp only [a,if_true,common,f,true_and]
      split <;> simp
    simp [a,f]
  have e : 3*mark C x=bucket C v x := by
    unfold mark
    rw [←update_sum v]
    simp_rw [wtup]
    rw [sum_comm]
    simp_rw [r]
    rw [sum_add_distrib,cf,add_zero];rfl
  exact (by decide : ∀ a b : D, 3*a=b → 2*b=0 → a=b) _ _ e small

end
end Q3798Plane


open Finset
set_option maxHeartbeats 4400000
set_option maxRecDepth 3600
namespace Q3798Plane
open Q3798Fourier
open scoped Classical
noncomputable section
variable {V I : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype I] [DecidableEq I]
variable (C : Code I V)

lemma c0 : C.X 0=0 := zero C.X C.ad
lemma mark0 (n : 5 ≤ Fintype.card I) (v : I) : mark C 0=0 := by
  have z (t) : onLines t (C.X 0) := by rw [c0];exact fun i => hit_zero _
  simp only [mark,z,if_true]
  exact transition_zero C v n

lemma dual_compat (x y : I → P) : compat x y ↔ compat y x := by
  exact ⟨fun h i => (det_symm _ _).trans (h i),fun h i => (det_symm _ _).trans (h i)⟩

def mass (v : I) := ∑ x, if C.X x v=0 then bucket C v x else 0
def double (v w : I) := ∑ x, if C.X x v=0 ∧ C.X x w=0 then mark C x else 0

lemma first_mass (n : 5 ≤ Fintype.card I) (v : I) (x : V) (z : C.X x v=0) :
    mark C x=bucket C v x := by
  by_cases e : x=0
  · subst x
    rw [mark0 C n v]
    have h (y : V) : compat (C.X 0) (C.X y) := by
      intro i
      rw [c0];simp [det]
    simp only [bucket,h,and_true]
    exact (vzero C v n).symm
  exact mark_at_zero C x e v z

lemma avoid (n : 5 ≤ Fintype.card I) (v w : I) :
    (∑ x, if C.X x v=0 ∧ C.X x w≠0 then bucket C v x else 0)=0 := by
  let A (x : V) := C.X x v=0 ∧ C.X x w≠0
  let B (y : V) := C.X y v=0 ∧ C.X y w=0
  let f (x y : V) : D := if A x ∧ B y ∧ compat (C.X x) (C.X y) then 1 else 0
  have eq (x : V) : (if A x then bucket C v x else 0) = 2*∑ y, f x y := by
    by_cases ax : A x
    swap
    · simp [f,ax]
    rw [if_pos ax,bucket]
    have h (y) : (if C.X y v=0 ∧ compat (C.X x) (C.X y) then (1:D) else 0)=
        f x y + f x (y+x) := by
      have c : compat (C.X x) (C.X (y+x)) ↔ compat (C.X x) (C.X y) := by
        simp only [compat,C.ad,Pi.add_apply,det_add,det_self,add_zero]
      have ay : C.X (y+x) v=C.X y v := by simp [C.ad,ax.1]
      by_cases g : compat (C.X x) (C.X y)
      swap
      · simp [f,c,g]
      have b : C.X y w=0 ∨ C.X y w=C.X x w :=
        (by decide : ∀ p q : P, p≠0 → det p q=0 → q=0 ∨ q=p) _ _ ax.2 (g w)
      have aw : C.X (y+x) w=C.X y w+C.X x w := by simp [C.ad]
      rcases b with h|h
      · simp [f,B,ax,c,g,ay,aw,h,ax.2]
      simp [f,B,ax,c,g,ay,aw,h,ax.2,dbl]
    have shift : ∑ y, f x (y+x) = ∑ y, f x y :=
      Equiv.sum_comp (Equiv.addRight x) (f x)
    simp_rw [h]
    rw [sum_add_distrib,shift,two_mul]
  have row (y : V) : (∑ x, 2*f x y)=0 := by
    by_cases by0 : B y
    swap
    · simp [f,by0]
    by_cases zy : y=0
    · subst y
      have h (x : V) : 2*f x 0 =
          2*(if C.X x v=0 then (1:D) else 0)-
          2*(if C.X x v=0 ∧ C.X x w=0 then (1:D) else 0) := by
        have c : compat (C.X x) (C.X 0) := by intro i;rw [c0];simp [det]
        unfold f A
        simp only [by0,c,and_true]
        by_cases a : C.X x v=0 <;> by_cases b : C.X x w=0 <;> simp [a,b]
      simp_rw [h]
      rw [sum_sub_distrib,←mul_sum,←mul_sum,vzero C v n,tzero C v w n,mul_zero,sub_zero]
    apply sum_involution (fun x _ => x+y)
    · intro x _
      have c : compat (C.X (x+y)) (C.X y) ↔ compat (C.X x) (C.X y) := by
        simp only [compat,C.ad,Pi.add_apply,add_det,det_self,add_zero]
      have a : A (x+y) ↔ A x := by simp [A,C.ad,by0.1,by0.2]
      simp only [f,a,c]
      split <;> decide
    · intro x _ _ e;exact zy (add_left_cancel (e.trans (add_zero x).symm))
    · exact fun _ _ => mem_univ _
    · intro x _;rw [add_assoc,dbl,add_zero]
  change (∑ x, if A x then bucket C v x else 0)=0
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun y _ => row y)

lemma same_mass (n : 5 ≤ Fintype.card I) (v w : I) :
    double C v w=mass C v := by
  unfold double mass
  conv_lhs =>
    rw [←add_zero (∑ x, if C.X x v=0 ∧ C.X x w=0 then mark C x else 0)]
    rhs
    rw [←avoid C n v w]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : C.X x v=0
  · by_cases b : C.X x w=0 <;> simp [a,b,first_mass C n v x a]
  simp [a]

lemma masses (n : 5 ≤ Fintype.card I) (v w : I) : mass C v=mass C w := by
  rw [←same_mass C n v w,←same_mass C n w v];simp only [double,and_comm]

lemma small_mark (x : V) (v : I) (z : C.X x v=0) (n : 5 ≤ Fintype.card I) :
    2*mark C x=0 := by
  by_cases nx : x=0
  · rw [nx,mark0 C n v,mul_zero]
  rw [first_mass C n _ _ z,bucket,mul_sum]
  apply sum_involution (fun y _ => y+x)
  · intro y _
    have c : compat (C.X x) (C.X (y+x)) ↔ compat (C.X x) (C.X y) := by
      simp only [compat,C.ad,Pi.add_apply,det_add,det_self,add_zero]
    have h : C.X (y+x) v=C.X y v := by simp [C.ad,z]
    simp only [c,h]
    split <;> decide
  · intro y _ _ e;exact nx (add_left_cancel (e.trans (add_zero y).symm))
  · exact fun _ _ => mem_univ _
  · intro y _;rw [add_assoc,dbl,add_zero]

lemma many (n : 5 ≤ Fintype.card I) (x : V)
    (v : I) (z : C.X x v=0)
    (h : 3 ≤ (univ.filter fun i => C.X x i=0).card) : mark C x=0 := by
  by_cases nx : x=0
  · rw [nx,mark0 C n v]
  obtain ⟨r,nr⟩ : ∃ r, C.X x r≠0 := by
    by_contra! no
    exact nx (C.inj ((funext no).trans (c0 C).symm))
  let J := univ.filter fun i => C.X x i≠0
  let S := J.erase r
  let f (y : V) : P × (↥S → F) := (C.X y v, fun i => det (C.X x i.val) (C.X y i.val))
  have size : 4*Fintype.card (P × (↥S → F)) ≤ Fintype.card V := by
    rw [C.size,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,ZMod.card]
    have hj : J.card+(univ.filter fun i => C.X x i=0).card=Fintype.card I := by
      rw [add_comm,←card_univ (α:=I)];exact card_filter_add_card_filter_not _
    have hs : S.card+4 ≤ Fintype.card I := by
      have p : r ∈ J := mem_filter.mpr ⟨mem_univ _,nr⟩
      have j := card_pos.mpr (show J.Nonempty from ⟨r,p⟩)
      unfold S;rw [card_erase_of_mem p];omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
    rw [pow_add];ring_nf;exact le_rfl
  have a (y u) : f (y+u)=f y+f u := by
    apply Prod.ext
    · simp [f,C.ad]
    funext i
    simp [f,C.ad,det_add]
  have he (y) : f y=0 ↔ C.X y v=0 ∧ compat (C.X x) (C.X y) := by
    constructor
    · intro g
      have q (i : I) (hi : i≠r) : det (C.X x i) (C.X y i)=0 := by
        by_cases e : C.X x i=0
        · simp [e,det]
        exact congrFun (congrArg Prod.snd g) ⟨i,mem_erase.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
      refine ⟨congrArg Prod.fst g,fun i => ?_⟩
      by_cases e : i=r
      · subst i
        have t := C.iso x y
        unfold form at t
        rw [sum_eq_single r (fun i _ hi => q i hi) (by simp)] at t
        exact t
      exact q i e
    rintro ⟨b,c⟩
    exact Prod.ext b (funext fun i => c i.val)
  rw [first_mass C n _ _ z,bucket]
  exact (sum_congr rfl (fun y _ => if_congr (he y).symm rfl rfl)).trans (ker4 f a size)

end
end Q3798Plane


open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000
namespace Q3798Plane
open Q3798Fourier
open scoped Classical
noncomputable section

variable {V I : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype I] [DecidableEq I]
variable (C : Code I V)

def good (x : V) : Prop := (∀ i, C.X x i ≠ 0) ∧
    (∑ y, if compat (C.X x) (C.X y) then (1:ℕ) else 0)=2

lemma full (x : V) (h : ∀ i, C.X x i ≠ 0) :
    mark C x=if good C x then 1 else 0 := by
  have e (t) (ht : onLines t (C.X x)) :
      total C t = ∑ y, if compat (C.X x) (C.X y) then (1:ℕ) else 0 := by
    refine sum_congr rfl fun y _ => if_congr ?_ rfl rfl
    exact ⟨fun hy i => hit_parallel _ _ _ (ht i) (hy i),fun hc i =>
      (by decide : ∀ j : Fin 3, ∀ a b : P, a≠0 → hit j a → det a b=0 → hit j b)
        _ _ _ (h i) (ht i) (hc i)⟩
  have c : (∑ t, if onLines t (C.X x) then (1:D) else 0)=1 := by
    rw [line_sum];simp [h]
  unfold mark
  rw [←one_mul (if good C x then (1:D) else 0)]
  conv_rhs => lhs; rw [←c]
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases t0 : onLines t (C.X x)
  · simp [t0,wt,e t t0,good,h]
  simp [t0]

lemma mark_sum (v : I) (n : 5 ≤ Fintype.card I) : ∑ x, mark C x=0 := by
  have e (t : I → Fin 3) :
      (∑ x, if onLines t (C.X x) then wt C t else 0) = 2*wt C t := by
    by_cases a : total C t=2
    · have g := congrArg (Nat.cast (R:=D)) a
      simp only [total,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat] at g
      simpa only [wt,if_pos a,mul_one] using g
    simp [wt,a]
  unfold mark
  rw [sum_comm]
  simp_rw [e]
  rw [←mul_sum,transition_zero C v n,mul_zero]

def missing (x : V) := univ.filter fun i => C.X x i=0

lemma expansion (n : 5 ≤ Fintype.card I) (x : V) :
    mark C x = (if good C x then (1:D) else 0) +
      (∑ v, if C.X x v=0 then mark C x else 0)+
      ∑ S ∈ powersetCard 2 (univ : Finset I), if S ⊆ missing C x then mark C x else 0 := by
  let S := missing C x
  have eq : ((powersetCard 2 (univ : Finset I)).filter fun T => T ⊆ missing C x) = powersetCard 2 S := by
    ext T
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,S,and_comm]
  rw [←sum_filter,←sum_filter,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_powersetCard]
  change mark C x = _ + (S.card:D)*_ + ((S.card.choose 2:D)*_)
  by_cases a : ∀ i, C.X x i≠0
  · have z : S=∅ := by ext i;simp [S,missing,a]
    rw [z,card_empty,show Nat.choose 0 2=0 by decide,Nat.cast_zero,zero_mul,add_zero,add_zero]
    exact full C x a
  have bad : ¬good C x := fun h => a h.1
  rw [if_neg bad,zero_add]
  push Not at a
  obtain ⟨v,hv⟩ := a
  have ht : 0 < S.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  by_cases b : 3 ≤ S.card
  · rw [many C n x v hv b];simp
  have sm := small_mark C x v hv n
  rcases (show S.card=1 ∨ S.card=2 by omega) with e|e
  · rw [e,show Nat.choose 1 2=0 by decide];simp
  rw [e,show Nat.choose 2 2=1 by decide,Nat.cast_ofNat,Nat.cast_one,one_mul,sm,zero_add]

lemma finish (v : I) (n : 5 ≤ Fintype.card I) :
    (∑ x, if good C x then (1:D) else 0) =
      (Nat.choose (Fintype.card I+1) 2:D)*mass C v := by
  have d (T : Finset I) (hT : T ∈ powersetCard 2 univ) :
      (∑ x, if T ⊆ missing C x then mark C x else 0)=mass C v := by
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
    rw [masses C n v i,←same_mass C n i j]
    refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
    simp [missing,insert_subset_iff]
  have s (i : I) : (∑ x, if C.X x i=0 then mark C x else 0)=mass C v := by
    rw [masses C n v i,mass]
    refine sum_congr rfl fun x _ => ?_
    split
    · next z => exact first_mass C n i x z
    rfl
  have m : 2*mass C v=0 := by
    rw [←s v,mul_sum]
    refine sum_eq_zero fun x _ => ?_
    split
    · next z => exact small_mark C x v z n
    rw [mul_zero]
  have e := mark_sum C v n
  rw [sum_congr rfl (fun x _ => expansion C n x)] at e
  rw [sum_add_distrib,sum_add_distrib,
    sum_comm (f:=fun x i => if C.X x i=0 then mark C x else 0),
    sum_comm (f:=fun x T => if T ⊆ missing C x then mark C x else 0),
    sum_congr rfl d,sum_congr rfl (fun i _ => s i),sum_const,sum_const,
    card_powersetCard,card_univ,nsmul_eq_mul,nsmul_eq_mul,add_assoc,←add_mul] at e
  rw [show Nat.choose (Fintype.card I+1) 2=Fintype.card I+(Fintype.card I).choose 2 by
    rw [Nat.choose_succ_succ];simp,Nat.cast_add]
  exact (by decide : ∀ a b c : D, a+b*c=0 → 2*c=0 → a=b*c) _ _ _ e m

end
end Q3798Plane

open scoped Classical in
theorem quartic_binary_transition_congruence {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] (C : Q3798Plane.Code I V)
    (v : I) (n : 5 ≤ Fintype.card I) :
    (∑ x, if Q3798Plane.good C x then (1:ZMod 4) else 0) =
      (Nat.choose (Fintype.card I+1) 2:ZMod 4)*
        (∑ x, ∑ y, if C.X x v=0 ∧ C.X y v=0 ∧ Q3798Plane.compat (C.X x) (C.X y)
          then (1:ZMod 4) else 0) := by
  rw [Q3798Plane.finish C v n]
  unfold Q3798Plane.mass Q3798Plane.bucket
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : C.X x v=0 <;> simp [h]
