import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticAlternatingFiberModFour
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Code

/-!
# quartic_intersection_mod_eight

Topic: graphs   Node: 69507d5f304b

Provenance: original. Related work: OP-3798. Compare quartic_turn_intersection_residue, where the two local turns agree and the intersection boundary avoids the root. For distinct turns a factor of six calls for one extra binary digit of precision. The proof adapts the determinant pairing of quartic_alternating_zero_count and the local weights of quartic_binary_transition_congruence. Experiment 68811.

Let G be a finite connected simple quartic graph of order n at least five. Fix a vertex v, an incident edge p, and a nonzero binary vertex vector r of coordinate sum zero. Count ordered pairs of even edge sets, both avoiding p, whose intersection has boundary r. This count is congruent modulo eight to 2(n−1) times the number of unordered partitions of G minus v into two spanning trees.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3200
namespace Q3798Eighth
open Q3798Fourier
noncomputable section
variable {V L : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup L] [Module F L] [Fintype L]

lemma fixed8 {n : ℕ} (D : L → Fin n → Fin n → F)
    (sym : ∀ l i j, D l i j=D l j i) (diag : ∀ l i, D l i i=0)
    (ad : ∀ l k i j, D (l+k) i j=D l i j + D k i j)
    (hn : 5 ≤ n) (size : Module.finrank F L+2=n)
    (σ : Equiv.Perm (Fin n)) (inv : σ⁻¹=σ) :
    ∑ l, ∏ i, D l (σ i) i = 0 := by
  classical
  let S := univ.filter fun i => i < σ i
  let f (l : L) (i : S) := D l (σ i.val) i.val
  have sm : S.card < Module.finrank F L := by
    have b : 2*S.card ≤ n := tiny σ inv (by omega)
    omega
  have less : Fintype.card (↥S → F) < Fintype.card L := by
    rw [Fintype.card_fun,Fintype.card_coe,ZMod.card,count L]
    exact Nat.pow_lt_pow_right (by decide) sm
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f less
  have pos : a+b≠0 := fun z => ne (add_right_cancel (z.trans (dbl b).symm))
  have eq (i) (hi : i < σ i) : D a (σ i) i=D b (σ i) i :=
    congrFun e ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have d (i) : σ (σ i)=i := by
    have t : σ⁻¹ (σ i)=i := σ.symm_apply_apply i
    rwa [inv] at t
  apply pair_off _ pos
  intro l
  refine prod_congr rfl fun i _ => ?_
  rw [ad,ad,add_eq_left]
  rcases lt_trichotomy i (σ i) with h|h|h
  · rw [eq i h,dbl]
  · rw [←h,diag,diag,add_zero]
  have q := eq (σ i) (by rw [d];exact h)
  rw [d] at q
  rw [sym a,sym b,q,dbl]

lemma detsum8 (B : L → LinearMap.BilinForm F V)
    (ad : ∀ l k x y, B (l+k) x y = B l x y+B k x y)
    (sym : ∀ l x y, B l x y=B l y x) (diag : ∀ l x, B l x x=0)
    {n : ℕ} (b : Module.Basis (Fin n) F V)
    (hn : 5 ≤ n) (size : Module.finrank F L+2=n) :
    ∑ l, (LinearMap.BilinForm.toMatrix b (B l)).det = 0 := by
  classical
  let D := fun l i j => B l (b i) (b j)
  let f := fun (σ : Equiv.Perm (Fin n)) =>
    ((Equiv.Perm.sign σ:ℤ):F)*(∑ l, ∏ i, D l (σ i) i)
  have same (σ : Equiv.Perm (Fin n)) : f σ⁻¹=f σ := by
    unfold f
    rw [Equiv.Perm.sign_inv]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    apply Fintype.prod_equiv σ.symm
    intro i
    change D l (σ.symm i) i = D l (σ (σ.symm i)) (σ.symm i)
    rw [σ.apply_symm_apply]
    exact sym _ _ _
  simp_rw [Matrix.det_apply',LinearMap.BilinForm.toMatrix_apply]
  rw [sum_comm]
  simp_rw [←mul_sum]
  change (∑ σ, f σ)=0
  apply sum_involution (fun σ _ => σ⁻¹)
  · intro σ _;rw [same,dbl]
  · intro σ _ nz inv
    exact nz (by
      unfold f
      rw [fixed8 D (fun l i j => sym _ _ _) (fun l i => diag _ _) (fun l k i j => ad _ _ _ _)
        hn size σ inv,mul_zero])
  · exact fun _ _ => inv_inv _
  · exact fun _ _ => mem_univ _

end

open scoped Classical in
lemma zeros8 {V L : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup L] [Module (ZMod 2) L] [Fintype L]
    (B : L → LinearMap.BilinForm (ZMod 2) V)
    (ad : ∀ l k x y, B (l+k) x y = B l x y+B k x y)
    (sym : ∀ l x y, B l x y=B l y x) (diag : ∀ l x, B l x x=0)
    (pos : 5 ≤ Module.finrank (ZMod 2) V)
    (lt : Module.finrank (ZMod 2) L+2 ≤ Module.finrank (ZMod 2) V) :
    8 ∣ (∑ x : V, ∑ y : V, if ∀ l : L, B l x y=0 then 1 else (0:ℕ)) := by
  classical
  let N := ∑ x : V, ∑ y : V, if ∀ l : L, B l x y=0 then 1 else (0:ℕ)
  let K := ∑ l : L, ∑ x : V, if ∀ y : V, B l x y=0 then 1 else (0:ℕ)
  let S := ∑ x : V, ∑ y : V, ∑ l : L, Q3798Fourier.sign (B l x y)
  have t : S = Fintype.card L*(N:ℤ) := by
    unfold S N
    simp only [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Q3798Fourier.ortho _ (fun l k => ad l k x y)]
    split <;> simp
  have t' : S = Fintype.card V*(K:ℤ) := by
    have e (x : V) : (∑ y : V, ∑ l : L, Q3798Fourier.sign (B l x y)) =
        ∑ l : L, ∑ y : V, Q3798Fourier.sign (B l x y) := sum_comm
    unfold S K
    simp_rw [e]
    rw [sum_comm]
    simp only [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
    rw [Q3798Fourier.ortho _ (fun a b => map_add (B l x) a b)]
    split <;> simp
  have eq : Fintype.card L*N=Fintype.card V*K := by exact_mod_cast t.symm.trans t'
  rw [Q3798Fourier.count L,Q3798Fourier.count V] at eq
  let d := Module.finrank (ZMod 2) V-Module.finrank (ZMod 2) L
  have p : N=2^d*K := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^Module.finrank (ZMod 2) L)
    rw [eq,←mul_assoc,←pow_add,show Module.finrank (ZMod 2) L+d=Module.finrank (ZMod 2) V by
      unfold d;omega]
  change 8 ∣ N
  rw [p]
  by_cases more : 3 ≤ d
  · rw [show d=3+(d-3) by omega,pow_add,mul_assoc]
    exact dvd_mul_right _ _
  have a : Module.finrank (ZMod 2) L+2=Module.finrank (ZMod 2) V := by unfold d at more;omega
  let b := Module.finBasis (ZMod 2) V
  have ek : 2 ∣ K := by
    rw [←ZMod.natCast_eq_zero_iff]
    unfold K
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    simp_rw [fun l => Q3798Fourier.rad (B l) (sym l) b]
    exact detsum8 B ad sym diag b pos a
  rw [show d=2 by unfold d;omega]
  exact Nat.mul_dvd_mul (dvd_refl 4) ek

open scoped Classical in
lemma paired8 {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)
    (sym : ∀ x y, B x y=B y x) (diag : ∀ x, B x x=0)
    (pos : 5 ≤ Module.finrank (ZMod 2) V)
    (size : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) V)
    (t : W) (nt : t≠0) :
    (∑ x : V, ∑ y : V, if B x y=t then (1:ZMod 8) else 0) +
    (∑ x : V, ∑ y : V, if B x y=0 then (1:ZMod 8) else 0)=0 := by
  classical
  let U := Submodule.span (ZMod 2) ({t} : Set W)
  let L := Module.Dual (ZMod 2) (W ⧸ U)
  letI : Fintype L := Fintype.ofInjective (fun l : L => fun w : W => l (U.mkQ w)) (by
    intro l k h
    apply LinearMap.ext
    intro a
    obtain ⟨w,rfl⟩ := U.mkQ_surjective a
    exact congrFun h w)
  have lt : Module.finrank (ZMod 2) L+2 ≤ Module.finrank (ZMod 2) V := by
    unfold L
    rw [Subspace.dual_finrank_eq]
    have d := U.finrank_quotient_add_finrank
    have e : Module.finrank (ZMod 2) U=1 := finrank_span_singleton nt
    omega
  let A := fun l : L => LinearMap.mk₂ (ZMod 2) (fun x y => l (U.mkQ (B x y)))
    (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)
  have eq (x y) : (∀ l : L, A l x y=0) ↔ B x y=t ∨ B x y=0 := by
    change (∀ l : L, l (U.mkQ (B x y))=0) ↔ _
    have sep : (∀ l : L, l (U.mkQ (B x y))=0) ↔ U.mkQ (B x y)=0 := by
      refine ⟨fun h => Classical.byContradiction ?_,fun h l => by rw [h,map_zero]⟩
      intro z
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) z
      exact zero_ne_one ((h l).symm.trans hl)
    rw [sep,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    unfold U
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c,e⟩
      rcases (by decide : ∀ c : ZMod 2, c=0 ∨ c=1) c with rfl|rfl
      · right;simpa using e.symm
      left;simpa using e.symm
    rintro (h|h)
    · exact ⟨1,by simp [h]⟩
    exact ⟨0,by simp [h]⟩
  have z := zeros8 A
    (fun l k x y => rfl)
    (fun l x y => by change l (U.mkQ (B x y))=l (U.mkQ (B y x)); rw [sym])
    (fun l x => by change l (U.mkQ (B x x))=0; simp [diag]) pos lt
  let N (r : W) := ∑ x, ∑ y, if B x y=r then 1 else (0:ℕ)
  have div : 8 ∣ N t + N 0 := by
    have e (x y) : (if ∀ l, A l x y=0 then 1 else (0:ℕ)) =
        (if B x y=t then 1 else 0)+(if B x y=0 then 1 else 0) := by
      simp only [eq]
      split_ifs <;> norm_num <;> grind
    simp only [e,sum_add_distrib] at z
    exact z
  have e := (ZMod.natCast_eq_zero_iff (N t+N 0) 8).mpr div
  simpa only [N,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using e

end Q3798Eighth

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
namespace Q3798Eighth
open Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
abbrev R := ZMod 8
def lift4 : D →+ R where
  toFun a := 2 * (a.val : R)
  map_zero' := by decide
  map_add' := by decide

lemma lift1 : lift4 1=2 := by decide
lemma lift_nat (a : ℕ) : lift4 (a:D)=2*(a:R) := by
  induction a with
  | zero => simp
  | succ a h => rw [Nat.cast_succ,Nat.cast_succ,map_add,h,lift1,mul_add,mul_one]

variable {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module F V] [Fintype V] (C : Code I V)
def z (i : I) (x y : V) := C.X x i=0 ∧ C.X y i=0
instance dz (i : I) (x y : V) : Decidable (z C i x y) :=
  inferInstanceAs (Decidable (C.X x i=0 ∧ C.X y i=0))
def markPair (S : Finset I) (x y : V) : R :=
  if compat (C.X x) (C.X y) then
    ∏ i∈S, if z C i x y then 3 else 1 else 0

lemma update {S : Finset I} {i : I} (hi : i∉S) (x y : V) :
    markPair C (insert i S) x y = markPair C S x y+
      (if z C i x y then 2*markPair C S x y else 0) := by
  by_cases h : compat (C.X x) (C.X y) <;> by_cases t : z C i x y <;>
    simp [markPair,prod_insert hi,h,t] <;> ring

lemma drop4 (S : Finset I) (x y : V) :
    4*markPair C S x y = if compat (C.X x) (C.X y) then 4 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [markPair,mul_ite]
  | @insert i S hi ih =>
    rw [update C hi,mul_add,←ih]
    split
    · rw [←mul_assoc,show (4:R)*2=0 by decide,zero_mul,add_zero]
    rw [mul_zero,add_zero]

lemma diag4 (n : 5≤Fintype.card I) (i j : I) (S : Finset I) :
    (∑ x,∑ y,if z C i x y ∧ z C j x y then 4*markPair C S x y else 0)=0 := by
  simp_rw [drop4]
  let f (x y : V) : R := if z C i x y ∧ z C j x y then
    (if compat (C.X x) (C.X y) then 4 else 0) else 0
  have e : (∑ x,∑ y, if x≠y then f x y else 0)=0 := by
    rw [←Fintype.sum_prod_type' (fun x y => if x≠y then f x y else 0)]
    apply sum_involution (fun p _ => Prod.swap p)
    · rintro ⟨x,y⟩ _
      change (if x≠y then f x y else 0)+(if y≠x then f y x else 0)=0
      have h : f y x=f x y := by
        unfold f
        apply if_congr
        · unfold z; tauto
        · exact if_congr (dual_compat _ _) rfl rfl
        · rfl
      simp only [h,ne_comm (a:=y)]
      unfold f
      split_ifs <;> decide
    · rintro ⟨x,y⟩ _ h e
      have t : y=x := congrArg Prod.fst e
      exact h (by simp [t])
    · exact fun _ _ => mem_univ _
    · intros; rfl
  have d (x y : V) : f x y = (if x≠y then f x y else 0)+
        (if x=y then (if C.X x i=0 ∧ C.X x j=0 then 4 else 0) else 0) := by
    by_cases u : x=y
    · subst y
      have k : compat (C.X x) (C.X x) := fun i => det_self _
      simp [f,z,k]
    simp [u]
  change (∑ x,∑ y, f x y)=0
  have eq (x) : (∑ y,f x y)= (∑ y,if x≠y then f x y else 0)+
      (if C.X x i=0 ∧ C.X x j=0 then 4 else 0) := by
    conv_lhs => arg 2;ext y;rw [d]
    rw [sum_add_distrib]
    simp
  simp_rw [eq]
  rw [sum_add_distrib,e,zero_add]
  have h := congrArg lift4 (tzero C i j n)
  rw [mul_sum,map_sum,map_zero] at h
  apply Eq.trans _ h
  refine sum_congr rfl fun x _ => ?_
  split <;> decide

lemma root_mass (n : 5≤Fintype.card I) (i : I) (S : Finset I) :
    (∑ x,∑ y,if z C i x y then 2*markPair C S x y else 0)=lift4 (mass C i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [mass,map_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : C.X x i=0
    · rw [if_pos h,bucket,map_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases a : C.X y i=0 <;> by_cases b : compat (C.X x) (C.X y) <;>
        simp [z,markPair,h,a,b,lift1]
    simp [z,h]
  | @insert j S hj ih =>
    have e (x y : V) :
        (if z C i x y then 2*markPair C (insert j S) x y else 0)=
        (if z C i x y then 2*markPair C S x y else 0)+
        (if z C i x y ∧ z C j x y then 4*markPair C S x y else 0) := by
      rw [update C hj]
      by_cases a : z C i x y <;> by_cases b : z C j x y <;> simp [a,b] <;> ring
    simp_rw [e,sum_add_distrib]
    rw [ih,diag4 C n i j,add_zero]

lemma expand (n : 5 ≤ Fintype.card I) (v : I) (S : Finset I) :
    (∑ x,∑ y,markPair C S x y) =
    (∑ x,∑ y,if compat (C.X x) (C.X y) then (1:R) else 0)+
       (S.card:R)*lift4 (mass C v) := by
  induction S using Finset.induction_on with
  | empty => simp [markPair]
  | @insert i S hi ih =>
    simp_rw [update C hi,sum_add_distrib]
    rw [ih,root_mass C n i,masses C n i v,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

lemma periods (n : 5≤Fintype.card I) (v : I) :
    (∑ t, (∑ x, if off v t (C.X x) then (1:R) else 0)^2)=0 := by
  have z : (∑ t,(rcount C v t:D))=0 := by
    simp_rw [←one_root C v]
    rw [update_sum,transition_zero C v n,mul_zero]
  have e (t : I → Fin 3) :
      (∑ x, if off v t (C.X x) then (1:R) else 0)^2 =
      lift4 (2*(rcount C v t:D)) := by
    have a := quartic_self_dual_line_count C.X C.ad C.inj C.size C.iso v t
    change _ = 2*rcount C v t at a
    have b := congrArg (Nat.cast (R:=R)) a
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat] at b
    rw [b,two_mul (rcount C v t:D),map_add,lift_nat]
    exact (by decide : ∀ r : R, (2*r)^2=2*r+2*r) _
  simp_rw [e]
  rw [←map_sum,←mul_sum,z,mul_zero,map_zero]

lemma period_term (v : I) (x y : V) :
    (∑ t,if off v t (C.X x) ∧ off v t (C.X y) then (1:R) else 0)=
      3 * markPair C (univ.erase v) x y := by
  let u (i : I) (j : Fin 3) : R :=
    if i=v ∨ (hit j (C.X x i) ∧ hit j (C.X y i)) then 1 else 0
  have eq (t : I → Fin 3) :
      (if off v t (C.X x) ∧ off v t (C.X y) then (1:R) else 0)=∏ i,u i (t i) := by
    split
    · next h =>
      symm
      refine prod_eq_one fun i _ => if_pos ?_
      by_cases a : i=v
      · exact Or.inl a
      exact Or.inr ⟨h.1 i a,h.2 i a⟩
    next h =>
      have e : ∃ i,i≠v ∧ ¬(hit (t i) (C.X x i) ∧ hit (t i) (C.X y i)) := by
        by_contra! ne
        exact h ⟨fun i hi => (ne i hi).1,fun i hi => (ne i hi).2⟩
      obtain ⟨i,a,b⟩ := e
      exact (prod_eq_zero (mem_univ i) (show u i (t i)=0 from if_neg (not_or.mpr ⟨a,b⟩))).symm
  by_cases h : compat (C.X x) (C.X y)
  · simp_rw [eq]
    rw [←Fintype.prod_sum u,←mul_prod_erase _ _ (mem_univ v),markPair,if_pos h]
    have a : (∑ j,u v j)=3 := by simp [u]
    rw [a]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have b := congrArg (Nat.cast (R:=R)) (joint (C.X x i) (C.X y i))
    simpa only [u,if_neg (mem_erase.mp hi).1,or_false,false_or,Nat.cast_sum,
      Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,if_pos (h i),z,
      (mem_erase.mp hi).1] using! b
  rw [markPair,if_neg h,mul_zero]
  refine sum_eq_zero fun t _ => if_neg fun a => h ?_
  intro i
  by_cases e : i=v
  · subst i;exact off_det C v t x y a.1 a.2
  exact hit_parallel _ _ _ (a.1 i e) (a.2 i e)

lemma total_mass (n : 5 ≤ Fintype.card I) (v : I) :
    (∑ x,∑ y,if compat (C.X x) (C.X y) then (1:R) else 0)+
    ((Fintype.card I-1:ℕ):R)*lift4 (mass C v)=0 := by
  have h := periods C n v
  have eq (t : I → Fin 3) :
      (∑ x, if off v t (C.X x) then (1:R) else 0)^2 =
      ∑ x,∑ y,if off v t (C.X x) ∧ off v t (C.X y) then (1:R) else 0 := by
    rw [sq,sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> simp <;> tauto
  simp_rw [eq] at h
  rw [sum_comm] at h
  have e (x : V) :
      (∑ t,∑ y,if off v t (C.X x) ∧ off v t (C.X y) then (1:R) else 0)=
      ∑ y,∑ t,if off v t (C.X x) ∧ off v t (C.X y) then (1:R) else 0 := sum_comm
  simp_rw [e,period_term C v] at h
  simp only [←mul_sum] at h
  rw [expand C n v,card_erase_of_mem (mem_univ v),card_univ] at h
  exact (by decide : ∀ a : R,3*a=0 → a=0) _ h

end
end Q3798Eighth

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
namespace Q3798Eighth
open Q3798Graph Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (hc : G.Connected) (p : G.edgeSet)

def pair (v : I) : pinned G p →ₗ[F] pinned G p →ₗ[F] (Out v → F) :=
  LinearMap.mk₂ F (fun x y : pinned G p => short v (bd G (x.val*y.val)))
    (by
      intro x y z
      change short v (bd G ((x.val+y.val)*z.val))=_
      rw [add_mul,bd_add];rfl)
    (by
      intro c x y
      change short v (bd G ((c • x.val)*y.val))=_
      rw [smul_mul_assoc,bd_smul];rfl)
    (by
      intro x y z
      change short v (bd G (x.val*(y.val+z.val)))=_
      rw [mul_add,bd_add];rfl)
    (by
      intro c x y
      change short v (bd G (x.val*(c • y.val)))=_
      rw [mul_smul_comm,bd_smul];rfl)

lemma enough (v : I) (r s : I → F) (hr : ∑ i,r i=0) (hs : ∑ i,s i=0) :
    short v r=short v s ↔ r=s := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have e (i) (hi : i≠v) : r i=s i := congrFun h ⟨i,hi⟩
  funext i
  by_cases k : i=v
  · subst i
    have t : (∑ i ∈ univ.erase v, r i)=(∑ i ∈ univ.erase v,s i) :=
      sum_congr rfl (fun j hj => e j (mem_erase.mp hj).1)
    have u := hr.trans hs.symm
    rw [←add_sum_erase _ _ (mem_univ v),←add_sum_erase _ s (mem_univ v),t] at u
    exact add_right_cancel u
  exact e i k

lemma graph_mass (n : 5≤Fintype.card I) (v : I) (hp : p∈Q3798Graph.star G v) :
    mass (coding G reg p hc) v=(Nat.card (unord (drop G v) SimpleGraph.IsTree):D) := by
  rw [←quartic_deleted_root_mass G reg p hc v hp n,mass]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : (coding G reg p hc).X x v=0 <;> simp [bucket,a]

lemma diagonal (x : pinned G p) : bd G (x.val*x.val)=0 := by
  have e : x.val*x.val=x.val := by
    funext i
    exact (by decide : ∀ a:F,a*a=a) _
  rw [e,pin_bd]

end
end Q3798Eighth

open Finset Q3798Graph Q3798Fourier in
open scoped Classical in
theorem quartic_intersection_mod_eight {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (v : I)
    (p : G.edgeSet) (hp : p∈Q3798Graph.star G v)
    (r : I → F) (rs : ∑ i,r i=0) (nr : r≠0) :
    (∑ x : pinned G p, ∑ y : pinned G p,
      if bd G (x.val*y.val)=r then (1:ZMod 8) else 0) =
    2*((Fintype.card I-1:ℕ):ZMod 8)*(Nat.card (unord (drop G v) SimpleGraph.IsTree):ZMod 8) := by
  open Q3798Eighth Q3798Plane in
    let C := coding G reg p hc
    let B := Q3798Eighth.pair G p v
    have dim : Module.finrank (ZMod 2) (pinned G p)=Fintype.card I := by
      have e := C.size
      rw [Q3798Fourier.count] at e
      exact Nat.pow_right_injective (by decide : 2≤(2:ℕ)) e
    have val (x y : pinned G p) : B x y=short v (bd G (x.val*y.val)) := rfl
    have sym (x y) : B x y=B y x := by rw [val,val,mul_comm]
    have dia (x) : B x x=0 := by rw [val,diagonal];rfl
    have dif : short v r≠0 := fun t =>
      nr ((enough v r 0 rs (by simp)).mp t)
    have a := paired8 B sym dia (by omega)
      (by rw [Module.finrank_pi,noVertex]; omega) _ dif
    have first (x y) : B x y=short v r ↔ bd G (x.val*y.val)=r := by
      rw [val,enough v _ _ (bd_sum G _) rs]
    have sec (x y) : B x y=0 ↔ compat (C.X x) (C.X y) := by
      change B x y=short v 0 ↔ _
      rw [val,enough v _ _ (bd_sum G _) (by simp)]
      have e (i) : det (C.X x i) (C.X y i)=bd G (x.val*y.val) i :=
        local_det G reg _ _ (pin_bd G p x) (pin_bd G p y) i
      simp only [compat,e,funext_iff,Pi.zero_apply]
    simp only [first,sec] at a
    have z := total_mass C n v
    rw [show mass C v=_ from graph_mass G reg hc p n v hp,lift_nat] at z
    rw [mul_comm 2, mul_assoc]
    rw [add_comm] at z
    exact add_right_cancel (a.trans z.symm)
