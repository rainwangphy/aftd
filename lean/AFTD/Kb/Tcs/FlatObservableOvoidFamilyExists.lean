import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointSmul
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Weight

/-!
# flat_observable_ovoid_family_exists

Topic: quantum   Node: 8c4eb8a13b7d

Provenance: helper lemma. step towards flat_quantum_observables_ovoid_bound

For every integer k ≥ 1, there exists an orthonormal flat family of m = (2^k - 1)(4^k + 1) traceless Hermitian matrices on C^(4^k) with positive flatness constant c.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace QOvoid
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable (χ : AddChar F ℂ)
abbrev V (F : Type) := F × F
abbrev Label (F : Type) := V F × V F
def dot (x y : V F) := x.1*y.1 + x.2*y.2
lemma dot_sym (x y : V F) : dot x y = dot y x := by unfold dot; ring
lemma dot_add (x y z : V F) : dot (x+y) z = dot x z + dot y z := by
  simp [dot]; ring
lemma dot_zero (x : V F) : dot 0 x = 0 := by simp [dot]
lemma twice (x : V F) : x+x=0 := Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
lemma zero_iff (x y : V F) : x+y=0 ↔ x=y := by
  rw [← neg_eq_iff_add_eq_zero, show -x=x from neg_eq_of_add_eq_zero_left (twice x)]
lemma shift (x y : V F) : x+(x+y)=y := by rw [← add_assoc,twice,zero_add]
lemma sign (a : F) : χ a = 1 ∨ χ a = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq,← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
lemma neg_exists (hχ : χ.IsPrimitive) : ∃ t, χ t = -1 := by
  by_contra! h
  have e := AddChar.sum_mulShift (1:F) hχ
  simp [fun a => (sign χ a).resolve_right (h a),Fintype.card_ne_zero] at e

lemma orth (hχ : χ.IsPrimitive) (x : V F) :
    (∑ y : V F, χ (dot x y)) = if x=0 then (Fintype.card F : ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  have e (u v : F) : χ (dot x (u,v)) = χ (u*x.1)*χ (v*x.2) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp [dot,mul_comm]
  simp_rw [e,← mul_sum,← sum_mul, AddChar.sum_mulShift _ hχ]
  rcases x with ⟨a,b⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,Prod.mk_eq_zero,sq]

def move (z : F) (x : V F) : V F := (z^2*x.1,z^2*x.2+z)
def phase (t z : F) (x : V F) := t*(z*x.2)^2
def arg (t z : F) (x y : V F) := phase t z x + dot (move z x) y
def good (t : F) (x y : V F) : Prop := ∀ z : F, χ (arg t z x y) = 1
lemma good_zero (t : F) : good χ t 0 0 := by
  intro z
  simp [arg,phase,dot]
lemma arg_add (t z w : F) (x y : V F) :
    arg t (z+w) x y = arg t z x y + arg t w x y := by
  simp only [arg, dot,move,phase, mul_pow,CharTwo.add_sq]
  ring

lemma test (t : F) (x y : V F) [Decidable (good χ t x y)] :
    (∑ z, χ (arg t z x y)) = if good χ t x y then (Fintype.card F : ℂ) else 0 := by
  split_ifs with h
  · unfold good at h
    simp [h]
  · unfold good at h
    push Not at h
    obtain ⟨w,hw⟩ := h
    have e := Equiv.sum_comp (Equiv.addLeft w) (fun z => χ (arg t z x y))
    simp only [Equiv.coe_addLeft,arg_add,AddChar.map_add_eq_mul,← mul_sum] at e
    exact eq_zero_of_mul_eq_self_left hw e
def S (D : Finset (Label F)) (x l : V F) := ∑ y : V F, if (x,y) ∈ D then χ (dot l y) else 0
def term (t z : F) (x l : V F) : ℂ := if move z x = l then χ (phase t z x) else 0
def domain (t : F) : Finset (Label F) := by
  classical
  exact univ.filter (fun p => good χ t p.1 p.2)
lemma mem_domain (t : F) (x y : V F) : (x,y) ∈ domain χ t ↔ good χ t x y := by
  classical
  simp [domain]

lemma transform (hχ : χ.IsPrimitive) (t : F) (x l : V F) :
    S χ (domain χ t) x l = (Fintype.card F : ℂ) * ∑ z : F, term χ t z x l := by
  classical
  let q := (Fintype.card F : ℂ)
  have qpos : q ≠ 0 := by unfold q; exact_mod_cast Fintype.card_ne_zero
  have step (y : V F) : q*(if (x,y) ∈ domain χ t then χ (dot l y) else 0) =
      ∑ z, χ (arg t z x y)*χ (dot l y) := by
    rw [← sum_mul,test]
    by_cases h : good χ t x y <;> simp [mem_domain,h,q]
  have row (z : F) :
      (∑ y, χ (arg t z x y)*χ (dot l y)) = q^2 * term χ t z x l := by
    have e (y : V F) :
        χ (arg t z x y)*χ (dot l y) = χ (phase t z x)*χ (dot (move z x+l) y) := by
      rw [arg,dot_add,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,add_assoc]
    simp_rw [e]
    rw [← mul_sum,orth χ hχ]
    simp only [zero_iff]
    unfold term
    split <;> simp [q,mul_comm]
  apply mul_left_cancel₀ qpos
  rw [S,mul_sum]
  simp_rw [step]
  rw [sum_comm]
  simp_rw [row]
  rw [← mul_sum]
  change q^2*_ = q*(q*_)
  ring

lemma reverse (x : V F) {z : F} (hz : z ≠ 0) : move z⁻¹ (move z x) = x := by
  ext
  · simp only [move,← mul_assoc,← mul_pow,inv_mul_cancel₀ hz,one_pow,one_mul]
  · change z⁻¹^2*(z^2*x.2+z)+z⁻¹=x.2
    rw [mul_add,← mul_assoc,← mul_pow,inv_mul_cancel₀ hz,one_pow,one_mul,
      sq z⁻¹,mul_assoc z⁻¹ z⁻¹ z,inv_mul_cancel₀ hz,mul_one, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

lemma phase_rev (t : F) (x : V F) {z : F} (hz : z ≠ 0) :
    phase t z⁻¹ (move z x) = phase t z x + t := by
  have e : z⁻¹ * (z^2*x.2+z) = z*x.2+1 := by
    rw [mul_add,← mul_assoc,sq,← mul_assoc,inv_mul_cancel₀ hz,one_mul]
  simp only [phase,move,e,CharTwo.add_sq,one_pow,mul_add,mul_one]

lemma pair (t : F) (ht : χ t = -1) (x l : V F) {z : F} (hz : z ≠ 0) :
    term χ t z x l + term χ t z⁻¹ l x = 0 := by
  by_cases h : move z x=l
  · subst l
    simp [term,reverse x hz, phase_rev t x hz,AddChar.map_add_eq_mul,ht]
  have hn : move z⁻¹ l ≠ x := by
    intro e
    apply h
    rw [← e]
    simpa using reverse l (inv_ne_zero hz)
  simp [term,h,hn]

lemma paired (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1) (x l : V F) :
    S χ (domain χ t) x l + S χ (domain χ t) l x =
      (Fintype.card F : ℂ) * ((if x=0 then 1 else 0)+(if l=0 then 1 else 0)) := by
  rw [transform χ hχ,transform χ hχ, ← mul_add]
  congr 1
  have e := Equiv.sum_comp (⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩ : F ≃ F) (fun z => term χ t z l x)
  rw [← e,← sum_add_distrib,sum_eq_single (0:F)]
  · have e0 (v : V F) : move 0 v = 0 := by ext <;> simp [move]
    simp [term,phase,e0,eq_comm,add_comm]
  · intro z _ hz
    exact pair χ t ht x l hz
  · simp
def root (s : ℂ) := if s=1 then (1:ℂ) else Complex.I
lemma root_sq (a : F) : root (χ a)*root (χ a) = χ a := by
  rcases sign χ a with h|h <;> norm_num [h,root,Complex.I_mul_I]
lemma root_star (a : F) : star (root (χ a)) = root (χ a)*χ a := by
  rcases sign χ a with h|h <;> norm_num [h,root,Complex.star_def,Complex.conj_I]
lemma star_sign (a : F) : star (χ a) = χ a := by
  rcases sign χ a with h|h <;> simp [h]

def W (p : Label F) : Matrix (V F) (V F) ℂ := Matrix.of fun i j =>
  if i+j=p.1 then root (χ (dot p.1 p.2))*χ (dot i p.2) else 0

lemma herm (p : Label F) : (W χ p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [W,of_apply,add_comm j i]
  split_ifs with h
  · rw [star_mul,star_sign,root_star,mul_comm (χ _),mul_assoc,← AddChar.map_add_eq_mul,
        ← dot_add,← h,add_assoc,twice,add_zero]
  · exact star_zero _

lemma W_zero : W χ (0 : Label F) = 1 := by
  ext i j
  simp [W,root,Matrix.one_apply,zero_iff,dot]

lemma traceless (hχ : χ.IsPrimitive) (p : Label F) (hp : p≠0) : (W χ p).trace = 0 := by
  rcases p with ⟨a,b⟩
  by_cases ha : a=0
  · subst a
    have hb : b≠0 := by intro h; subst b; exact hp rfl
    simp only [trace,diag_apply,W,of_apply,twice,if_true,← mul_sum]
    simp_rw [fun i => dot_sym i b]
    rw [orth χ hχ, if_neg hb, mul_zero]
  · simp [trace,W,twice,Ne.symm ha]

lemma entry_two (a b i j k l : V F) :
    W χ (a,b) i j * W χ (a,b) k l =
    if i+j=a then (if k+l=a then χ (dot (a+i+k) b) else 0) else 0 := by
  simp only [W,of_apply]
  split_ifs
  · rw [mul_mul_mul_comm, root_sq,dot_add,dot_add,AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul,mul_assoc]
  all_goals simp

lemma tr_diag (hχ : χ.IsPrimitive) (a b d : V F) :
    (W χ (a,b) * W χ (a,d)).trace = if b=d then (Fintype.card F : ℂ)^2 else 0 := by
  let R := root (χ (dot a b))*root (χ (dot a d))*χ (dot a d)
  have step (i : V F) :
      (W χ (a,b) * W χ (a,d)) i i = R*χ (dot (b+d) i) := by
    rw [Matrix.mul_apply,sum_eq_single (i+a)]
    · have e : i+a+i=a := by rw [add_comm _ i,shift]
      simp only [W,of_apply,shift,e,if_true,dot_add, AddChar.map_add_eq_mul,R]
      rw [dot_sym b i, dot_sym d i]
      ring
    · intro j _ hj
      have hn : i+j ≠ a := by intro h; apply hj; rw [← h,shift]
      simp [W,hn]
    · simp
  simp only [trace,diag_apply,step,← mul_sum]
  rw [orth χ hχ]
  simp only [zero_iff]
  split_ifs with h
  · subst d
    unfold R
    rw [root_sq,← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one,
      one_mul]
  · rw [mul_zero]

lemma tr_prod (hχ : χ.IsPrimitive) (p s : Label F) :
    (W χ p * W χ s).trace = if p=s then (Fintype.card F : ℂ)^2 else 0 := by
  rcases p with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  by_cases h : a=c
  · subst c
    simpa using tr_diag χ hχ a b d
  · rw [if_neg (by simp [h])]
    simp only [trace,diag_apply,Matrix.mul_apply]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    simp only [W,of_apply,add_comm j i]
    split_ifs <;> simp <;> grind
def kern (D : Finset (Label F)) (i j k l : V F) :=
  ∑ p ∈ D, W χ p i j * W χ p k l

lemma kern_eq (D : Finset (Label F)) (i j k l : V F) :
    kern χ D i j k l = if i+j=k+l then S χ D (i+j) (i+l) else 0 := by
  have h : kern χ D i j k l =
      ∑ p : Label F, if p∈D then W χ p i j * W χ p k l else 0 := by
    rw [sum_ite_mem,univ_inter,kern]
  rw [h,Fintype.sum_prod_type,sum_comm]
  have aux (b : V F) :
      (∑ a : V F, if (a,b)∈D then W χ (a,b) i j * W χ (a,b) k l else 0) =
      if i+j=k+l then (if (i+j,b)∈D then χ (dot (i+l) b) else 0) else 0 := by
    rw [sum_eq_single (i+j)]
    · rw [entry_two,if_pos rfl]
      by_cases e : i+j=k+l
      · have r : i+j+i+k=i+l := by
          rw [e, show k+l+i+k=i+(k+(k+l)) by abel,shift]
        rw [if_pos e, if_pos e.symm,r]
      · simp [e,Ne.symm e]
    · intro a _ ha
      simp [entry_two,Ne.symm ha]
    · simp
  simp_rw [aux]
  rw [sum_ite_irrel,sum_const_zero,S]

def delta {ι : Type} [DecidableEq ι] (i j : ι) : ℂ := if i=j then 1 else 0

lemma polar (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1) (i j k l : V F) :
    kern χ (domain χ t) i j k l + kern χ (domain χ t) i l k j =
     (Fintype.card F : ℂ) * (delta i j*delta k l + delta i l*delta k j) := by
  have e : i+l=k+j ↔ i+j=k+l := by
    rw [← zero_iff,← zero_iff (i+j),show i+l+(k+j)=i+j+(k+l) by abel]
  rw [kern_eq,kern_eq]
  by_cases h : i+j=k+l
  · rw [if_pos h,if_pos (e.mpr h),paired χ hχ t ht]
    have e1 : i=j ↔ k=l := by rw [← zero_iff,← zero_iff k,h]
    have e2 : i=l ↔ k=j := by rw [← zero_iff,← zero_iff k,e.mpr h]
    simp only [delta,zero_iff,e1,e2]
    split_ifs <;> ring
  · rw [if_neg h,if_neg (mt e.mp h)]
    have ea : ¬ (i=j ∧ k=l) := by
      rintro ⟨rfl,rfl⟩
      exact h ((twice _).trans (twice _).symm)
    have eb : ¬ (i=l ∧ k=j) := by
      rintro ⟨rfl,rfl⟩
      exact h (add_comm _ _)
    unfold delta
    split_ifs <;> simp_all

lemma polar_erase (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1) (i j k l : V F) :
    kern χ ((domain χ t).erase 0) i j k l + kern χ ((domain χ t).erase 0) i l k j =
     ((Fintype.card F : ℂ)-1) * (delta i j*delta k l + delta i l*delta k j) := by
  have h0 : (0 : Label F) ∈ domain χ t := (mem_domain χ t 0 0).mpr (good_zero χ t)
  have e (u v : V F) :
      kern χ ((domain χ t).erase 0) i u k v + delta i u*delta k v =
      kern χ (domain χ t) i u k v := by
    have h := sum_erase_add _ (fun p => W χ p i u * W χ p k v) h0
    simpa only [kern,W_zero,Matrix.one_apply,delta] using h
  linear_combination polar χ hχ t ht i j k l + e j l + e l j
section Contraction
variable {r m : ℕ} (B : Fin m → Matrix (Fin r) (Fin r) ℂ) (u : ℂ)
def weight (x : Fin r → ℂ) (T : Fin r → Fin r → ℂ) :=
  ∑ j, ∑ l, T j l * (x j*x l)
lemma weighted_prod (x f g : Fin r → ℂ) :
    weight x (fun j l => f j * g l) = (∑ j, f j*x j)*(∑ l, g l*x l) := by
  rw [weight,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma swap_sum (x : Fin r → ℂ) (T : Fin r → Fin r → ℂ) :
    weight x (fun j l => T l j) = weight x T := by
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma contra (x : Fin r → ℂ) (T : Fin m → Fin r → Fin r → ℂ) (u : ℂ)
    (U : Fin r → Fin r → ℂ)
    (h : ∀ j l, (∑ p, T p j l) + (∑ p, T p l j) = u*(U j l + U l j)) :
    ∑ p, weight x (T p) = u*weight x U := by
  have e := sum_congr (s₁:=univ) rfl fun j _ => sum_congr (s₁:=univ) rfl fun l _ =>
    congrArg (fun a => a*(x j*x l)) (h j l)
  simp only [add_mul,sum_add_distrib,sum_mul,mul_assoc u,← mul_sum] at e
  have move (V : Fin m → Fin r → Fin r → ℂ) :
      (∑ j, ∑ l, ∑ p, V p j l*(x j*x l)) = ∑ p, weight x (V p) := by
    simp_rw [show ∀ j, (∑ l, ∑ p, V p j l*(x j*x l)) =
      ∑ p, ∑ l, V p j l*(x j*x l) from fun _ => sum_comm]
    rw [sum_comm]
    rfl
  rw [move T, move (fun p j l => T p l j)] at e
  have s (p : Fin m) : weight x (fun j l => T p l j) = weight x (T p) :=
    swap_sum x (T p)
  simp_rw [s] at e
  change _ = u*(weight x U + weight x (fun j l => U l j)) at e
  rw [swap_sum x U] at e
  linear_combination e/2

lemma contract
    (h : ∀ i j k l, (∑ p, B p i j * B p k l) + (∑ p, B p i l * B p k j) =
      u*(delta i j*delta k l + delta i l*delta k j))
    (x : Matrix (Fin r) Unit ℂ) :
    ∑ p, ((xᴴ * B p * x) () ())^2 = u*((xᴴ*x) () ())^2 := by
  have rows (i k : Fin r) : ∑ p, (B p*x) i ()*(B p*x) k () = u*(x i ()*x k ()) := by
    have e := contra (fun j => x j ()) (fun p j l => B p i j * B p k l) u
      (fun j l => delta i j * delta k l) (fun j l => h i j k l)
    simp only [weighted_prod] at e
    simpa [Matrix.mul_apply,delta,ite_mul] using e
  have e := contra (fun i => xᴴ () i) (fun p i k => (B p*x) i ()*(B p*x) k ()) u
    (fun i k => x i ()*x k ()) (by intro i k; rw [rows,rows,mul_add])
  simp only [weighted_prod] at e
  have ev (Y : Matrix (Fin r) Unit ℂ) :
      (xᴴ*Y) () () = ∑ i, Y i () * xᴴ () i := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.mul_assoc,sq,ev]
  exact e
end Contraction
variable {r m : ℕ}
def basis (e : Fin r ≃ V F) (p : Label F) : Matrix (Fin r) (Fin r) ℂ :=
  ((Fintype.card F : ℂ)⁻¹) • (W χ p).submatrix e e
lemma tr_change (e : Fin r ≃ V F) (B : Matrix (V F) (V F) ℂ) :
    (B.submatrix e e).trace = B.trace := Equiv.sum_comp e (fun i => B i i)
lemma gram (hχ : χ.IsPrimitive) (e : Fin r ≃ V F) (p s : Label F) :
    (basis χ e p * basis χ e s).trace = if p=s then 1 else 0 := by
  have hn : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [basis,basis,Matrix.smul_mul,Matrix.mul_smul,Matrix.submatrix_mul_equiv,
      trace_smul,trace_smul,tr_change,tr_prod χ hχ,smul_eq_mul,smul_eq_mul]
  split
  · field_simp
  · simp

lemma polar_basis (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1)
    (e : Fin r ≃ V F) (d : Fin m ≃ ↥((domain χ t).erase 0)) (i j k l : Fin r) :
    (∑ p, basis χ e (d p) i j * basis χ e (d p) k l) +
    (∑ p, basis χ e (d p) i l * basis χ e (d p) k j) =
      (((Fintype.card F:ℂ)-1)/(Fintype.card F:ℂ)^2)*
        (delta i j*delta k l + delta i l*delta k j) := by
  let D := (domain χ t).erase 0
  let q := (Fintype.card F : ℂ)
  have row (u v : Fin r) :
      (∑ p, basis χ e (d p) i u * basis χ e (d p) k v) =
      q⁻¹^2 * kern χ D (e i) (e u) (e k) (e v) := by
    rw [kern,← sum_attach D,← univ_eq_attach D]
    have a := Equiv.sum_comp d (fun p => W χ p.val (e i) (e u)* W χ p.val (e k) (e v))
    rw [← a, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [basis,Matrix.smul_apply,smul_eq_mul,submatrix_apply,q]
    ring
  rw [row,row,← mul_add,polar_erase χ hχ t ht]
  simp only [q,delta,Equiv.apply_eq_iff_eq,div_eq_mul_inv,inv_pow]
  ring

lemma family (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1)
    (e : Fin r ≃ V F) (d : Fin m ≃ ↥((domain χ t).erase 0)) :
    let A := fun p => basis χ e (d p)
    let c : ℝ := ((Fintype.card F:ℝ)-1)/(Fintype.card F:ℝ)^2
    0 < c ∧ (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i = j then 1 else 0) ∧
    ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (c:ℂ) * ((xᴴ * x) () ())^2 := by
  dsimp only
  refine ⟨div_pos (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)) (by positivity),
    fun i => ((herm χ (d i)).submatrix e).smul (by simp [IsSelfAdjoint]),
    fun i => ?_, fun i j => ?_, ?_⟩
  · rw [basis,trace_smul,tr_change,traceless χ hχ _ (mem_erase.mp (d i).property).1,smul_zero]
  · rw [gram χ hχ]
    simp only [Subtype.val_inj,Equiv.apply_eq_iff_eq]
  · intro x
    push_cast
    exact contract _ _ (polar_basis χ hχ t ht e d) x
lemma count (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1)
    (e : Fin r ≃ V F) (hr : r = Fintype.card F ^ 2) :
    Fintype.card ↥((domain χ t).erase 0) = (Fintype.card F - 1)*(r+1) := by
  let d := (Fintype.equivFin ↥((domain χ t).erase 0)).symm
  obtain ⟨_,ha,hb,hc,hd⟩ := family χ hχ t ht e d
  have H := (flat_observable_triple_energy _ ha hb hc hd).1
  have qpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hr] at H ⊢
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_mul,Nat.cast_sub hq,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  push_cast at H ⊢
  rw [H]
  field_simp
end
end QOvoid
open QOvoid

/-- For every integer k >= 1, there exists an orthonormal flat family of m = (2^k - 1)(4^k + 1) traceless Hermitian matrices on C^(4^k) with positive flatness constant c. -/
theorem flat_observable_ovoid_family_exists :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (A : Fin ((2^k - 1)*(4^k+1)) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ) (c : ℝ),
      0 < c ∧ (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i j, (A i * A j).trace = if i = j then 1 else 0) ∧
      ∀ x : Matrix (Fin (4^k)) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
        (c:ℂ) * ((x.conjTranspose * x) () ())^2 := by
  intro k hk
  classical
  let F := GaloisField 2 k
  letI : Fintype F := Fintype.ofFinite F
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hχ : χ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  obtain ⟨t,ht⟩ := QOvoid.neg_exists χ hχ
  have hq : Fintype.card F = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k (by omega)
  have hr : 4^k = Fintype.card F ^ 2 := by
    rw [hq,← pow_mul,mul_comm,pow_mul]; rfl
  have hv : Fintype.card (V F) = 4^k := by rw [hr, Fintype.card_prod,sq]
  let e := (Fintype.equivFinOfCardEq hv).symm
  have hD := QOvoid.count χ hχ t ht e hr
  rw [hq] at hD
  let d := (Fintype.equivFinOfCardEq hD).symm
  exact ⟨_,_,QOvoid.family χ hχ t ht e d⟩
