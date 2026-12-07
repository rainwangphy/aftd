import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation
import AFTD.Kb.Tcs.C

/-!
# op1056_six_coordinate_carry_code

Topic: combinatorics   Node: 227a18bd4249

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2, Lemma 5.10 and Proposition 5.11. The standard systematic MDS matrix criterion is recorded in https://doi.org/10.1016/j.ffa.2020.101677 .

Given information alphabet sizes a(0),a(1),a(2) at most both d and m, with d,m positive and gcd(6,m)=1, the three information digits admit a systematic six-coordinate encoding of minimum distance at least four. The other coordinates lie in alphabets of sizes d, 2m and 3m, respectively.
-/

namespace WCPCarryMatrix
private theorem fewer (P Q R S T U : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S] [Decidable T] [Decidable U]
    (h : ¬ ((P ∧ Q ∧ R) ∨ (P ∧ Q ∧ S) ∨ (P ∧ Q ∧ T) ∨ (P ∧ Q ∧ U) ∨ (P ∧ R ∧ S) ∨ (P ∧ R ∧ T) ∨ (P ∧ R ∧ U) ∨ (P ∧ S ∧ T) ∨ (P ∧ S ∧ U) ∨ (P ∧ T ∧ U) ∨ (Q ∧ R ∧ S) ∨ (Q ∧ R ∧ T) ∨ (Q ∧ R ∧ U) ∨ (Q ∧ S ∧ T) ∨ (Q ∧ S ∧ U) ∨ (Q ∧ T ∧ U) ∨ (R ∧ S ∧ T) ∨ (R ∧ S ∧ U) ∨ (R ∧ T ∧ U) ∨ (S ∧ T ∧ U))) :
    (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) + (if S then 1 else 0) + (if T then 1 else 0) + (if U then 1 else 0) < (3 : ℕ) := by
  by_cases a : P <;> by_cases b : Q <;> by_cases c : R <;> by_cases d : S <;> by_cases e : T <;> by_cases f : U <;> simp_all

private theorem matrix {K : Type*} [CommRing K] [DecidableEq K] (u2 : IsUnit (2:K)) (u3 : IsUnit (3:K))
    (x y z x' y' z' : K) (ne : ¬(x=x' ∧ y=y' ∧ z=z')) :
    (if x = x' then 1 else 0) + (if y = y' then 1 else 0) + (if z = z' then 1 else 0) + (if x+y+z = x'+y'+z' then 1 else 0) + (if x+2*y+3*z = x'+2*y'+3*z' then 1 else 0) + (if x+3*y+4*z = x'+3*y'+4*z' then 1 else 0) < (3:ℕ) := by
  classical
  have u4 : IsUnit (4:K) := by convert u2.mul u2 using 1 <;> norm_num
  apply fewer
  rintro (⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩)
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a
    · linear_combination b
    · linear_combination c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a
    · linear_combination b
    · linear_combination (-1) * a + (-1) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u3.mul_left_cancel; linear_combination (3) * a
    · apply u3.mul_left_cancel; linear_combination (3) * b
    · apply u3.mul_left_cancel; linear_combination (-1) * a + (-2) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u4.mul_left_cancel; linear_combination (4) * a
    · apply u4.mul_left_cancel; linear_combination (4) * b
    · apply u4.mul_left_cancel; linear_combination (-1) * a + (-3) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a
    · linear_combination (-1) * a + (-1) * b + c
    · linear_combination b
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u2.mul_left_cancel; linear_combination (2) * a
    · apply u2.mul_left_cancel; linear_combination (-1) * a + (-3) * b + c
    · apply u2.mul_left_cancel; linear_combination (2) * b
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u3.mul_left_cancel; linear_combination (3) * a
    · apply u3.mul_left_cancel; linear_combination (-1) * a + (-4) * b + c
    · apply u3.mul_left_cancel; linear_combination (3) * b
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a
    · linear_combination (-2) * a + (3) * b + (-1) * c
    · linear_combination a + (-2) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a
    · linear_combination (-3) * a + (4) * b + (-1) * c
    · linear_combination (2) * a + (-3) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a
    · linear_combination a + (-4) * b + (3) * c
    · linear_combination (-1) * a + (3) * b + (-2) * c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination (-1) * a + (-1) * b + c
    · linear_combination a
    · linear_combination b
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination (-2) * a + (-3) * b + c
    · linear_combination a
    · linear_combination b
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination (-3) * a + (-4) * b + c
    · linear_combination a
    · linear_combination b
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u2.mul_left_cancel; linear_combination (-1) * a + (3) * b + (-1) * c
    · apply u2.mul_left_cancel; linear_combination (2) * a
    · apply u2.mul_left_cancel; linear_combination (-1) * a + (-1) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u3.mul_left_cancel; linear_combination (-1) * a + (4) * b + (-1) * c
    · apply u3.mul_left_cancel; linear_combination (3) * a
    · apply u3.mul_left_cancel; linear_combination (-2) * a + (-1) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a + (4) * b + (-3) * c
    · linear_combination a
    · linear_combination (-1) * a + (-1) * b + c
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a + (2) * b + (-1) * c
    · linear_combination (-2) * a + (-1) * b + c
    · linear_combination a
  · apply ne; refine ⟨?_,?_,?_⟩
    · apply u2.mul_left_cancel; linear_combination a + (3) * b + (-1) * c
    · apply u2.mul_left_cancel; linear_combination (-3) * a + (-1) * b + c
    · apply u2.mul_left_cancel; linear_combination (2) * a
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination (-1) * a + (3) * b + (-2) * c
    · linear_combination (-1) * a + (-1) * b + c
    · linear_combination a
  · apply ne; refine ⟨?_,?_,?_⟩
    · linear_combination a + b + (-1) * c
    · linear_combination a + (-3) * b + (2) * c
    · linear_combination (-1) * a + (2) * b + (-1) * c
end WCPCarryMatrix

private theorem op1056_six_residue_template (m : ℕ) (cop : Nat.Coprime 6 m)
    (a : Fin 3 → ℕ) (ha : ∀ i,a i ≤ m) (x y : (i : Fin 3) → Fin (a i)) (ne : x ≠ y) :
    let f := fun (w : (i : Fin 3) → Fin (a i)) => (![(w 0).val+2*(w 1).val+3*(w 2).val,
        (w 0).val+3*(w 1).val+4*(w 2).val] : Fin 2 → ℕ)
    (Finset.univ.filter (fun i => x i=y i)).card +
      (Finset.univ.filter (fun k => f x k%m=f y k%m)).card +
      (if (∑ i,(x i).val)%m=(∑ i,(y i).val)%m then 1 else 0) < 3 := by
  classical
  dsimp only
  have u2 : IsUnit (2:ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (cop.coprime_dvd_left (by decide : 2 ∣ 6))
  have u3 : IsUnit (3:ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 3 m).mpr (cop.coprime_dvd_left (by decide : 3 ∣ 6))
  have eq (i : Fin 3) : ((x i).val : ZMod m)=((y i).val : ZMod m) ↔ x i=y i := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ((x i).isLt.trans_le (ha i)),Nat.mod_eq_of_lt ((y i).isLt.trans_le (ha i)),Fin.ext_iff]
  have neq : ¬(((x 0).val:ZMod m)=(y 0).val ∧ ((x 1).val:ZMod m)=(y 1).val ∧ ((x 2).val:ZMod m)=(y 2).val) := by
    rw [eq,eq,eq]; rintro ⟨h0,h1,h2⟩; apply ne; funext i; fin_cases i <;> assumption
  have H := WCPCarryMatrix.matrix u2 u3 _ _ _ _ _ _ neq
  simp only [Finset.card_filter,Fin.sum_univ_succ,Fin.val_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Finset.sum_empty,Finset.univ_eq_empty,add_zero] 
  simp only [←ZMod.natCast_eq_natCast_iff',Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  simp only [eq,add_assoc] at H ⊢
  omega

theorem op1056_six_coordinate_carry_code (a : Fin 3 → ℕ) (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (cop : Nat.Coprime 6 m) (fit : ∀ i,a i ≤ m) (within : ∀ i,a i ≤ d) :
    ∃ F : ((i : Fin 3) → Fin (a i)) → Fin 6 → ℕ,
      (∀ x i,F x (Fin.castAdd 3 i)=(x i).val) ∧
      (∀ x,F x 3 < d ∧ F x 4 < 2*m ∧ F x 5 < 3*m) ∧
      ∀ x y,x≠y → 3 < hammingDist (F x) (F y) := by
  classical
  let P := (i : Fin 3) → Fin (a i)
  let f (k : Fin 2) (w : P) := (![(w 0).val+2*(w 1).val+3*(w 2).val,
    (w 0).val+3*(w 1).val+4*(w 2).val] : Fin 2 → ℕ) k%m
  let S (w : P) := ∑ i,(w i).val
  let tag (k : Fin 2) (w : P) := (S w/d)%(k.val+2)
  let g (k : Fin 2) (w : P) := f k w + m*tag k w
  let F (w : P) : Fin 6 → ℕ := Fin.append (fun i : Fin 3 => (w i).val)
    (Fin.cons (S w%d) (fun k : Fin 2 => g k w))
  have hf (k : Fin 2) (w : P) : f k w < m := Nat.mod_lt _ hm
  have hg (k : Fin 2) (w : P) : g k w < (k.val+2)*m := by
    have h := Nat.mod_lt (S w/d) (show 0 < k.val+2 by omega)
    change tag k w < k.val+2 at h
    have a := Nat.mul_le_mul_left m (show tag k w+1 ≤ k.val+2 by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m (k.val+2)] at a
    dsimp [g]; have := hf k w; omega
  have eq (k : Fin 2) (x y : P) : g k x=g k y ↔ f k x=f k y ∧ tag k x=tag k y := by
    constructor
    · intro h
      have a := congrArg (fun n => n%m) h
      have b := congrArg (fun n => n/m) h
      simp only [g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf _ _)] at a
      simp only [g,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (hf _ _),Nat.zero_add] at b
      exact ⟨a,b⟩
    · rintro ⟨h,t⟩; simp [g,h,t]
  refine ⟨F,fun x i => by simp [F],fun x => ⟨Nat.mod_lt _ hd,hg 0 x,hg 1 x⟩,?_⟩
  intro x y ne
  have tpl (u v : P) (h : u≠v) := op1056_six_residue_template m cop a fit u v h
  have H := op1056_carry_compression_preserves_separation d m hd a within f tpl x y ne
  change _ + (Finset.univ.filter (fun k => f k x=f k y ∧ tag k x=tag k y)).card +
    (if S x%d=S y%d then 1 else 0) < 3 at H
  have e : (Finset.univ.filter (fun k => F x k=F y k)).card =
      (Finset.univ.filter (fun i => x i=y i)).card +
      (Finset.univ.filter (fun k => f k x=f k y ∧ tag k x=tag k y)).card +
      (if S x%d=S y%d then 1 else 0) := by
    simp only [Finset.card_filter]
    rw [Fin.sum_univ_add (a:=3) (b:=3) (fun k : Fin 6 => if F x k=F y k then (1:ℕ) else 0)]
    simp only [F,Fin.append_left,Fin.append_right,Fin.val_inj]
    conv_lhs => rhs; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,eq]
    omega
  have tot := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 6))) (fun k => F x k=F y k)
  change _ + hammingDist (F x) (F y)=6 at tot
  omega
