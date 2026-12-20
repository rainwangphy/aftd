import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableThroughSeven
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Delta

/-!
# flat_observable_eight_diagram_matches

Topic: quantum   Node: 2f12c8f4e0cc

Provenance: helper lemma. Finite check for flat_observable_through_nine on OP-4066, using experiments 70198 and 70200.

In dimension 8, all 245 supplied trace reductions pass their side conditions and match the listed canonical trace diagrams. All 864 upper triangular Gram terms also match those diagrams by the indicated relabelings, rotations, simultaneous reversals and trace permutations.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace UpperGram
open FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {n r m : ℕ} {A : Fam r m} {c : ℝ}

structure Atlas (n : ℕ) where
  letters : U → W
  mul : U → U → U
  base : (Fin n) → Atom
  onto : ∀ a j, ∃ i, ren (letters a) i = j
  fix4 : ∀ a, ren (letters a) 4 = 4
  fix5 : ∀ a, ren (letters a) 5 = 5
  no4 : ∀ a i, ren (letters a) i = 4 → i = 4
  compose : ∀ a b i, ren (letters a) (ren (letters b) i) = ren (letters (mul a b)) i
  left : ∀ a j, ∃ i, mul a i = j
  good : ∀ i a, (5:L) ∉ (act (letters a) (base i)).1 ++ (act (letters a) (base i)).2.flatten
def row (P : (Atlas n)) (i : (Fin n)) (a : U) := act (P.letters a) (P.base i)
def G (A : Fam r m) (P : (Atlas n)) (i j : (Fin n)) (q : U) :=
  FlatMoment.F A (pair (P.base i) (row P j q))

lemma relative (ha : ∀ i,(A i).IsHermitian) (P : (Atlas n)) (i j : (Fin n)) (a b : U) :
    FlatMoment.F A (pair (row P i a) (row P j (P.mul a b))) = G A P i j b := by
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

def orbit (A : Fam r m) (P : (Atlas n)) (w : (Fin n) → U → ℤ) (v : V m) :=
  ∑ i, ∑ a, (w i a:ℂ) • op A v (row P i a)
def orbit' (A : Fam r m) (P : (Atlas n)) (w : (Fin n) → U → ℤ) (v : V m) :=
  ∑ i, ∑ a, (w i a:ℂ) • op A v (cut 5 (row P i a))
def corr (P : (Atlas n)) (w : (Fin n) → U → ℤ) (i j : (Fin n)) (b : U) :=
  ∑ a, w i a * w j (P.mul a b)
lemma orbit_pos (A : Fam r m) (P : (Atlas n)) (w : (Fin n) → U → ℤ)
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

lemma form (ha : ∀ i,(A i).IsHermitian) (P : (Atlas n)) (w : (Fin n) → U → ℤ) (hm : 0 < m) :
    0 ≤ ∑ i, ∑ j, ∑ b, (corr P w i j b:ℝ) * G A P i j b := by
  have h := orbit_pos A P w hm
  have g (i : (Fin n)) (a : U) (j : (Fin n)) (b : U) (v : V m) :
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
  rw [← Complex.re_sum,← Finset.mul_sum,← relative ha P i j a b,FlatMoment.F]
  simp [Complex.mul_re,z]


end
end UpperGram
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace UpperGram
open FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {n r m : ℕ} {A : Fam r m} {c : ℝ}

lemma symPair (ha : ∀ i,(A i).IsHermitian) (hm : 0 < m)
    (t u : Atom) (ht : (5:L) ∉ t.1 ++ t.2.flatten) (hu : (5:L) ∉ u.1 ++ u.2.flatten) :
    FlatMoment.F A (pair t u) = FlatMoment.F A (pair u t) := by
  have avg2 (D : Dg) :
      ∑ v, ∑ i, ∑ j, val A (shiftVal v i j) D = (m:ℂ)*((m:ℂ)*z A D) := by
    rw [z,← reshuffle 5,← reshuffle 4 (fun v => ∑ j,val A (Function.update v (5:L) j) D)]
    rfl
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by positivity)
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by positivity)
  have e (D : Dg) : (m:ℝ)*((m:ℝ)* FlatMoment.F A D) = (∑ v, ∑ i, ∑ j, val A (shiftVal v i j) D).re := by
    rw [avg2]
    simp [FlatMoment.F,Complex.mul_re]
  rw [e,e,Complex.re_sum,Complex.re_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp only [Complex.re_sum,glue ha,cutval A v t ht,opval A v t ht,cutval A v u hu,opval A v u hu]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have q (X Y : Mat r) : (Xᴴ*Y).trace.re = (Yᴴ*X).trace.re := by
    have s := congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ*Y))
    simpa [conjTranspose_mul] using s.symm
  exact q _ _

def block (A : Fam r m) (P : Atlas n) (w : Fin n → U → ℤ) (i j : Fin n) :=
  ∑ b, (corr P w i j b:ℝ)*G A P i j b
lemma unfolded (ha : ∀ i,(A i).IsHermitian) (P : Atlas n) (w : Fin n → U → ℤ) (i j : Fin n) :
    block A P w i j =
     ∑ a, ∑ b, ((w i a*w j b:ℤ):ℝ) * FlatMoment.F A (pair (row P i a) (row P j b)) := by
  simp only [block,corr,Int.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  let p : U ≃ U := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (P.left a))
  symm
  rw [← Equiv.sum_comp p]
  refine sum_congr rfl fun b _ => ?_
  change ((w i a * w j (P.mul a b):ℤ):ℝ)*FlatMoment.F A (pair (row P i a) (row P j (P.mul a b))) = _
  rw [relative ha]
lemma symBlock (ha : ∀ i,(A i).IsHermitian) (hm : 0 < m) (P : Atlas n)
    (w : Fin n → U → ℤ) (i j : Fin n) :
    block A P w i j = block A P w j i := by
  rw [unfolded ha, unfolded ha,sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [mul_comm (w i a),symPair ha hm (row P i a) (row P j b) (P.good i a) (P.good j b)]

def tri (i j : Fin n) : ℤ := if i<j then 2 else if i=j then 1 else 0
lemma tri_pos (ha : ∀ i,(A i).IsHermitian) (hm : 0 < m) (P : Atlas n)
    (w : Fin n → U → ℤ) :
    0 ≤ ∑ i, ∑ j, (tri i j:ℝ) * block A P w i j := by
  have h : 0 ≤ ∑ i, ∑ j, block A P w i j := form ha P w hm
  set v := ∑ i, ∑ j, (tri i j:ℝ) * block A P w i j
  have e : v + v = ∑ i, ∑ j, (block A P w i j + block A P w i j) := by
    conv_lhs => rhs; unfold v; rw [sum_comm]
    unfold v
    simp only [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [symBlock ha hm P w j i]
    rcases lt_trichotomy i j with h|h|h <;>
      simp [tri,h,not_lt.mpr,ne_of_lt,ne_of_gt,lt_asymm,two_mul]
  simp only [Finset.sum_add_distrib] at e
  linarith

end
end UpperGram
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace UpperGram
open FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {n r m : ℕ} {A : Fam r m} {c : ℝ}

def totalN (g : ℕ → ℤ) : ℕ → ℤ :=
  @Nat.rec (fun _ => ℤ) 0 (fun i z => z + g i)
lemma totalN_sum (g : ℕ → ℤ) (n : ℕ) :
    totalN g n = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp [totalN]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change totalN g n + g n = _
    rw [ih]
    rfl
def quick {k : ℕ} [NeZero k] (g : Fin k → ℤ) :=
  totalN (fun i => g (Fin.ofNat k i)) k
lemma quick_sum {k : ℕ} [NeZero k] (g : Fin k → ℤ) :
    quick g = ∑ i, g i := by
  rw [quick,totalN_sum]
  exact sum_congr rfl fun i _ => congrArg g (Fin.ext (Nat.mod_eq_of_lt i.isLt))

abbrev Weights (n : ℕ) := Fin 13 → Fin n → U → ℤ
def joint (P : Atlas n) (w : Weights n) (y : Fin 13 → ℕ) (i j : Fin n) (b : U) : ℤ :=
  quick fun k => (y k:ℤ)*quick fun a => w k i a * w k j (P.mul a b)
def hline (P : Atlas n) (w : Weights n) (y : Fin 13 → ℕ) (i j : Fin n) : Terms Dg :=
  if j < i then [] else List.ofFn fun b =>
   (pair (P.base i) (row P j b),tri i j * joint P w y i j b)
def half (P : Atlas n) (w : Weights n) (y : Fin 13 → ℕ) : Terms Dg :=
  series fun i => series fun j => hline P w y i j

lemma hline_val (A : Fam r m) (P : Atlas n) (w : Weights n) (y : Fin 13 → ℕ) (i j : Fin n) :
    evalTerms (FlatMoment.F A) (hline P w y i j) =
      ∑ k, (y k:ℝ)*((tri i j:ℝ)*block A P (w k) i j) := by
  by_cases h : j < i
  · simp [hline,h,tri,not_lt.mpr h.le,ne_of_gt h,enil]
  simp only [hline,if_neg h,evalTerms,List.map_ofFn,List.sum_ofFn]
  simp only [block,Finset.mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  change _ = ((tri i j * joint P w y i j b:ℤ):ℝ)*G A P i j b
  rw [Int.cast_mul,joint,quick_sum,Int.cast_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [quick_sum,Int.cast_mul,Int.cast_natCast,corr]
  ring

lemma half_pos (ha : ∀ i,(A i).IsHermitian) (hm : 0 < m)
    (P : Atlas n) (w : Weights n) (y : Fin 13 → ℕ) :
    0 ≤ evalTerms (FlatMoment.F A) (half P w y) := by
  have h : 0 ≤ ∑ k, (y k:ℝ)*(∑ i, ∑ j, (tri i j:ℝ)*block A P (w k) i j) :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (tri_pos ha hm P _)
  refine h.trans_eq ?_
  simp only [half,eval_series,hline_val, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

end
end UpperGram
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace UpperGram
open FlatMoment
open QUniform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {n r m : ℕ} {A : Fam r m} {c : ℝ}

inductive Bin where
  | empty
  | node (v : ℤ) (l r : Bin)
def left : Bin → Bin
  | .empty => .empty
  | .node _ l _ => l
def right : Bin → Bin
  | .empty => .empty
  | .node _ _ r => r
def center : Bin → ℤ
  | .empty => 0
  | .node v _ _ => v
def updateBin (z : ℤ) : ℕ → Bin → Bin
  | 0, x => .node (z+center x) (left x) (right x)
  | i+1, x =>
    if i%2=0 then .node (center x) (updateBin z (i/2) (left x)) (right x)
    else .node (center x) (left x) (updateBin z (i/2) (right x))
def toBin : Terms ℕ → Bin
  | [] => .empty
  | (i,z)::xs => updateBin z i (toBin xs)
def checkBin : Bin → Bool
  | .empty => true
  | .node v l r => decide (v=0) && checkBin l && checkBin r
def cost : Bin → (ℕ → ℝ) → ℝ
  | .empty, _ => 0
  | .node v l r, g =>
    (v:ℝ)*g 0 + cost l (fun i => g (2*i+1)) + cost r (fun i => g (2*i+2))

lemma cost_split (x : Bin) (g : ℕ → ℝ) :
    cost x g = (center x:ℝ)*g 0 + cost (left x) (fun i => g (2*i+1)) +
      cost (right x) (fun i => g (2*i+2)) := by
  cases x <;> simp [cost,center,left,right]
lemma cost_update (z : ℤ) (i : ℕ) (x : Bin) (g : ℕ → ℝ) :
    cost (updateBin z i x) g = (z:ℝ)*g i + cost x g := by
  induction i using Nat.strong_induction_on generalizing x g with
  | h i ih =>
    rw [cost_split x g]
    cases i with
    | zero => rw [updateBin,cost,Int.cast_add]; ring
    | succ i =>
      rw [updateBin]
      split
      · rw [cost,ih (i/2) (by omega)]
        simp only [show 2*(i/2)+1=i+1 by omega]
        ring
      · rw [cost,ih (i/2) (by omega)]
        simp only [show 2*(i/2)+2=i+1 by omega]
        ring

lemma cost_correct (l : Terms ℕ) (g : ℕ → ℝ) : cost (toBin l) g = evalTerms g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [toBin,cost_update,ih,econs]
lemma check_zero (x : Bin) (g : ℕ → ℝ) (h : checkBin x = true) : cost x g = 0 := by
  induction x generalizing g with
  | empty => rfl
  | node z l r il ir =>
    simp only [checkBin,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [cost,il _ h.1.2,ir _ h.2,h.1.1]
lemma aggregate (l : Terms ℕ) (g : ℕ → ℝ) (h : checkBin (toBin l) = true) :
    evalTerms g l = 0 := by rw [← cost_correct,check_zero _ _ h]

end
end UpperGram

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace Proof8
open FlatMoment UpperGram
open QUniform
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

inductive Move where
  | one (a : L) (D : Dg)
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
  | .one a D => [([a]::D,1)]
  | .loop D => [([]::D,1),(D,-8)]
  | .diag a D => [([a,a]::D,1),(D,-1)]
  | .delta a b D => [([a,b]::D,16),(D.map (fun t => t.map fun j => if j=a then b else j),-1)]
  | .double a w D => [((a::a::w)::D,8),(w::D,-1)]
  | .short a b w D => [((a::b::a::w)::D,1152),((b::w)::D,56)]
  | .splice a u w D => [((a::(u++(a::w)))::D,72),((a::u)::(a::w)::D,72),
                        ((u++w)::D,-1),(u::w::D,-1)]

structure Conditions (A : Fam 8 16) : Prop where
  herm : ∀ i,(A i).IsHermitian
  tr : ∀ i,(A i).trace=0
  gram : ∀ i j,(A i*A j).trace=if i=j then 1 else 0
  flatness : flat A (16/72)
variable {B : Fam 8 16}

lemma rule_ok (h : Conditions B) (s : Move) (hs : allowed s = true) :
    evalTerms (FlatMoment.F B) (rule s) = 0 := by
  cases s with
  | one a D => simp [rule,econs,enil,FlatMoment.one a D h.tr]
  | loop D => simp [rule,econs,enil,FlatMoment.loop]
  | diag a D => simp [rule,econs,enil,FlatMoment.diag a D h.gram]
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
    evalTerms (FlatMoment.F B ∘ pick ds) (ss.flatMap path) = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons,checkStep,Bool.and_eq_true] at hs
    rw [List.flatMap_cons,eapp,ih hs.2,path,etimes,collect_ok h.herm _ _ _ hs.1.2,
      rule_ok h _ hs.1.1,mul_zero,add_zero]


end
end Proof8
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace Proof8
open FlatMoment UpperGram
open QUniform
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def choices : List Atom := [
    ([],[[0,1],[2,3]]),
    ([],[[0,1,2,3]]),
    ([0,1,2,3],[]),
    ([0,4],[[1,2,3,4]]),
    ([4],[[0,1,2,3,4]]),
    ([4,0],[[1,2,3,4]]),
    ([2,3],[[0,1]]),
    ([4,2,3],[[0,1,4]])]
def atIdx (i : Fin 8) : Atom := choices[i.val]?.getD ([],[])
def atlas : Atlas 8 where
  letters := plan.letters
  mul := plan.mul
  base := atIdx
  onto := plan.onto
  fix4 := plan.fix4
  fix5 := plan.fix5
  no4 := plan.no4
  compose := plan.compose
  left := plan.left
  good := by decide +kernel
def dataW : List (List (List ℤ)) := [
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-66,-27,-66,-27,-12,-12,-54,-15,-39,39,15,54,-54,-15,-39,39,15,54,12,12,27,66,27,66],
    [8096,8192,8096,8192,6992,6992,1104,1200,-96,96,-1200,-1104,1104,1200,-96,96,-1200,-1104,-6992,-6992,-8192,-8096,-8192,-8096],
    [1760,1728,1760,1728,1536,1536,224,192,32,-32,-192,-224,224,192,32,-32,-192,-224,-1536,-1536,-1728,-1760,-1728,-1760],
    [4064,5088,4064,5088,5056,5056,-992,32,-1024,1024,-32,992,-992,32,-1024,1024,-32,992,-5056,-5056,-5088,-4064,-5088,-4064],
    [65,87,65,87,0,0,65,87,-22,22,-87,-65,65,87,-22,22,-87,-65,0,0,-87,-65,-87,-65],
    [336,2032,336,2032,-2624,-2624,2960,4656,-1696,1696,-4656,-2960,2960,4656,-1696,1696,-4656,-2960,2624,2624,-2032,-336,-2032,-336]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [24,22,24,22,-51,-51,75,73,2,-2,-73,-75,75,73,2,-2,-73,-75,51,51,-22,-24,-22,-24],
    [-6704,-8192,-6704,-8192,-6048,-6048,-656,-2144,1488,-1488,2144,656,-656,-2144,1488,-1488,2144,656,6048,6048,8192,6704,8192,6704],
    [-864,2160,-864,2160,3136,3136,-4000,-976,-3024,3024,976,4000,-4000,-976,-3024,3024,976,4000,-3136,-3136,-2160,864,-2160,864],
    [-352,-1664,-352,-1664,-2256,-2256,1904,592,1312,-1312,-592,-1904,1904,592,1312,-1312,-592,-1904,2256,2256,1664,352,1664,352],
    [-30,-84,-30,-84,0,0,-30,-84,54,-54,84,30,-30,-84,54,-54,84,30,0,0,84,30,84,30],
    [352,-896,352,-896,-448,-448,800,-448,1248,-1248,448,-800,800,-448,1248,-1248,448,-800,448,448,896,-352,896,-352]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [150,-150,0,0,0,0,150,-150,-150,150,150,-150,0,0,-150,150,0,0,0,0,150,-150,0,0],
    [104,-104,21,43,-21,-43,126,-126,-126,126,126,-126,-21,-43,-104,104,43,21,21,43,104,-104,-43,-21],
    [-4704,4704,-5968,-5424,5968,5424,-4160,4160,4160,-4160,-4160,4160,5968,5424,4704,-4704,-5424,-5968,-5968,-5424,-4704,4704,5424,5968],
    [-2112,2112,-2816,-576,2816,576,128,-128,-128,128,128,-128,2816,576,2112,-2112,-576,-2816,-2816,-576,-2112,2112,576,2816],
    [-8192,8192,-6944,-3360,6944,3360,-4608,4608,4608,-4608,-4608,4608,6944,3360,8192,-8192,-3360,-6944,-6944,-3360,-8192,8192,3360,6944],
    [21,-21,0,0,0,0,21,-21,-21,21,21,-21,0,0,-21,21,0,0,0,0,21,-21,0,0],
    [-848,848,7072,880,-7072,-880,-7040,7040,7040,-7040,-7040,7040,-7072,-880,848,-848,880,7072,7072,880,-848,848,-880,-7072]],
    [
    [-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6],
    [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32],
    [-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55,-55],
    [-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824,-1824],
    [-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192],
    [272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272],
    [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32],
    [5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648,5648]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-59,25,-59,25,-89,-89,30,114,-84,84,-114,-30,30,114,-84,84,-114,-30,89,89,-25,59,-25,59],
    [-3248,-4176,-3248,-4176,-3344,-3344,96,-832,928,-928,832,-96,96,-832,928,-928,832,-96,3344,3344,4176,3248,4176,3248],
    [976,-320,976,-320,720,720,256,-1040,1296,-1296,1040,-256,256,-1040,1296,-1296,1040,-256,-720,-720,320,-976,320,-976],
    [6592,8192,6592,8192,6336,6336,256,1856,-1600,1600,-1856,-256,256,1856,-1600,1600,-1856,-256,-6336,-6336,-8192,-6592,-8192,-6592],
    [83,-37,83,-37,0,0,83,-37,120,-120,37,-83,83,-37,120,-120,37,-83,0,0,37,-83,37,-83],
    [-2096,-1360,-2096,-1360,-2272,-2272,176,912,-736,736,-912,-176,176,912,-736,736,-912,-176,2272,2272,1360,2096,1360,2096]],
    [
    [11,11,0,0,-11,-11,11,11,-11,-11,0,0,0,0,-11,-11,11,11,-11,-11,0,0,11,11],
    [0,-25,25,-25,25,0,-25,0,25,0,25,-25,-25,25,0,25,0,-25,0,25,-25,25,-25,0],
    [388,223,165,-165,-223,-388,223,388,-223,-388,165,-165,-165,165,-388,-223,388,223,-388,-223,-165,165,223,388],
    [-2096,-336,-1760,1760,336,2096,-336,-2096,336,2096,-1760,1760,1760,-1760,2096,336,-2096,-336,2096,336,1760,-1760,-336,-2096],
    [-6256,-4016,-2240,2240,4016,6256,-4016,-6256,4016,6256,-2240,2240,2240,-2240,6256,4016,-6256,-4016,6256,4016,2240,-2240,-4016,-6256],
    [2880,3936,-1056,1056,-3936,-2880,3936,2880,-3936,-2880,-1056,1056,1056,-1056,-2880,-3936,2880,3936,-2880,-3936,1056,-1056,3936,2880],
    [-94,-94,0,0,94,94,-94,-94,94,94,0,0,0,0,94,94,-94,-94,94,94,0,0,-94,-94],
    [8192,10704,-2512,2512,-10704,-8192,10704,8192,-10704,-8192,-2512,2512,2512,-2512,-8192,-10704,8192,10704,-8192,-10704,2512,-2512,10704,8192]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [16,-16,0,0,0,0,16,-16,-16,16,16,-16,0,0,-16,16,0,0,0,0,16,-16,0,0],
    [8,-8,-69,8,69,-8,85,-85,-85,85,85,-85,69,-8,-8,8,8,-69,-69,8,8,-8,-8,69],
    [-32,32,672,-128,-672,128,-832,832,832,-832,-832,832,-672,128,32,-32,-128,672,672,-128,-32,32,128,-672],
    [656,-656,-1024,-720,1024,720,960,-960,-960,960,960,-960,1024,720,-656,656,-720,-1024,-1024,-720,656,-656,720,1024],
    [-3008,3008,144,1104,-144,-1104,-2048,2048,2048,-2048,-2048,2048,-144,-1104,3008,-3008,1104,144,144,1104,-3008,3008,-1104,-144],
    [11,-11,0,0,0,0,11,-11,-11,11,11,-11,0,0,-11,11,0,0,0,0,11,-11,0,0],
    [-4560,4560,8192,3120,-8192,-3120,-9632,9632,9632,-9632,-9632,9632,-8192,-3120,4560,-4560,3120,8192,8192,3120,-4560,4560,-3120,-8192]],
    [
    [-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16,-16],
    [84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84],
    [-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59,-59],
    [-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584,-3584],
    [-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440,-7440],
    [-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904,-1904],
    [78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78],
    [8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [71,-71,0,0,0,0,71,-71,-71,71,71,-71,0,0,-71,71,0,0,0,0,71,-71,0,0],
    [37,-37,-1,35,1,-35,73,-73,-73,73,73,-73,1,-35,-37,37,35,-1,-1,35,37,-37,-35,1],
    [-2032,2032,-2064,-2688,2064,2688,-2656,2656,2656,-2656,-2656,2656,2064,2688,2032,-2032,-2688,-2064,-2064,-2688,-2032,2032,2688,2064],
    [-1168,1168,-2720,-1648,2720,1648,-96,96,96,-96,-96,96,2720,1648,1168,-1168,-1648,-2720,-2720,-1648,-1168,1168,1648,2720],
    [-4448,4448,-1968,-1728,1968,1728,-4208,4208,4208,-4208,-4208,4208,1968,1728,4448,-4448,-1728,-1968,-1968,-1728,-4448,4448,1728,1968],
    [9,-9,0,0,0,0,9,-9,-9,9,9,-9,0,0,-9,9,0,0,0,0,9,-9,0,0],
    [-2992,2992,8192,5040,-8192,-5040,-6144,6144,6144,-6144,-6144,6144,-8192,-5040,2992,-2992,5040,8192,8192,5040,-2992,2992,-5040,-8192]],
    [
    [-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12,-12],
    [60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60],
    [-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73,-73],
    [-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160,-4160],
    [-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192,-8192],
    [-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768,-768],
    [77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77],
    [5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536,5536]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-92,99,-92,99,-181,-181,89,280,-191,191,-280,-89,89,280,-191,191,-280,-89,181,181,-99,92,-99,92],
    [-3776,-5120,-3776,-5120,-1296,-1296,-2480,-3824,1344,-1344,3824,2480,-2480,-3824,1344,-1344,3824,2480,1296,1296,5120,3776,5120,3776],
    [688,-1136,688,-1136,2368,2368,-1680,-3504,1824,-1824,3504,1680,-1680,-3504,1824,-1824,3504,1680,-2368,-2368,1136,-688,1136,-688],
    [-608,1008,-608,1008,-1264,-1264,656,2272,-1616,1616,-2272,-656,656,2272,-1616,1616,-2272,-656,1264,1264,-1008,608,-1008,608],
    [-3,-47,-3,-47,0,0,-3,-47,44,-44,47,3,-3,-47,44,-44,47,3,0,0,47,3,47,3],
    [-3760,-8192,-3760,-8192,720,720,-4480,-8912,4432,-4432,8912,4480,-4480,-8912,4432,-4432,8912,4480,-720,-720,8192,3760,8192,3760]],
    [
    [16,16,0,0,-16,-16,16,16,-16,-16,0,0,0,0,-16,-16,16,16,-16,-16,0,0,16,16],
    [0,-37,37,-37,37,0,-37,0,37,0,37,-37,-37,37,0,37,0,-37,0,37,-37,37,-37,0],
    [512,313,199,-199,-313,-512,313,512,-313,-512,199,-199,-199,199,-512,-313,512,313,-512,-313,-199,199,313,512],
    [-4064,-528,-3536,3536,528,4064,-528,-4064,528,4064,-3536,3536,3536,-3536,4064,528,-4064,-528,4064,528,3536,-3536,-528,-4064],
    [-6608,-2960,-3648,3648,2960,6608,-2960,-6608,2960,6608,-3648,3648,3648,-3648,6608,2960,-6608,-2960,6608,2960,3648,-3648,-2960,-6608],
    [2416,3840,-1424,1424,-3840,-2416,3840,2416,-3840,-2416,-1424,1424,1424,-1424,-2416,-3840,2416,3840,-2416,-3840,1424,-1424,3840,2416],
    [-129,-129,0,0,129,129,-129,-129,129,129,0,0,0,0,129,129,-129,-129,129,129,0,0,-129,-129],
    [1184,5056,-3872,3872,-5056,-1184,5056,1184,-5056,-1184,-3872,3872,3872,-3872,-1184,-5056,1184,5056,-1184,-5056,3872,-3872,5056,1184]],
    [
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [20,-20,-20,20,20,-20,-20,20,20,-20,-20,20,20,-20,-20,20,20,-20,-20,20,20,-20,-20,20],
    [-3936,3936,3936,-3936,-3936,3936,3936,-3936,-3936,3936,3936,-3936,-3936,3936,3936,-3936,-3936,3936,3936,-3936,-3936,3936,3936,-3936],
    [-352,352,352,-352,-352,352,352,-352,-352,352,352,-352,-352,352,352,-352,-352,352,352,-352,-352,352,352,-352],
    [-5552,5552,5552,-5552,-5552,5552,5552,-5552,-5552,5552,5552,-5552,-5552,5552,5552,-5552,-5552,5552,5552,-5552,-5552,5552,5552,-5552],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-8192,8192,8192,-8192,-8192,8192,8192,-8192,-8192,8192,8192,-8192,-8192,8192,8192,-8192,-8192,8192,8192,-8192,-8192,8192,8192,-8192]]]
def dataY : List ℕ := [4124894104163627434420855130600277577381067512889887209250581387812654611376877582,13973910811523431371301491500067990432840318786144330677529413726751216360824143116,11082096298090756655266542193983328009910537713702626625119459130994182064708215776,6250999266272053110176258839675832646692183589415971969333930920377673692405721652,16371253997343157777976310812819402845856818150584736233818869918528053865293609738,11342439361760243343974791364377159264012634819969592819851497485920962568108355048,11526114776048770027426168695170647944544294238215399114973088534351511326253912968,7101868937560355609032290354335874927682521881036447017915424047486864623633997110,5626472948369782148707873769328416091174061751948858802795085108427203426589700552,6849484191563856416404284725614658283584019104322445083958027699975827265910839218,18631652119032801252293355678949146363263770808772255146215938836226329687667749280,50926723534660918173284171469249897660934196707860818180070290778096891339566178504,3387535138751993669760251897302658028667502467471915543181669698093188741843528027]
def w : Weights 8 := fun k i a =>
  (((dataW[k.val]?.getD [])[i.val]?.getD [])[a.val]?).getD 0
def y (k : Fin 13) := dataY[k.val]?.getD 0

end
end Proof8
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace Proof8
open FlatMoment UpperGram
open QUniform
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def reps : List Dg := [
    [],[],[[0,0]],[[0,0],[1,1]],
    [[0,0,1],[1]],[[0,0,1,1]],[[0,1],[0,1]],[[0,1,0,1]],
    [[0,0],[1,2],[1,2]],[[0,0,1],[1,2,2]],[[0,0,1,1],[2,2]],[[0,0,1,1,2,2]],
    [[0,0,1,2],[1,2]],[[0,0,1,2,1],[2]],[[0,0,1,2,1,2]],[[0,0,1,2,2,1]],
    [[0,1],[0,2],[1,2]],[[0,1,0,1],[2,2]],[[0,1,0,1,2],[2]],[[0,1,0,2],[1,2]],
    [[0,1,0,2,1,2]],[[0,1,2],[0,1,2]],[[0,1,2],[0,2,1]],[[0,1,2,0,1,2]],
    [[0,0,1],[1,2,3],[2,3]],[[0,0,1,1],[2,3],[2,3]],[[0,0,1,1,2,3],[2,3]],[[0,0,1,2],[1,2,3,3]],
    [[0,0,1,2],[1,3],[2,3]],[[0,0,1,2],[1,3,2,3]],[[0,0,1,2],[1,3,3,2]],[[0,0,1,2,1],[2,3,3]],
    [[0,0,1,2,1,3],[2,3]],[[0,0,1,2,3],[1,2,3]],[[0,0,1,2,3],[1,3,2]],[[0,0,1,2,3,1],[2,3]],
    [[0,0,1,2,3,1,2,3]],[[0,0,1,2,3,1,3,2]],[[0,0,1,2,3,2,3,1]],[[0,0,1,2,3,3,1,2]],
    [[0,0,1,2,3,3,2,1]],[[0,1],[0,1],[2,3],[2,3]],[[0,1],[0,1],[2,3],[2,3],[]],[[0,1],[0,2],[1,3],[2,3]],
    [[0,1],[0,2],[1,3],[2,3],[]],[[0,1,0,1],[2,3],[2,3]],[[0,1,0,1,2],[2,3,3]],[[0,1,0,1,2,3],[2,3]],
    [[0,1,0,1,2,3,2,3]],[[0,1,0,2],[1,3],[2,3]],[[0,1,0,2],[1,3,2,3]],[[0,1,0,2,1,3],[2,3]],
    [[0,1,0,2,1,3,2,3]],[[0,1,0,2,3],[1,2,3]],[[0,1,0,2,3],[1,3,2]],[[0,1,0,2,3,1,2,3]],
    [[0,1,0,2,3,1,3,2]],[[0,1,0,2,3,2],[1,3]],[[0,1,2],[0,1,3],[2,3]],[[0,1,2],[0,2,3],[1,3]],
    [[0,1,2,0,1,3],[2,3]],[[0,1,2,0,3,1,2,3]],[[0,1,2,0,3,2,1,3]],[[0,1,2,3],[0,1],[2,3]],
    [[0,1,2,3],[0,1],[2,3],[]],[[0,1,2,3],[0,1,2,3]],[[0,1,2,3],[0,1,2,3],[]],[[0,1,2,3],[0,1,3,2]],
    [[0,1,2,3],[0,1,3,2],[]],[[0,1,2,3],[0,2],[1,3]],[[0,1,2,3],[0,2],[1,3],[]],[[0,1,2,3],[0,3,2,1]],
    [[0,1,2,3],[0,3,2,1],[]],[[0,1,2,3,0,1,2,3]],[[0,0,1,2],[1,2,3,4],[3,4]],[[0,0,1,2],[1,3,2,4],[3,4]],
    [[0,0,1,2],[1,3,4],[2,3,4]],[[0,0,1,2],[1,3,4],[2,4,3]],[[0,0,1,2],[1,3,4,2],[3,4]],[[0,0,1,2,1],[2,3,4],[3,4]],
    [[0,0,1,2,1,3,4],[2,3,4]],[[0,0,1,2,1,3,4],[2,4,3]],[[0,0,1,2,3],[1,2,4],[3,4]],[[0,0,1,2,3],[1,4,2],[3,4]],
    [[0,0,1,2,3,1,4],[2,3,4]],[[0,0,1,2,3,1,4],[2,4,3]],[[0,0,1,2,3,4],[1,2,3,4]],[[0,0,1,2,3,4],[1,2,4,3]],
    [[0,0,1,2,3,4],[1,3,2,4]],[[0,0,1,2,3,4],[1,4,2,3]],[[0,0,1,2,3,4],[1,4,3,2]],[[0,0,1,2,3,4,1],[2,3,4]],
    [[0,0,1,2,3,4,1],[2,4,3]],[[0,1,0,1,2],[2,3,4],[3,4]],[[0,1,0,1,2,3,4],[2,3,4]],[[0,1,0,1,2,3,4],[2,4,3]],
    [[0,1,0,2],[1,2,3,4],[3,4]],[[0,1,0,2],[1,3,2,4],[3,4]],[[0,1,0,2,1,3,4],[2,3,4]],[[0,1,0,2,1,3,4],[2,4,3]],
    [[0,1,0,2,1,3,4,2,3,4]],[[0,1,0,2,3],[1,2,4],[3,4]],[[0,1,0,2,3],[1,2,4,3,4]],[[0,1,0,2,3],[1,3,4],[2,4]],
    [[0,1,0,2,3],[2,3,4],[1,4]],[[0,1,0,2,3],[2,4,3],[1,4]],[[0,1,0,2,3,1,4,2,3,4]],[[0,1,0,2,3,1,4,3,2,4]],
    [[0,1,0,2,3,2,4],[1,3,4]],[[0,1,0,2,3,2,4],[1,4,3]],[[0,1,0,2,3,4],[1,2,3,4]],[[0,1,0,2,3,4],[1,2,4,3]],
    [[0,1,0,2,3,4],[1,3,4,2]],[[0,1,0,2,3,4],[1,4,3,2]],[[0,1,0,2,3,4,1,2,3,4]],[[0,1,0,2,3,4,1,2,4,3]],
    [[0,1,0,2,3,4,1,3,4,2]],[[0,1,0,2,3,4,1,4,3,2]],[[0,1,0,2,3,4,2],[1,3,4]],[[0,1,0,2,3,4,2],[1,4,3]],
    [[0,1,2],[0,3,4],[1,2],[3,4]],[[0,1,2],[0,3,4],[1,3],[2,4]],[[0,1,2],[0,3,4],[1,4],[2,3]],[[0,1,2,0,1,3,2,4],[3,4]],
    [[0,1,2,0,1,3,4],[2,3,4]],[[0,1,2,0,1,3,4],[2,4,3]],[[0,1,2,0,3,1,2,4],[3,4]],[[0,1,2,0,3,1,4],[2,3,4]],
    [[0,1,2,0,3,1,4],[2,4,3]],[[0,1,2,0,3,1,4,2,3,4]],[[0,1,2,0,3,4],[1,2,3,4]],[[0,1,2,0,3,4],[1,2,4,3]],
    [[0,1,2,0,3,4],[1,3],[2,4]],[[0,1,2,0,3,4],[1,3,2,4]],[[0,1,2,0,3,4],[1,4,3,2]],[[0,1,2,0,3,4,1,2,3,4]],
    [[0,1,2,3],[0,1],[2,4],[3,4]],[[0,1,2,3],[0,1,2,4],[3,4]],[[0,1,2,3],[0,1,3,4],[2,4]],[[0,1,2,3],[0,1,4],[2,3,4]],
    [[0,1,2,3],[0,1,4],[2,4,3]],[[0,1,2,3],[0,2],[1,4],[3,4]],[[0,1,2,3],[0,2,1,4],[3,4]],[[0,1,2,3],[0,2,4],[1,3,4]],
    [[0,1,2,3],[0,3,2,4],[1,4]],[[0,1,2,3],[0,3,4],[1,4,2]],[[0,1,2,3,4],[0,1],[2,3],[4]],[[0,1,2,3,4],[0,1],[2,4],[3]],
    [[0,1,2,3,4],[0,1,2],[3,4]],[[0,1,2,3,4],[0,1,2,3],[4]],[[0,1,2,3,4],[0,1,2,3,4]],[[0,1,2,3,4],[0,1,2,4,3]],
    [[0,1,2,3,4],[0,1,3],[2,4]],[[0,1,2,3,4],[0,1,3,2],[4]],[[0,1,2,3,4],[0,1,3,4,2]],[[0,1,2,3,4],[0,1,4,2],[3]],
    [[0,1,2,3,4],[0,1,4,3,2]],[[0,1,2,3,4],[0,2],[1,3],[4]],[[0,1,2,3,4],[0,2,1],[3,4]],[[0,1,2,3,4],[0,2,1,3],[4]],
    [[0,1,2,3,4],[0,2,1,4,3]],[[0,1,2,3,4],[0,2,4,1,3]],[[0,1,2,3,4],[0,3,1],[2,4]],[[0,1,2,3,4],[0,3,2,1],[4]],
    [[0,1,2,3,4],[0,4,3,2,1]],[[0,0,1,2],[1,3,4,5],[2,3,4,5]],[[0,0,1,2],[1,3,4,5],[2,3,5,4]],[[0,0,1,2],[1,3,4,5],[2,4,5,3]],
    [[0,0,1,2],[1,3,4,5],[2,5,3,4]],[[0,0,1,2],[1,3,4,5],[2,5,4,3]],[[0,0,1,2,3],[1,3,4,5],[2,4,5]],[[0,0,1,2,3],[1,3,4,5],[2,5,4]],
    [[0,0,1,2,3],[1,4,3,5],[2,4,5]],[[0,0,1,2,3],[1,4,5,3],[2,4,5]],[[0,0,1,2,3],[1,4,5,3],[2,5,4]],[[0,0,1,2,3,1],[2,4,5],[3,4,5]],
    [[0,0,1,2,3,1],[2,4,5],[3,5,4]],[[0,0,1,2,3,4],[1,3,5],[2,4,5]],[[0,0,1,2,3,4],[1,3,5],[2,5,4]],[[0,0,1,2,3,4],[1,5,3],[2,5,4]],
    [[0,1,0,1,2,3],[2,4,5],[3,4,5]],[[0,1,0,1,2,3],[2,4,5],[3,5,4]],[[0,1,0,2],[1,3,4,5],[2,3,4,5]],[[0,1,0,2],[1,3,4,5],[2,3,5,4]],
    [[0,1,0,2],[1,3,4,5],[2,4,5,3]],[[0,1,0,2],[1,3,4,5],[2,5,4,3]],[[0,1,0,2,1,3,2,4,5],[3,4,5]],[[0,1,0,2,1,3,4,2,5],[3,5,4]],
    [[0,1,0,2,1,3,4,5],[2,3,4,5]],[[0,1,0,2,1,3,4,5],[2,5,3,4]],[[0,1,0,2,3],[1,2,4,5],[3,4,5]],[[0,1,0,2,3],[1,2,4,5],[3,5,4]],
    [[0,1,0,2,3],[1,3,4,5],[2,4,5]],[[0,1,0,2,3],[1,3,4,5],[2,5,4]],[[0,1,0,2,3],[1,4,2,5],[3,4,5]],[[0,1,0,2,3],[1,4,2,5],[3,5,4]],
    [[0,1,0,2,3],[2,3,4,5],[1,4,5]],[[0,1,0,2,3],[2,3,4,5],[1,5,4]],[[0,1,0,2,3],[2,4,3,5],[1,4,5]],[[0,1,0,2,3],[2,4,5,3],[1,4,5]],
    [[0,1,0,2,3],[2,4,5,3],[1,5,4]],[[0,1,0,2,3,1,2,4,5],[3,4,5]],[[0,1,0,2,3,1,2,4,5],[3,5,4]],[[0,1,0,2,3,1,4,2,5],[3,4,5]],
    [[0,1,0,2,3,1,4,2,5],[3,5,4]],[[0,1,0,2,3,1,4,5],[2,3,4,5]],[[0,1,0,2,3,1,4,5],[2,3,5,4]],[[0,1,0,2,3,1,4,5],[2,4,3,5]],
    [[0,1,0,2,3,1,4,5],[2,5,4,3]],[[0,1,0,2,3,1,4,5,2],[3,4,5]],[[0,1,0,2,3,1,4,5,2],[3,5,4]],[[0,1,0,2,3,4],[1,3,5],[2,4,5]],
    [[0,1,0,2,3,4],[1,3,5],[2,5,4]],[[0,1,2,0,3,1,2,4,5],[3,4,5]],[[0,1,2,0,3,1,4,2,5],[3,5,4]],[[0,1,2,0,3,1,4,2,5,4,3,5]],
    [[0,1,2,0,3,1,4,3,5],[2,4,5]],[[0,1,2,0,3,1,4,5],[2,3,4,5]],[[0,1,2,0,3,1,4,5],[2,4,3,5]],[[0,1,2,0,3,1,4,5],[2,5,3,4]],
    [[0,1,2,0,3,1,4,5,2,3,4,5]],[[0,1,2,0,3,2,4,5],[1,4,3,5]],[[0,1,2,0,3,4],[1,3,5],[2,4,5]],[[0,1,2,0,3,4],[1,3,5],[2,5,4]],
    [[0,1,2,0,3,4],[1,3,5,4,2,5]],[[0,1,2,3],[0,1,4,5],[2,3,4,5]],[[0,1,2,3],[0,1,4,5],[2,3,5,4]],[[0,1,2,3],[0,1,4,5],[2,4,3,5]],
    [[0,1,2,3],[0,1,4,5],[2,5,4,3]],[[0,1,2,3],[0,2,4,5],[1,3,5,4]],[[0,1,2,3],[0,2,4,5],[1,4,3,5]],[[0,1,2,3],[0,2,4,5],[1,5,3,4]],
    [[0,1,2,3],[0,3,4,5],[1,5,4,2]],[[0,1,2,3],[0,4,2,5],[1,4,3,5]],[[0,1,2,3,0,1,4,2,5],[3,4,5]],[[0,1,2,3,0,1,4,5],[2,4,3,5]],
    [[0,1,2,3,0,4,2,5],[1,3,5,4]],[[0,1,2,3,4],[0,1,2,3,5],[4,5]],[[0,1,2,3,4],[0,1,2,4,5],[3,5]],[[0,1,2,3,4],[0,1,2,5],[3,4,5]],
    [[0,1,2,3,4],[0,1,2,5],[3,5,4]],[[0,1,2,3,4],[0,1,3,2,5],[4,5]],[[0,1,2,3,4],[0,1,3,4,5],[2,5]],[[0,1,2,3,4],[0,1,3,5],[2,4,5]],
    [[0,1,2,3,4],[0,1,3,5],[2,5,4]],[[0,1,2,3,4],[0,1,3,5,2],[4,5]],[[0,1,2,3,4],[0,1,4,3,5],[2,5]],[[0,1,2,3,4],[0,1,4,5],[2,3,5]],
    [[0,1,2,3,4],[0,1,4,5],[2,5,3]],[[0,1,2,3,4],[0,1,4,5,2],[3,5]],[[0,1,2,3,4],[0,2,1,3,5],[4,5]],[[0,1,2,3,4],[0,2,1,4,5],[3,5]],
    [[0,1,2,3,4],[0,2,1,5],[3,4,5]],[[0,1,2,3,4],[0,2,1,5],[3,5,4]],[[0,1,2,3,4],[0,2,4,1,5],[3,5]],[[0,1,2,3,4],[0,2,4,5],[1,3,5]],
    [[0,1,2,3,4],[0,2,4,5],[1,5,3]],[[0,1,2,3,4],[0,3,1,5],[2,4,5]],[[0,1,2,3,4],[0,3,1,5],[2,5,4]],[[0,1,2,3,4],[0,3,2,1,5],[4,5]],
    [[0,1,2,3,4],[0,3,2,5],[1,4,5]],[[0,1,2,3,4],[0,3,2,5],[1,5,4]],[[0,1,2,3,4],[0,3,2,5,1],[4,5]],[[0,1,2,3,4],[0,4,3,2,5],[1,5]],
    [[0,1,2,3,4],[0,4,3,5],[1,2,5]],[[0,1,2,3,4],[0,4,3,5],[1,5,2]],[[0,1,2,3,4,5],[0,1,3],[2,4,5]],[[0,1,2,3,4,5],[0,1,3],[2,5,4]],
    [[0,1,2,3,4,5],[0,3,1],[2,5,4]]]
def moves : List Step := [
    (-99657365564590843060096665855088720476167447883951394515440991068859883324498997436680129740800,.double 0 [1,2] [[1,3,4,5],[2,5,4,3]],[(169,[0,1,2,3,4,5],false,[0,0,0]),(144,[5,1,4,2,3,0],false,[0,3,1])]),
    (-26716211461909713577354263241238918148320039014742403752787884061278117077998264829179439349760,.double 0 [1,2] [[1,3,4,5],[2,4,5,3]],[(167,[0,1,2,3,4,5],false,[0,0,0]),(138,[5,2,4,3,0,1],false,[0,2,1])]),
    (-50468633489875365146692287249851845727568462568662838594356785976915132650479399534219409227776,.double 0 [1,2] [[1,3,4,5],[2,5,3,4]],[(168,[0,1,2,3,4,5],false,[0,0,0]),(138,[5,4,2,0,1,3],false,[1,1,2])]),
    (-47144350479794908784179440245268058937971637822290136864500807707049641470626164108508512387072,.double 0 [1,2] [[1,3,4,5],[2,3,5,4]],[(166,[0,1,2,3,4,5],false,[0,0,0]),(142,[5,3,4,0,1,2],false,[0,1,1])]),
    (-9154103947678051166232089134343644938192253144798651262442432996555971064511268945382855671808,.double 0 [1,2] [[1,3,4,5],[2,3,4,5]],[(165,[0,1,2,3,4,5],false,[0,0,0]),(137,[5,3,4,0,1,2],false,[0,1,1])]),
    (1004595443466287855791175296995333984668658472052385062133934148704241700922492122306651881472,.splice 4 [5,0,2] [1,3,5] [[0,1,2,3]],[(207,[2,4,3,5,1,0],false,[7,0]),(229,[0,1,2,3,4,5],false,[2,1,0]),(88,[1,3,2,4,5,0],false,[5,0]),(143,[0,1,2,3,5,4],false,[1,0,0])]),
    (-62787215216642990986948456062208374041791154503274066383370884294015106307655757644165742592,.short 0 1 [2,3,1,4,5] [[2,4,3,5]],[(207,[0,1,2,3,4,5],false,[0,0]),(133,[5,0,1,2,3,4],false,[0,0])]),
    (3401157256723392863543162784841016067554025452226926462884615282216692327573735545420717752320,.splice 2 [3,0,1,4] [5,0,1] [[3,4,5]],[(234,[0,1,2,3,4,5],false,[7,0]),(244,[0,1,3,4,2,5],false,[2,2,1]),(124,[0,1,5,2,3,4],false,[5,0]),(140,[0,1,5,3,2,4],false,[1,1,1])]),
    (-3401157256723392863543162784841016067554025452226926462884615282216692327573735545420717752320,.splice 0 [1,2] [3,1,4,5,2,3,4,5] [],[(220,[0,1,2,3,4,5],false,[0]),(234,[5,4,3,2,1,0],true,[0,0]),(135,[5,0,1,2,3,4],false,[0]),(126,[5,3,4,0,1,2],false,[0,5])]),
    (5439940517616512617616621203246424891777934131987781273787913333109729534309483727722227171328,.splice 0 [1,2] [3,1,4,5] [[2,3,4,5]],[(217,[0,1,2,3,4,5],false,[0,0]),(243,[4,2,5,3,1,0],true,[1,0,0]),(130,[5,0,1,2,3,4],false,[0,0]),(138,[5,4,2,3,0,1],false,[1,2,2])]),
    (3401157256723392863543162784841016067554025452226926462884615282216692327573735545420717752320,.splice 2 [3,0,1,4,5,0,1] [4,3,5] [],[(220,[5,4,1,0,3,2],true,[10]),(235,[0,1,2,3,4,5],false,[6,0]),(114,[2,3,5,0,4,1],false,[8]),(125,[0,1,5,2,3,4],false,[5,1])]),
    (-5439940517616512617616621203246424891777934131987781273787913333109729534309483727722227171328,.splice 2 [3,0,1] [4,3,5] [[0,1,4,5]],[(217,[5,4,1,0,3,2],true,[6,0]),(227,[0,1,2,3,4,5],false,[2,0,0]),(110,[2,3,5,0,4,1],false,[4,3]),(140,[0,1,5,4,2,3],false,[1,0,0])]),
    (-3401157256723392863543162784841016067554025452226926462884615282216692327573735545420717752320,.splice 0 [1,2,3] [1,4,5] [[2,4,3,5]],[(235,[0,1,2,3,4,5],false,[0,0]),(227,[0,1,2,3,4,5],false,[0,0,0]),(133,[5,0,1,2,3,4],false,[0,0]),(143,[5,4,0,2,1,3],false,[1,1,0])]),
    (-7038489922044329939025551369073109831983416109058588814489624086087111342437022176004081188864,.splice 3 [1,4] [5,0,1,2,0] [[2,4,5]],[(216,[0,1,2,3,4,5],false,[5,0]),(222,[0,3,4,1,5,2],false,[0,5,2]),(124,[0,1,2,5,3,4],false,[3,0]),(103,[0,2,3,5,4,1],false,[0,4,2])]),
    (7038489922044329939025551369073109831983416109058588814489624086087111342437022176004081188864,.splice 0 [1,2,3,4] [3,1,5] [[2,4,5]],[(216,[1,0,5,3,4,2],true,[7,0]),(257,[0,1,2,3,4,5],false,[0,0,0]),(108,[5,2,4,0,1,3],false,[2,1]),(143,[5,3,0,1,2,4],false,[1,0,0])]),
    (-5961221515882668557669219135482573968657118532761418658846689510532902755115028304999260094464,.splice 0 [1,2] [3,1,4,5] [[2,4,3,5]],[(218,[0,1,2,3,4,5],false,[0,0]),(257,[2,4,5,3,0,1],false,[0,3,1]),(133,[5,0,1,2,3,4],false,[0,0]),(142,[5,3,4,2,0,1],false,[0,2,1])]),
    (5961221515882668557669219135482573968657118532761418658846689510532902755115028304999260094464,.splice 0 [1,2,3] [2,4,5] [[1,5,3,4]],[(218,[1,3,0,2,5,4],true,[2,1]),(231,[0,1,2,3,4,5],false,[0,0,0]),(111,[5,4,0,1,2,3],false,[1,2]),(143,[5,2,4,0,1,3],false,[2,1,2])]),
    (2001697127001963387046222710141485523928200458764869802110099850796430528483769319141277696000,.splice 2 [3,0,4] [5,0,1] [[1,3,5,4]],[(236,[0,1,2,3,4,5],false,[6,0]),(233,[2,5,0,1,3,4],false,[0,0,1]),(131,[0,1,5,2,3,4],false,[4,0]),(143,[4,1,5,2,0,3],false,[2,2,3])]),
    (-2738603781075129907054332939489079785465029372176257221637128072345008718046723326909010149376,.splice 0 [1,2] [3,1,4,5] [[2,5,3,4]],[(219,[0,1,2,3,4,5],false,[0,0]),(255,[1,3,5,2,4,0],false,[0,4,1]),(133,[5,0,3,4,1,2],false,[3,3]),(138,[5,2,4,1,3,0],false,[0,3,1])]),
    (-2001697127001963387046222710141485523928200458764869802110099850796430528483769319141277696000,.splice 1 [2,3,0] [4,3,5] [[0,2,4,5]],[(236,[5,0,4,2,1,3],false,[4,2]),(230,[0,1,2,3,4,5],false,[3,0,0]),(133,[3,5,2,0,4,1],false,[4,3]),(140,[0,5,1,4,2,3],false,[2,0,0])]),
    (2738603781075129907054332939489079785465029372176257221637128072345008718046723326909010149376,.splice 0 [1,2,3] [2,4,5] [[1,4,3,5]],[(219,[1,3,0,2,5,4],true,[2,1]),(230,[0,1,2,3,4,5],false,[0,0,0]),(112,[5,4,0,1,2,3],false,[1,2]),(143,[5,3,4,1,0,2],false,[2,1,1])]),
    (-4365051449692091356714120866155467701674152712069886861926275562916967438169579950448993894400,.splice 0 [1,2,3,4] [4,3,5] [[1,5,2]],[(210,[1,4,5,2,0,3],false,[4,1]),(265,[0,1,2,3,4,5],false,[0,0,0]),(92,[5,3,4,1,0,2],false,[3,1]),(145,[5,3,0,1,2,4],false,[1,1,2])]),
    (272815715605755709794632554134716731354634544504367928870392222682310464885598746903062118400,.short 0 1 [2,3,1,4,5,2] [[3,5,4]],[(210,[0,1,2,3,4,5],false,[0,0]),(99,[5,1,0,2,3,4],false,[6,0])]),
    (14076306040381939060305880590509549209722004820456902543952190429506536538481435765004975472640,.splice 2 [3,4,0,1] [5,3] [[0,1,4,5]],[(189,[4,3,1,0,5,2],true,[6,0]),(248,[0,1,2,3,4,5],false,[3,0,0]),(89,[2,3,5,0,1,4],false,[5,2]),(138,[0,1,5,2,3,4],false,[2,1,0])]),
    (-879769127523871191269117536906846825607625301278556408997011901844158533655089735312810967040,.short 0 1 [2,1,3,4,5] [[2,5,3,4]],[(189,[0,1,2,3,4,5],false,[0,0]),(112,[5,0,1,4,3,2],true,[3,3])]),
    (11089214882339633083760161310597241013609776751991516969688256279621333837788485033491855048704,.splice 1 [2,3,4,0] [5,0,2] [[3,5,4]],[(202,[2,1,0,5,4,3],true,[7,1]),(253,[0,1,2,3,4,5],false,[4,2,0]),(81,[1,5,0,4,3,2],true,[6,1]),(140,[0,5,1,2,3,4],false,[3,1,0])]),
    (-693075930146227067735010081912327563350611046999469810605516017476333364861780314593240940544,.short 0 1 [2,3,1,2,4,5] [[3,5,4]],[(202,[0,1,2,3,4,5],false,[0,0]),(125,[5,0,1,2,3,4],false,[0,0])]),
    (20882436900547079745060964823016586989878449699432632271769695699000828552113037168912914972672,.splice 3 [4,0,1,2] [5,4] [[0,1,2,5]],[(188,[5,4,3,1,0,2],true,[6,0]),(240,[0,1,2,3,4,5],false,[2,0,0]),(86,[1,2,3,5,0,4],false,[5,0]),(137,[0,1,2,5,3,4],false,[1,1,0])]),
    (-1305152306284192484066310301438536686867403106214539516985605981187551784507064823057057185792,.short 0 1 [2,1,3,4,5] [[2,3,4,5]],[(188,[0,1,2,3,4,5],false,[0,0]),(110,[5,0,1,2,3,4],false,[0,0])]),
    (267715952440895159542567177970254267506330277243469600101842700383463330575877940828169043968,.splice 2 [3,4,0,1] [5,0,3] [[1,4,5]],[(204,[2,4,1,0,5,3],true,[7,0]),(260,[0,1,2,3,4,5],false,[3,2,0]),(85,[1,3,5,0,4,2],true,[6,0]),(143,[0,1,5,2,3,4],false,[2,1,0])]),
    (-16732247027555947471410448623140891719145642327716850006365168773966458160992371301760565248,.short 0 1 [2,3,1,4,2,5] [[3,5,4]],[(204,[0,1,2,3,4,5],false,[0,0]),(128,[5,0,1,2,3,4],false,[0,0])]),
    (-464356026080594061234091004624600197090511103610450710362800401073850080160540624824603508736,.splice 2 [3,4,0,1] [5,0,3] [[1,5,4]],[(203,[2,4,1,0,5,3],true,[7,1]),(261,[0,1,2,3,4,5],false,[3,2,0]),(84,[1,3,5,0,4,2],true,[6,1]),(143,[1,2,5,3,0,4],false,[1,1,2])]),
    (29022251630037128827130687789037512318156943975653169397675025067115630010033789051537719296,.short 0 1 [2,3,1,4,2,5] [[3,4,5]],[(203,[0,1,2,3,4,5],false,[0,0]),(127,[5,0,1,2,3,4],false,[0,0])]),
    (19741923177487561885037001201080103082006499703524762438163831768264730382814001943294644322304,.splice 0 [1,2,3,4] [4,3,5] [[1,2,5]],[(209,[1,4,5,2,0,3],false,[4,2]),(264,[0,1,2,3,4,5],false,[0,0,0]),(91,[5,3,4,1,0,2],false,[3,2]),(140,[5,0,1,2,3,4],false,[0,1,0])]),
    (-1233870198592972617814812575067506442625406231470297652385239485516545648925875121455915270144,.short 0 1 [2,3,1,4,5,2] [[3,4,5]],[(209,[0,1,2,3,4,5],false,[0,0]),(98,[5,1,0,2,3,4],false,[6,0])]),
    (-7876113295329253050832587295605253533530417498805495757788498317293209057594329285047407869952,.splice 0 [1,2] [3,1,2,4,5] [[3,4,5]],[(213,[0,1,2,3,4,5],false,[0,0]),(266,[2,4,5,3,0,1],false,[0,4,1]),(124,[5,0,1,2,3,4],false,[0,0]),(148,[5,3,4,2,0,1],false,[0,3,1])]),
    (7876113295329253050832587295605253533530417498805495757788498317293209057594329285047407869952,.splice 0 [1,2,3,4] [1,4,5] [[2,3,5]],[(213,[1,2,4,5,0,3],false,[4,2]),(247,[0,1,2,3,4,5],false,[0,0,0]),(98,[5,1,3,4,0,2],false,[3,2]),(140,[5,3,0,1,2,4],false,[1,1,0])]),
    (-210966963803874957142273256681551798112321689600040585880235026659511178985935304032942817280,.splice 5 [4,2] [1,3] [[0,1,2,0,3,4]],[(224,[0,1,2,3,4,5],false,[4,0]),(223,[0,1,2,3,4,5],false,[2,1,0]),(131,[0,3,4,1,2,5],false,[3,3]),(132,[0,1,2,3,4,5],false,[1,0,0])]),
    (210966963803874957142273256681551798112321689600040585880235026659511178985935304032942817280,.splice 3 [1,4,2,5,4] [5,0,1,2,0] [],[(215,[0,1,2,3,4,5],false,[8]),(224,[0,3,4,1,5,2],false,[0,5]),(100,[4,3,2,5,1,0],true,[4]),(102,[4,1,2,5,0,3],false,[4,2])]),
    (-5720197634139510652396433432301225786157938309499197647720974500428410625020888435661142491136,.splice 0 [1,2] [3,2,4,5] [[1,4,3,5]],[(221,[0,1,2,3,4,5],false,[0,0]),(258,[2,5,4,3,0,1],false,[0,3,1]),(112,[5,4,0,1,2,3],false,[1,2]),(142,[5,4,3,2,0,1],false,[1,2,1])]),
    (-210966963803874957142273256681551798112321689600040585880235026659511178985935304032942817280,.splice 3 [1,4,2,5,0,1,2,0] [5,4] [],[(215,[0,2,1,5,4,3],true,[3]),(214,[0,1,2,3,4,5],false,[5,0]),(115,[4,1,2,5,0,3],false,[9]),(123,[0,1,2,5,3,4],false,[4,1])]),
    (5720197634139510652396433432301225786157938309499197647720974500428410625020888435661142491136,.splice 1 [2,3,4,0] [5,3] [[0,2,4,5]],[(221,[4,2,1,0,5,3],true,[5,2]),(256,[0,1,2,3,4,5],false,[4,0,0]),(111,[3,5,1,0,2,4],false,[5,1]),(138,[0,5,1,2,3,4],false,[3,1,0])]),
    (210966963803874957142273256681551798112321689600040585880235026659511178985935304032942817280,.splice 0 [1,2,3,4] [2,4,5] [[1,5,3]],[(214,[1,4,2,5,0,3],false,[4,1]),(256,[0,1,2,3,4,5],false,[0,0,0]),(99,[5,3,1,2,0,4],true,[1,0]),(143,[5,3,0,1,2,4],false,[1,0,2])]),
    (8718506600331589139791782382703143782847891376293488855516365306423985644619763164837602918400,.splice 1 [2,3,4,0] [5,0,2] [[3,4,5]],[(201,[2,1,0,5,4,3],true,[7,0]),(252,[0,1,2,3,4,5],false,[4,2,0]),(80,[1,5,0,4,3,2],true,[6,0]),(139,[2,5,3,0,1,4],false,[1,1,0])]),
    (-544906662520724321236986398918946486427993211018343053469772831651499102788735197802350182400,.short 0 1 [2,3,1,2,4,5] [[3,4,5]],[(201,[0,1,2,3,4,5],false,[0,0]),(124,[5,0,1,2,3,4],false,[0,0])]),
    (-99087498069883639736553326059714802093347069573018596430174638379087696118940659548168323072,.short 0 1 [2] [[1,3,4,5],[2,5,4,3]],[(185,[0,1,2,3,4,5],false,[0,0,0]),(144,[5,1,4,2,3,0],false,[0,3,1])]),
    (165373465348607236352091295155595529146058767036734355168819129638070651298524481305617432576,.short 0 1 [2] [[1,3,4,5],[2,4,5,3]],[(184,[0,1,2,3,4,5],false,[0,0,0]),(138,[5,2,4,3,0,1],false,[0,2,1])]),
    (-116477355512876280160910853393031360742896585785398712648772266698858880815360688305610227712,.short 0 1 [2] [[1,3,4,5],[2,3,5,4]],[(183,[0,1,2,3,4,5],false,[0,0,0]),(142,[5,3,4,0,1,2],false,[0,1,1])]),
    (16148119972825042969022486262761851606409752575949969250915447365011151223748516622197915648,.short 0 1 [2] [[1,3,4,5],[2,3,4,5]],[(182,[0,1,2,3,4,5],false,[0,0,0]),(137,[5,3,4,0,1,2],false,[0,1,1])]),
    (1789187235140484609068940083355485129450202498633045421183733560492379666795556112750010695680,.splice 2 [3,0,1] [5,4,3] [[0,1,4,5]],[(206,[2,3,1,0,5,4],false,[7,0]),(228,[0,1,2,3,4,5],false,[2,0,0]),(87,[1,2,5,0,4,3],false,[5,0]),(140,[0,1,5,4,2,3],false,[1,1,0])]),
    (-111824202196280288066808755209717820590637656164565338823983347530773729174722257046875668480,.short 0 1 [2,3,1,4,5] [[2,3,5,4]],[(206,[0,1,2,3,4,5],false,[0,0]),(131,[5,0,1,2,3,4],false,[0,0])]),
    (-1177559512469682265142903362543299339305783042632649581838795938782969280522578983735698391040,.splice 4 [5,0,1] [2,3,5] [[0,1,2,3]],[(205,[2,3,4,5,1,0],false,[7,0]),(226,[0,1,2,3,4,5],false,[2,1,0]),(86,[1,2,3,4,5,0],false,[5,0]),(139,[0,1,2,3,5,4],false,[1,0,0])]),
    (73597469529355141571431460158956208706611440164540598864924746173935580032661186483481149440,.short 0 1 [2,3,1,4,5] [[2,3,4,5]],[(205,[0,1,2,3,4,5],false,[0,0]),(130,[5,0,1,2,3,4],false,[0,0])]),
    (-4169895160260422325530781495376509249732495423151640604945581217754933011207561845468902195200,.splice 0 [1,2,3] [3,4,5] [[1,5,4,2]],[(208,[1,4,5,0,2,3],false,[3,2]),(232,[0,1,2,3,4,5],false,[0,0,0]),(90,[5,3,4,0,1,2],false,[2,2]),(145,[5,0,3,4,2,1],false,[0,2,0])]),
    (260618447516276395345673843461031828108280963946977537809098826109683313200472615341806387200,.short 0 1 [2,3,1,4,5] [[2,5,4,3]],[(208,[0,1,2,3,4,5],false,[0,0]),(134,[5,0,1,2,3,4],false,[0,0])]),
    (120057419993332202307698973536852533958120503666592920779086037029021359867196490200408260608,.short 0 1 [2,3] [[2,4,5,3],[1,5,4]],[(200,[0,1,2,3,4,5],false,[0,0,0]),(145,[5,4,0,3,1,2],false,[1,0,2])]),
    (457898340597659015120187091661208252633171561326700437626318867391234769309167678985366208512,.short 0 1 [2,3] [[1,3,4,5],[2,5,4]],[(193,[0,1,2,3,4,5],false,[0,0,0]),(145,[5,3,4,0,1,2],false,[2,1,2])]),
    (673045855442936773777978170958381371432106282984504335950386270239858831129189857872161079296,.short 0 1 [2,3] [[2,4,3,5],[1,4,5]],[(198,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,4,0,2,1,3],false,[1,0,1])]),
    (542108985630149862482417392596594019009248930256488011903952519121588300668365472332645597184,.short 0 1 [2,3] [[1,4,2,5],[3,5,4]],[(195,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,1,3,4,2,0],false,[0,3,1])]),
    (120070371548757969846361646417766137671025350475572119517033673402955145227841940986100711424,.short 0 1 [2,3] [[2,4,5,3],[1,4,5]],[(199,[0,1,2,3,4,5],false,[0,0,0]),(140,[5,4,3,2,0,1],false,[2,1,1])]),
    (-223221906429889594829446791698333668371557885933747066583359475314754240478960459015411924992,.short 0 1 [2,3] [[1,3,4,5],[2,4,5]],[(192,[0,1,2,3,4,5],false,[0,0,0]),(140,[5,2,4,3,0,1],false,[0,2,1])]),
    (277430478189342070667417198483430371493623076049897842992314006643934355466139517000767111168,.short 0 1 [2,3] [[2,3,4,5],[1,5,4]],[(197,[0,1,2,3,4,5],false,[0,0,0]),(140,[5,4,0,1,2,3],false,[1,0,2])]),
    (450730319984693074136070349429390377563621389752058289173380897353706613788313013772968656896,.short 0 1 [2,3] [[1,2,4,5],[3,5,4]],[(191,[0,1,2,3,4,5],false,[0,0,0]),(140,[5,0,1,4,2,3],false,[0,0,2])]),
    (255333785372814357973442715314092622942068766438535121861017580829176837234710400989053386752,.short 0 1 [2,3] [[1,4,2,5],[3,4,5]],[(194,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,0,2,4,1,3],false,[0,0,1])]),
    (518733415909995565772183397674373894711155345414499128724676411343935011520497818899948044288,.short 0 1 [2,3] [[2,3,4,5],[1,4,5]],[(196,[0,1,2,3,4,5],false,[0,0,0]),(139,[5,4,0,1,2,3],false,[1,0,1])]),
    (31629402602871164311811420784727711287748742861666131056091502710568005695916556625505026048,.short 0 1 [2,3] [[1,2,4,5],[3,4,5]],[(190,[0,1,2,3,4,5],false,[0,0,0]),(139,[5,0,1,4,2,3],false,[0,0,1])]),
    (-39683710452703407606329424562409713343338719587873130077742718781698871664412607389842747162624,.delta 1 5 [[0,1,2,3,4],[0,4,3,2,5]],[(263,[0,1,2,3,4,5],false,[0,0,0]),(164,[0,5,2,3,4,1],false,[0,0])]),
    (-52541747807122145003008311410951018975789972886836298666398985444654203025562835163149969129472,.delta 2 5 [[0,1,2,3,4],[0,1,4,3,5]],[(246,[0,1,2,3,4,5],false,[0,0,0]),(156,[0,1,5,3,4,2],false,[0,0])]),
    (-28153830656177018967977969113775915717004362334962298700307967257090150716184941882960647290880,.delta 3 5 [[0,1,2,3,4],[0,1,4,5,2]],[(249,[0,1,2,3,4,5],false,[0,0,0]),(156,[0,1,2,5,4,3],false,[0,0])]),
    (-30104112904030179386037827991235871064788341723370770235294281187386889345289166168528961667072,.delta 3 5 [[0,1,2,3,4],[0,2,1,4,5]],[(251,[0,1,2,3,4,5],false,[0,0,0]),(160,[0,1,2,5,4,3],false,[0,0])]),
    (436991028526306469200334199810793548250850569493443260492094032390646712546964239105488060416,.delta 3 5 [[0,1,2,3,4],[0,1,2,4,5]],[(238,[0,1,2,3,4,5],false,[0,0,0]),(151,[0,1,2,5,4,3],false,[0,0])]),
    (-34065367135721536693416079089090844735785765652925512086541008605292463237054945634360940822528,.delta 2 5 [[0,1,2,3,4],[0,1,3,4,5]],[(242,[0,1,2,3,4,5],false,[0,0,0]),(154,[0,1,5,3,4,2],false,[0,0])]),
    (2438345648879921795182240584607810542961330780843832893249017213598484331811560068749637713920,.delta 4 5 [[0,1,2,3,4],[0,3,2,1,5]],[(259,[0,1,2,3,4,5],false,[0,0,0]),(156,[1,2,3,4,5,0],false,[4,4])]),
    (-52743315145497292083862472974342387243921123853648188821463912799753301036312172755080485797888,.delta 3 5 [[0,1,2,3,4],[0,2,4,1,5]],[(254,[0,1,2,3,4,5],false,[0,0,0]),(161,[0,1,2,5,4,3],false,[0,0])]),
    (-36338019415283238050918913303114520452922995144815499858736553487679494699876998769905089118208,.delta 4 5 [[0,1,2,3,4],[0,1,3,5,2]],[(245,[0,1,2,3,4,5],false,[0,0,0]),(154,[0,1,2,3,5,4],false,[0,0])]),
    (-35382445646501439149560393684347258872767407139245411445225979565335441266276088497490651774976,.delta 4 5 [[0,1,2,3,4],[0,3,2,5,1]],[(262,[0,1,2,3,4,5],false,[0,0,0]),(160,[1,2,3,4,5,0],false,[4,3])]),
    (-51471441350706260479402010763426977116720317008377216323667471070718578462459915038317053214720,.delta 4 5 [[0,1,2,3,4],[0,1,3,2,5]],[(241,[0,1,2,3,4,5],false,[0,0,0]),(151,[1,2,3,4,5,0],false,[4,4])]),
    (-28950126630916185381060781475328448544961073758890762471543074608021437987564142965047308582912,.delta 4 5 [[0,1,2,3,4],[0,2,1,3,5]],[(250,[0,1,2,3,4,5],false,[0,0,0]),(151,[2,3,4,0,5,1],false,[3,3])]),
    (-35550725418514614184867480388335377353955887275006842240879213425330953690213748620230955892736,.delta 4 5 [[0,1,2,3,4],[0,1,2,3,5]],[(237,[0,1,2,3,4,5],false,[0,0,0]),(150,[0,1,2,3,5,4],false,[0,0])]),
    (-15274057332765378593072498666700361745178080051324704083423921939917978957793052070413033537536,.double 0 [1,2,3] [[1,3,4,5],[2,5,4]],[(171,[0,1,2,3,4,5],false,[0,0,0]),(145,[5,3,4,0,1,2],false,[2,1,2])]),
    (91476025918540690282546568232334702420494839726167169114042324882808321717418660343187596378112,.double 0 [1,2,3] [[1,4,3,5],[2,4,5]],[(172,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,3,4,1,0,2],false,[2,1,1])]),
    (5348269096816480457439017486379149090165452039272877373940019289192238643546744376479737446400,.double 0 [1,2,3] [[1,3,4,5],[2,4,5]],[(170,[0,1,2,3,4,5],false,[0,0,0]),(140,[5,2,4,3,0,1],false,[0,2,1])]),
    (9890455456065730620059450150813989603896278787415802655631998090010286886653767093428022149120,.double 0 [1,2,3] [[1,4,5,3],[2,5,4]],[(174,[0,1,2,3,4,5],false,[0,0,0]),(140,[5,1,4,0,2,3],false,[2,3,2])]),
    (-64922866133885825052124203072649275885641784417567154711969585355088228616613189064763049508864,.double 0 [1,2,3] [[1,4,5,3],[2,4,5]],[(173,[0,1,2,3,4,5],false,[0,0,0]),(139,[5,3,4,2,0,1],false,[2,1,1])]),
    (-117735081515612083342547443503381580695126380887017177753466718547572327660491175450590750703616,.double 0 [1,2,3,1] [[2,4,5],[3,5,4]],[(176,[0,1,2,3,4,5],false,[0,0,0]),(77,[5,0,1,2,3,4],false,[3,0,0])]),
    (-275994338036168988343680661365354241569655785187271254146997802248196580108268387184354328576,.short 0 1 [1,2,3] [[2,4,5],[3,5,4]],[(181,[0,1,2,3,4,5],false,[0,0,0]),(77,[5,0,1,2,3,4],false,[0,0,0])]),
    (47567243873219552034205670843525059276279562873589028360408333042546031791489225870434037137408,.double 0 [1,2,3,4] [[1,3,5],[2,4,5]],[(177,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,0,1,2,3,4],false,[0,0,0])]),
    (-705596253231580491432339033797200950530362638077950813982360756157597880538889543801960136704,.short 0 1 [2,3,4] [[1,3,5],[2,4,5]],[(211,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,0,1,2,3,4],false,[0,0,0])]),
    (-47172297100889095413633865237168626166582722352294755796970849374766749264112206608132461297664,.double 0 [1,2,3,1] [[2,4,5],[3,4,5]],[(175,[0,1,2,3,4,5],false,[0,0,0]),(76,[5,0,1,2,3,4],false,[3,0,0])]),
    (-430483202569572227418718563288857693603005990568630050357994346809761849917244646372102111232,.short 0 1 [1,2,3] [[2,4,5],[3,4,5]],[(180,[0,1,2,3,4,5],false,[0,0,0]),(76,[5,0,1,2,3,4],false,[0,0,0])]),
    (15909580677270638156713074357709205574648006400162481995015997332056982697322720761448901902336,.double 0 [1,2,3,4] [[1,3,5],[2,5,4]],[(178,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,1,2,3,0,4],false,[3,0,2])]),
    (-112547096311247101860559496075511578428977505935039897202849624157704863469533355863522803712,.short 0 1 [2,3,4] [[1,3,5],[2,5,4]],[(212,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,1,2,3,0,4],false,[3,0,2])]),
    (-49926793306698370857495803266220172020376520934952919829954641024485050653460445887184985128960,.double 0 [1,2,3,4] [[1,5,3],[2,5,4]],[(179,[0,1,2,3,4,5],false,[0,0,0]),(143,[5,2,3,0,1,4],false,[2,2,2])]),
    (-3320282741606560630060823444592257312469947235940201643710246819887763155120239704223294423040,.splice 0 [1,2,3,4,5] [3,1] [[2,5,4]],[(187,[1,0,5,2,4,3],true,[7,1]),(268,[0,1,2,3,4,5],false,[0,0,0]),(85,[5,0,4,1,3,2],true,[6,1]),(162,[5,2,3,4,0,1],false,[3,1,2])]),
    (207517671350410039378801465287016082029371702246262602731890426242985197195014981513955901440,.short 0 1 [2,1,3,4,2,5] [[3,5,4]],[(187,[0,1,2,3,4,5],false,[0,0]),(99,[5,0,1,4,3,2],true,[4,1])]),
    (-5660046186534233358841788541603658022748697771787908610366733353104163712767538514439243300864,.splice 4 [5,0,1,2,3] [2,5] [[0,1,3]],[(186,[5,4,2,3,1,0],true,[7,0]),(267,[0,1,2,3,4,5],false,[2,1,0]),(80,[4,3,1,2,5,0],true,[6,0]),(152,[0,1,2,3,5,4],false,[1,0,0])]),
    (353752886658389584927611783850228626421793610736744288147920834569010232047971157152452706304,.short 0 1 [2,1,3,2,4,5] [[3,4,5]],[(186,[0,1,2,3,4,5],false,[0,0]),(98,[5,0,1,2,3,4],false,[0,0])]),
    (-1036757648689636474392845323664841567180280588596538802250361750854010929443899272124620079104,.delta 3 4 [[0,1,2,3],[0,1],[2,4]],[(136,[0,1,2,3,4,5],false,[0,0,0,0]),(63,[0,1,2,4,3,5],false,[0,0,0])]),
    (315568652723719147601791611257205372977603398414855105485742911279873063393103355741837721600,.delta 3 4 [[0,1,2,3],[0,2],[1,4]],[(141,[0,1,2,3,4,5],false,[0,0,0,0]),(69,[0,1,2,4,3,5],false,[0,0,0])]),
    (4246630519972907159025051299127866790276116478194302906784381368912758712797786341106222366720,.one 4 [[0,1,2,3,4],[0,1],[2,3]],[(146,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (-6062147827995668811392595476779625325428510619709018305508967424222542791573008545075064471552,.one 4 [[0,1,2,3,4],[0,2],[1,3]],[(157,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (-17570682965255843310801671798750262467571561319742734309389017524378306777503224497716382924800,.one 3 [[0,1,2,3,4],[0,1],[2,4]],[(147,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (-195303501005684103217742363836449208227067950462273810327928661769476110762017163021853392896,.delta 3 4 [[0,1,2],[0,3,4],[1,2]],[(120,[0,1,2,3,4,5],false,[0,0,0,0]),(24,[1,2,3,4,0,5],false,[0,1,0])]),
    (1011315471124150893957775087048743921446804099142608040702313814219225125154554974792940781568,.delta 2 4 [[0,1,2],[0,3,4],[1,3]],[(121,[0,1,2,3,4,5],false,[0,0,0,0]),(58,[1,2,4,3,0,5],false,[2,2,0])]),
    (244154988567724648532177970650988637858244456892561238285665759140133560211842987806867587072,.delta 2 3 [[0,1,2],[0,3,4],[1,4]],[(122,[0,1,2,3,4,5],false,[0,0,0,0]),(59,[0,1,4,2,3,5],false,[0,0,0])]),
    (-4403132146405329291225534190682825183278105677107854287101593696406974595491774337184293142528,.delta 1 4 [[0,1,2,3],[0,3,2,4]],[(144,[0,1,2,3,4,5],false,[0,0,0]),(71,[0,4,2,3,1,5],false,[0,0])]),
    (-4914162106452636044125796293881114179999557683325476726864568104132046705198701040047785312256,.delta 2 4 [[0,1,2,3],[0,1,3,4]],[(138,[0,1,2,3,4,5],false,[0,0,0]),(67,[0,1,4,3,2,5],false,[0,0])]),
    (-1508859701940502489680968462604108933451061265880643392902806214335954383251681690891487739904,.delta 3 4 [[0,1,2,3],[0,2,1,4]],[(142,[0,1,2,3,4,5],false,[0,0,0]),(67,[1,2,3,4,0,5],false,[3,3])]),
    (2544212481460636894919230875370930440720548074322288943605056687991307001579080586025587261440,.delta 3 4 [[0,1,2,3],[0,1,2,4]],[(137,[0,1,2,3,4,5],false,[0,0,0]),(65,[0,1,2,4,3,5],false,[0,0])]),
    (19657464651263032068786712270501893485168976955752430122928131971910928345548346871107188424704,.one 4 [[0,1,2,3,4],[0,3,2,1]],[(163,[0,1,2,3,4,5],false,[0,0,0])]),
    (7781799939408041551172030003011349246342544788609824650606929601052866705562149205948904767488,.one 4 [[0,1,2,3,4],[0,1,3,2]],[(153,[0,1,2,3,4,5],false,[0,0,0])]),
    (30923672401099128321918283352175491016860728841891689618407683047567909191568149780873986703360,.one 3 [[0,1,2,3,4],[0,1,4,2]],[(155,[0,1,2,3,4,5],false,[0,0,0])]),
    (27200801087507989921675189217353595430789598032255610992315525349936749600164260151630783053824,.one 4 [[0,1,2,3,4],[0,2,1,3]],[(159,[0,1,2,3,4,5],false,[0,0,0])]),
    (14698485340488991074500521193497344078095239085363446765373002078591703804021887703966715740160,.one 4 [[0,1,2,3,4],[0,1,2,3]],[(149,[0,1,2,3,4,5],false,[0,0,0])]),
    (-819192017491380154932978294247233936468164942385724274310138110308766177189343107688786886656,.splice 0 [1,2,3] [3,4] [[1,4,2]],[(99,[1,3,4,0,2,5],false,[3,1]),(145,[0,1,2,3,4,5],false,[0,0,0]),(34,[4,2,3,0,1,5],false,[2,1]),(59,[4,2,0,1,3,5],false,[1,0,2])]),
    (21605296859020386687405829462688767852038871739777589867767443347784308836405699532744548352,.short 0 1 [2,1,3,4] [[2,4,3]],[(99,[0,1,2,3,4,5],false,[0,0]),(54,[4,0,1,2,3,5],false,[0,0])]),
    (-232296023162127807363251993065973357614037933708507564779389107832969550731294869421885161472,.splice 2 [3,0,1] [4,3] [[0,1,4]],[(98,[4,3,1,0,2,5],true,[5,0]),(140,[0,1,2,3,4,5],false,[2,0,0]),(33,[1,2,4,0,3,5],false,[4,0]),(58,[0,1,4,2,3,5],false,[1,1,0])]),
    (126254755262867068753824561077050565881466008380292128600738729586332478843117123369949847552,.short 0 1 [2,1,3,4] [[2,3,4]],[(98,[0,1,2,3,4,5],false,[0,0]),(53,[4,0,1,2,3,5],false,[0,0])]),
    (-354992780265219530958733228114014709528070407885051896837019229709365413477092351362318991360,.splice 2 [0,3,1,4] [3,4,0,1] [],[(129,[0,1,2,3,4,5],false,[8]),(161,[1,3,0,2,4,5],false,[0,0]),(52,[0,1,4,2,3,5],false,[6]),(67,[1,3,4,2,0,5],false,[3,1])]),
    (354992780265219530958733228114014709528070407885051896837019229709365413477092351362318991360,.splice 2 [0,3,1,4,0,1] [3,4] [],[(129,[3,4,0,1,2,5],false,[7]),(127,[0,1,2,3,4,5],false,[5,0]),(61,[2,0,4,3,1,5],false,[2]),(51,[0,1,4,2,3,5],false,[4,0])]),
    (430496039879382420856234298137353315328103162688163363012433343662600746277137792291167535104,.splice 4 [0,2] [1,3] [[0,1,2,3]],[(133,[1,3,2,4,0,5],false,[0,0]),(143,[0,1,2,3,4,5],false,[1,1,0]),(67,[1,3,2,0,4,5],false,[3,3]),(69,[0,1,2,3,4,5],false,[0,0,0])]),
    (-114876523624335848754980751879826889076738403880641065455414919165345373144627527332215062528,.splice 1 [2,3,0] [3,4] [[0,2,4]],[(128,[4,0,3,1,2,5],false,[4,2]),(143,[0,1,2,3,4,5],false,[3,0,0]),(54,[1,4,3,0,2,5],false,[1,0]),(58,[0,4,1,2,3,5],false,[2,0,0])]),
    (161004372211425272777738421595990245425628011738121013111033588280807488706826080699533492224,.splice 0 [1,2,3] [2,4] [[1,3,4]],[(127,[0,3,1,4,2,5],false,[4,2]),(143,[0,1,2,3,4,5],false,[0,0,0]),(53,[4,3,0,1,2,5],false,[1,1]),(59,[4,0,1,2,3,5],false,[0,0,0])]),
    (-1845587699629565022134140186646552555672388369676862236914295364709403575784471965818264616960,.splice 1 [2,0,3,4] [2,3,4,0] [],[(135,[0,1,2,3,4,5],false,[9]),(154,[2,0,1,3,4,5],false,[0,0]),(55,[0,4,1,2,3,5],false,[7]),(67,[3,4,2,0,1,5],false,[2,1])]),
    (1798349404397295676807151814634871776956360238395932702707564596900838404568170083242976870400,.splice 2 [0,1,3,4,0,1] [3,4] [],[(135,[3,4,0,1,2,5],false,[7]),(124,[0,1,2,3,4,5],false,[5,0]),(73,[0,1,4,2,3,5],false,[0]),(47,[0,1,4,2,3,5],false,[4,0])]),
    (-106970181847291705056970239964420510482780270796388712257315904930604690893890102920625061888,.splice 4 [0,1] [2,3] [[0,1,2,3]],[(130,[1,2,3,4,0,5],false,[0,0]),(139,[0,1,2,3,4,5],false,[1,1,0]),(65,[0,1,2,3,4,5],false,[0,0]),(63,[0,1,2,3,4,5],false,[0,0,0])]),
    (-1149607486574719211116165290626752953590782745986657938638415011013703675953106874825451896832,.splice 0 [1,2,3] [1,4] [[2,3,4]],[(124,[0,1,3,4,2,5],false,[4,2]),(139,[0,1,2,3,4,5],false,[0,0,0]),(53,[4,0,2,3,1,5],false,[3,2]),(58,[4,2,0,1,3,5],false,[1,0,0])]),
    (4998745989190667663580182063136226353697535445695453383572137665505005523135223873786689421312,.double 0 [1,2,3,4] [[1,4,3,2]],[(90,[0,1,2,3,4,5],false,[0,0]),(71,[4,0,1,2,3,5],false,[0,0])]),
    (1380713751622253806167780135977085754002828044788229162023416449425051597229301686356342210560,.double 0 [1,2,3,4] [[1,4,2,3]],[(89,[0,1,2,3,4,5],false,[0,0]),(67,[4,3,0,1,2,5],false,[1,2])]),
    (4998146009528580620532140919229373696067709057046536108035742359957803852722376724649847488512,.double 0 [1,2,3,4] [[1,2,4,3]],[(87,[0,1,2,3,4,5],false,[0,0]),(67,[4,0,1,2,3,5],false,[0,0])]),
    (-7069169154208900155964853506974433668909499898461931309962692467732709870081873274153226010624,.double 0 [1,2,3,4] [[1,3,2,4]],[(88,[0,1,2,3,4,5],false,[0,0]),(67,[4,1,2,3,0,5],false,[3,3])]),
    (-3810571759281746738398146394340566616594036940317419149844903617955462445383494758060099174400,.double 0 [1,2,3,4] [[1,2,3,4]],[(86,[0,1,2,3,4,5],false,[0,0]),(65,[4,0,1,2,3,5],false,[0,0])]),
    (-35953966911557805379816092777033565877004019806912950281710451621632710317377401572058615808,.short 0 1 [2,3,4] [[1,4,3,2]],[(113,[0,1,2,3,4,5],false,[0,0]),(71,[4,0,1,2,3,5],false,[0,0])]),
    (83313553866778757427681562777643324527151489716632867038368392966229270279977057670685822976,.short 0 1 [2,3,4] [[1,3,4,2]],[(112,[0,1,2,3,4,5],false,[0,0]),(67,[4,2,3,0,1,5],false,[2,1])]),
    (34203013683020068712670879790646318090619704552528925328502945083314041908135136125255458816,.short 0 1 [2,3,4] [[1,2,4,3]],[(111,[0,1,2,3,4,5],false,[0,0]),(67,[4,0,1,2,3,5],false,[0,0])]),
    (45174426771576946601887466204350229764674869470348078653525319974179165869428200108988284928,.short 0 1 [2,3,4] [[1,2,3,4]],[(110,[0,1,2,3,4,5],false,[0,0]),(65,[4,0,1,2,3,5],false,[0,0])]),
    (-1056479847495264445729911104451281867666918128784343962071084491122506215179207516491564449792,.splice 1 [2,0,3,4,0] [4,3,2] [],[(107,[4,1,0,2,3,5],true,[8]),(134,[0,3,4,1,2,5],false,[2,2]),(37,[1,4,0,2,3,5],false,[7]),(54,[0,4,1,2,3,5],false,[4,2])]),
    (66029990468454027858119444028205116729182383049021497629442780695156638448700469780722778112,.short 0 1 [2,3,1,4,3,2,4] [],[(107,[0,1,2,3,4,5],false,[0]),(62,[4,0,1,2,3,5],false,[0])]),
    (-156108382996515778752646918147431931098884340821859534231491214482984141736826089784452317184,.splice 3 [4,0,1,2,0] [1,2,4] [],[(106,[4,3,2,1,0,5],true,[8]),(131,[0,1,2,3,4,5],false,[2,1]),(36,[1,2,3,4,0,5],false,[7]),(53,[0,2,3,4,1,5],false,[4,2])]),
    (9756773937282236172040432384214495693680271301366220889468200905186508858551630611528269824,.short 0 1 [2,3,1,4,2,3,4] [],[(106,[0,1,2,3,4,5],false,[0]),(61,[4,0,1,2,3,5],false,[0])]),
    (55209312709437672048869598123143524343858087658698969286569197212253322940755219780144332800,.splice 0 [1,2,3,4] [4,3,2,1] [],[(117,[1,4,3,2,0,5],false,[4]),(164,[0,1,2,3,4,5],false,[0,0]),(40,[4,3,2,1,0,5],false,[3]),(71,[4,0,1,2,3,5],false,[0,3])]),
    (-3450582044339854503054349882696470271491130478668685580410574825765832683797201236259020800,.short 0 1 [2,3,4,1,4,3,2] [],[(117,[0,1,2,3,4,5],false,[0]),(56,[4,1,3,2,0,5],false,[3])]),
    (-1704575290972576228912760435496146840969981573910028377445008485790134610243763966927045853184,.splice 2 [3,4,0,1] [0,1,4,3] [],[(116,[3,4,1,0,2,5],false,[9]),(156,[0,1,2,3,4,5],false,[3,1]),(38,[2,3,4,0,1,5],false,[7]),(67,[0,1,4,2,3,5],false,[2,0])]),
    (106535955685786014307047527218509177560623848369376773590313030361883413140235247932940365824,.short 0 1 [2,3,4,1,3,4,2] [],[(116,[0,1,2,3,4,5],false,[0]),(55,[4,1,0,2,3,5],false,[7])]),
    (-1879637335877878932760769853165079118606479001315545149846761713956972572167446563583752011776,.splice 1 [2,3,4,0] [4,3,0,2] [],[(115,[2,1,0,3,4,5],true,[8]),(160,[0,1,2,3,4,5],false,[4,3]),(37,[1,4,0,2,3,5],true,[7]),(67,[0,4,1,2,3,5],false,[3,2])]),
    (117294202447398791841695448065281375643710213893332647745734903106113293417595674717011460096,.short 0 1 [2,3,4,1,2,4,3] [],[(115,[0,1,2,3,4,5],false,[0]),(61,[4,1,2,3,0,5],false,[3])]),
    (-1612030106784548493658650733363865716668485120071124474042226701391845229919830532055905271808,.splice 3 [4,0,1,2] [0,1,2,4] [],[(114,[2,3,4,1,0,5],false,[9]),(151,[0,1,2,3,4,5],false,[2,1]),(36,[1,2,3,4,0,5],false,[7]),(65,[1,2,3,4,0,5],false,[0,3])]),
    (103704275126051114936602444085971655961532078209503375515559841825025650071008275914449563648,.short 0 1 [2,3,4,1,2,3,4] [],[(114,[0,1,2,3,4,5],false,[0]),(73,[4,0,1,2,3,5],false,[0])]),
    (-1421908746851298623835801444412925084990417832960267683269773305297098546535147089465415761920,.double 0 [1,2,3,4,1] [[2,4,3]],[(92,[0,1,2,3,4,5],false,[0,0]),(34,[4,0,1,2,3,5],false,[4,0])]),
    (-32294943545558761586101486123911609379113184554259417108566786518469793192019667249065410560,.short 0 1 [1,2,3,4] [[2,4,3]],[(95,[0,1,2,3,4,5],false,[0,0]),(34,[4,0,1,2,3,5],false,[0,0])]),
    (2110024162701408535079839695674432871286705666196754784494752897003223239563520272778748100608,.double 0 [1,2,3,1,4] [[2,4,3]],[(85,[0,1,2,3,4,5],false,[0,0]),(54,[4,0,2,3,1,5],false,[3,1])]),
    (21064640805984652046912765053303646937313476379584525393173455386987474225434548993366265856,.short 0 1 [2,3,4,2] [[1,4,3]],[(119,[0,1,2,3,4,5],false,[0,0]),(54,[4,1,0,2,3,5],false,[4,0])]),
    (192560390787311704615653410484487951825151064292682563206766437973620307856799896494445494272,.splice 3 [4,0,1,2,0,1] [2,4] [],[(100,[4,3,2,1,0,5],true,[8]),(125,[0,1,2,3,4,5],false,[2,1]),(36,[1,2,3,4,0,5],false,[7]),(60,[0,1,2,4,3,5],false,[1,0])]),
    (-11851893379238340082625670397744427719877217829403736080735198357153776898180258023929802752,.short 0 1 [2,1,3,4,2,3,4] [],[(100,[0,1,2,3,4,5],false,[0]),(55,[4,0,1,2,3,5],false,[0])]),
    (-1031467138220263790145270719399444410131232036032534684742209834620219885859069000456471183360,.double 0 [1,2,3,4,1] [[2,3,4]],[(91,[0,1,2,3,4,5],false,[0,0]),(33,[4,0,1,2,3,5],false,[4,0])]),
    (-13356597787126063677034312374092172471245264862513333769553234201994874121807802156138172416,.short 0 1 [1,2,3,4] [[2,3,4]],[(94,[0,1,2,3,4,5],false,[0,0]),(33,[4,0,1,2,3,5],false,[0,0])]),
    (6621796528453572916537215498165558472256583758446829058988649914341286959442457343617787101184,.double 0 [1,2,1,3,4] [[2,4,3]],[(81,[0,1,2,3,4,5],false,[0,0]),(54,[4,0,1,2,3,5],false,[0,0])]),
    (35315514544496045098835215212477839926478371592639339696239187922948645089296732408198766592,.short 0 1 [2,3,2,4] [[1,4,3]],[(109,[0,1,2,3,4,5],false,[0,0]),(54,[4,3,0,1,2,5],false,[1,2])]),
    (-3262270957196794482492884975134450648901377126046639834754625782473832153104130372017858150400,.double 0 [1,2,3,1,4] [[2,3,4]],[(84,[0,1,2,3,4,5],false,[0,0]),(53,[4,0,2,3,1,5],false,[3,2])]),
    (2548877162052911465497228885550827589895261327223794036666446010332613805952360606592584318976,.double 0 [1,2,1,3,4] [[2,3,4]],[(80,[0,1,2,3,4,5],false,[0,0]),(53,[4,0,1,2,3,5],false,[0,0])]),
    (-19628428334194156385230369979592345634594272452923063485187251457779746607256628693590241280,.short 0 1 [2,3,4,2] [[1,3,4]],[(118,[0,1,2,3,4,5],false,[0,0]),(53,[4,1,0,2,3,5],false,[4,0])]),
    (-6819197846384315336166436826746837794411967578653403854292999407479283177727663731379757056,.short 0 1 [2,3,2,4] [[1,3,4]],[(108,[0,1,2,3,4,5],false,[0,0]),(53,[4,3,0,1,2,5],false,[1,1])]),
    (2807958687209309580717326722461206450002168603248346208019553363717694411041549494348982910976,.delta 3 4 [[0,0,1,2],[1,3,4,2]],[(78,[0,1,2,3,4,5],false,[0,0,0]),(30,[0,1,2,4,3,5],false,[0,0])]),
    (1421084300595430705715377921759308119686751688332602720239837753989942912720957630184720433152,.delta 3 4 [[0,1,0,2],[1,2,3,4]],[(96,[0,1,2,3,4,5],false,[0,0,0]),(29,[3,1,2,4,0,5],false,[1,2])]),
    (-5551711596514658863148781800634704756867123817321269152849162401296623053598731556264280064,.delta 3 4 [[0,0,1,2],[1,3,2,4]],[(75,[0,1,2,3,4,5],false,[0,0,0]),(29,[0,1,2,4,3,5],false,[0,0])]),
    (-1223224281688721361929607842481374088370242210252729304268188718859410353615024676875872436224,.delta 3 4 [[0,1,0,2],[1,3,2,4]],[(97,[0,1,2,3,4,5],false,[0,0,0]),(50,[0,1,2,4,3,5],false,[0,0])]),
    (480837834053185002961554883766034133222107974703567696389022342435513093973578569038801797120,.delta 3 4 [[0,0,1,2],[1,2,3,4]],[(74,[0,1,2,3,4,5],false,[0,0,0]),(27,[0,1,2,4,3,5],false,[0,0])]),
    (907457342675716599281789231290213932475156026950697547000561254878906226471884437924033855488,.delta 3 4 [[0,1,2,3,4],[0,2,1]],[(158,[0,1,2,3,4,5],false,[0,0,0]),(34,[1,2,3,4,0,5],false,[3,0])]),
    (705706073878503917634366091119119675138365929701097306455868311126899621608678754309906366464,.delta 3 4 [[0,1,2,3,4],[0,1,2]],[(148,[0,1,2,3,4,5],false,[0,0,0]),(33,[1,2,3,4,0,5],false,[3,0])]),
    (3064635172572548045239822295147566599935782085308843517667226245538034080935521050643757662208,.delta 2 4 [[0,1,2,3,4],[0,3,1]],[(162,[0,1,2,3,4,5],false,[0,0,0]),(54,[2,3,4,1,0,5],false,[2,1])]),
    (2523503655973853024429778303760915103792310168680867860330020050901766661434628184843127750656,.delta 2 4 [[0,1,2,3,4],[0,1,3]],[(152,[0,1,2,3,4,5],false,[0,0,0]),(53,[2,3,4,1,0,5],false,[2,2])]),
    (517395181002998134636672142582451228335263990693083989849601747908727916408845904640410386432,.delta 3 4 [[0,0,1,2,1],[2,3,4]],[(79,[0,1,2,3,4,5],false,[0,0,0]),(31,[0,1,2,4,3,5],false,[0,0])]),
    (525127686559140558929333605521707841490519220298948389776269333807982258424062707194780712960,.delta 3 4 [[0,1,0,1,2],[2,3,4]],[(93,[0,1,2,3,4,5],false,[0,0,0]),(46,[0,1,2,4,3,5],false,[0,0])]),
    (-1745377571407581327855775347758080169933651768942626208118393495323807024707573593937311301632,.delta 3 4 [[0,0,1,2,3],[1,2,4]],[(82,[0,1,2,3,4,5],false,[0,0,0]),(33,[0,1,2,4,3,5],false,[0,0])]),
    (-154068135734727620757065131974931061820936340888918491158741883173435316511104685051158331392,.delta 1 4 [[0,1,0,2,3],[2,3,4]],[(104,[0,1,2,3,4,5],false,[0,0,0]),(53,[0,4,2,3,1,5],false,[0,2])]),
    (-2131710573007345095678307101682048692119847133768772764852168156464728320035553081700102701056,.delta 3 4 [[0,1,0,2,3],[1,2,4]],[(101,[0,1,2,3,4,5],false,[0,0,0]),(53,[0,1,2,4,3,5],false,[0,0])]),
    (-61830683462262561518458943493930299666536083415585752042886832746348100911432773355694063616,.delta 3 4 [[0,0,1,2,3],[1,4,2]],[(83,[0,1,2,3,4,5],false,[0,0,0]),(34,[0,1,2,4,3,5],false,[0,0])]),
    (-1703944537242333019976400212695973357361527042393312686941307278839458606131186511096049958912,.delta 1 4 [[0,1,0,2,3],[2,4,3]],[(105,[0,1,2,3,4,5],false,[0,0,0]),(54,[0,4,2,3,1,5],false,[0,1])]),
    (-2949566872455284010515444068816795100092362228951234820892785301154787850960915585767434878976,.delta 2 4 [[0,1,0,2,3],[1,3,4]],[(103,[0,1,2,3,4,5],false,[0,0,0]),(54,[0,1,4,3,2,5],false,[0,0])]),
    (-212572328545212053971447674052563504222126590764182903930288455138543270473358471588794859520,.delta 3 4 [[0,1,2,0,3,1,2,4]],[(126,[0,1,2,3,4,5],false,[0,0]),(61,[0,1,2,4,3,5],false,[0])]),
    (-13185435237742184821392078542596987382020105600002536617514689166219448686620956502058926080,.delta 2 4 [[0,1,2,0,3,4],[1,3]],[(132,[0,1,2,3,4,5],false,[0,0,0]),(60,[1,3,4,2,0,5],false,[2,1])]),
    (183131044968641455852667757536069269194723688888924119687704016197492342869735506973040640,.short 4 3 [1,2] [[0,1,0,2,3]],[(102,[0,1,2,3,4,5],false,[3,0]),(53,[0,1,2,3,4,5],false,[1,0])]),
    (-13185435237742184821392078542596987382020105600002536617514689166219448686620956502058926080,.delta 3 4 [[0,1,2,0,1,3,2,4]],[(123,[0,1,2,3,4,5],false,[0,0]),(55,[2,3,1,4,0,5],false,[5])]),
    (-12784924823198327499412665808365217895903207114566248440154355202709164896803518221033363537920,.double 0 [1,2] [[1,3,4],[2,4,3]],[(77,[0,1,2,3,4,5],false,[0,0,0]),(59,[4,1,3,2,0,5],false,[0,2,1])]),
    (-2883154719624131334773203211624074415601798360056434122115395744177510708593313301411842883584,.double 0 [1,2] [[1,3,4],[2,3,4]],[(76,[0,1,2,3,4,5],false,[0,0,0]),(58,[4,2,3,0,1,5],false,[0,1,1])]),
    (-22358855443917387090190200422822133729716165478708565531941487574918670272659379990732734464,.loop [[0,1],[0,1],[2,3],[2,3]],[(42,[0,1,2,3,4,5],false,[0,0,0,0,0]),(41,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (6277326906167364568105996166946386399723662680472459495243438770954022730542950851653140480,.loop [[0,1],[0,2],[1,3],[2,3]],[(44,[0,1,2,3,4,5],false,[0,0,0,0,0]),(43,[0,1,2,3,4,5],false,[0,0,0,0])]),
    (189446722237124011806480779833236685262673054629499634188244229752704442131138541094877265920,.loop [[0,1,2,3],[0,1],[2,3]],[(64,[0,1,2,3,4,5],false,[0,0,0,0]),(63,[0,1,2,3,4,5],false,[0,0,0])]),
    (-23009488789767988472522286715505887803173552435128309183651232726743508961641770917122015232,.loop [[0,1,2,3],[0,2],[1,3]],[(70,[0,1,2,3,4,5],false,[0,0,0,0]),(69,[0,1,2,3,4,5],false,[0,0,0])]),
    (-179194711255574103505401888601073448834411391741147306717717743122835717088797455564028444672,.loop [[0,1,2,3],[0,3,2,1]],[(72,[0,1,2,3,4,5],false,[0,0,0]),(71,[0,1,2,3,4,5],false,[0,0])]),
    (-196649859689471868171677453728755076361397659096900953576263824785254996119587735358882709504,.loop [[0,1,2,3],[0,1,3,2]],[(68,[0,1,2,3,4,5],false,[0,0,0]),(67,[0,1,2,3,4,5],false,[0,0])]),
    (-55039309261236623531830482597048120996657722588847990067491324494127698873801036948554186752,.loop [[0,1,2,3],[0,1,2,3]],[(66,[0,1,2,3,4,5],false,[0,0,0]),(65,[0,1,2,3,4,5],false,[0,0])]),
    (-104485535758140382850920669777016539595087629519398115297379859869254913226684867627325759488,.delta 2 3 [[0,1,2,3],[0,1]],[(63,[0,1,2,3,4,5],false,[0,0,0]),(12,[1,2,3,0,4,5],false,[2,0])]),
    (60306105024238446440846281614411174280652895999591640884999158872106108180690841659559346176,.delta 1 3 [[0,1,2,3],[0,2]],[(69,[0,1,2,3,4,5],false,[0,0,0]),(19,[2,3,1,0,4,5],false,[1,1])]),
    (9675158045472083179536224315087343950493332708241069756358037961585248097407353255073218560,.delta 2 3 [[0,1],[0,1],[2,3]],[(41,[2,3,0,1,4,5],false,[0,0,0,0]),(8,[1,2,3,0,4,5],false,[0,0,0])]),
    (-6838813577670685363599190907367053730740866543973523740725148825310212461541479435639848960,.delta 2 3 [[0,1],[0,2],[1,3]],[(43,[2,3,0,1,4,5],false,[0,0,1,1]),(16,[0,1,3,2,4,5],false,[0,0,0])]),
    (19163808522847589135425985676473915070908730958849797358304889256156066514140278949528233984,.splice 0 [1,2,3] [3,2,1] [],[(56,[1,3,2,0,4,5],false,[3]),(71,[0,1,2,3,4,5],false,[0,0]),(15,[3,2,1,0,4,5],false,[2]),(22,[3,0,1,2,4,5],false,[0,2])]),
    (1959153433781255199777739962086801076971128577520015808814059674049976263264433515071150720,.short 0 1 [2,3,1,3,2] [],[(56,[0,1,2,3,4,5],false,[0]),(20,[3,1,2,0,4,5],false,[2])]),
    (-282711450229684603015018910975148974368847819983926377302563016860646122369760819327743750144,.splice 2 [3,0,1] [0,1,3] [],[(55,[2,3,1,0,4,5],false,[7]),(67,[0,1,2,3,4,5],false,[2,1]),(14,[1,2,3,0,4,5],false,[5]),(21,[1,2,3,0,4,5],false,[0,2])]),
    (14145902280529741575719850086849027534346163390432005344764393594074865784092263748340965632,.short 0 1 [2,3,1,2,3] [],[(55,[0,1,2,3,4,5],false,[0]),(23,[3,0,1,2,4,5],false,[0])]),
    (-77251155957603382496180833721961331759255780238116832743575503195243036533694736260713248768,.splice 0 [1,2,3] [1,2,3] [],[(73,[0,1,2,3,4,5],false,[0]),(65,[0,1,2,3,4,5],false,[0,0]),(23,[3,0,1,2,4,5],false,[0]),(21,[3,0,1,2,4,5],false,[0,0])]),
    (-228769086824952407154703555351271525585457286927218727468514023888140770530512384090840889344,.double 0 [1,2,3,3,2,1] [],[(40,[0,1,2,3,4,5],false,[0]),(15,[3,2,1,0,4,5],false,[2])]),
    (-518466968340231145990257831968861850084474878616191252672887537073697344539638333674448936960,.double 0 [1,2,3,2,3,1] [],[(38,[0,1,2,3,4,5],false,[0]),(14,[3,0,1,2,4,5],false,[5])]),
    (-44379863331290621833448295147695023441685160189087739399369812903603887762384370816920813568,.double 0 [1,2,3,3,1,2] [],[(39,[0,1,2,3,4,5],false,[0]),(14,[3,1,2,0,4,5],false,[2])]),
    (72751203539356318350750796200714760412624893659338981458319457979603275508961125329387356160,.double 0 [1,2,3,1,3,2] [],[(37,[0,1,2,3,4,5],false,[0]),(20,[3,1,2,0,4,5],false,[2])]),
    (183628953843190492950168859281517546918711332607698228600333072862318215660479044470969716736,.double 0 [1,2,3,1,2,3] [],[(36,[0,1,2,3,4,5],false,[0]),(23,[3,0,1,2,4,5],false,[0])]),
    (-1393801619313173429629121628608252184313718361779636778997883249674623336979214314972151424,.short 0 1 [1,2,3,2,3] [],[(48,[0,1,2,3,4,5],false,[0]),(14,[3,0,1,2,4,5],false,[0])]),
    (-1153633319458188733689413522664920748609290703599252231697466947170960641237635868833119232,.short 0 1 [2,1,3,2,3] [],[(52,[0,1,2,3,4,5],false,[0]),(20,[3,0,1,2,4,5],false,[0])]),
    (-76250140468251001877721284419242354264286726942129238869435151516154931747236443171314956288,.splice 0 [1,2] [3,2,1,3] [],[(62,[0,1,2,3,4,5],false,[0]),(54,[1,3,2,0,4,5],false,[0,4]),(20,[3,2,0,1,4,5],false,[1]),(12,[3,2,1,0,4,5],false,[1,3])]),
    (6158344507719030913558559448380899281444140400958436238530627710877827555436557727748584064,.short 0 1 [2,3] [[1,3,2]],[(54,[0,1,2,3,4,5],false,[0,0]),(22,[3,0,1,2,4,5],false,[0,0])]),
    (-137464556752307838085526899873695599628646964347111603529045639208948277640087888952445845504,.splice 0 [1,2] [3,1,2,3] [],[(61,[0,1,2,3,4,5],false,[0]),(53,[1,2,3,0,4,5],false,[0,4]),(23,[3,0,1,2,4,5],false,[0]),(12,[3,1,2,0,4,5],false,[0,3])]),
    (2324316991117922361737768533564534312874393835951486995859685235819103837138262197936598272,.short 0 1 [2,3] [[1,2,3]],[(53,[0,1,2,3,4,5],false,[0,0]),(21,[3,0,1,2,4,5],false,[0,0])]),
    (244281120195433417309095637759513066306111467691781182455572260012728674714414952109285048320,.delta 2 3 [[0,0,1,2,3,1]],[(35,[0,1,2,3,4,5],false,[0,0]),(15,[0,1,3,2,4,5],false,[0])]),
    (238912797360489230909094518358463267239614662940349371237827503417051582556298917849087537152,.delta 2 3 [[0,1,0,1,2,3]],[(47,[0,1,2,3,4,5],false,[0,0]),(14,[1,2,3,0,4,5],false,[4])]),
    (-26654157833502919632335514375140790547269266055350152563923304650650961123922190282834452480,.delta 2 3 [[0,0,1,2,1,3]],[(32,[0,1,2,3,4,5],false,[0,0]),(14,[0,1,3,2,4,5],false,[0])]),
    (7243069412485567163093201035390541156643953019027314521423549653196732212324782705364590592,.delta 2 3 [[0,1,0,2,1,3]],[(51,[0,1,2,3,4,5],false,[0,0]),(20,[0,1,3,2,4,5],false,[0])]),
    (-103413162306881231286862073888721996863835192103977309036726260229108212361319150314982821888,.delta 1 3 [[0,1,0,2,3,2]],[(57,[0,1,2,3,4,5],false,[0,0]),(20,[0,3,2,1,4,5],false,[0])]),
    (-71838924083879268876779747927684107677630299309434072989223469367135388923467336506279391232,.delta 2 3 [[0,1,2,0,1,3]],[(60,[0,1,2,3,4,5],false,[0,0]),(23,[0,1,3,2,4,5],false,[0])]),
    (-88201561816611319788108105017928654382556957762337506501781658863041856855892985667998355456,.delta 2 3 [[0,0,1,1,2,3]],[(26,[0,1,2,3,4,5],false,[0,0]),(11,[0,1,3,2,4,5],false,[0])]),
    (-24604658203365533740930181424800731104048696356799691718192066028881516436989142174836041728,.delta 2 3 [[0,0,1,1],[2,3]],[(25,[0,1,2,3,4,5],false,[0,0,0]),(10,[0,1,3,2,4,5],false,[0,0])]),
    (-18620382756377840043035771258425746799770784479905055129703396452244862052448975737578268672,.delta 2 3 [[0,1,0,1],[2,3]],[(45,[0,1,2,3,4,5],false,[0,0,0]),(17,[0,1,3,2,4,5],false,[0,0])]),
    (19346514582924300431167370775101037927436413746273406208412924262668334670316394522954866688,.delta 2 3 [[0,0,1,2],[1,3]],[(28,[0,1,2,3,4,5],false,[0,0,0]),(12,[0,1,3,2,4,5],false,[0,0])]),
    (30569939859510928030289478507420810867245060929654460604367533867155551787336346483730587648,.delta 2 3 [[0,1,0,2],[1,3]],[(49,[0,1,2,3,4,5],false,[0,0,0]),(19,[0,1,3,2,4,5],false,[0,0])]),
    (-12206468812855256451108897739778075514191746903892113145495541360592256922626072688865837056,.delta 2 3 [[0,0,1],[1,2,3]],[(24,[0,1,2,3,4,5],false,[0,0,0]),(9,[0,1,3,2,4,5],false,[0,0])]),
    (-210538705116322706753114135009242730902284584030602040642893810498144011454236724887403388928,.delta 2 3 [[0,1,2],[0,1,3]],[(58,[0,1,2,3,4,5],false,[0,0,0]),(21,[0,1,3,2,4,5],false,[0,0])]),
    (-824934842494409858314732981897842059317968724270080653941737122849811876567137016263484334080,.delta 1 3 [[0,1,2],[0,2,3]],[(59,[0,1,2,3,4,5],false,[0,0,0]),(22,[0,3,2,1,4,5],false,[0,0])]),
    (51630341677758238477029221509396842072546937903455899432187881445125227573632854170225016832,.double 0 [1,2,3] [[1,3,2]],[(34,[0,1,2,3,4,5],false,[0,0]),(22,[3,0,1,2,4,5],false,[0,0])]),
    (-194433147854051180227001309519402075518852622085228057511142876417297986108502723595252953088,.double 0 [1,2,3] [[1,2,3]],[(33,[0,1,2,3,4,5],false,[0,0]),(21,[3,0,1,2,4,5],false,[0,0])]),
    (350994835901163697589665840307650806250271075406043276002444170464711801380193686793622863872,.double 3 [2,1] [[0,0,1,2]],[(30,[3,2,1,0,4,5],false,[0,3]),(12,[0,1,2,3,4,5],false,[1,0])]),
    (1228760927950447957337004461769681783793302573363959592957455374642922126447360155059423744,.short 3 2 [1] [[0,0,1,2]],[(29,[0,1,2,3,4,5],false,[3,0]),(12,[0,1,2,3,4,5],false,[1,0])]),
    (-1061826633410348404452784585487303896154724140844383076621691596232127043068597809788083712,.short 3 2 [1] [[0,1,0,2]],[(50,[3,2,1,0,4,5],false,[0,3]),(19,[0,1,2,3,4,5],false,[1,0])]),
    (60104729256648125370194360470754266652763496837945962048627792804439136746697321129850224640,.double 3 [1,2] [[0,0,1,2]],[(27,[3,1,2,0,4,5],false,[0,2]),(12,[0,1,2,3,4,5],false,[0,0])]),
    (64674397625374766829584017822806403541907998836635498731200218488590989551105738080051298304,.double 3 [2] [[0,0,1,2,1]],[(31,[0,1,2,3,4,5],false,[2,0]),(13,[0,1,2,3,4,5],false,[0,0])]),
    (65640960819892569866166700690213480186314902537368548722033666725997782303007838399347589120,.double 3 [2] [[0,1,0,1,2]],[(46,[0,1,2,3,4,5],false,[2,0]),(18,[0,1,2,3,4,5],false,[0,0])]),
    (2714702174800738435374154226528089840626545067077621834875420997341094443884127125750854016,.delta 1 2 [[0,0,1,2]],[(12,[0,1,2,3,4,5],false,[0,0]),(5,[0,2,1,3,4,5],false,[0])]),
    (9396146022170555320030731056820062708285156801033222111261338883016298398741791593213913856,.delta 1 2 [[0,1,0,2]],[(19,[0,1,2,3,4,5],false,[0,0]),(7,[0,2,1,3,4,5],false,[0])]),
    (604697377842005198721014019692958996905833294265066859772377372599078006087959578442076160,.delta 1 2 [[0,0],[1,2]],[(8,[0,1,2,3,4,5],false,[0,0,0]),(3,[0,2,1,3,4,5],false,[0,0])]),
    (-427425848604417835224949431710440858171304158998345233795321801581888278846342464727490560,.delta 1 2 [[0,1],[0,2]],[(16,[2,0,1,3,4,5],false,[0,1,1]),(6,[0,2,1,3,4,5],false,[0,0])]),
    (4334480236666074911227258510589431973945363965426531543170390672592996337255355870996549120,.double 0 [1,2,2,1] [],[(15,[0,1,2,3,4,5],false,[0]),(5,[2,1,0,3,4,5],false,[1])]),
    (-15263999787862080025854959775295856415769234970297880368179993110523457299775154387467385984,.splice 0 [1,2] [2,1] [],[(20,[1,2,0,3,4,5],false,[2]),(22,[0,1,2,3,4,5],false,[0,0]),(5,[2,1,0,3,4,5],false,[1]),(6,[2,0,1,3,4,5],false,[0,1])]),
    (828324503906846954956485644220327529503705663675472547104177002725695238162361772792340448,.short 0 1 [2,1,2] [],[(20,[0,1,2,3,4,5],false,[0]),(7,[2,0,1,3,4,5],false,[0])]),
    (-69405843961585293437841902863290156110136779205568311384629338261220978296071349326802492032,.double 0 [1,2,1,2] [],[(14,[0,1,2,3,4,5],false,[0]),(7,[2,0,1,3,4,5],false,[0])]),
    (-12431891814725910065953197598685681028752873071543841388448855280238902379804690099382817280,.splice 0 [1,2] [1,2] [],[(23,[0,1,2,3,4,5],false,[0]),(21,[0,1,2,3,4,5],false,[0,0]),(7,[2,0,1,3,4,5],false,[0]),(6,[2,0,1,3,4,5],false,[0,0])]),
    (-11025195227076414973513513127241081797819619720292188312722707357880232106986623208499794432,.double 0 [1,1,2,2] [],[(11,[0,1,2,3,4,5],false,[0]),(5,[2,0,1,3,4,5],false,[0])]),
    (-24604658203365533740930181424800731104048696356799691718192066028881516436989142174836041728,.diag 2 [[0,0,1,1]],[(10,[0,1,2,3,4,5],false,[0,0]),(5,[0,1,2,3,4,5],false,[0])]),
    (-18620382756377840043035771258425746799770784479905055129703396452244862052448975737578268672,.diag 2 [[0,1,0,1]],[(17,[0,1,2,3,4,5],false,[0,0]),(7,[0,1,2,3,4,5],false,[0])]),
    (-1525808601606907056388612217472259439273968362986514143186942670074032115328259086108229632,.double 2 [1] [[0,0,1]],[(9,[2,1,0,3,4,5],false,[0,2]),(4,[0,1,2,3,4,5],false,[0,0])]),
    (64674397625374766829584017822806403541907998836635498731200218488590989551105738080051298304,.one 2 [[0,0,1,2,1]],[(13,[0,1,2,3,4,5],false,[0,0])]),
    (65640960819892569866166700690213480186314902537368548722033666725997782303007838399347589120,.one 2 [[0,1,0,1,2]],[(18,[0,1,2,3,4,5],false,[0,0])]),
    (-5480583850854651924212155198777518437883205251860700877631119353418889382826429596756977376,.double 0 [1,1] [],[(5,[0,1,2,3,4,5],false,[0]),(2,[1,0,2,3,4,5],false,[0])]),
    (-119312625633074581340593174253402658752242011390460458706036600054971682002322467749063133,.short 0 1 [1] [],[(7,[0,1,2,3,4,5],false,[0]),(2,[1,0,2,3,4,5],false,[0])]),
    (604697377842005198721014019692958996905833294265066859772377372599078006087959578442076160,.diag 1 [[0,0]],[(3,[1,0,2,3,4,5],false,[0,0]),(2,[0,1,2,3,4,5],false,[0])]),
    (-1757707340699525495439569175355748643918338262552504186901510637021515497401636684473605864,.delta 0 1 [[0,1]],[(6,[0,1,2,3,4,5],false,[0,0]),(2,[1,0,2,3,4,5],false,[0])]),
    (-1525808601606907056388612217472259439273968362986514143186942670074032115328259086108229632,.one 1 [[0,0,1]],[(4,[0,1,2,3,4,5],false,[0,0])]),
    (47913221740004334142507403750240805229842417717647482777796985237087317989951491159028368,.diag 0 [],[(2,[0,1,2,3,4,5],false,[0]),(0,[0,1,2,3,4,5],false,[])])]


end
end Proof8
open scoped Matrix ComplexConjugate
open Matrix Finset
namespace Proof8
open FlatMoment UpperGram
open QUniform
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def ids : List Tag := [
    (42,[1,0,3,2,4,5],false,[0,0,1,1,0]),(42,[1,0,3,2,4,5],false,[0,0,1,0,0]),(44,[1,0,3,2,4,5],false,[0,0,0,0,0]),(44,[1,0,3,2,4,5],false,[0,0,0,1,0]),
    (44,[1,0,2,3,4,5],false,[0,1,0,0,0]),(44,[1,0,2,3,4,5],false,[0,1,0,1,0]),(42,[1,0,3,2,4,5],false,[0,0,0,1,0]),(42,[1,0,3,2,4,5],false,[0,0,0,0,0]),
    (44,[1,0,2,3,4,5],false,[0,1,0,0,0]),(44,[1,0,2,3,4,5],false,[0,1,0,1,0]),(44,[1,0,3,2,4,5],false,[0,0,0,0,0]),(44,[1,0,3,2,4,5],false,[0,0,0,1,0]),
    (44,[1,0,3,2,4,5],false,[0,0,1,0,0]),(44,[1,0,3,2,4,5],false,[0,0,1,1,0]),(44,[1,0,2,3,4,5],false,[0,1,1,0,0]),(44,[1,0,2,3,4,5],false,[0,1,1,1,0]),
    (42,[1,0,3,2,4,5],false,[0,0,1,1,0]),(42,[1,0,3,2,4,5],false,[0,0,1,0,0]),(44,[1,0,2,3,4,5],false,[0,1,1,0,0]),(44,[1,0,2,3,4,5],false,[0,1,1,1,0]),
    (44,[1,0,3,2,4,5],false,[0,0,1,0,0]),(44,[1,0,3,2,4,5],false,[0,0,1,1,0]),(42,[1,0,3,2,4,5],false,[0,0,0,1,0]),(42,[1,0,3,2,4,5],false,[0,0,0,0,0]),
    (64,[0,1,2,3,4,5],false,[1,1,0,0]),(64,[0,1,3,2,4,5],false,[1,0,0,0]),(70,[0,2,1,3,4,5],false,[1,1,0,0]),(64,[3,2,0,1,4,5],false,[0,1,1,0]),
    (70,[0,2,3,1,4,5],false,[1,0,0,0]),(64,[3,2,1,0,4,5],false,[0,0,1,0]),(64,[1,0,2,3,4,5],false,[0,1,0,0]),(64,[1,0,3,2,4,5],false,[0,0,0,0]),
    (70,[2,0,1,3,4,5],false,[0,1,0,0]),(64,[2,3,0,1,4,5],false,[1,1,1,0]),(70,[2,0,3,1,4,5],false,[0,0,0,0]),(64,[2,3,1,0,4,5],false,[1,0,1,0]),
    (64,[0,1,3,2,4,5],false,[1,0,1,0]),(70,[1,3,0,2,4,5],false,[1,1,0,0]),(64,[1,0,3,2,4,5],false,[0,0,1,0]),(70,[3,1,0,2,4,5],false,[0,1,0,0]),
    (64,[2,3,0,1,4,5],false,[1,1,0,0]),(64,[3,2,0,1,4,5],false,[0,1,0,0]),(64,[0,1,2,3,4,5],false,[1,1,1,0]),(70,[1,3,2,0,4,5],false,[1,0,0,0]),
    (64,[1,0,2,3,4,5],false,[0,1,1,0]),(70,[3,1,2,0,4,5],false,[0,0,0,0]),(64,[2,3,1,0,4,5],false,[1,0,0,0]),(64,[3,2,1,0,4,5],false,[0,0,0,0]),
    (63,[0,1,2,3,4,5],false,[1,1,0]),(63,[0,1,3,2,4,5],false,[1,0,0]),(69,[0,2,1,3,4,5],false,[1,1,0]),(63,[3,2,0,1,4,5],false,[0,1,1]),
    (69,[0,2,3,1,4,5],false,[1,0,0]),(63,[3,2,1,0,4,5],false,[0,0,1]),(63,[1,0,2,3,4,5],false,[0,1,0]),(63,[1,0,3,2,4,5],false,[0,0,0]),
    (69,[2,0,1,3,4,5],false,[0,1,0]),(63,[2,3,0,1,4,5],false,[1,1,1]),(69,[2,0,3,1,4,5],false,[0,0,0]),(63,[2,3,1,0,4,5],false,[1,0,1]),
    (63,[0,1,3,2,4,5],false,[1,0,1]),(69,[1,3,0,2,4,5],false,[1,1,0]),(63,[1,0,3,2,4,5],false,[0,0,1]),(69,[3,1,0,2,4,5],false,[0,1,0]),
    (63,[2,3,0,1,4,5],false,[1,1,0]),(63,[3,2,0,1,4,5],false,[0,1,0]),(63,[0,1,2,3,4,5],false,[1,1,1]),(69,[1,3,2,0,4,5],false,[1,0,0]),
    (63,[1,0,2,3,4,5],false,[0,1,1]),(69,[3,1,2,0,4,5],false,[0,0,0]),(63,[2,3,1,0,4,5],false,[1,0,0]),(63,[3,2,1,0,4,5],false,[0,0,0]),
    (136,[4,3,0,1,5,2],false,[0,1,1,1]),(136,[4,3,1,0,5,2],false,[0,0,1,1]),(141,[4,1,0,2,5,3],false,[0,1,0,1]),(136,[4,2,0,1,5,3],false,[0,1,0,1]),
    (141,[4,1,2,0,5,3],false,[0,0,0,1]),(136,[4,2,1,0,5,3],false,[0,0,0,1]),(136,[3,4,0,1,5,2],false,[1,1,1,1]),(136,[3,4,1,0,5,2],false,[1,0,1,1]),
    (141,[1,4,0,2,5,3],false,[1,1,0,1]),(136,[2,4,0,1,5,3],false,[1,1,0,1]),(141,[1,4,2,0,5,3],false,[1,0,0,1]),(136,[2,4,1,0,5,3],false,[1,0,0,1]),
    (136,[0,1,4,2,5,3],false,[1,0,0,1]),(141,[0,2,4,1,5,3],false,[1,0,0,1]),(136,[1,0,4,2,5,3],false,[0,0,0,1]),(141,[2,0,4,1,5,3],false,[0,0,0,1]),
    (136,[0,1,4,3,5,2],false,[1,0,1,1]),(136,[1,0,4,3,5,2],false,[0,0,1,1]),(136,[0,1,2,4,5,3],false,[1,1,0,1]),(141,[0,2,1,4,5,3],false,[1,1,0,1]),
    (136,[1,0,2,4,5,3],false,[0,1,0,1]),(141,[2,0,1,4,5,3],false,[0,1,0,1]),(136,[0,1,3,4,5,2],false,[1,1,1,1]),(136,[1,0,3,4,5,2],false,[0,1,1,1]),
    (146,[0,1,2,3,5,4],false,[1,1,0,0]),(146,[0,1,3,2,5,4],false,[1,0,0,0]),(157,[0,2,1,3,5,4],false,[1,1,0,0]),(147,[4,2,0,1,5,3],false,[0,1,1,0]),
    (157,[0,2,3,1,5,4],false,[1,0,0,0]),(147,[4,2,1,0,5,3],false,[0,0,1,0]),(146,[1,0,2,3,5,4],false,[0,1,0,0]),(146,[1,0,3,2,5,4],false,[0,0,0,0]),
    (157,[2,0,1,3,5,4],false,[0,1,0,0]),(147,[2,4,0,1,5,3],false,[1,1,1,0]),(157,[2,0,3,1,5,4],false,[0,0,0,0]),(147,[2,4,1,0,5,3],false,[1,0,1,0]),
    (147,[0,1,4,2,5,3],false,[1,0,1,0]),(157,[1,3,0,2,5,4],false,[1,1,0,0]),(147,[1,0,4,2,5,3],false,[0,0,1,0]),(157,[3,1,0,2,5,4],false,[0,1,0,0]),
    (146,[2,3,0,1,5,4],false,[1,1,0,0]),(146,[3,2,0,1,5,4],false,[0,1,0,0]),(147,[0,1,2,4,5,3],false,[1,1,1,0]),(157,[1,3,2,0,5,4],false,[1,0,0,0]),
    (147,[1,0,2,4,5,3],false,[0,1,1,0]),(157,[3,1,2,0,5,4],false,[0,0,0,0]),(146,[2,3,1,0,5,4],false,[1,0,0,0]),(146,[3,2,1,0,5,4],false,[0,0,0,0]),
    (136,[4,3,0,1,5,2],false,[0,1,1,0]),(136,[4,3,1,0,5,2],false,[0,0,1,0]),(141,[4,1,0,2,5,3],false,[0,1,0,0]),(136,[4,2,0,1,5,3],false,[0,1,0,0]),
    (141,[4,1,2,0,5,3],false,[0,0,0,0]),(136,[4,2,1,0,5,3],false,[0,0,0,0]),(136,[3,4,0,1,5,2],false,[1,1,1,0]),(136,[3,4,1,0,5,2],false,[1,0,1,0]),
    (141,[1,4,0,2,5,3],false,[1,1,0,0]),(136,[2,4,0,1,5,3],false,[1,1,0,0]),(141,[1,4,2,0,5,3],false,[1,0,0,0]),(136,[2,4,1,0,5,3],false,[1,0,0,0]),
    (136,[0,1,4,2,5,3],false,[1,0,0,0]),(141,[0,2,4,1,5,3],false,[1,0,0,0]),(136,[1,0,4,2,5,3],false,[0,0,0,0]),(141,[2,0,4,1,5,3],false,[0,0,0,0]),
    (136,[0,1,4,3,5,2],false,[1,0,1,0]),(136,[1,0,4,3,5,2],false,[0,0,1,0]),(136,[0,1,2,4,5,3],false,[1,1,0,0]),(141,[0,2,1,4,5,3],false,[1,1,0,0]),
    (136,[1,0,2,4,5,3],false,[0,1,0,0]),(141,[2,0,1,4,5,3],false,[0,1,0,0]),(136,[0,1,3,4,5,2],false,[1,1,1,0]),(136,[1,0,3,4,5,2],false,[0,1,1,0]),
    (41,[1,0,3,2,4,5],false,[0,0,1,1]),(41,[1,0,3,2,4,5],false,[0,0,1,0]),(43,[1,0,3,2,4,5],false,[0,0,0,0]),(43,[1,0,3,2,4,5],false,[0,0,0,1]),
    (43,[1,0,2,3,4,5],false,[0,1,0,0]),(43,[1,0,2,3,4,5],false,[0,1,0,1]),(41,[1,0,3,2,4,5],false,[0,0,0,1]),(41,[1,0,3,2,4,5],false,[0,0,0,0]),
    (43,[1,0,2,3,4,5],false,[0,1,0,0]),(43,[1,0,2,3,4,5],false,[0,1,0,1]),(43,[1,0,3,2,4,5],false,[0,0,0,0]),(43,[1,0,3,2,4,5],false,[0,0,0,1]),
    (43,[1,0,3,2,4,5],false,[0,0,1,0]),(43,[1,0,3,2,4,5],false,[0,0,1,1]),(43,[1,0,2,3,4,5],false,[0,1,1,0]),(43,[1,0,2,3,4,5],false,[0,1,1,1]),
    (41,[1,0,3,2,4,5],false,[0,0,1,1]),(41,[1,0,3,2,4,5],false,[0,0,1,0]),(43,[1,0,2,3,4,5],false,[0,1,1,0]),(43,[1,0,2,3,4,5],false,[0,1,1,1]),
    (43,[1,0,3,2,4,5],false,[0,0,1,0]),(43,[1,0,3,2,4,5],false,[0,0,1,1]),(41,[1,0,3,2,4,5],false,[0,0,0,1]),(41,[1,0,3,2,4,5],false,[0,0,0,0]),
    (120,[1,2,3,4,5,0],false,[1,1,2,0]),(120,[1,2,4,3,5,0],false,[1,0,2,0]),(121,[1,3,2,4,5,0],false,[1,1,2,0]),(122,[1,4,2,3,5,0],false,[1,1,2,0]),
    (121,[1,3,4,2,5,0],false,[1,0,2,0]),(122,[1,4,3,2,5,0],false,[1,0,2,0]),(120,[2,1,3,4,5,0],false,[0,1,2,0]),(120,[2,1,4,3,5,0],false,[0,0,2,0]),
    (121,[3,1,2,4,5,0],false,[0,1,2,0]),(122,[4,1,2,3,5,0],false,[0,1,2,0]),(121,[3,1,4,2,5,0],false,[0,0,2,0]),(122,[4,1,3,2,5,0],false,[0,0,2,0]),
    (122,[2,3,1,4,5,0],false,[1,1,2,0]),(121,[2,4,1,3,5,0],false,[1,1,2,0]),(122,[3,2,1,4,5,0],false,[0,1,2,0]),(121,[4,2,1,3,5,0],false,[0,1,2,0]),
    (120,[3,4,1,2,5,0],false,[1,1,2,0]),(120,[4,3,1,2,5,0],false,[0,1,2,0]),(122,[2,3,4,1,5,0],false,[1,0,2,0]),(121,[2,4,3,1,5,0],false,[1,0,2,0]),
    (122,[3,2,4,1,5,0],false,[0,0,2,0]),(121,[4,2,3,1,5,0],false,[0,0,2,0]),(120,[3,4,2,1,5,0],false,[1,0,2,0]),(120,[4,3,2,1,5,0],false,[0,0,2,0]),
    (72,[3,2,1,0,4,5],false,[0,3,0]),(68,[3,2,1,0,4,5],false,[0,2,0]),(68,[2,1,0,3,4,5],false,[1,1,0]),(68,[1,0,3,2,4,5],false,[2,3,0]),
    (68,[0,3,2,1,4,5],false,[3,0,0]),(66,[3,2,1,0,4,5],false,[0,1,0]),(68,[1,0,3,2,4,5],false,[2,0,0]),(66,[3,2,1,0,4,5],false,[0,2,0]),
    (68,[0,3,2,1,4,5],false,[3,2,0]),(72,[3,2,1,0,4,5],false,[0,2,0]),(68,[2,1,0,3,4,5],false,[1,3,0]),(68,[3,2,1,0,4,5],false,[0,1,0]),
    (68,[3,2,1,0,4,5],false,[0,3,0]),(68,[0,3,2,1,4,5],false,[3,1,0]),(66,[3,2,1,0,4,5],false,[0,3,0]),(68,[2,1,0,3,4,5],false,[1,0,0]),
    (72,[3,2,1,0,4,5],false,[0,1,0]),(68,[1,0,3,2,4,5],false,[2,2,0]),(72,[3,2,1,0,4,5],false,[0,0,0]),(68,[2,1,0,3,4,5],false,[1,2,0]),
    (68,[1,0,3,2,4,5],false,[2,1,0]),(68,[0,3,2,1,4,5],false,[3,3,0]),(68,[3,2,1,0,4,5],false,[0,0,0]),(66,[3,2,1,0,4,5],false,[0,0,0]),
    (71,[3,2,1,0,4,5],false,[0,3]),(67,[3,2,1,0,4,5],false,[0,2]),(67,[2,1,0,3,4,5],false,[1,1]),(67,[1,0,3,2,4,5],false,[2,3]),
    (67,[0,3,2,1,4,5],false,[3,0]),(65,[3,2,1,0,4,5],false,[0,1]),(67,[1,0,3,2,4,5],false,[2,0]),(65,[3,2,1,0,4,5],false,[0,2]),
    (67,[0,3,2,1,4,5],false,[3,2]),(71,[3,2,1,0,4,5],false,[0,2]),(67,[2,1,0,3,4,5],false,[1,3]),(67,[3,2,1,0,4,5],false,[0,1]),
    (67,[3,2,1,0,4,5],false,[0,3]),(67,[0,3,2,1,4,5],false,[3,1]),(65,[3,2,1,0,4,5],false,[0,3]),(67,[2,1,0,3,4,5],false,[1,0]),
    (71,[3,2,1,0,4,5],false,[0,1]),(67,[1,0,3,2,4,5],false,[2,2]),(71,[3,2,1,0,4,5],false,[0,0]),(67,[2,1,0,3,4,5],false,[1,2]),
    (67,[1,0,3,2,4,5],false,[2,1]),(67,[0,3,2,1,4,5],false,[3,3]),(67,[3,2,1,0,4,5],false,[0,0]),(65,[3,2,1,0,4,5],false,[0,0]),
    (144,[1,0,3,2,5,4],false,[2,0,0]),(138,[4,3,1,0,5,2],false,[0,1,1]),(138,[2,1,0,3,5,4],false,[1,0,0]),(142,[3,0,1,2,5,4],true,[1,1,1]),
    (142,[3,2,1,0,5,4],false,[0,0,0]),(137,[3,2,1,0,5,4],false,[0,0,0]),(142,[0,3,2,1,5,4],false,[3,0,0]),(137,[0,3,2,1,5,4],false,[3,0,0]),
    (138,[0,4,3,1,5,2],false,[3,1,1]),(144,[2,1,0,3,5,4],false,[1,0,0]),(142,[2,3,0,1,5,4],true,[2,1,1]),(138,[3,2,1,0,5,4],false,[0,0,0]),
    (142,[1,2,3,0,5,4],true,[3,1,1]),(138,[0,3,2,1,5,4],false,[3,0,0]),(137,[1,0,3,2,5,4],false,[2,0,0]),(142,[1,0,3,2,5,4],false,[2,0,0]),
    (144,[3,2,1,0,5,4],false,[0,0,0]),(138,[1,0,4,3,5,2],false,[2,1,1]),(144,[0,3,2,1,5,4],false,[3,0,0]),(138,[3,1,0,4,5,2],false,[1,1,1]),
    (138,[1,0,3,2,5,4],false,[2,0,0]),(142,[0,1,2,3,5,4],true,[0,1,1]),(142,[2,1,0,3,5,4],false,[1,0,0]),(137,[2,1,0,3,5,4],false,[1,0,0]),
    (163,[0,1,2,3,5,4],false,[3,0,0]),(153,[3,2,0,1,5,4],true,[2,1,0]),(155,[4,1,0,2,5,3],false,[1,1,0]),(159,[0,3,1,2,5,4],false,[3,0,0]),
    (153,[0,2,3,1,5,4],false,[3,0,0]),(149,[0,3,2,1,5,4],false,[3,0,0]),(153,[1,0,2,3,5,4],false,[2,0,0]),(149,[1,0,3,2,5,4],false,[2,0,0]),
    (153,[1,3,2,0,5,4],true,[3,1,0]),(163,[3,0,1,2,5,4],false,[2,0,0]),(159,[2,0,3,1,5,4],false,[2,0,0]),(155,[2,4,1,0,5,3],false,[0,1,0]),
    (159,[1,2,0,3,5,4],false,[1,0,0]),(155,[0,2,4,1,5,3],false,[3,1,0]),(149,[2,1,0,3,5,4],false,[1,0,0]),(153,[3,1,0,2,5,4],false,[1,0,0]),
    (163,[2,3,0,1,5,4],false,[1,0,0]),(153,[0,1,3,2,5,4],true,[0,1,0]),(163,[1,2,3,0,5,4],false,[0,0,0]),(153,[2,0,1,3,5,4],true,[1,1,0]),
    (155,[1,0,2,4,5,3],false,[2,1,0]),(159,[3,1,2,0,5,4],false,[0,0,0]),(153,[2,3,1,0,5,4],false,[0,0,0]),(149,[3,2,1,0,5,4],false,[0,0,0]),
    (144,[1,0,3,2,5,4],false,[2,0,1]),(138,[4,3,1,0,5,2],false,[0,1,0]),(138,[2,1,0,3,5,4],false,[1,0,1]),(142,[3,0,1,2,5,4],true,[1,1,0]),
    (142,[3,2,1,0,5,4],false,[0,0,1]),(137,[3,2,1,0,5,4],false,[0,0,1]),(142,[0,3,2,1,5,4],false,[3,0,1]),(137,[0,3,2,1,5,4],false,[3,0,1]),
    (138,[0,4,3,1,5,2],false,[3,1,0]),(144,[2,1,0,3,5,4],false,[1,0,1]),(142,[2,3,0,1,5,4],true,[2,1,0]),(138,[3,2,1,0,5,4],false,[0,0,1]),
    (142,[1,2,3,0,5,4],true,[3,1,0]),(138,[0,3,2,1,5,4],false,[3,0,1]),(137,[1,0,3,2,5,4],false,[2,0,1]),(142,[1,0,3,2,5,4],false,[2,0,1]),
    (144,[3,2,1,0,5,4],false,[0,0,1]),(138,[1,0,4,3,5,2],false,[2,1,0]),(144,[0,3,2,1,5,4],false,[3,0,1]),(138,[3,1,0,4,5,2],false,[1,1,0]),
    (138,[1,0,3,2,5,4],false,[2,0,1]),(142,[0,1,2,3,5,4],true,[0,1,0]),(142,[2,1,0,3,5,4],false,[1,0,1]),(137,[2,1,0,3,5,4],false,[1,0,1]),
    (63,[3,2,1,0,4,5],false,[0,1,1]),(63,[3,2,1,0,4,5],false,[0,1,0]),(69,[3,2,1,0,4,5],false,[0,1,1]),(69,[3,2,1,0,4,5],false,[0,1,0]),
    (63,[2,1,0,3,4,5],false,[1,0,1]),(63,[2,1,0,3,4,5],false,[1,0,0]),(63,[3,2,1,0,4,5],false,[0,0,1]),(63,[3,2,1,0,4,5],false,[0,0,0]),
    (63,[2,1,0,3,4,5],false,[1,1,0]),(63,[2,1,0,3,4,5],false,[1,1,1]),(69,[3,2,1,0,4,5],false,[0,1,1]),(69,[3,2,1,0,4,5],false,[0,1,0]),
    (69,[3,2,1,0,4,5],false,[0,0,1]),(69,[3,2,1,0,4,5],false,[0,0,0]),(63,[2,1,0,3,4,5],false,[1,0,0]),(63,[2,1,0,3,4,5],false,[1,0,1]),
    (63,[3,2,1,0,4,5],false,[0,1,1]),(63,[3,2,1,0,4,5],false,[0,1,0]),(63,[2,1,0,3,4,5],false,[1,1,1]),(63,[2,1,0,3,4,5],false,[1,1,0]),
    (69,[3,2,1,0,4,5],false,[0,0,1]),(69,[3,2,1,0,4,5],false,[0,0,0]),(63,[3,2,1,0,4,5],false,[0,0,1]),(63,[3,2,1,0,4,5],false,[0,0,0]),
    (145,[2,1,0,3,5,4],false,[1,1,1]),(140,[3,2,1,0,5,4],false,[0,1,1]),(143,[1,0,3,2,5,4],false,[2,0,1]),(143,[0,3,2,1,5,4],false,[3,0,1]),
    (140,[0,3,2,1,5,4],false,[3,0,2]),(139,[2,1,0,3,5,4],false,[1,0,1]),(140,[1,0,3,2,5,4],false,[2,0,2]),(139,[3,2,1,0,5,4],false,[0,0,1]),
    (140,[0,3,2,1,5,4],false,[3,1,1]),(145,[3,2,1,0,5,4],false,[0,1,1]),(143,[1,0,3,2,5,4],false,[2,0,1]),(143,[2,1,0,3,5,4],false,[1,0,1]),
    (143,[2,1,0,3,5,4],false,[1,0,1]),(143,[3,2,1,0,5,4],false,[0,0,1]),(139,[2,1,0,3,5,4],false,[1,0,1]),(140,[2,1,0,3,5,4],false,[1,0,2]),
    (145,[2,1,0,3,5,4],false,[1,0,2]),(140,[1,0,3,2,5,4],false,[2,1,1]),(145,[3,2,1,0,5,4],false,[0,0,2]),(140,[2,1,0,3,5,4],false,[1,1,1]),
    (143,[0,3,2,1,5,4],false,[3,0,1]),(143,[3,2,1,0,5,4],false,[0,0,1]),(140,[3,2,1,0,5,4],false,[0,0,2]),(139,[3,2,1,0,5,4],false,[0,0,1]),
    (40,[0,1,2,3,4,5],false,[3]),(38,[0,1,3,2,4,5],false,[3]),(39,[0,2,1,3,4,5],false,[3]),(37,[0,1,2,3,4,5],true,[3]),
    (37,[0,2,3,1,4,5],false,[3]),(36,[0,3,2,1,4,5],false,[3]),(38,[3,2,1,0,4,5],false,[7]),(48,[1,0,3,2,4,5],false,[2]),
    (37,[1,3,2,0,4,5],true,[7]),(56,[1,0,2,3,4,5],false,[2]),(52,[1,0,3,2,4,5],false,[2]),(55,[1,0,3,2,4,5],false,[2]),
    (37,[3,2,1,0,4,5],false,[7]),(52,[3,1,2,0,4,5],false,[6]),(36,[3,2,1,0,4,5],false,[7]),(55,[1,3,2,0,4,5],false,[6]),
    (62,[2,1,0,3,4,5],false,[1]),(61,[2,1,0,3,4,5],false,[1]),(56,[0,2,3,1,4,5],false,[3]),(55,[0,3,2,1,4,5],false,[3]),
    (55,[3,2,0,1,4,5],false,[7]),(61,[1,0,3,2,4,5],false,[2]),(61,[0,3,2,1,4,5],false,[3]),(73,[3,2,1,0,4,5],false,[0]),
    (90,[0,4,3,2,5,1],false,[3,3]),(89,[0,4,3,2,5,1],false,[3,3]),(87,[0,1,2,3,5,4],true,[2,1]),(88,[0,4,3,2,5,1],false,[3,3]),
    (87,[0,4,3,2,5,1],false,[3,3]),(86,[0,4,3,2,5,1],false,[3,3]),(113,[1,0,4,3,5,2],false,[0,2]),(112,[1,0,4,3,5,2],false,[0,2]),
    (111,[1,0,2,3,5,4],true,[2,1]),(111,[1,0,4,3,5,2],false,[2,2]),(112,[1,0,2,3,5,4],true,[2,1]),(110,[1,0,4,3,5,2],false,[2,2]),
    (134,[2,1,0,4,5,3],false,[1,1]),(133,[2,1,0,4,5,3],false,[2,1]),(131,[2,1,0,4,5,3],false,[0,1]),(133,[4,3,0,2,5,1],false,[3,4]),
    (131,[4,3,0,2,5,1],false,[3,4]),(130,[2,1,0,4,5,3],false,[1,1]),(113,[4,3,2,0,5,1],false,[3,4]),(112,[2,3,4,0,5,1],true,[0,5]),
    (112,[4,3,2,0,5,1],false,[3,4]),(111,[2,3,4,0,5,1],true,[0,5]),(111,[4,3,2,0,5,1],false,[3,4]),(110,[4,3,2,0,5,1],false,[3,4]),
    (164,[0,1,2,3,5,4],false,[0,3]),(156,[3,4,1,0,5,2],false,[2,0]),(156,[4,1,0,2,5,3],false,[1,1]),(160,[2,0,3,4,5,1],false,[3,2]),
    (160,[4,1,2,0,5,3],false,[1,0]),(151,[4,2,1,0,5,3],false,[1,0]),(156,[1,0,2,3,5,4],false,[0,2]),(154,[4,3,1,0,5,2],false,[2,0]),
    (160,[0,3,4,1,5,2],false,[2,3]),(156,[0,2,3,4,5,1],false,[3,3]),(161,[2,0,3,1,5,4],false,[0,2]),(154,[0,2,4,3,5,1],false,[3,3]),
    (160,[1,2,0,3,5,4],false,[0,1]),(161,[3,2,1,0,5,4],false,[2,0]),(151,[2,1,0,3,5,4],false,[0,1]),(154,[3,1,0,2,5,4],false,[0,1]),
    (160,[3,4,1,2,5,0],false,[4,4]),(151,[1,0,3,4,5,2],false,[2,2]),(156,[2,3,4,1,5,0],false,[4,4]),(154,[2,4,3,1,5,0],false,[4,4]),
    (154,[1,0,2,4,5,3],false,[1,2]),(151,[0,3,4,2,5,1],false,[3,3]),(151,[3,4,2,1,5,0],false,[4,4]),(150,[3,2,1,0,5,4],false,[0,0]),
    (113,[0,4,3,2,5,1],false,[3,3]),(112,[0,2,3,4,5,1],true,[0,0]),(112,[0,4,3,2,5,1],false,[3,3]),(111,[0,2,3,4,5,1],true,[0,0]),
    (111,[0,4,3,2,5,1],false,[3,3]),(110,[0,4,3,2,5,1],false,[3,3]),(134,[1,0,4,3,5,2],false,[0,2]),(131,[3,0,2,1,5,4],false,[1,5]),
    (133,[1,0,4,3,5,2],false,[1,2]),(131,[1,0,4,3,5,2],false,[2,2]),(133,[3,0,2,1,5,4],false,[0,5]),(130,[1,0,4,3,5,2],false,[2,2]),
    (113,[3,2,0,1,5,4],false,[2,5]),(111,[3,2,0,1,5,4],false,[1,5]),(112,[3,4,0,1,5,2],true,[1,4]),(112,[3,2,0,1,5,4],false,[1,5]),
    (111,[3,4,0,1,5,2],true,[3,4]),(110,[3,2,0,1,5,4],false,[0,5]),(90,[3,2,1,0,5,4],false,[2,5]),(87,[3,2,1,0,5,4],false,[1,5]),
    (89,[3,2,1,0,5,4],false,[2,5]),(87,[2,3,4,0,5,1],true,[0,5]),(88,[3,2,1,0,5,4],false,[0,5]),(86,[3,2,1,0,5,4],false,[0,5]),
    (35,[3,2,1,0,4,5],false,[1,5]),(47,[3,2,1,0,4,5],false,[1,4]),(32,[2,1,3,0,4,5],true,[1,5]),(51,[3,1,2,0,4,5],false,[1,4]),
    (57,[1,0,2,3,4,5],false,[0,2]),(60,[2,1,0,3,4,5],false,[0,1]),(35,[3,2,1,0,4,5],false,[0,5]),(47,[3,2,1,0,4,5],false,[0,4]),
    (26,[0,3,2,1,4,5],false,[1,3]),(47,[0,3,2,1,4,5],false,[1,3]),(32,[0,3,1,2,4,5],false,[1,3]),(51,[0,3,1,2,4,5],false,[1,3]),
    (32,[2,1,3,0,4,5],true,[0,5]),(51,[3,1,2,0,4,5],false,[0,4]),(26,[0,3,2,1,4,5],false,[0,3]),(47,[0,3,2,1,4,5],false,[0,3]),
    (35,[0,1,3,2,4,5],false,[1,3]),(47,[1,0,3,2,4,5],false,[1,2]),(57,[1,0,2,3,4,5],false,[1,2]),(60,[2,1,0,3,4,5],false,[1,1]),
    (32,[0,3,1,2,4,5],false,[0,3]),(51,[0,3,1,2,4,5],false,[0,3]),(35,[0,1,3,2,4,5],false,[0,3]),(47,[1,0,3,2,4,5],false,[0,2]),
    (92,[3,2,1,0,5,4],false,[1,6]),(95,[3,2,1,0,5,4],false,[1,5]),(85,[3,1,4,0,5,2],true,[0,6]),(99,[3,1,2,0,5,4],false,[1,5]),
    (119,[3,2,0,1,5,4],false,[1,6]),(125,[3,1,0,2,5,4],false,[1,5]),(91,[3,2,1,0,5,4],false,[0,6]),(94,[3,2,1,0,5,4],false,[0,5]),
    (81,[1,3,4,0,5,2],true,[0,6]),(99,[1,3,4,0,5,2],true,[0,6]),(109,[0,4,2,3,5,1],false,[2,3]),(128,[1,3,0,2,5,4],false,[1,5]),
    (84,[3,1,4,0,5,2],true,[0,6]),(98,[3,1,2,0,5,4],false,[0,5]),(80,[1,3,4,0,5,2],true,[0,6]),(98,[1,3,4,0,5,2],true,[0,6]),
    (119,[0,2,4,3,5,1],false,[2,3]),(125,[1,0,4,3,5,2],false,[2,2]),(118,[3,2,0,1,5,4],false,[0,6]),(124,[3,1,0,2,5,4],false,[0,5]),
    (108,[0,4,2,3,5,1],false,[2,3]),(127,[1,3,0,2,5,4],false,[0,5]),(118,[0,2,4,3,5,1],false,[2,3]),(124,[1,0,4,3,5,2],false,[2,2]),
    (169,[0,3,4,5,2,1],false,[0,3,1]),(167,[0,3,5,4,2,1],false,[0,3,1]),(168,[0,4,3,5,2,1],false,[0,3,1]),(166,[0,3,4,5,1,2],true,[3,0,1]),
    (166,[0,4,5,3,2,1],false,[0,3,1]),(165,[0,5,4,3,2,1],false,[0,3,1]),(229,[3,0,5,4,2,1],false,[3,3,2]),(227,[5,2,1,0,3,4],false,[1,1,2]),
    (231,[3,4,2,0,5,1],false,[1,2,3]),(229,[0,1,4,5,3,2],false,[3,2,1]),(230,[1,4,2,0,5,3],false,[1,0,1]),(227,[2,4,1,0,5,3],false,[1,0,1]),
    (231,[5,0,3,2,1,4],false,[3,1,0]),(230,[5,2,1,0,3,4],false,[1,1,2]),(233,[5,2,1,0,3,4],false,[1,2,2]),(230,[4,0,3,2,1,5],false,[3,0,0]),
    (233,[4,3,2,1,0,5],false,[0,0,0]),(231,[4,2,1,0,3,5],false,[1,0,2]),(229,[2,4,5,3,1,0],false,[0,3,3]),(227,[3,1,0,5,4,2],false,[2,1,3]),
    (230,[3,2,0,5,4,1],false,[2,2,3]),(229,[1,5,4,2,0,3],false,[0,2,0]),(231,[1,2,0,5,4,3],false,[2,0,1]),(227,[4,1,0,3,2,5],false,[2,0,0]),
    (265,[2,3,4,0,5,1],false,[1,3,2]),(248,[3,4,1,0,5,2],false,[1,2,2]),(248,[2,0,1,4,5,3],true,[0,2,1]),(253,[3,0,2,1,5,4],true,[0,1,1]),
    (253,[4,1,2,0,5,3],false,[1,1,2]),(240,[4,2,1,0,5,3],false,[1,1,2]),(260,[4,0,3,2,5,1],true,[0,4,0]),(244,[4,3,1,0,5,2],false,[1,2,2]),
    (261,[4,2,3,0,5,1],false,[1,3,2]),(264,[1,3,4,0,5,2],false,[1,2,1]),(255,[1,4,2,0,5,3],false,[1,1,1]),(247,[2,4,1,0,5,3],false,[1,1,1]),
    (256,[3,4,2,0,5,1],false,[1,3,2]),(258,[4,1,3,0,5,2],false,[1,2,2]),(243,[4,0,1,3,5,2],true,[0,3,0]),(247,[3,0,1,4,5,2],true,[0,3,0]),
    (261,[1,0,3,2,5,4],true,[0,1,1]),(252,[4,0,2,1,5,3],true,[0,2,0]),(260,[1,2,3,0,5,4],false,[1,0,1]),(244,[2,0,1,3,5,4],true,[0,1,1]),
    (257,[2,1,3,0,5,4],false,[1,0,1]),(252,[3,1,2,0,5,4],false,[1,0,1]),(243,[2,3,1,0,5,4],false,[1,0,1]),(239,[3,2,1,0,5,4],false,[1,0,1]),
    (185,[0,3,4,5,2,1],false,[0,3,1]),(184,[0,3,5,4,2,1],false,[0,3,1]),(184,[0,5,4,3,1,2],false,[0,3,3]),(183,[0,3,5,4,2,1],true,[3,0,0]),
    (183,[0,4,5,3,2,1],false,[0,3,1]),(182,[0,5,4,3,2,1],false,[0,3,1]),(228,[4,0,3,2,1,5],false,[3,2,3]),(226,[5,2,1,0,3,4],false,[1,1,3]),
    (227,[2,0,5,4,1,3],false,[3,1,3]),(226,[0,2,4,5,3,1],false,[3,2,1]),(227,[4,0,3,2,1,5],false,[3,0,3]),(225,[4,2,1,0,3,5],false,[1,0,3]),
    (229,[4,1,0,3,2,5],false,[2,1,3]),(229,[5,2,1,0,3,4],false,[1,1,3]),(230,[4,1,0,3,2,5],false,[2,0,3]),(227,[0,4,2,5,3,1],false,[2,2,1]),
    (231,[4,1,0,3,2,5],false,[2,2,3]),(227,[0,3,4,2,5,1],false,[1,2,1]),(232,[4,2,1,0,3,5],false,[1,2,3]),(228,[5,1,0,3,2,4],false,[2,1,0]),
    (229,[0,3,1,4,5,2],false,[2,1,1]),(228,[0,2,3,4,5,1],false,[3,2,1]),(229,[1,2,0,5,4,3],false,[2,0,1]),(226,[2,1,0,5,4,3],false,[2,0,1]),
    (144,[4,1,0,3,2,5],false,[2,1,2]),(138,[4,2,1,0,3,5],false,[1,1,2]),(142,[4,0,3,2,1,5],false,[3,1,2]),(138,[2,0,4,3,1,5],false,[3,0,3]),
    (142,[4,1,2,3,0,5],true,[3,0,3]),(137,[4,1,0,3,2,5],false,[2,1,2]),(144,[4,1,0,3,2,5],false,[2,0,2]),(138,[4,2,1,0,3,5],false,[1,0,2]),
    (78,[0,4,3,1,2,5],false,[1,1,1]),(96,[0,4,3,2,1,5],false,[0,1,3]),(75,[0,3,1,4,2,5],false,[2,0,1]),(97,[0,3,1,4,2,5],false,[2,0,1]),
    (142,[4,0,3,2,1,5],false,[3,0,2]),(138,[2,0,4,3,1,5],false,[3,1,3]),(78,[0,4,3,1,2,5],false,[1,0,1]),(96,[0,4,3,2,1,5],false,[0,0,3]),
    (74,[0,1,4,3,2,5],false,[3,1,1]),(96,[0,1,4,3,2,5],false,[3,1,1]),(142,[4,1,2,3,0,5],true,[3,1,3]),(137,[4,1,0,3,2,5],false,[2,0,2]),
    (75,[0,3,1,4,2,5],false,[2,1,1]),(97,[0,3,1,4,2,5],false,[2,1,1]),(74,[0,1,4,3,2,5],false,[3,0,1]),(96,[0,1,4,3,2,5],false,[3,0,1]),
    (265,[1,5,3,4,0,2],false,[0,0,0]),(248,[3,5,0,1,4,2],true,[1,0,0]),(253,[3,0,5,1,2,4],false,[3,0,3]),(248,[2,0,5,4,1,3],false,[3,0,4]),
    (253,[4,2,1,5,0,3],true,[3,0,4]),(240,[3,1,0,5,2,4],false,[2,0,3]),(264,[1,5,3,4,0,2],false,[0,1,0]),(247,[3,5,0,1,4,2],true,[1,0,0]),
    (200,[0,5,4,2,3,1],false,[1,2,1]),(193,[0,5,4,3,1,2],false,[0,2,4]),(198,[0,4,2,5,3,1],false,[2,2,1]),(195,[0,4,2,5,1,3],true,[3,0,3]),
    (252,[3,0,5,1,2,4],false,[3,1,3]),(247,[2,0,5,4,1,3],false,[3,1,4]),(199,[0,5,4,2,3,1],false,[1,2,1]),(192,[0,5,4,3,1,2],false,[0,2,4]),
    (197,[0,2,5,4,3,1],false,[3,2,1]),(191,[0,2,4,5,1,3],true,[3,0,3]),(252,[4,2,1,5,0,3],true,[3,0,4]),(239,[3,1,0,5,2,4],false,[2,1,3]),
    (198,[0,4,3,5,2,1],true,[3,0,1]),(194,[0,4,2,5,1,3],true,[3,0,3]),(196,[0,2,5,4,3,1],false,[3,2,1]),(190,[0,2,4,5,1,3],true,[3,0,3]),
    (263,[0,4,3,2,1,5],false,[4,0,0]),(246,[3,4,1,0,5,2],false,[1,2,1]),(249,[2,1,0,4,3,5],false,[2,1,0]),(251,[4,0,1,2,3,5],true,[1,1,1]),
    (251,[4,1,2,0,5,3],false,[1,1,1]),(238,[4,2,1,0,5,3],false,[1,1,1]),(246,[1,0,4,3,2,5],false,[3,0,0]),(242,[1,0,4,3,2,5],false,[3,0,0]),
    (251,[0,2,1,4,5,3],true,[0,2,0]),(259,[0,1,2,3,4,5],true,[0,1,1]),(254,[1,4,2,0,5,3],false,[1,1,1]),(245,[3,2,1,0,4,5],false,[1,1,0]),
    (251,[2,1,0,4,3,5],false,[2,0,0]),(254,[2,1,0,4,3,5],false,[2,0,0]),(238,[2,1,0,4,3,5],false,[2,0,0]),(245,[3,1,0,2,5,4],false,[2,0,1]),
    (262,[3,2,1,0,4,5],false,[1,1,0]),(241,[0,1,2,3,4,5],true,[0,1,1]),(259,[3,2,1,0,4,5],false,[1,0,0]),(245,[2,0,1,3,5,4],true,[1,1,0]),
    (245,[0,1,2,3,4,5],true,[0,2,1]),(250,[3,2,1,0,4,5],false,[1,0,0]),(241,[3,2,1,0,4,5],false,[1,0,0]),(237,[3,2,1,0,4,5],false,[1,0,0]),
    (264,[1,0,4,3,2,5],false,[3,0,2]),(247,[3,4,0,1,2,5],true,[2,1,2]),(247,[2,1,0,4,3,5],false,[2,0,2]),(252,[4,0,1,2,3,5],true,[1,1,2]),
    (252,[3,2,1,0,4,5],false,[1,0,2]),(239,[3,2,1,0,4,5],false,[1,0,2]),(261,[0,4,3,2,1,5],false,[4,0,0]),(243,[3,4,0,1,2,5],true,[2,1,2]),
    (255,[2,1,0,4,3,5],false,[2,0,2]),(261,[0,1,2,3,4,5],true,[0,1,0]),(257,[3,2,1,0,4,5],false,[1,0,2]),(243,[3,2,1,0,4,5],false,[1,0,2]),
    (260,[2,3,4,0,1,5],true,[3,1,2]),(256,[0,4,3,2,1,5],false,[4,0,0]),(244,[1,0,4,3,2,5],false,[3,0,0]),(258,[1,0,4,3,2,5],false,[3,0,0]),
    (260,[3,2,1,0,4,5],false,[1,0,2]),(244,[0,1,2,3,4,5],true,[0,1,0]),(265,[0,4,3,2,1,5],false,[4,0,0]),(248,[4,0,1,2,3,5],true,[1,1,0]),
    (248,[1,0,4,3,2,5],false,[3,0,0]),(253,[0,1,2,3,4,5],true,[0,1,0]),(253,[2,1,0,4,3,5],false,[2,0,0]),(240,[2,1,0,4,3,5],false,[2,0,0]),
    (158,[4,3,2,1,0,5],false,[0,1,0]),(148,[4,3,2,1,0,5],false,[0,1,0]),(162,[4,3,2,1,0,5],false,[0,1,0]),(152,[4,3,2,1,0,5],false,[0,1,0]),
    (162,[2,1,0,4,3,5],false,[2,0,2]),(152,[2,1,0,4,3,5],false,[2,0,1]),(158,[4,3,2,1,0,5],false,[0,0,0]),(148,[4,3,2,1,0,5],false,[0,0,0]),
    (158,[0,4,3,2,1,5],false,[4,1,1]),(148,[0,4,3,2,1,5],false,[4,1,2]),(162,[0,4,3,2,1,5],false,[4,1,1]),(152,[0,4,3,2,1,5],false,[4,1,2]),
    (162,[4,3,2,1,0,5],false,[0,0,0]),(152,[4,3,2,1,0,5],false,[0,0,0]),(158,[0,4,3,2,1,5],false,[4,0,1]),(148,[0,4,3,2,1,5],false,[4,0,2]),
    (158,[1,0,4,3,2,5],false,[3,1,2]),(148,[1,0,4,3,2,5],false,[3,1,1]),(162,[2,1,0,4,3,5],false,[2,1,2]),(152,[2,1,0,4,3,5],false,[2,1,1]),
    (162,[0,4,3,2,1,5],false,[4,0,1]),(152,[0,4,3,2,1,5],false,[4,0,2]),(158,[1,0,4,3,2,5],false,[3,0,2]),(148,[1,0,4,3,2,5],false,[3,0,1]),
    (265,[2,1,0,4,3,5],false,[2,1,2]),(248,[3,2,1,0,4,5],false,[1,1,2]),(260,[1,0,4,3,2,5],false,[3,0,2]),(256,[3,2,1,0,4,5],false,[1,1,2]),
    (261,[1,2,3,4,0,5],true,[4,2,3]),(243,[2,1,0,4,3,5],false,[2,0,2]),(264,[2,1,0,4,3,5],false,[2,0,2]),(247,[3,2,1,0,4,5],false,[1,0,2]),
    (253,[0,4,3,2,1,5],false,[4,1,2]),(248,[1,2,3,4,0,5],true,[4,2,3]),(258,[0,4,3,2,1,5],false,[4,1,2]),(244,[1,2,3,4,0,5],true,[4,2,3]),
    (261,[1,0,4,3,2,5],false,[3,1,2]),(255,[3,2,1,0,4,5],false,[1,0,2]),(252,[0,4,3,2,1,5],false,[4,0,2]),(247,[1,2,3,4,0,5],true,[4,1,3]),
    (253,[1,2,3,4,0,5],true,[4,2,3]),(240,[1,0,4,3,2,5],false,[3,1,2]),(260,[1,2,3,4,0,5],true,[4,1,3]),(244,[2,1,0,4,3,5],false,[2,1,2]),
    (257,[0,4,3,2,1,5],false,[4,0,2]),(243,[1,2,3,4,0,5],true,[4,1,3]),(252,[1,2,3,4,0,5],true,[4,1,3]),(239,[1,0,4,3,2,5],false,[3,0,2]),
    (169,[0,5,4,3,1,2],false,[0,3,3]),(168,[0,5,4,3,1,2],false,[0,3,3]),(167,[0,5,4,3,1,2],false,[0,3,3]),(166,[0,3,5,4,2,1],true,[3,0,3]),
    (166,[0,5,4,3,1,2],false,[0,3,3]),(165,[0,5,4,3,1,2],false,[0,3,3]),(229,[2,1,4,5,3,0],false,[3,3,2]),(227,[3,4,1,0,5,2],false,[1,1,2]),
    (230,[3,4,2,0,5,1],false,[1,2,2]),(229,[1,0,5,4,2,3],false,[3,2,3]),(231,[1,4,2,0,5,3],false,[1,0,0]),(227,[4,2,1,0,3,5],false,[1,0,3]),
    (230,[5,0,3,2,1,4],false,[3,1,1]),(231,[5,2,1,0,3,4],false,[1,1,3]),(233,[5,3,2,1,0,4],false,[0,2,1]),(231,[4,0,3,2,1,5],false,[3,0,1]),
    (233,[4,2,1,0,3,5],false,[1,0,3]),(230,[4,2,1,0,3,5],false,[1,0,3]),(229,[3,5,4,2,0,1],false,[0,3,1]),(227,[5,1,0,3,2,4],false,[2,1,1]),
    (231,[3,2,0,5,4,1],false,[2,2,2]),(229,[0,4,5,3,1,2],false,[0,2,0]),(230,[1,2,0,5,4,3],false,[2,0,0]),(227,[2,1,0,5,4,3],false,[2,0,0]),
    (142,[4,3,2,1,0,5],false,[0,1,1]),(137,[4,3,2,1,0,5],false,[0,1,1]),(142,[4,2,3,0,1,5],true,[2,0,0]),(138,[4,3,2,1,0,5],false,[0,1,1]),
    (144,[4,3,2,1,0,5],false,[0,1,1]),(138,[2,1,0,4,3,5],false,[2,0,2]),(142,[4,3,2,1,0,5],false,[0,0,1]),(137,[4,3,2,1,0,5],false,[0,0,1]),
    (96,[0,4,3,2,1,5],false,[0,1,0]),(74,[0,4,3,2,1,5],false,[0,1,3]),(97,[0,4,2,3,1,5],false,[0,1,0]),(75,[0,4,2,3,1,5],false,[0,1,3]),
    (142,[4,2,3,0,1,5],true,[2,1,0]),(138,[4,3,2,1,0,5],false,[0,0,1]),(96,[0,4,3,2,1,5],false,[0,0,0]),(74,[0,4,3,2,1,5],false,[0,0,3]),
    (96,[0,1,4,3,2,5],false,[3,1,2]),(78,[0,2,4,3,1,5],false,[0,1,3]),(144,[4,3,2,1,0,5],false,[0,0,1]),(138,[2,1,0,4,3,5],false,[2,1,2]),
    (97,[0,4,2,3,1,5],false,[0,0,0]),(75,[0,4,2,3,1,5],false,[0,0,3]),(96,[0,1,4,3,2,5],false,[3,0,2]),(78,[0,2,4,3,1,5],false,[0,0,3]),
    (260,[4,5,2,3,0,1],false,[0,2,1]),(244,[4,5,0,1,3,2],true,[1,0,0]),(258,[2,0,5,1,3,4],false,[3,0,3]),(256,[1,0,5,4,2,3],false,[3,0,4]),
    (260,[1,3,2,5,0,4],true,[3,2,3]),(244,[2,1,0,5,3,4],false,[2,0,3]),(261,[4,5,2,3,0,1],false,[0,2,1]),(243,[4,5,0,1,3,2],true,[1,0,0]),
    (193,[0,4,5,1,3,2],true,[2,0,4]),(171,[0,5,4,3,1,2],false,[0,2,4]),(194,[0,4,1,5,2,3],false,[2,2,3]),(172,[0,5,1,4,3,2],true,[1,0,4]),
    (257,[2,0,5,1,3,4],false,[3,1,3]),(255,[1,0,5,4,2,3],false,[3,1,4]),(192,[0,4,5,1,3,2],true,[2,0,4]),(170,[0,5,4,3,1,2],false,[0,2,4]),
    (191,[0,1,5,4,2,3],false,[3,2,3]),(174,[0,3,5,4,1,2],false,[0,2,4]),(261,[1,3,2,5,0,4],true,[3,1,3]),(243,[2,1,0,5,3,4],false,[2,1,3]),
    (195,[0,4,1,5,2,3],false,[2,2,3]),(172,[0,5,3,4,1,2],false,[0,2,4]),(190,[0,1,5,4,2,3],false,[3,2,3]),(173,[0,3,5,4,1,2],false,[0,2,4]),
    (25,[3,2,0,1,4,5],false,[0,1,1]),(45,[3,2,1,0,4,5],false,[0,1,0]),(28,[3,2,1,0,4,5],false,[0,1,3]),(49,[3,2,1,0,4,5],false,[0,1,0]),
    (49,[3,1,0,2,4,5],false,[0,1,1]),(28,[3,1,0,2,4,5],false,[0,1,1]),(25,[3,2,0,1,4,5],false,[0,0,1]),(45,[3,2,1,0,4,5],false,[0,0,0]),
    (28,[2,3,1,0,4,5],false,[1,1,3]),(49,[2,3,1,0,4,5],false,[1,1,0]),(49,[1,3,0,2,4,5],false,[1,1,1]),(28,[1,3,0,2,4,5],false,[1,1,1]),
    (28,[3,2,1,0,4,5],false,[0,0,3]),(49,[3,2,1,0,4,5],false,[0,0,0]),(28,[2,3,1,0,4,5],false,[1,0,3]),(49,[2,3,1,0,4,5],false,[1,0,0]),
    (63,[2,3,1,0,4,5],false,[1,1,0]),(63,[3,2,1,0,4,5],false,[0,1,0]),(49,[3,1,0,2,4,5],false,[0,0,1]),(28,[3,1,0,2,4,5],false,[0,0,1]),
    (49,[1,3,0,2,4,5],false,[1,0,1]),(28,[1,3,0,2,4,5],false,[1,0,1]),(63,[2,3,1,0,4,5],false,[1,0,0]),(63,[3,2,1,0,4,5],false,[0,0,0]),
    (79,[3,4,1,0,5,2],false,[1,2,4]),(93,[3,4,1,0,5,2],false,[1,2,3]),(82,[4,3,1,0,5,2],false,[0,1,4]),(104,[4,1,2,0,5,3],false,[0,1,3]),
    (101,[4,3,0,1,5,2],false,[0,1,4]),(101,[4,3,0,2,5,1],true,[1,0,1]),(79,[4,3,1,0,5,2],false,[0,2,4]),(93,[4,3,1,0,5,2],false,[0,2,3]),
    (82,[3,4,1,0,5,2],false,[1,1,4]),(104,[1,4,2,0,5,3],false,[1,1,3]),(101,[3,4,0,1,5,2],false,[1,1,4]),(101,[3,4,0,2,5,1],true,[0,0,1]),
    (83,[4,3,1,0,5,2],false,[0,0,4]),(105,[4,1,2,0,5,3],false,[0,0,3]),(83,[3,4,1,0,5,2],false,[1,0,4]),(105,[1,4,2,0,5,3],false,[1,0,3]),
    (158,[3,4,1,0,5,2],false,[1,1,0]),(158,[4,3,1,0,5,2],false,[0,1,0]),(103,[4,2,0,1,5,3],true,[1,2,3]),(103,[4,2,0,3,5,1],false,[0,2,1]),
    (103,[2,4,0,1,5,3],true,[0,2,3]),(103,[2,4,0,3,5,1],false,[1,2,1]),(148,[3,4,1,0,5,2],false,[1,0,0]),(148,[4,3,1,0,5,2],false,[0,0,0]),
    (176,[5,4,1,0,2,3],false,[0,2,5]),(181,[5,4,1,0,2,3],false,[0,2,4]),(177,[5,4,1,0,2,3],false,[0,1,5]),(211,[5,1,4,0,3,2],true,[1,0,5]),
    (211,[5,4,0,1,2,3],false,[0,1,5]),(223,[5,3,0,4,1,2],false,[0,2,1]),(175,[5,4,1,0,2,3],false,[0,2,5]),(180,[5,4,1,0,2,3],false,[0,2,4]),
    (178,[4,5,1,0,2,3],false,[0,1,5]),(211,[1,5,2,0,3,4],false,[2,1,4]),(212,[4,5,0,1,2,3],false,[0,1,5]),(222,[1,5,0,2,3,4],false,[2,1,4]),
    (178,[5,1,4,0,3,2],true,[1,0,5]),(212,[5,1,4,0,3,2],true,[1,0,5]),(179,[4,5,1,0,2,3],false,[0,0,5]),(212,[1,5,2,0,3,4],false,[2,0,4]),
    (268,[4,5,1,0,2,3],false,[0,1,0]),(267,[0,1,4,5,3,2],true,[0,0,0]),(211,[5,2,0,1,4,3],true,[1,2,4]),(222,[5,3,0,4,1,2],false,[0,2,1]),
    (212,[2,5,0,1,4,3],true,[0,2,4]),(223,[1,5,0,2,3,4],false,[2,0,4]),(267,[4,5,1,0,2,3],false,[0,0,0]),(266,[5,4,1,0,2,3],false,[0,0,0])]
def paired := half atlas w y


end
end Proof8

set_option maxHeartbeats 180000000
set_option maxRecDepth 22000

theorem flat_observable_eight_diagram_matches :
    Proof8.moves.all (Proof8.checkStep Proof8.reps) = true ∧
    FlatMoment.valid Proof8.reps Proof8.ids Proof8.paired = true := by
  constructor <;> decide +kernel
