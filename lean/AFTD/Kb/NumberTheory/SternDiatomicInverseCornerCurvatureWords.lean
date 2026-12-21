import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthDifference
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicMomentDoubling
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta

/-!
# stern_diatomic_inverse_corner_curvature_words

Topic: elementary_number_theory   Node: 6133db9349bd

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

There are three fixed lists of words with natural coefficients, of lengths 17, 34 and 75. For every m and a≥4 let C be DiatomicBatch.corner 8 m, G(t) the change in C₁₁ from t to t+2, and S the second difference of C from a+4 to a+8 at step two. The linear combinations of DiatomicBatch.moment 8 m a given by the three lists are respectively 2(S₀₀−16C₁₁(a+4)+G(a+2)−G(a+3)), 2(S₀₁+S₁₁) and S₁₁ modulo 512.
-/

namespace DiatomicAccel
open DiatomicSlots DiatomicState DiatomicBatch Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {n m a : ℕ}
def hpair (x y : V 8 n) : DiatomicSlots.R := x ⬝ᵥ (K 8 n *ᵥ y)
lemma flip (x y : V 8 n) : hpair x y=hpair y x := by
  have g : (K 8 n)ᵀ=K 8 n := by ext i j;simp [K,add_comm i.val j.val]
  rw [hpair,hpair,dotProduct_mulVec,←mulVec_transpose,g,dotProduct_comm]
lemma combine (hn : Reg 8 n) (c : Bool) (x y : V 8 n) :
    hpair (step c x) y=x ⬝ᵥ (A 8 n c.toNat *ᵥ y) := by
  have g : (A 8 n c.toNat)ᵀ=A 8 n c.toNat := by ext i j;simp [A,add_comm i.val j.val]
  rw [flip,hpair,step,hn.mul,dotProduct_mulVec,←mulVec_transpose,g,dotProduct_comm]
lemma moveStep (hn : Reg 8 n) (c : Bool) (x y : V 8 n) :
    hpair (step c x) y=hpair x (step c y) := by
  rw [combine hn,hpair,step,hn.mul]
lemma pushRun (hn : Reg 8 n) (w : List Bool) (x y : V 8 n) :
    hpair (run w x) y=hpair x (run w.reverse y) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.reverse_cons,run_append,run,ih,moveStep hn]
    rfl
def seedV (m a : ℕ) := DiatomicState.solve (unitV 8 (zeroI m a))
lemma unitPair (x : V 8 (order m a)) : hpair x (seedV m a)=x (zeroI m a) := by
  have e : unitV 8 (zeroI m a)=Pi.single (zeroI m a) 1 := by
    funext i;simp [unitV,Pi.single_apply]
  rw [hpair,seedV,(regOrd ..).mul,e,dotProduct_single,mul_one]
lemma revM (m a : ℕ) (w : List Bool) : moment 8 m a w.reverse=moment 8 m a w := by
  change run w.reverse.reverse (seedV m a) (zeroI m a) = run w.reverse (seedV m a) (zeroI m a)
  rw [List.reverse_reverse,←unitPair (run w (seedV m a)),pushRun (regOrd ..),flip,unitPair]
abbrev Table := List (List Bool × ℕ)
def mass (m a : ℕ) (T : Table) : DiatomicSlots.R :=
  (T.map fun p=> (p.2:DiatomicSlots.R)*moment 8 m a p.1).sum
def indexC (p : Row) (w : List Bool) := slot (p w.length) (pos w.reverse)
def tree (p : Row) : ℕ → List Bool → Table
  | 0,_ => []
  | d+1,w => (w,indexC p w)::(tree p d (false::w) ++ tree p d (true::w))
lemma unfoldTree (m a : ℕ) (p : Row) (d : ℕ) (w : List Bool) :
    mass m a (tree p d w) =
    see (zeroI m a) d (fun t=>DiatomicSlots.get p (w.reverse++t)) (run w.reverse (seedV m a)) := by
  induction d generalizing w with
  | zero => simp [mass,tree,see]
  | succ d ih =>
    rw [tree,see]
    have e (b : Bool) : mass m a (tree p d (b::w)) =
        see (zeroI m a) d (fun t=>DiatomicSlots.get p (w.reverse++b::t))
          (step b (run w.reverse (seedV m a))) := by
      rw [ih,List.reverse_cons,run_append]
      simp only [List.append_assoc,List.singleton_append]
      rfl
    have subT (t u : Table) : mass m a ((w,indexC p w)::(t++u)) =
        (indexC p w:DiatomicSlots.R)*moment 8 m a w + (mass m a t + mass m a u) := by
      simp only [mass,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rw [subT,e,e,←add_assoc,List.append_nil]
    simp only [indexC,DiatomicSlots.get,DiatomicSlots.read,value,List.length_reverse]
    rfl
def cap (w : List Bool) := 2^(9-w.length)
lemma remM (h : 4≤a) (m : ℕ) (w : List Bool) (c : ℕ) :
    ((c % cap w : ℕ):DiatomicSlots.R)*moment 8 m a w=(c:DiatomicSlots.R)*moment 8 m a w := by
  have hh : 8+1 ≤ 2^a := le_trans (by decide : 8+1 ≤ 2^4) (Nat.pow_le_pow_right (by decide) h)
  have hv : (2:DiatomicSlots.R)^w.length ∣ moment 8 m a w:=obsDiv w hh _ rfl _
  have z : (cap w:DiatomicSlots.R)*moment 8 m a w=0 := by
    obtain ⟨t,ht⟩:=hv
    rw [ht,cap,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,←pow_add,
      show (2:DiatomicSlots.R)^(9-w.length+w.length)=0 from zeroPow 8 _ (by omega),zero_mul]
  have e:=congrArg (fun u:ℕ => (u:DiatomicSlots.R)*moment 8 m a w) (Nat.mod_add_div c (cap w))
  simpa only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,mul_left_comm (cap w:DiatomicSlots.R) _ (moment 8 m a w),z,mul_zero,add_zero] using e
def put (w : List Bool) (c : ℕ) : Table → Table
  | [] => [(w,c)]
  | (u,b)::t => if w=u then (w,c+b)::t else (u,b)::put w c t
def wrap (p : List Bool × ℕ) (t : Table) :=
  let w:=p.1
  let c:=p.2 % cap w
  if c=0 then t else put (if w.reverse < w then w.reverse else w) c t
def pack (t : Table) := t.foldr wrap []
def cut (t : Table) := t.filterMap fun p=>
  if p.2 % cap p.1 = 0 then none else some (p.1,p.2 % cap p.1)
lemma mCons (w : List Bool) (b : ℕ) (t : Table) :
    mass m a ((w,b)::t)=(b:DiatomicSlots.R)*moment 8 m a w+mass m a t := rfl
lemma mPut (w : List Bool) (b : ℕ) (t : Table) :
    mass m a (put w b t)=(b:DiatomicSlots.R)*moment 8 m a w+mass m a t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨u,c⟩
    rw [put,mCons]
    split
    · subst u;rw [mCons,Nat.cast_add,add_mul,add_assoc]
    · rw [mCons,ih,add_left_comm]
lemma mPack (h : 4≤a) (m : ℕ) (t : Table) :
    mass m a (pack t)=mass m a t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨w,c⟩
    change mass m a (wrap (w,c) (pack t))=_
    rw [mCons,←remM h m w c]
    dsimp only [wrap]
    split
    · rename_i e
      rw [e,Nat.cast_zero,zero_mul,zero_add,ih]
    · rw [mPut,ih]
      split
      · rw [revM]
      · rfl
lemma mCut (h : 4≤a) (m : ℕ) (t : Table) :
    mass m a (cut t)=mass m a t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨w,c⟩
    rw [mCons,←remM h m w c]
    unfold cut at *
    by_cases e : c % cap w = 0 <;> simp only [List.filterMap_cons,e,if_true,if_false,Nat.cast_zero,zero_mul,zero_add,mCons,ih]

def twiceR (p : Row) : Row := fun d=>plus (2^d) (p d) (p d)
lemma obsTwice (m a : ℕ) (p : Row) : obs m a (twiceR p)=obs m a p+obs m a p := by
  have e : DiatomicSlots.get (twiceR p)=DiatomicSlots.get p+DiatomicSlots.get p := by
    funext v
    exact valPlus _ _ _ _ (posLt v)
  rw [obs,e,addP]
  rfl
def acc (u v : Bool) := (act 9)^[4] (delta 9 (delta 9 (seed u v)))
def joinR (p q : Row) : Row := fun d=>plus (2^d) (p d) (q d)
def diffR (p q : Row) : Row := fun d=>minus (2^d) (p d) (q d)
lemma joinV (m a : ℕ) (p q : Row) : obs m a (joinR p q)=obs m a p+obs m a q := by
  have e : DiatomicSlots.get (joinR p q)=DiatomicSlots.get p+DiatomicSlots.get q := by
    funext v
    exact valPlus _ _ _ _ (posLt v)
  rw [obs,e,addP]
  rfl
lemma diffV (m a : ℕ) (p q : Row) : obs m a (diffR p q)=obs m a p-obs m a q := by
  have e : DiatomicSlots.get (diffR p q)=DiatomicSlots.get p-DiatomicSlots.get q := by
    funext v
    exact valMinus _ _ _ _ (posLt v)
  rw [obs,e,subP]
  rfl
def largeR (p : Row) := twiceR (twiceR (twiceR (twiceR p)))
lemma largeV (m a : ℕ) (p : Row) : obs m a (largeR p)=16*obs m a p := by
  simp only [largeR,obsTwice]
  ring
def drift (m a : ℕ) := DiatomicBatch.corner 8 m (a+2) 1 1-DiatomicBatch.corner 8 m a 1 1
def driftR (t : ℕ) := (act 9)^[t] (delta 9 (seed true true))
lemma driftV (h : 4≤a) (t : ℕ) : obs m a (driftR t)=drift m (a+t) := by
  rw [driftR,riseN h,obsDelta (by omega),start (by omega),start (by omega)]
  rfl
def matrix (u v : Bool) :=
  if u then acc u v
  else if v then twiceR (joinR (acc false true) (acc true true))
  else twiceR (diffR (joinR (diffR (acc false false)
    (largeR ((act 9)^[4] (seed true true)))) (driftR 2)) (driftR 3))
def listed (u v : Bool) := cut (pack (tree (matrix u v) 9 []))
def bend (m a : ℕ) (i j : Fin 2) :=
    (DiatomicBatch.corner 8 m (a+4) i j - DiatomicBatch.corner 8 m (a+2) i j) -
    (DiatomicBatch.corner 8 m (a+2) i j - DiatomicBatch.corner 8 m a i j)
lemma valueAcc (h : 4≤a) (u v : Bool) :
    obs m a (acc u v) = bend m (a+4) ⟨u.toNat,by cases u <;> decide⟩
      ⟨v.toNat,by cases v <;> decide⟩ := by
  rw [acc,riseN h,obsDelta (by omega),obsDelta (by omega),obsDelta (by omega),
    start (by omega),start (by omega),start (by omega)]
  rfl
lemma fromTable (h : 4≤a) (u v : Bool) : mass m a (listed u v) = obs m a (matrix u v) := by
  rw [listed,mCut h,mPack h,unfoldTree]
  rfl
end
end DiatomicAccel
namespace DiatomicAccel
open DiatomicSlots
set_option maxRecDepth 22000
set_option maxHeartbeats 5600000
def termsA : Table := [
    ([false,true,true,true],16),
    ([true,true,true],8),
    ([true,false,true,true],16),
    ([false,true,true],48),
    ([true,true],48),
    ([false,true,false,true],16),
    ([true,false,true],16),
    ([false,false,false,true],16),
    ([false,false,true],48),
    ([true],96),
    ([false,true,true,false],16),
    ([false,false,true,false],16),
    ([false,true,false],16),
    ([false,false,false],24),
    ([false,false],64),
    ([false],128),
    ([],320)]
lemma okA : listed false false=termsA := by decide +kernel
lemma evalA {m a : ℕ} (h : 4≤a) :
    mass m a termsA = 2*(bend m (a+4) 0 0-16*DiatomicBatch.corner 8 m (a+4) 1 1 +
      drift m (a+2) - drift m (a+3)) := by
  rw [←okA,fromTable h]
  simp only [matrix,Bool.false_eq_true,if_false,obsTwice,joinV,diffV,
    largeV,driftV h,valueAcc h,riseN h]
  rw [start (by omega)]
  have e : (⟨Bool.false.toNat,by decide⟩:Fin 2)=0:=rfl
  have g : (⟨Bool.true.toNat,by decide⟩:Fin 2)=1:=rfl
  simp only [e,g]
  ring
end DiatomicAccel
namespace DiatomicAccel
open DiatomicSlots
set_option maxRecDepth 22000
set_option maxHeartbeats 5600000
def termsB : Table := [
    ([true,true,true,true,true],8),
    ([false,true,true,true,true],8),
    ([true,true,true,true],24),
    ([true,false,true,true,true],8),
    ([false,true,true,true],8),
    ([true,true,true],48),
    ([true,true,false,true,true],12),
    ([false,true,false,true,true],8),
    ([true,false,true,true],8),
    ([false,false,false,true,true],8),
    ([false,true,true],32),
    ([true,true],64),
    ([true,false,true,false,true],4),
    ([false,false,true,false,true],8),
    ([false,true,false,true],24),
    ([true,false,true],48),
    ([false,true,false,false,true],8),
    ([true,false,false,false,true],12),
    ([false,false,false,true],8),
    ([false,false,true],16),
    ([false,true],96),
    ([true],128),
    ([false,true,true,true,false],4),
    ([false,false,true,true,false],8),
    ([false,true,false,true,false],8),
    ([false,false,false,true,false],8),
    ([false,false,true,false],24),
    ([false,true,false],32),
    ([false,false,true,false,false],8),
    ([false,false,false,false,false],12),
    ([false,false,false,false],8),
    ([false,false,false],16),
    ([false,false],32),
    ([],256)]
lemma okB : listed false true=termsB := by decide +kernel
lemma evalB {m a : ℕ} (h : 4≤a) :
    mass m a termsB = 2*(bend m (a+4) 0 1+bend m (a+4) 1 1) := by
  rw [←okB,fromTable h]
  simp only [matrix,Bool.false_eq_true,if_false,if_true,obsTwice,joinV,valueAcc h]
  have e : (⟨Bool.false.toNat,by decide⟩:Fin 2)=0:=rfl
  have g : (⟨Bool.true.toNat,by decide⟩:Fin 2)=1:=rfl
  simp only [e,g]
  ring
end DiatomicAccel
namespace DiatomicAccel
set_option maxRecDepth 22000
set_option maxHeartbeats 5600000
def termsC : Table := [
    ([true,true,true,true,true,true,true],2),
    ([true,true,true,true,true,true],6),
    ([false,true,true,true,true,true],2),
    ([true,true,true,true,true],1),
    ([true,false,true,true,true,true],2),
    ([false,true,true,true,true],6),
    ([true,true,true,true],2),
    ([true,true,false,true,true,true],6),
    ([false,true,false,true,true,true],2),
    ([true,false,true,true,true],4),
    ([false,false,false,true,true,true],6),
    ([false,false,true,true,true],14),
    ([true,true,true],28),
    ([false,true,true,false,true,true],4),
    ([true,true,false,true,true],3),
    ([true,false,true,false,true,true],6),
    ([false,false,true,false,true,true],2),
    ([false,true,false,true,true],12),
    ([true,true,false,false,true,true],4),
    ([false,true,false,false,true,true],6),
    ([true,false,false,true,true],6),
    ([true,true,false,false,false,true,true],2),
    ([true,false,false,false,true,true],2),
    ([false,false,false,false,true,true],4),
    ([false,false,false,true,true],14),
    ([false,false,true,true],8),
    ([true,true],88),
    ([true,false,true,true,true,false,true],2),
    ([false,true,true,true,false,true],6),
    ([false,false,true,true,false,true],2),
    ([false,true,true,false,true],6),
    ([true,false,true,false,true,false,true],2),
    ([true,false,true,false,true],1),
    ([true,false,false,true,false,true],2),
    ([false,false,false,true,false,true],2),
    ([false,true,false,true],28),
    ([true,false,true],56),
    ([false,true,true,false,false,true],6),
    ([true,false,false,true,false,false,true],2),
    ([false,false,true,false,false,true],4),
    ([false,true,false,false,true],2),
    ([true,false,false,true],22),
    ([false,true,false,false,false,true],2),
    ([true,false,false,false,true],14),
    ([true,false,false,false,false,true],2),
    ([false,false,false,false,false,true],2),
    ([false,false,false,false,true],10),
    ([false,false,false,true],4),
    ([false,false,true],24),
    ([false,true],32),
    ([true],64),
    ([false,false,true,true,true,false],6),
    ([false,true,true,true,false],10),
    ([false,true,true,false,true,true,false],2),
    ([false,true,false,true,true,false],6),
    ([false,false,true,true,false],6),
    ([false,true,true,false],4),
    ([false,true,false,true,false,true,false],2),
    ([false,false,true,false,true,false],2),
    ([false,true,false,true,false],7),
    ([false,true,false,false,false,true,false],2),
    ([false,false,false,false,true,false],2),
    ([false,false,true,false],24),
    ([false,true,false],36),
    ([false,false,true,true,true,false,false],2),
    ([false,false,true,true,false,false],2),
    ([false,false,false,true,false,false],2),
    ([false,false,true,false,false],5),
    ([false,false,false,false,false,false,false],2),
    ([false,false,false,false,false],11),
    ([false,false,false,false],6),
    ([false,false,false],8),
    ([false,false],24),
    ([false],144),
    ([],384)]
lemma okC : listed true true=termsC := by decide +kernel
lemma evalC {m a : ℕ} (h : 4≤a) :
    mass m a termsC = bend m (a+4) 1 1 := by
  rw [←okC,fromTable h]
  exact valueAcc h true true
end DiatomicAccel

theorem stern_diatomic_inverse_corner_curvature_words :
    ∃ U V W : List (List Bool × ℕ), U.length=17 ∧ V.length=34 ∧ W.length=75 ∧
    ∀ m a : ℕ, 4≤a →
      let C:=DiatomicBatch.corner 8 m
      let G:=fun t=>C (t+2) 1 1-C t 1 1
      let S:=fun i j=>(C (a+8) i j-C (a+6) i j)-(C (a+6) i j-C (a+4) i j)
      let M:=fun T : List (List Bool × ℕ)=>
        (T.map fun p=> (p.2:ZMod 512)*DiatomicBatch.moment 8 m a p.1).sum
      M U=2*(S 0 0-16*C (a+4) 1 1+G (a+2)-G (a+3)) ∧
      M V=2*(S 0 1+S 1 1) ∧ M W=S 1 1 := by
  refine ⟨DiatomicAccel.termsA,DiatomicAccel.termsB,DiatomicAccel.termsC,rfl,rfl,rfl,?_⟩
  intro m a h
  exact ⟨DiatomicAccel.evalA h,DiatomicAccel.evalB h,DiatomicAccel.evalC h⟩
