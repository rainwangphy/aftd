import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinaryPeriodicProductCorner
import AFTD.Kb.Tcs.G

/-!
# binary_periodic_word_operator

Topic: elementary_number_theory   Node: e4e9a3b0b568

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Iterations of the parity split for the inverse corner of the half-filter.

An operator on binary functions of words substitutes two matrices of left shifts into a word and evaluates the upper right entry. After r+1 iterations every word of length at most 2^(r+1) has the same value as after r+3 iterations.
-/

namespace BinaryMoment
open Matrix Function
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

abbrev Data := List Bool → ZMod 2
def act (b : Bool) (v : Data × Data) : Data × Data :=
  if b then
    (fun w=>v.1 (w++[true])+v.2 w+v.2 (w++[false]),
     fun w=>v.1 (w++[false])+v.1 (w++[true])+v.2 (w++[true]))
  else
    (fun w=>v.1 (w++[false])+v.1 (w++[true])+v.2 (w++[true]),
     fun w=>v.1 (w++[false])+v.2 (w++[false])+v.2 (w++[true]))

def step (f : Data) (w : List Bool) := (w.foldr act (0,f)).1 []

variable {R : Type} [Ring R]
def block (x y : R) (b : Bool) : Matrix (Fin 2) (Fin 2) R :=
  if b then !![y,1+x;x+y,y] else !![x+y,y;x,x+y]

def word (x y : R) (w : List Bool) := (w.map fun b=>if b then y else x).prod
def series (l : R →+ ZMod 2) (x y : R) (w : List Bool) := l (word x y w)
def matL (l : R →+ ZMod 2) : Matrix (Fin 2) (Fin 2) R →+ ZMod 2 where
  toFun a:=l (a 0 1)
  map_zero' := by simp
  map_add' := by intros;simp

def pair (l : R →+ ZMod 2) (x y : R) (m : Matrix (Fin 2) (Fin 2) R) : Data × Data :=
  (fun w=>l (word x y w * m 0 1),fun w=>l (word x y w * m 1 1))

lemma actPair (l : R →+ ZMod 2) (x y : R) (b : Bool) (m : Matrix (Fin 2) (Fin 2) R) :
    act b (pair l x y m)=pair l x y (block x y b*m) := by
  cases b <;> apply Prod.ext <;> funext w <;>
    simp [act,pair,block,word,Matrix.mul_apply,Fin.sum_univ_two,add_mul,mul_add,mul_assoc,map_add] <;> abel

lemma stepSeries (l : R →+ ZMod 2) (x y : R) :
    step (series l x y)=series (matL l) (block x y false) (block x y true) := by
  have e (w : List Bool) : w.foldr act (0,series l x y)=
      pair l x y (word (block x y false) (block x y true) w) := by
    induction w with
    | nil => apply Prod.ext <;> funext t <;> simp [word,pair,series]
    | cons b w ih =>
      rw [List.foldr_cons,ih,actPair]
      cases b <;> simp only [word,List.map_cons,List.prod_cons,Bool.false_eq_true,if_false,if_true]
  funext w
  rw [step,e]
  simp only [pair,series,matL,AddMonoidHom.coe_mk,ZeroHom.coe_mk,word,List.map_nil,List.prod_nil,one_mul]

def sh (b : Bool) : Module.End (ZMod 2) Data where
  toFun f w:=f (w++[b])
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def obs (f : Data) : Module.End (ZMod 2) Data →+ ZMod 2 where
  toFun a:=a f []
  map_zero' := by simp
  map_add' := by intros;rfl

lemma realise (f : Data) : series (obs f) (sh false) (sh true)=f := by
  have e (w t : List Bool) : word (sh false) (sh true) w f t=f (t++w) := by
    induction w generalizing t with
    | nil => simp [word]
    | cons b w ih =>
      have u : word (sh false) (sh true) (b::w)=sh b*word (sh false) (sh true) w := by
        cases b <;> simp [word]
      rw [u]
      change word (sh false) (sh true) w f (t++[b])=_
      rw [ih,List.append_assoc,List.singleton_append]
  funext w
  change word (sh false) (sh true) w f []=f w
  rw [e,List.nil_append]

lemma binary : CharP (Module.End (ZMod 2) Data) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_ofNat,show (2:Module.End (ZMod 2) Data)=1+1 from one_add_one_eq_two.symm]
  ext f w
  change f w+f w=0
  exact BinaryCorner.twice _

end
end BinaryMoment

namespace BinaryMoment
open Matrix Function
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {R : Type} [Ring R]

def rule (n : ℕ) (x y : R) (b : Bool) : BinaryCorner.Rule R :=
  fun i j t =>
    (if (j.val+(if b then 0 else 2))%3=i.val then 0 else x+(if t then 1 else 0))+
    (if (j.val+(if b then 0 else 2)+n)%3=i.val then 0 else y)
def liftM (n : ℕ) (x y : R) (b : Bool) := BinaryCorner.build n (rule n x y b)
def val (n i j c : ℕ) (x y : R) :=
  (if (j+c)%3=i%3 then 0 else x+(if i < j then 1 else 0))+
  (if (j+c+n)%3=i%3 then 0 else y)
lemma liftEq (n : ℕ) (x y : R) (b : Bool) (i j : Fin n) :
    liftM n x y b i j=val n i.val j.val (if b then 0 else 2) x y := by
  simp only [liftM,BinaryCorner.build,of_apply,rule,BinaryCorner.pos,val,decide_eq_true_eq]
  have e (a : ℕ) : (j.val%3+a)%3=(j.val+a)%3:=by omega
  simp only [Nat.add_assoc,e]

lemma unitVal (x y : R) (b : Bool) :
    liftM 1 x y b 0 0=if b then y else x := by
  rw [liftEq];cases b <;> norm_num [val]

variable [CharP R 2]
lemma extVal (n i j c : ℕ) (hn : n%3≠0) (hi : i < n) (hj : j < n)
    (x y : R) (a b : Fin 2) :
    val n i j c (block x y false) (block x y true) a b =
      val (2*n) (i+n*a.val) (j+n*b.val) c x y := by
  have yy:=BinaryCorner.twice y
  have xx:=BinaryCorner.twice x
  have tri : (j+c)%3=i%3 ∨ (j+c+n)%3=i%3 ∨ (j+c+2*n)%3=i%3 := by
    have e : ∀ u v w : Fin 3, w.val≠0 → v.val=u.val ∨ (v.val+w.val)%3=u.val ∨ (v.val+2*w.val)%3=u.val := by decide +kernel
    have g:=e (BinaryCorner.pos i) (BinaryCorner.pos (j+c)) (BinaryCorner.pos n) hn
    simp only [BinaryCorner.pos] at g
    omega
  have b00 : (!![x+y,y;x,x+y] : Matrix (Fin 2) (Fin 2) R) 0 0=x+y := rfl
  have b01 : (!![x+y,y;x,x+y] : Matrix (Fin 2) (Fin 2) R) 0 1=y := rfl
  have b10 : (!![x+y,y;x,x+y] : Matrix (Fin 2) (Fin 2) R) 1 0=x := rfl
  have b11 : (!![x+y,y;x,x+y] : Matrix (Fin 2) (Fin 2) R) 1 1=x+y := rfl
  have c00 : (!![y,1+x;x+y,y] : Matrix (Fin 2) (Fin 2) R) 0 0=y := rfl
  have c01 : (!![y,1+x;x+y,y] : Matrix (Fin 2) (Fin 2) R) 0 1=1+x := rfl
  have c10 : (!![y,1+x;x+y,y] : Matrix (Fin 2) (Fin 2) R) 1 0=x+y := rfl
  have c11 : (!![y,1+x;x+y,y] : Matrix (Fin 2) (Fin 2) R) 1 1=y := rfl
  have cancelL (u v : R) : u+(u+v)=v:=by rw [←add_assoc,BinaryCorner.twice,zero_add]
  have cancelR (u v : R) : u+(v+u)=v:=by rw [add_comm v u,cancelL]
  have cases2 (i : Fin 2) : i=0 ∨ i=1 := by omega
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
    simp only [val,block,Bool.false_eq_true,if_false,if_true,Matrix.add_apply,Matrix.zero_apply,
      Matrix.one_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.zero_eta,Fin.isValue,
      Fin.val_zero,Fin.val_one,mul_zero,mul_one,add_zero] <;>
    split_ifs <;> first | omega | simp only [Matrix.add_apply,Matrix.zero_apply,Matrix.one_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Fin.isValue,Fin.zero_eta,if_neg zero_ne_one,if_neg one_ne_zero,
      if_true,b00,b01,b10,b11,c00,c01,c10,c11,zero_add,add_zero] <;>
      first | rfl | (simp only [cancelL,cancelR,add_comm,add_left_comm,add_assoc,yy,xx,zero_add,add_zero]) | skip

lemma coord {n : ℕ} (i : Fin n) (a : Fin 2) :
    (finProdFinEquiv (a,i)).val=i.val+n*a.val := rfl

lemma coincide (n : ℕ) (hn : n%3≠0) (x y : R) (w : List Bool)
    (i j : Fin n) (a b : Fin 2) :
    (w.map (liftM n (block x y false) (block x y true))).prod i j a b =
    (w.map (liftM (2*n) x y)).prod (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j)) := by
  induction w generalizing i a with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases e:i=j <;> simp [e,Matrix.one_apply]
  | cons t w ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply,Matrix.sum_apply]
    rw [←finProdFinEquiv.sum_comp]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro d _
    rw [ih d k,liftEq,liftEq,coord,coord]
    rw [extVal _ _ _ _ hn i.isLt d.isLt]

end
end BinaryMoment

namespace BinaryMoment
open Matrix Function
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

def start (n : ℕ) : Fin (2^n) := ⟨0,by positivity⟩
def last (n : ℕ) : Fin (2^n) := ⟨2^n-1,Nat.sub_lt (by positivity) (by decide)⟩
lemma nonzero (r : ℕ) : 2^r%3≠0 := by
  intro h
  have a : 3 ∣ 2^r:=Nat.dvd_iff_mod_eq_zero.mpr h
  exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow a)

lemma comp {R : Type} [Ring R] [CharP R 2] (r : ℕ) (l : R →+ ZMod 2)
    (x y : R) (w : List Bool) :
    (step^[r] (series l x y)) w=
       l ((w.map (liftM (2^r) x y)).prod (start r) (last r)) := by
  induction r generalizing R with
  | zero =>
    rw [iterate_zero_apply,series]
    change _=l ((w.map (liftM 1 x y)).prod 0 0)
    congr 1
    induction w with
    | nil => simp [word]
    | cons b w ih =>
      rw [List.map_cons,List.prod_cons,Matrix.mul_apply,Fintype.sum_unique]
      change word x y (b::w)=liftM 1 x y b 0 0*(w.map (liftM 1 x y)).prod 0 0
      rw [unitVal,←ih]
      simp [word]
  | succ r ih =>
    rw [iterate_succ_apply,stepSeries,ih]
    change l (((w.map (liftM (2^r) (block x y false) (block x y true))).prod (start r) (last r)) 0 1)=_
    rw [coincide _ (nonzero r)]
    have e : finProdFinEquiv ((1:Fin 2),last r)=
        (⟨2*2^r-1,Nat.sub_lt (by positivity) (by decide)⟩ : Fin (2*2^r)) := by
      ext
      rw [coord]
      simp only [last,Fin.val_one,mul_one]
      have : 0 < 2^r:=by positivity
      omega
    rw [e]
    have z : finProdFinEquiv ((0:Fin 2),start r)=(⟨0,by positivity⟩ : Fin (2*2^r)) := by
      ext;rw [coord];simp [start]
    rw [z]
    let atN (m : ℕ) (hm : 0 < m):=(w.map (liftM m x y)).prod ⟨0,hm⟩ ⟨m-1,by omega⟩
    change l (atN (2*2^r) (by positivity)) = l (atN (2^(r+1)) (by positivity))
    simp only [pow_succ']

lemma same {R : Type} [Ring R] [CharP R 2] (r : ℕ) (l : R →+ ZMod 2)
    (x y : R) (w : List Bool) (hw : w.length ≤ 2^(r+1)) :
    (step^[r+1+2] (series l x y)) w=(step^[r+1] (series l x y)) w := by
  let n:=2^(r+1)
  have g : rule (4*n) x y=rule n x y := by
    funext b i j t
    unfold rule
    rw [show (j.val+(if b then 0 else 2)+4*n)%3=(j.val+(if b then 0 else 2)+n)%3 by omega]
  have e:=binary_periodic_product_corner r (w.map (rule n x y)) (by simpa using hw)
  have h : ∀ (m : ℕ) (hm : 0 < m), (w.map (fun b => BinaryCorner.build m (rule n x y b))).prod
      ⟨0,hm⟩ ⟨m-1,by omega⟩ = (w.map (rule n x y) |>.map (BinaryCorner.build m)).prod
      ⟨0,hm⟩ ⟨m-1,by omega⟩ := by intros;rw [List.map_map];rfl
  rw [comp,comp]
  let atN (m : ℕ) (hm : 0 < m):=(w.map (liftM m x y)).prod ⟨0,hm⟩ ⟨m-1,by omega⟩
  change l (atN (2^(r+1+2)) (by positivity))=l (atN n (by unfold n;positivity))
  simp only [show 2^(r+1+2)=4*n by unfold n;rw [pow_add,mul_comm];rfl]
  have eq : liftM (4*n) x y=fun b=> BinaryCorner.build (4*n) (rule n x y b) := by
    funext b;unfold liftM;rw [g]
  unfold atN
  rw [eq]
  apply congrArg l
  rw [h]
  change _=(w.map (fun b=>BinaryCorner.build n (rule n x y b))).prod ⟨0,by unfold n;positivity⟩
    ⟨n-1,by have : 0 < n := by unfold n;positivity
            omega⟩
  rw [h]
  exact e

end
end BinaryMoment

theorem binary_periodic_word_operator (r : ℕ) (f : BinaryMoment.Data)
    (w : List Bool) (hw : w.length ≤ 2^(r+1)) :
    (BinaryMoment.step^[r+1+2] f) w=(BinaryMoment.step^[r+1] f) w := by
  letI : CharP (Module.End (ZMod 2) BinaryMoment.Data) 2:=BinaryMoment.binary
  simpa only [BinaryMoment.realise] using BinaryMoment.same r (BinaryMoment.obs f) (BinaryMoment.sh false) (BinaryMoment.sh true) w hw
