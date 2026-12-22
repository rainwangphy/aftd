import AFTD.Prelude
import AFTD.Kb.Tcs.PetrialLogConcave
import AFTD.Kb.Tcs.PetrialNullityPolyLeafRec
import AFTD.Kb.Tcs.PetrialNullityPolyCoeffEqPetrialCoeff
import AFTD.Kb.Tcs.PetrialNullityPolyMulOfCut
import AFTD.Kb.Tcs.Op1239SubcubicTransferInduction
import AFTD.Kb.Tcs.PetrialLogConcaveOfCardLeOne
import AFTD.Kb.Tcs.PetrialCoeffEqZeroOfGtCard
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PetrialCoeff
import AFTD.Kb.Tcs.PetrialNullityPoly

/-!
# op_1239_subcubic_tree_six_branch_vertices_log_concave

Topic: combinatorics   Node: 19655b53b1e0

Provenance: formalization of a published result. Source: GH-2, part (b), follow-up to arXiv:2611.07503 Problem 16, https://github.com/rainwangphy/aftd-platform/issues/2 . Written proof and integer certificate in https://github.com/tomato414941/truth-mines/blob/00d945de9c/experiments/partial-petrial-trees/SUBDIVISIONS.md , opening claim. Arbitrary order and unrestricted degree-two paths.

For every finite type V with decidable equality and every simple graph T on V with decidable adjacency, if T is a tree, T has maximum degree at most three, and the number of vertices of T of degree exactly three is at most six, then T has a log-concave partial Petrial polynomial (petrial_log_concave T).
-/

open Polynomial
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
namespace BranchCert
noncomputable section

abbrev Q := Polynomial ℕ
abbrev Vec := List ℕ

def val : Vec → Q
  | [] => 0
  | a::s => C a + X * val s

def plus : Vec → Vec → Vec
  | [],t => t
  | a::s,[] => a::s
  | a::s,b::t => (a+b) :: plus s t

def scale (a : ℕ) : Vec → Vec := List.map (a * ·)

def shift : Vec → Vec
  | [] => []
  | a::t => 0::a::t

@[simp] lemma val_shift (v : Vec) : val (shift v) = X * val v := by
  cases v <;> simp [val,shift]

def times : Vec → Vec → Vec
  | [],_ => []
  | a::s,t => plus (scale a t) (shift (times s t))

@[simp] lemma val_plus (a b : Vec) : val (plus a b) = val a + val b := by
  induction a generalizing b with
  | nil => simp [plus,val]
  | cons a s ih =>
    cases b with
    | nil => simp [plus,val]
    | cons b t => simp only [plus,val,map_add,ih]; ring

@[simp] lemma val_scale (a : ℕ) (s : Vec) : val (scale a s) = C a * val s := by
  induction s with
  | nil => simp [scale,val]
  | cons b t ih =>
    change val ((a*b)::scale a t) = _
    rw [val,val,ih,map_mul]
    ring

@[simp] lemma val_times (s t : Vec) : val (times s t) = val s * val t := by
  induction s with
  | nil => simp [times,val]
  | cons a s ih =>
    simp only [times,val_plus,val_scale,val_shift,val,ih]
    ring

abbrev W := Vec × Vec
def tip : W := ([1],[1])
def up (p : W) : W := (plus p.1 (scale 2 p.2),p.1)
def merge (p q : W) : W :=
  let a := times p.1 q.1
  (plus a (scale 2 (plus (plus (times p.1 q.2) (times p.2 q.1))
                         (0 :: times p.2 q.2))),a)
def out (p : W) : Vec := plus (up p).1 (0 :: p.1)

lemma vup (p : W) : val (up p).1 = val p.1 + 2*val p.2 := by
  simp [up]
lemma vmerge (p q : W) : val (merge p q).1 =
    val p.1*val q.1 + 2*(val p.1*val q.2+val p.2*val q.1+X*val p.2*val q.2) := by
  simp [merge,val,mul_assoc]
lemma vout (p : W) : val (out p) = val p.1 + 2*val p.2 + X*val p.1 := by
  simp [out,vup,val]

def zeroes (s : Vec) : Bool := s.all (· == 0)
lemma vhead (s : Vec) : (val s).coeff 0 = s.headD 0 := by
  cases s <;> simp [val,List.headD]

lemma vtail (s : Vec) : (val s).divX = val s.tail := by
  ext n
  cases s <;> simp [val,coeff_divX]

lemma vzero (s : Vec) (e : zeroes s) : val s=0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp [zeroes] at e
    rw [val,e.1,ih (by simpa [zeroes] using e.2)]
    simp

end
end BranchCert

open Polynomial
namespace BranchCert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
abbrev Pair := Q × Q
def U (p : Pair) : Pair := (p.1+2*p.2,p.1)
def F (p q : Pair) : Pair :=
  (p.1*q.1+2*(p.1*q.2+p.2*q.1+X*p.2*q.2),p.1*q.1)
-- A free edge applies U any number of times. The second-order identity
-- rec2 reduces additive claims to the first two lengths.
def walk : ℕ → Pair → Pair
  | 0,p => p
  | n+1,p => walk n (U p)

lemma U_add (p q : Pair) : U (p+q)=U p+U q := by
  ext1 <;> simp [U] <;> ring
lemma F_add (p q r : Pair) : F (p+q) r=F p r+F q r := by
  ext1 <;> simp [F] <;> ring
lemma F_comm (p q : Pair) : F p q=F q p := by
  ext1 <;> simp [F] <;> ring
lemma walk_add (n : ℕ) (p q : Pair) : walk n (p+q)=walk n p+walk n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => rw [walk,walk,walk,U_add,ih]
lemma rec2 (n : ℕ) (p : Pair) : walk (n+2) p = walk (n+1) p + (walk n p + walk n p) := by
  have e : U (U p) = U p + (p+p) := by ext1 <;> simp [U] <;> ring
  rw [walk,walk,e,walk_add,walk_add,walk]
lemma walk_succ (n : ℕ) (p : Pair) : walk (n+1) p=U (walk n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (U p)

inductive Tree where
  | leaf
  | join (s t : Tree)
  | step (s : Tree)
  | free (s : Tree)
deriving DecidableEq

def Runs (b : Bool) : Tree → Pair → Prop
  | .leaf,p => p=(1,1)
  | .join s t,p => ∃ a c, Runs b s a ∧ Runs b t c ∧ p=F a c
  | .step s,p => ∃ a, Runs b s a ∧ p=U a
  | .free s,p => ∃ a n, Runs b s a ∧ (b=true → n≤1) ∧ p=walk n a

def Linear (R : Pair → Prop) : Prop := ∀ a b, R a → R b → R (a+b)
lemma interp (s : Tree) {p : Pair} (h : Runs false s p) {R : Pair → Prop}
    (add : Linear R) (small : ∀ p, Runs true s p → R p) : R p := by
  induction s generalizing p R with
  | leaf => exact small p (by simpa [Runs] using h)
  | step s ih =>
    rw [Runs] at h
    obtain ⟨a,g,rfl⟩ := h
    refine ih g (R:=fun p => R (U p)) (fun a b x y => ?_) ?_
    · dsimp only;rw [U_add];exact add _ _ x y
    exact fun a ha => small _ (by rw [Runs];exact ⟨a,ha,rfl⟩)
  | join s t ih ig =>
    rw [Runs] at h
    obtain ⟨a,b,g,f,rfl⟩ := h
    refine ih g (R:=fun p => R (F p b)) (fun a c x y => ?_) ?_
    · dsimp only;rw [F_add];exact add _ _ x y
    intro c hc
    refine ig f (R:=fun p => R (F c p)) (fun d e x y => ?_) ?_
    · dsimp only;rw [F_comm,F_add,F_comm d,F_comm e];exact add _ _ x y
    exact fun d hd => small _ (by rw [Runs]; exact ⟨c,d,hc,hd,rfl⟩)
  | free s ih =>
    rw [Runs] at h
    obtain ⟨a,n,g,h0,rfl⟩ := h
    clear h0
    refine ih g (R:=fun p => R (walk n p)) (fun c d x y => ?_) ?_
    · dsimp only;rw [walk_add];exact add _ _ x y
    intro c hc
    induction n using Nat.strong_induction_on with
    | h n hn =>
      by_cases e : n≤1
      · exact small _ (by rw [Runs]; exact ⟨c,n,hc,fun _ => e,rfl⟩)
      obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
      rw [rec2]
      exact add _ _ (hn (k+1) (by omega)) (add _ _ (hn k (by omega)) (hn k (by omega)))

-- Follow the word of left and right turns to one free edge.
-- Replace it by its shortest realization or require one additional step.
def narrow (late : Bool) : Tree → List ℕ → Tree
  | .free s,[] => if late then .free (.step s) else s
  | .free s,d::r => .free (narrow late s (d::r))
  | .step s,r => .step (narrow late s r)
  | .join s t,d::r => if d=0 then .join (narrow late s r) t else .join s (narrow late t r)
  | s,_ => s

lemma narrowing (s : Tree) (r : List ℕ) (p : Pair) (h : Runs false s p) :
    Runs false (narrow false s r) p ∨ Runs false (narrow true s r) p := by
  induction s generalizing p r with
  | leaf => exact .inl (by simpa [narrow] using h)
  | join s t ih ig =>
    cases r with
    | nil => exact .inl h
    | cons d r =>
      rw [Runs] at h
      obtain ⟨a,b,g,f,rfl⟩ := h
      by_cases e : d=0
      · simp only [narrow,e,if_true,Runs]
        rcases ih r _ g with q|q
        · exact .inl ⟨a,b,q,f,rfl⟩
        exact .inr ⟨a,b,q,f,rfl⟩
      simp only [narrow,e,if_false,Runs]
      rcases ig r _ f with q|q
      · exact .inl ⟨a,b,g,q,rfl⟩
      exact .inr ⟨a,b,g,q,rfl⟩
  | step s ih =>
    rw [Runs] at h
    obtain ⟨a,g,rfl⟩ := h
    simp only [narrow,Runs]
    rcases ih r _ g with q|q
    · exact .inl ⟨a,q,rfl⟩
    exact .inr ⟨a,q,rfl⟩
  | free s ih =>
    rw [Runs] at h
    obtain ⟨a,n,g,f,rfl⟩ := h
    cases r with
    | nil =>
      cases n with
      | zero => exact .inl g
      | succ n =>
        right
        simp only [narrow,if_true,Runs]
        exact ⟨U a,n,⟨a,g,rfl⟩,fun e => Bool.false_ne_true e |>.elim,rfl⟩
    | cons d r =>
      simp only [narrow,Runs]
      rcases ih (d::r) _ g with q|q
      · exact .inl ⟨a,n,q,f,rfl⟩
      exact .inr ⟨a,n,q,f,rfl⟩
end
end BranchCert

open Polynomial Finset
namespace BranchCert
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def geo (t l : ℕ) := (t^l-1)/(t-1)

lemma geo_id {t : ℕ} (ht : 2 ≤ t) (l : ℕ) : geo t l * (t-1) + 1 = t^l := by
  rw [geo,←Nat.geomSum_eq ht]
  simpa only [Nat.sub_add_cancel (show 1 ≤ t by omega)] using geom_sum_mul_add (t-1) l

lemma geo_add {t : ℕ} (ht : 2 ≤ t) (l k : ℕ) :
    geo t (l+k) = geo t l + t^l * geo t k := by
  apply Nat.eq_of_mul_eq_mul_right (show 0<t-1 by omega)
  apply Nat.add_right_cancel (m:=1)
  rw [geo_id ht,pow_add]
  have e := congrArg (t^l * ·) (geo_id ht k)
  nlinarith only [e,geo_id ht l]

lemma geo_one {t : ℕ} (ht : 2 ≤ t) : geo t 1 = 1 := by
  rw [geo,pow_one,Nat.div_self (show 0<t-1 by omega)]

lemma geo_mul {t l : ℕ} (ht : 2 ≤ t) (hl : 0<l) (j : ℕ) :
    geo t l * geo (t^l) j = geo t (l*j) := by
  have hh : 2 ≤ t^l := ht.trans (Nat.le_self_pow (by omega) _)
  apply Nat.eq_of_mul_eq_mul_right (show 0<t-1 by omega)
  rw [mul_right_comm,show geo t l * (t-1) = t^l-1 by have := geo_id ht l;omega,mul_comm,
      show geo (t^l) j * (t^l-1) = (t^l)^j-1 by have := geo_id hh j;omega,← pow_mul]
  have := geo_id ht (l*j)
  omega

-- Pack a rectangular family of coefficient vectors in base t.
-- Each coefficient of P contains l digits. The i-th is the corresponding
-- coefficient of p. Evaluating at one bounds all coefficients at once.
-- The prefix bound rules out carries. In products, the second block
-- uses stride t^l, making every ordered pair of digits a separate slot.
structure Slot (t l i m : ℕ) (P p : Q) : Prop where
  full : P.eval 1 ≤ m*geo t l
  part : p.eval 1 ≤ m
  at_digit : ∃ L H : Q, P = L + C (t^i) * (p+C t*H) ∧ L.eval 1 ≤ m*geo t i

variable {t l i m j n k : ℕ} {P p R r : Q}

lemma Slot.single (ht : 2 ≤ t) (P : Q) (h : P.eval 1 ≤ m) : Slot t 1 0 m P P :=
  ⟨by simpa [geo_one ht] using h,h,0,0,by simp,by simp⟩

lemma Slot.add (a : Slot t l i m P p) (b : Slot t l i n R r) :
    Slot t l i (m+n) (P+R) (p+r) := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  obtain ⟨U,V,f,h⟩ := b.at_digit
  refine ⟨by rw [eval_add,add_mul];exact Nat.add_le_add a.full b.full,
    by rw [eval_add];exact Nat.add_le_add a.part b.part,L+U,H+V,?_,?_⟩
  · rw [e,f];ring
  rw [eval_add,add_mul]
  exact Nat.add_le_add g h

lemma Slot.scale (a : Slot t l i m P p) (x : Q) (hx : x.eval 1 ≤ n) :
    Slot t l i (n*m) (x*P) (x*p) := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  refine ⟨by rw [eval_mul,mul_assoc];exact Nat.mul_le_mul hx a.full,
    by rw [eval_mul];exact Nat.mul_le_mul hx a.part,x*L,x*H,?_,?_⟩
  · rw [e];ring
  rw [eval_mul,mul_assoc]
  exact Nat.mul_le_mul hx g

lemma Slot.inc (a : Slot t l i m P p) (h : m ≤ n) : Slot t l i n P p := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  exact ⟨a.full.trans (Nat.mul_le_mul_right _ h),a.part.trans h,L,H,e,
    g.trans (Nat.mul_le_mul_right _ h)⟩

lemma Slot.prod (a : Slot t l i m P p) (b : Slot (t^l) k j n R r)
    (ht : 2 ≤ t) (hi : i<l) :
    Slot t (l*k) (l*j+i) (m*n) (P*R) (p*r) := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  obtain ⟨U,V,f,h⟩ := b.at_digit
  obtain ⟨q,hq⟩ : ∃ q, l=i+1+q := ⟨l-(i+1),by omega⟩
  have pp : C (t^l) = (C (t^i) * C t * C (t^q) : Q) := by
    rw [← map_mul,← map_mul,←pow_succ,←pow_add,←hq]
  have mul (k : ℕ) : m*geo t l * (n*geo (t^l) k) = m*n*geo t (l*k) := by
    rw [←geo_mul ht (by omega)]
    ring
  refine ⟨by rw [eval_mul,←mul];exact Nat.mul_le_mul a.full b.full,
    by rw [eval_mul];exact Nat.mul_le_mul a.part b.part,
    P*U + C (t^(l*j))*(L*r),H*r+P*C (t^q)*V,?_,?_⟩
  · rw [f,← pow_mul,pow_add,map_mul,pp,e];ring
  rw [eval_add,eval_mul,eval_mul,eval_C,eval_mul,geo_add ht]
  have d := Nat.mul_le_mul a.full h
  rw [mul] at d
  calc
    _ ≤ m*n*geo t (l*j) + t^(l*j)*(m*geo t i*n) :=
      Nat.add_le_add d (Nat.mul_le_mul_left _ (Nat.mul_le_mul g b.part))
    _ = _ := by ring

lemma Slot.front (a : Slot t l i m P p) (b : R.eval 1 ≤ m*geo t l)
    (ht : 2 ≤ t) (hi : i<l) : Slot t (l+l) i m (P+C (t^l)*R) p := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  obtain ⟨q,hq⟩ : ∃ q, l=i+1+q := ⟨l-(i+1),by omega⟩
  refine ⟨?_,a.part,L,H+C (t^q)*R,?_,g⟩
  · rw [eval_add,eval_mul,eval_C,geo_add ht]
    exact (Nat.add_le_add a.full (Nat.mul_le_mul_left _ b)).trans_eq (by ring)
  rw [e,show C (t^l) = (C (t^i)*C t*C (t^q) : Q) by
    rw [←map_mul,←map_mul,←pow_succ,←pow_add,←hq]]
  ring

lemma Slot.back (a : Slot t l i m R r) (b : P.eval 1 ≤ m*geo t l)
    (ht : 2 ≤ t) : Slot t (l+l) (l+i) m (P+C (t^l)*R) r := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  refine ⟨?_,a.part,P+C (t^l)*L,H,?_,?_⟩
  · rw [eval_add,eval_mul,eval_C,geo_add ht]
    exact (Nat.add_le_add b (Nat.mul_le_mul_left _ a.full)).trans_eq (by ring)
  · rw [e,pow_add,map_mul];ring
  rw [eval_add,eval_mul,eval_C,geo_add ht]
  exact (Nat.add_le_add b (Nat.mul_le_mul_left _ g)).trans_eq (by ring)
end
end BranchCert

open Polynomial Finset
namespace BranchCert
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def base : ℕ := 2^96
def half : ℕ := 2^95
lemma base_ge : 2 ≤ base := by decide
lemma base_eq : base=2*half := by decide
lemma geo_lt (i : ℕ) : (base-1) * geo base i < base^i := by
  rw [mul_comm]
  have e := geo_id base_ge i
  omega

-- A high guard bit in each 96-bit digit tests the inequalities together.
-- The checked lemma proves that no borrow can fake a passing digit.
def mask (l : ℕ) := half * geo base l
def compareAll (l X Y : ℕ) : Bool :=
  decide (Y ≤ mask l + X) && ((mask l + X - Y) &&& mask l == mask l)

lemma top_add (i u v : ℕ) (h : u<base^(i+1)) :
    (u+base^(i+1)*v).testBit (96*i+95) = u.testBit (96*i+95) := by
  let k := 96*i+95
  have b : base^(i+1)=2^(k+1) := by unfold base k;rw [←pow_mul];congr 1
  have e : (u+base^(i+1)*v)%2^(k+1)=u := by
    rw [←b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have g := Nat.testBit_mod_two_pow (u+base^(i+1)*v) (k+1) k
  rw [e,decide_eq_true (Nat.lt_succ_self k),Bool.true_and] at g
  exact g.symm

lemma diffbit (i u v w z : ℕ) (hu : u<base^(i+1)) (h : w≤u)
    (g : u-w < base^i*half) (ge : w+base^(i+1)*z ≤ u+base^(i+1)*v) :
    (u+base^(i+1)*v - (w+base^(i+1)*z)).testBit (96*i+95) = false := by
  have e : z≤v := by
    by_contra! q
    have t := Nat.mul_le_mul_left (base^(i+1)) q
    rw [Nat.mul_succ] at t
    omega
  rw [show u+base^(i+1)*v - (w+base^(i+1)*z) = u-w+base^(i+1)*(v-z) by
    rw [Nat.mul_sub];have := Nat.mul_le_mul_left (base^(i+1)) e;omega]
  rw [top_add i _ _ (by omega)]
  apply Nat.testBit_lt_two_pow
  simpa only [base,half,←pow_mul,←pow_add] using g

def Digit (i m X x : ℕ) : Prop := x ≤ m ∧
  ∃ L H, X=L+base^i*x+base^(i+1)*H ∧ L ≤ m*geo base i

lemma Digit.add {i m n X Y x y : ℕ} (a : Digit i m X x) (b : Digit i n Y y) :
    Digit i (m+n) (X+Y) (x+y) := by
  obtain ⟨e,L,H,rfl,h⟩ := a
  obtain ⟨f,R,K,rfl,g⟩ := b
  exact ⟨Nat.add_le_add e f,L+R,H+K,by ring,by rw [add_mul];exact Nat.add_le_add h g⟩

lemma Digit.scale {i m X x : ℕ} (a : Digit i m X x) (c : ℕ) :
    Digit i (c*m) (c*X) (c*x) := by
  obtain ⟨e,L,H,rfl,h⟩ := a
  exact ⟨Nat.mul_le_mul_left c e,c*L,c*H,by ring,by rw [mul_assoc];exact Nat.mul_le_mul_left c h⟩

lemma checked {l i m n X Y x y : ℕ} (hi : i<l)
    (a : Digit i m X x) (b : Digit i n Y y) (hm : m<half) (hn : n<half)
    (check : compareAll l X Y) : y ≤ x := by
  obtain ⟨ex,L,H,rfl,h⟩ := a
  obtain ⟨ey,R,K,rfl,g⟩ := b
  let J := geo base (l-(i+1))
  have mask_eq : mask l = mask i + base^i*half + base^(i+1)*(half*J) := by
    unfold mask
    have e := geo_add base_ge (i+1) (l-(i+1))
    rw [Nat.add_sub_of_le hi,geo_add base_ge i 1,geo_one base_ge] at e
    rw [e];unfold J;ring
  have ml : mask i + L < base^i := by
    unfold mask
    apply lt_of_le_of_lt _ (geo_lt i)
    have hle : half+m ≤ base-1 := by have := base_eq;omega
    exact (Nat.add_le_add_left h _).trans (by rw [←add_mul];exact Nat.mul_le_mul_right _ hle)
  have mr : R ≤ mask i :=
    g.trans (Nat.mul_le_mul_right _ hn.le)
  have top : (mask l).testBit (96*i+95) = true := by
    have e : base^i*half=2^(96*i+95) := by unfold base half;rw [←pow_mul,pow_add]
    have hh : 0<half := by decide
    have d := Nat.mul_le_mul_left (base^i) hh
    change base^i*1 ≤ base^i*half at d
    rw [mul_one] at d
    have q : base^(i+1)=base^i*half*2 := by rw [pow_succ,base_eq];ring
    rw [mask_eq,top_add i _ _ (by omega)]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    · omega
    rw [pow_succ];omega
  simp only [compareAll,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
  have c := congrArg (fun n : ℕ => n.testBit (96*i+95)) check.2
  simp only [Nat.testBit_and,top,Bool.and_true] at c
  by_contra! bad
  have h1 := Nat.mul_le_mul_left (base^i) bad
  rw [Nat.mul_succ] at h1
  have h2 := Nat.mul_le_mul_left (base^i) (ey.trans hn.le)
  have q : base^(i+1)=base^i*half*2 := by rw [pow_succ,base_eq];ring
  have eq : mask l + (L+base^i*x+base^(i+1)*H) =
      mask i+L+base^i*x+base^i*half+base^(i+1)*(half*J+H) := by rw [mask_eq]; ring
  have ch := check.1
  rw [eq] at c ch
  have f := diffbit i _ _ _ _ (by omega) (by omega) (by omega) ch
  exact Bool.false_ne_true (f.symm.trans c)

lemma coeff_bound (P : Q) (k : ℕ) : P.coeff k ≤ P.eval 1 := by
  rw [eval_eq_sum]
  by_cases hk : k ∈ P.support
  · simpa only [Polynomial.sum,one_pow,mul_one] using
      (Finset.single_le_sum (f:=fun i => P.coeff i * 1^i)
        (fun _ _ => Nat.zero_le _) hk)
  rw [notMem_support_iff.mp hk];exact Nat.zero_le _

lemma Slot.digit {l i m : ℕ} {P p : Q} (a : Slot base l i m P p) (k : ℕ) :
    Digit i m (P.coeff k) (p.coeff k) := by
  obtain ⟨L,H,e,g⟩ := a.at_digit
  refine ⟨(coeff_bound p k).trans a.part,L.coeff k,H.coeff k,?_,(coeff_bound L k).trans g⟩
  rw [e,coeff_add,coeff_C_mul,coeff_add,coeff_C_mul,pow_succ];ring
end
end BranchCert

open Polynomial
namespace BranchCert
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def width : Tree → ℕ
  | .leaf => 1
  | .step s => width s
  | .free s => width s+width s
  | .join s t => width s*width t

def bound : Tree → ℕ
  | .leaf => 1
  | .step s => 3*bound s
  | .free s => 3*bound s
  | .join s t => 7*(bound s*bound t)

def appendUp (t : ℕ) (p : W) : W :=
  (plus p.1 (scale t (up p).1),plus p.2 (scale t p.1))
def packed : Tree → ℕ → W
  | .leaf,_ => tip
  | .step s,t => up (packed s t)
  | .free s,t => appendUp (t^width s) (packed s t)
  | .join s r,t => merge (packed s t) (packed r (t^width s))

def Holds (t l i m : ℕ) (w : W) (p : Pair) :=
  Slot t l i m (val w.1) p.1 ∧ Slot t l i m (val w.2) p.2
variable {t l i m j n k : ℕ} {w v : W} {p q : Pair}
lemma Holds.up (h : Holds t l i m w p) : Holds t l i (3*m) (BranchCert.up w) (U p) := by
  have b := h.2.scale (2:Q) (n:=2) (by simp)
  refine ⟨?_,h.1.inc (by omega)⟩
  rw [vup]
  exact (h.1.add b).inc (by omega)

lemma Holds.fork (a : Holds t l i m w p) (b : Holds (t^l) k j n v q)
    (ht : 2 ≤ t) (hi : i<l) :
    Holds t (l*k) (l*j+i) (7*(m*n)) (merge w v) (F p q) := by
  have ac := a.1.prod b.1 ht hi
  have ad := a.1.prod b.2 ht hi
  have bc := a.2.prod b.1 ht hi
  have bd := (a.2.prod b.2 ht hi).scale X (n:=1) (by simp)
  have h := ((ad.add bc).add bd).scale (2:Q) (n:=2) (by simp)
  refine ⟨?_,?_⟩
  · rw [vmerge]
    simp only [F,mul_assoc]
    exact (ac.add h).inc (by omega)
  change Slot _ _ _ _ (val (times w.1 v.1)) _
  rw [val_times]
  exact ac.inc (by omega)

lemma Holds.left (a : Holds t l i m w p) (ht : 2 ≤ t) (hi : i<l) :
    Holds t (l+l) i (3*m) (appendUp (t^l) w) p := by
  have z := a.up
  simp only [Holds,appendUp,val_plus,val_scale]
  exact ⟨(a.1.inc (show m ≤ 3*m by omega)).front z.1.full ht hi,
    (a.2.inc (show m ≤ 3*m by omega)).front z.2.full ht hi⟩
lemma Holds.right (a : Holds t l i m w p) (ht : 2 ≤ t) :
    Holds t (l+l) (l+i) (3*m) (appendUp (t^l) w) (U p) := by
  have z := a.up
  simp only [Holds,appendUp,val_plus,val_scale]
  exact ⟨z.1.back (a.1.inc (show m ≤ 3*m by omega)).full ht,
    z.2.back (a.2.inc (show m ≤ 3*m by omega)).full ht⟩

lemma Holds.out (a : Holds t l i m w p) :
    Slot t l i (4*m) (val (BranchCert.out w)) (p.1+2*p.2+X*p.1) := by
  rw [vout,← vup]
  exact (a.up.1.add (a.1.scale X (n:=1) (by simp))).inc (by omega)

lemma represent (s : Tree) (p : Pair) (h : Runs true s p) (t : ℕ) (ht : 2 ≤ t) :
    ∃ i<width s, Holds t (width s) i (bound s) (packed s t) p := by
  induction s generalizing t p with
  | leaf =>
    rw [Runs] at h
    subst p
    refine ⟨0,by simp [width],?_⟩
    simp only [Holds,packed,tip,val,add_zero,mul_zero,map_one,width,bound]
    exact ⟨Slot.single ht _ (by simp),Slot.single ht _ (by simp)⟩
  | step s ih =>
    rw [Runs] at h
    obtain ⟨p,h,rfl⟩ := h
    obtain ⟨i,hi,g⟩ := ih p h t ht
    exact ⟨i,hi,g.up⟩
  | free s ih =>
    rw [Runs] at h
    obtain ⟨p,n,h,hn,rfl⟩ := h
    obtain ⟨i,hi,g⟩ := ih p h t ht
    have e : n=0 ∨ n=1 := by have := hn rfl;omega
    rw [width]
    rcases e with rfl|rfl
    · exact ⟨i,by omega,g.left ht hi⟩
    exact ⟨width s+i,by omega,g.right ht⟩
  | join s r ih ig =>
    rw [Runs] at h
    obtain ⟨p,q,h,g,rfl⟩ := h
    obtain ⟨i,hi,a⟩ := ih p h t ht
    have ht' : 2 ≤ t^width s := ht.trans (Nat.le_self_pow (by omega) _)
    obtain ⟨j,hj,b⟩ := ig q g _ ht'
    refine ⟨width s*j+i,?_,a.fork b ht hi⟩
    rw [width]
    have e := Nat.mul_le_mul_left (width s) hj
    rw [Nat.mul_succ] at e
    omega
end
end BranchCert

open Polynomial
namespace BranchCert
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500

abbrev Weights := List (ℕ × ℕ)
-- The weights (a,b) certify the linear inequality
-- b²*c[k] + a²*c[k+2] ≤ 2*a*b*c[k+1]. The remaining tail must vanish.
def cert (l m : ℕ) : Weights → Vec → Bool
  | [],s => s.tail.tail.all (· == 0)
  | (a,b)::w,s =>
    decide (0<a ∧ 0<b ∧ (b*b+a*a)*m<half ∧ 2*a*b*m<half) &&
    compareAll l (2*a*b*s.tail.headD 0)
      (b*b*s.headD 0+a*a*s.tail.tail.headD 0) && cert l m w s.tail

inductive Plan where
  | pass (w : Weights)
  | cut (r : List ℕ) (x y : Plan)
def verify : Plan → Tree → Bool
  | .pass w,s => cert (width s) (4*bound s) w (out (packed s base))
  | .cut r x y,s => verify x (narrow false s r) && verify y (narrow true s r)
end
end BranchCert

open Polynomial
namespace BranchCert
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
def good : Weights → Q → Prop
  | [],P => ∀ k, P.coeff (k+2)=0
  | (a,b)::w,P => b*b*P.coeff 0 + a*a*P.coeff 2 ≤ 2*a*b*P.coeff 1 ∧ good w P.divX
def positive (w : Weights) : Prop := ∀ ab ∈ w, 0<ab.1 ∧ 0<ab.2

lemma cert_pos (w : Weights) (s : Vec) (l m : ℕ) (c : cert l m w s) : positive w := by
  induction w generalizing s with
  | nil => simp [positive]
  | cons ab w ih =>
    obtain ⟨a,b⟩ := ab
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at c
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨c.1.1.1,c.1.1.2.1⟩
    exact ih _ c.2 _ hp

lemma cert_good (w : Weights) (s : Vec) (l m i : ℕ) (hi : i<l) (c : cert l m w s)
    (P : Q) (e : ∀ k, Digit i m ((val s).coeff k) (P.coeff k)) : good w P := by
  induction w generalizing s P with
  | nil =>
    rw [good]
    intro k
    have f := e (k+2)
    rw [←coeff_divX,←coeff_divX,vtail,vtail,vzero _ c,coeff_zero] at f
    obtain ⟨_,a,b,h,_⟩ := f
    have hp : 0<base^i := Nat.pow_pos (by unfold base;decide)
    by_contra! q
    have hq := Nat.mul_pos hp (Nat.pos_of_ne_zero q)
    omega
  | cons ab w ih =>
    obtain ⟨a,b⟩ := ab
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at c
    rw [good]
    constructor
    · have d := (e 1).scale (2*a*b)
      have f := ((e 0).scale (b*b)).add ((e 2).scale (a*a))
      rw [←coeff_divX (p:=val s) (n:=0),vtail,vhead] at d
      rw [vhead,←coeff_divX (p:=val s) (n:=1),vtail,←coeff_divX (p:=val s.tail) (n:=0),vtail,vhead] at f
      apply checked hi d f c.1.1.2.2.2 _ c.1.2
      rw [←add_mul]
      exact c.1.1.2.2.1
    refine ih _ c.2 _ (fun k => ?_)
    simpa only [←vtail,coeff_divX] using e (k+1)

lemma good.add {P R : Q} {w : Weights} (h : good w P) (g : good w R) : good w (P+R) := by
  induction w generalizing P R with
  | nil =>
    rw [good] at *
    intro k
    rw [coeff_add,h,g,add_zero]
  | cons ab w ih =>
    obtain ⟨a,b⟩ := ab
    rw [good] at *
    refine ⟨?_,?_⟩
    · simp only [coeff_add,mul_add]
      linarith only [h.1,g.1]
    rw [divX_add]
    exact ih h.2 g.2

lemma amgm (a b c x y : ℕ) (hx : 0<x) (hy : 0<y)
    (h : y*y*a + x*x*c ≤ 2*x*y*b) : a*c ≤ b^2 := by
  have k (u v : ℕ) : 4*u*v ≤ (u+v)^2 := by
    rcases le_total u v with g|g
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
      nlinarith
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
    nlinarith
  have q : (2*x*y)^2*(a*c) ≤ (2*x*y)^2*b^2 := by
    calc
      _ = 4*(y*y*a)*(x*x*c) := by ring
      _ ≤ (y*y*a+x*x*c)^2 := k _ _
      _ ≤ (2*x*y*b)^2 := Nat.pow_le_pow_left h _
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left q (by positivity)

def Concave (P : Q) := ∀ k, P.coeff k * P.coeff (k+2) ≤ P.coeff (k+1)^2
lemma good.lc {P : Q} {w : Weights} (h : good w P) (pos : positive w) : Concave P := by
  intro k
  induction w generalizing P k with
  | nil =>
    rw [good] at h
    rw [h,mul_zero]
    exact Nat.zero_le _
  | cons ab w ih =>
    obtain ⟨a,b⟩ := ab
    rw [good] at h
    cases k with
    | zero =>
      have e := pos (a,b) (by simp)
      exact amgm _ _ _ a b e.1 e.2 h.1
    | succ k =>
      simpa only [coeff_divX] using ih h.2 (fun b hb => pos b (List.mem_cons_of_mem _ hb)) k

def finish (p : Pair) := p.1+2*p.2+X*p.1
def Safe (s : Tree) := ∀ p, Runs false s p → Concave (finish p)

lemma verify_safe (x : Plan) (s : Tree) (h : verify x s) : Safe s := by
  induction x generalizing s with
  | cut r x y ih ig =>
    rw [verify,Bool.and_eq_true] at h
    intro p g
    exact (narrowing s r p g).elim (ih _ h.1 p) (ig _ h.2 p)
  | pass w =>
    rw [verify] at h
    intro p g
    refine good.lc (w:=w) ?_ (cert_pos _ _ _ _ h)
    refine interp s g (R:=fun p => good w (finish p)) ?_ ?_
    · intro a b ha hb
      rw [show finish (a+b) = finish a+finish b by simp [finish];ring]
      exact ha.add hb
    intro a ha
    obtain ⟨i,hi,f⟩ := represent _ _ ha _ base_ge
    exact cert_good _ _ _ _ _ hi h _ f.out.digit
end
end BranchCert

open Polynomial
namespace BranchCert
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
-- Plant the tree below one external leaf. Each fork has unordered children.
-- Exhaustiveness, including both possible child orders, is checked below.
def sh0_0 : Tree := (.free .leaf)
def sh1_0 : Tree := (.free (.join sh0_0 sh0_0))
def sh2_0 : Tree := (.free (.join sh0_0 sh1_0))
def sh3_0 : Tree := (.free (.join sh0_0 sh2_0))
def sh3_1 : Tree := (.free (.join sh1_0 sh1_0))
def sh4_0 : Tree := (.free (.join sh0_0 sh3_0))
def sh4_1 : Tree := (.free (.join sh0_0 sh3_1))
def sh4_2 : Tree := (.free (.join sh1_0 sh2_0))
def sh5_0 : Tree := (.free (.join sh0_0 sh4_0))
def sh5_1 : Tree := (.free (.join sh0_0 sh4_1))
def sh5_2 : Tree := (.free (.join sh0_0 sh4_2))
def sh5_3 : Tree := (.free (.join sh1_0 sh3_0))
def sh5_4 : Tree := (.free (.join sh1_0 sh3_1))
def sh5_5 : Tree := (.free (.join sh2_0 sh2_0))
def sh6_0 : Tree := (.free (.join sh0_0 sh5_0))
def sh6_1 : Tree := (.free (.join sh0_0 sh5_1))
def sh6_2 : Tree := (.free (.join sh0_0 sh5_2))
def sh6_3 : Tree := (.free (.join sh0_0 sh5_3))
def sh6_4 : Tree := (.free (.join sh0_0 sh5_4))
def sh6_5 : Tree := (.free (.join sh0_0 sh5_5))
def sh6_6 : Tree := (.free (.join sh1_0 sh4_0))
def sh6_7 : Tree := (.free (.join sh1_0 sh4_1))
def sh6_8 : Tree := (.free (.join sh1_0 sh4_2))
def sh6_9 : Tree := (.free (.join sh2_0 sh3_0))
def sh6_10 : Tree := (.free (.join sh2_0 sh3_1))

def shapes : ℕ → List Tree
  | 0 => [sh0_0]
  | 1 => [sh1_0]
  | 2 => [sh2_0]
  | 3 => [sh3_0,sh3_1]
  | 4 => [sh4_0,sh4_1,sh4_2]
  | 5 => [sh5_0,sh5_1,sh5_2,sh5_3,sh5_4,sh5_5]
  | 6 => [sh6_0,sh6_1,sh6_2,sh6_3,sh6_4,sh6_5,sh6_6,sh6_7,sh6_8,sh6_9,sh6_10]
  | _ => []

lemma exhaustive : ∀ n : Fin 6, ∀ m : Fin 6, n.val + m.val ≤ 5 →
    ∀ s ∈ shapes n.val, ∀ t ∈ shapes m.val,
      Tree.free (.join s t) ∈ shapes (n.val+m.val+1) ∨
      Tree.free (.join t s) ∈ shapes (n.val+m.val+1) := by decide +kernel

def Member (n : ℕ) (A B : Q) := n ≤ 6 → ∃ s ∈ shapes n, Runs false s (A,B)

lemma start : Member 0 1 1 := by
  intro _
  refine ⟨sh0_0,by simp [shapes],?_⟩
  rw [sh0_0,Runs]
  exact ⟨(1,1),0,rfl,by simp,rfl⟩

lemma all_free : ∀ n : Fin 7, ∀ s ∈ shapes n.val,
    (match s with | .free _ => true | _ => false) = true := by decide +kernel

lemma extend (n : ℕ) (A B : Q) (h : Member n A B) : Member n (A+2*B) A := by
  intro e
  obtain ⟨s,mem,g⟩ := h e
  have b := all_free ⟨n,by omega⟩ s mem
  refine ⟨s,mem,?_⟩
  cases s <;> try contradiction
  rw [Runs] at g ⊢
  obtain ⟨a,k,h,_,f⟩ := g
  refine ⟨a,k+1,h,by simp,?_⟩
  rw [walk_succ,← f]
  rfl

lemma combine (n m : ℕ) (A B E D : Q) (h : Member n A B) (g : Member m E D) :
    Member (n+m+1) (A*E+2*(A*D+B*E+X*B*D)) (A*E) := by
  intro e
  obtain ⟨s,hs,f⟩ := h (by omega)
  obtain ⟨t,ht,j⟩ := g (by omega)
  change ∃ u ∈ shapes (n+m+1), Runs false u (F (A,B) (E,D))
  have a := exhaustive ⟨n,by omega⟩ ⟨m,by omega⟩ (by simp;omega) s hs t ht
  rcases a with a|a
  · refine ⟨.free (.join s t),a,?_⟩
    rw [Runs]
    exact ⟨_,0,by rw [Runs];exact ⟨_,_,f,j,rfl⟩,by simp,rfl⟩
  refine ⟨.free (.join t s),a,?_⟩
  rw [F_comm,Runs]
  exact ⟨_,0,by rw [Runs];exact ⟨_,_,j,f,rfl⟩,by simp,rfl⟩
end
end BranchCert

open Polynomial
namespace BranchCert
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
-- The search for these weights is recorded in AFTD experiment 73772.
-- The kernel checks every split, weight and arithmetic bound independently.
def cert0_0 : Plan := (.pass [])
lemma safe0_0 : Safe sh0_0 :=
  verify_safe cert0_0 _ (by decide +kernel)

def cert1_0 : Plan := (.pass [(1,1)])
lemma safe1_0 : Safe sh1_0 :=
  verify_safe cert1_0 _ (by decide +kernel)

def cert2_0 : Plan := (.pass [(1,1),(5,1)])
lemma safe2_0 : Safe sh2_0 :=
  verify_safe cert2_0 _ (by decide +kernel)

def cert3_0 : Plan := (.cut [1] (.pass [(1,1),(4,1)]) (.pass [(1,1),(4,1),(14,1)]))
lemma safe3_0 : Safe sh3_0 :=
  verify_safe cert3_0 _ (by decide +kernel)

def cert3_1 : Plan := (.cut [0] (.pass [(1,1),(4,1)]) (.pass [(1,1),(4,1),(14,1)]))
lemma safe3_1 : Safe sh3_1 :=
  verify_safe cert3_1 _ (by decide +kernel)

def cert4_0 : Plan := (.cut [1] (.pass [(1,1),(3,1),(10,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(9,1)]) (.cut [1,1,1] (.pass [(1,1),(3,1),(7,1)]) (.pass [(1,1),(3,1),(7,1),(15,1)]))))
lemma safe4_0 : Safe sh4_0 :=
  verify_safe cert4_0 _ (by decide +kernel)

def cert4_1 : Plan := (.cut [1] (.pass [(1,1),(3,1),(14,1)]) (.cut [1,0] (.pass [(1,1),(3,1),(10,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(8,1)]) (.pass [(1,1),(3,1),(7,1),(15,1)]))))
lemma safe4_1 : Safe sh4_1 :=
  verify_safe cert4_1 _ (by decide +kernel)

def cert4_2 : Plan := (.cut [0] (.pass [(1,1),(3,1),(10,1)]) (.cut [1] (.pass [(1,1),(3,1),(9,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(7,1)]) (.pass [(1,1),(3,1),(7,1),(15,1)]))))
lemma safe4_2 : Safe sh4_2 :=
  verify_safe cert4_2 _ (by decide +kernel)

def cert5_0 : Plan := (.cut [1] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(3,1),(7,1)]) (.cut [1,1,1,1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(16,1)]))) (.cut [1,1,1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(16,1)]))) (.cut [1,1] (.pass [(1,1),(3,1),(6,1),(19,1)]) (.cut [1,1,1] (.pass [(1,1),(3,1),(6,1),(16,1)]) (.cut [1,1,1,1] (.pass [(1,1),(3,1),(5,1),(12,1)]) (.pass [(1,1),(3,1),(5,1),(10,1),(21,1)])))))
lemma safe5_0 : Safe sh5_0 :=
  verify_safe cert5_0 _ (by decide +kernel)

def cert5_1 : Plan := (.cut [1] (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(3,1),(7,1)]) (.pass [(1,1),(3,1),(7,1),(18,1)])) (.cut [1,1,0] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(17,1)]))) (.cut [1,1] (.pass [(1,1),(3,1),(7,1),(15,1)]) (.cut [1,1,0] (.pass [(1,1),(3,1),(6,1),(15,1)]) (.cut [1,1,1] (.pass [(1,1),(3,1),(6,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])))))
lemma safe5_1 : Safe sh5_1 :=
  verify_safe cert5_1 _ (by decide +kernel)

def cert5_2 : Plan := (.cut [1] (.cut [1,0] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(3,1),(7,1)]) (.pass [(1,1),(3,1),(7,1),(15,1)])) (.cut [1,1,1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(15,1)]))) (.pass [(1,1),(3,1),(7,1),(18,1)])) (.cut [1,0] (.pass [(1,1),(3,1),(7,1),(18,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(6,1),(15,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])))))
lemma safe5_2 : Safe sh5_2 :=
  verify_safe cert5_2 _ (by decide +kernel)

def cert5_3 : Plan := (.cut [0] (.cut [1] (.cut [1,1] (.pass [(1,1),(3,1),(7,1)]) (.cut [1,1,1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(16,1)]))) (.cut [1,1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(16,1)]))) (.cut [1] (.pass [(1,1),(3,1),(6,1),(19,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(6,1),(16,1)]) (.cut [1,1,1] (.pass [(1,1),(3,1),(5,1),(12,1)]) (.pass [(1,1),(3,1),(5,1),(10,1),(21,1)])))))
lemma safe5_3 : Safe sh5_3 :=
  verify_safe cert5_3 _ (by decide +kernel)

def cert5_4 : Plan := (.cut [0] (.cut [1] (.cut [1,0] (.pass [(1,1),(3,1),(7,1)]) (.pass [(1,1),(3,1),(7,1),(18,1)])) (.cut [1,0] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(17,1)]))) (.cut [1] (.pass [(1,1),(3,1),(7,1),(15,1)]) (.cut [1,0] (.pass [(1,1),(3,1),(6,1),(15,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(6,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])))))
lemma safe5_4 : Safe sh5_4 :=
  verify_safe cert5_4 _ (by decide +kernel)

def cert5_5 : Plan := (.cut [0] (.cut [0,1] (.cut [1] (.pass [(1,1),(3,1),(7,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(16,1)]))) (.pass [(1,1),(3,1),(6,1),(19,1)])) (.cut [0,1] (.cut [1] (.pass [(1,1),(3,1),(6,1)]) (.pass [(1,1),(3,1),(6,1),(16,1)])) (.cut [1] (.pass [(1,1),(3,1),(6,1),(16,1)]) (.cut [1,1] (.pass [(1,1),(3,1),(5,1),(12,1)]) (.pass [(1,1),(3,1),(5,1),(10,1),(21,1)])))))
lemma safe5_5 : Safe sh5_5 :=
  verify_safe cert5_5 _ (by decide +kernel)

def cert6_0 : Plan := (.cut [1] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(20,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(20,1)]) (.cut [1,1,1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)])))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.cut [1,1,1,1,1] (.pass [(1,1),(2,1),(5,1),(9,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))))) (.cut [1,1] (.cut [1,1,1] (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]))) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)]))) (.cut [1,1,1] (.cut [1,1,1,1] (.cut [1,1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])) (.cut [1,1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)]) (.cut [1,1,1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_0 : Safe sh6_0 :=
  verify_safe cert6_0 _ (by decide +kernel)

def cert6_1 : Plan := (.cut [1] (.cut [1,1] (.cut [1,1,1] (.cut [1,1,1,0] (.pass [(1,1),(2,1),(5,1),(65,3)]) (.pass [(1,1),(2,1),(5,1),(14,1)])) (.cut [1,1,1,0] (.pass [(1,1),(2,1),(5,1),(19,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)])))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1,1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)])))) (.cut [1,1] (.cut [1,1,1] (.cut [1,1,1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(11,1),(157,6)])) (.cut [1,1,1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)])))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]) (.cut [1,1,1,0] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_1 : Safe sh6_1 :=
  verify_safe cert6_1 _ (by decide +kernel)

def cert6_2 : Plan := (.cut [1] (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])))) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))))) (.cut [1,1] (.cut [1,1,0] (.cut [1,1,1] (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(19,1)])) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1),(53,2)]) (.pass [(1,1),(2,1),(5,1),(10,1),(25,1)]))) (.cut [1,1,0] (.cut [1,1,1] (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(23,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_2 : Safe sh6_2 :=
  verify_safe cert6_2 _ (by decide +kernel)

def cert6_3 : Plan := (.cut [1] (.cut [1,0] (.cut [1,1] (.cut [1,1,1] (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(65,3)]) (.pass [(1,1),(2,1),(5,1),(12,1)])) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(18,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(19,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])))) (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)])))) (.cut [1,0] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)]))) (.cut [1,1] (.cut [1,1,1] (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])) (.pass [(1,1),(2,1),(5,1),(10,1),(25,1)])) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1,0] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_3 : Safe sh6_3 :=
  verify_safe cert6_3 _ (by decide +kernel)

def cert6_4 : Plan := (.cut [1] (.cut [1,0] (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(2,1),(6,1),(12,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(19,1)]))) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(21,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])))) (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(11,1),(26,1)])) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]))))) (.cut [1,0] (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(11,1),(26,1)])) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)])))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(20,1)]) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1,0] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_4 : Safe sh6_4 :=
  verify_safe cert6_4 _ (by decide +kernel)

def cert6_5 : Plan := (.cut [1] (.cut [1,0] (.cut [1,0,1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(19,1)])) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])))) (.cut [1,0,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]))))) (.cut [1,0] (.cut [1,0,1] (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(11,1),(53,2)]) (.pass [(1,1),(2,1),(5,1),(10,1),(25,1)]))) (.cut [1,0,1] (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1,0] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(23,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_5 : Safe sh6_5 :=
  verify_safe cert6_5 _ (by decide +kernel)

def cert6_6 : Plan := (.cut [0] (.cut [1] (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(20,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(20,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)])))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(9,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))))) (.cut [1] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)]))) (.cut [1,1] (.cut [1,1,1] (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)]) (.cut [1,1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [0] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_6 : Safe sh6_6 :=
  verify_safe cert6_6 _ (by decide +kernel)

def cert6_7 : Plan := (.cut [0] (.cut [1] (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(65,3)]) (.pass [(1,1),(2,1),(5,1),(14,1)])) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(19,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)])))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)])))) (.cut [1] (.cut [1,1] (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(11,1),(157,6)])) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)])))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]) (.cut [1,1,0] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]) (.cut [0] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_7 : Safe sh6_7 :=
  verify_safe cert6_7 _ (by decide +kernel)

def cert6_8 : Plan := (.cut [0] (.cut [1] (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])))) (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))))) (.cut [1] (.cut [1,0] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(19,1)])) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(11,1),(53,2)]) (.pass [(1,1),(2,1),(5,1),(10,1),(25,1)]))) (.cut [1,0] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)])) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [0] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(23,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_8 : Safe sh6_8 :=
  verify_safe cert6_8 _ (by decide +kernel)

def cert6_9 : Plan := (.cut [0] (.cut [0,1] (.cut [1] (.pass [(1,1),(2,1),(5,1),(20,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(20,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)])))) (.cut [1] (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)])))) (.cut [0,1] (.cut [1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(11,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(9,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)])))) (.cut [1] (.cut [1,1] (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)])) (.cut [1,1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]))) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)]) (.cut [1,1,1] (.pass [(1,1),(2,1),(4,1),(8,1),(17,1)]) (.cut [0] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [0,1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_9 : Safe sh6_9 :=
  verify_safe cert6_9 _ (by decide +kernel)

def cert6_10 : Plan := (.cut [0] (.cut [0,1] (.cut [1] (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(65,3)]) (.pass [(1,1),(2,1),(5,1),(14,1)])) (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(19,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(13,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(23,1)])))) (.cut [1] (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(11,1),(157,6)])) (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(5,1),(10,1)]) (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]))))) (.cut [0,1] (.cut [1] (.pass [(1,1),(2,1),(5,1),(14,1)]) (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(12,1)]) (.pass [(1,1),(2,1),(5,1),(10,1),(24,1)]))) (.cut [1] (.pass [(1,1),(2,1),(5,1),(10,1),(21,1)]) (.cut [1,0] (.pass [(1,1),(2,1),(5,1),(10,1),(22,1)]) (.cut [1,1] (.pass [(1,1),(2,1),(4,1),(9,1),(17,1)]) (.cut [0] (.pass [(1,1),(2,1),(4,1),(13,2),(12,1),(22,1)]) (.cut [0,1] (.pass [(1,1),(2,1),(4,1),(7,1),(12,1),(22,1)]) (.pass [(1,1),(2,1),(4,1),(15,2),(27,2),(26,1)]))))))))
lemma safe6_10 : Safe sh6_10 :=
  verify_safe cert6_10 _ (by decide +kernel)

lemma classified (n : ℕ) (h : n ≤ 6) (s : Tree) (g : s ∈ shapes n) : Safe s := by
  interval_cases n
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl
    exact safe0_0
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl
    exact safe1_0
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl
    exact safe2_0
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl
    · exact safe3_0
    · exact safe3_1
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl
    · exact safe4_0
    · exact safe4_1
    · exact safe4_2
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl
    · exact safe5_0
    · exact safe5_1
    · exact safe5_2
    · exact safe5_3
    · exact safe5_4
    · exact safe5_5
  · simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact safe6_0
    · exact safe6_1
    · exact safe6_2
    · exact safe6_3
    · exact safe6_4
    · exact safe6_5
    · exact safe6_6
    · exact safe6_7
    · exact safe6_8
    · exact safe6_9
    · exact safe6_10
end
end BranchCert

open BranchCert Polynomial

theorem op_1239_subcubic_tree_six_branch_vertices_log_concave {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : T.maxDegree ≤ 3) (hbranch : (Finset.univ.filter fun v : V => T.degree v = 3).card ≤ 6) : petrial_log_concave T := by
  rcases subsingleton_or_nontrivial V with h|h
  · exact petrial_log_concave_of_card_le_one T (Fintype.card_le_one_iff_subsingleton.mpr h)
  obtain ⟨A,B,hfit,e⟩ := op_1239_subcubic_transfer_induction T hT hdeg BranchCert.Member BranchCert.start BranchCert.extend BranchCert.combine
  obtain ⟨s,mem,runs⟩ := hfit hbranch
  have g := BranchCert.classified _ hbranch s mem _ runs
  change BranchCert.Concave (A+2*B+X*A) at g
  rw [← e] at g
  intro k ⟨i,hi,_⟩ ⟨j,hj,hne⟩
  have hn : j ≤ Fintype.card V := le_of_not_gt fun q => hne (petrial_coeff_eq_zero_of_gt_card T q)
  rw [← petrial_nullity_poly_coeff_eq_petrial_coeff T (show k-1 ≤ Fintype.card V by omega),
      ← petrial_nullity_poly_coeff_eq_petrial_coeff T (show k+1 ≤ Fintype.card V by omega),
      ← petrial_nullity_poly_coeff_eq_petrial_coeff T (show k ≤ Fintype.card V by omega)]
  have f := g (Fintype.card V - (k+1))
  rw [show Fintype.card V - (k+1)+2=Fintype.card V - (k-1) by omega,
      show Fintype.card V - (k+1)+1=Fintype.card V - k by omega,mul_comm] at f
  exact f
