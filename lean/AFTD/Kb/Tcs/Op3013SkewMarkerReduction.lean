import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013AlternatingGapConcentration
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual

/-!
# op_3013_skew_marker_reduction

Topic: automata   Node: 9e5b1ae29d42

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87428. Applies op_3013_alternating_gap_concentration to the excess scales in op_3013_late_marker_reduction, with summation via op_3013_exact_missing_marker_cover.

In the inexact late marker problem with r<d, a family of 25600n admissible factors forces a scale v with the late numerical bounds and the following property. Put m=floor(log₂(n−d−1)), B=2^(floor(m/2)+1), R=n−2B−1, H=2^(m−v) and T=R+e−B. In [R−H,R) at least seven eighths of all positions i have successive hits p,q of the radius 2^(m−8v) strictly before T, with no hit in [i,p), and p−i>2^(v−8)(q−p).
-/

namespace GateWidth.Paired
open GateWidth.Alternate
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {z a : ℕ → Bool} {i j k p q A T C R : ℕ}

/-- Starting at i the next hit p is much further away than the gap from p
to the following hit q. Both hits must be strictly before T. -/
def shortPair (z : ℕ → Bool) (T C i : ℕ) :=
  ∃ p q, i < p ∧ p < q ∧ q < T ∧ z p=true ∧ z q=true ∧
    (∀ j, i ≤ j → j < q → j ≠ p → z j=false) ∧ C*(q-p) < p-i

noncomputable def sites (z : ℕ → Bool) (A R T C : ℕ) :=
  (Ico A R).filter (shortPair z T C)

def firstBit (z : ℕ → Bool) (i p : ℕ) :=
  i ≤ p ∧ z p=true ∧ ∀ j, i ≤ j → j < p → z j=false

lemma first (z : ℕ → Bool) (ex : ∃ j, i ≤ j ∧ j < T ∧ z j=true) :
    ∃ p, p < T ∧ firstBit z i p := by
  obtain ⟨lo,hi,on⟩ := Nat.find_spec ex
  refine ⟨_,hi,lo,on,?_⟩
  intro j l h
  cases hj : z j
  · rfl
  exact False.elim (Nat.find_min ex h ⟨l,by omega,hj⟩)

lemma constant (alt : sync z a T) (lo : i ≤ p) (hi : p ≤ T)
    (no : ∀ j, i ≤ j → j < p → z j=false) : a p=a i := by
  induction p,lo using Nat.le_induction with
  | base => rfl
  | succ p lo ih =>
    rw [alt p (by omega),no p lo (by omega)]
    exact ih (by omega) (fun j l h => no j l (by omega))

lemma two (alt : sync z a T) (endp : a T=false) (ai : a i=false)
    (zi : z i=false) (ex : ∃ j, i ≤ j ∧ j < T ∧ z j=true) :
    ∃ p q, i < p ∧ p < q ∧ q < T ∧ z p=true ∧ z q=true ∧
      (∀ j, i ≤ j → j < q → j ≠ p → z j=false) ∧
      (∀ j, p < j → j ≤ q → a j=true) := by
  obtain ⟨p,pt,ip,hp,no⟩ := first z ex
  have lt : i < p := lt_of_le_of_ne ip (by rintro rfl; simp_all)
  have yes : a (p+1)=true := by
    rw [alt _ pt,hp,constant alt ip pt.le no,ai]; rfl
  have ex' : ∃ j, p+1 ≤ j ∧ j < T ∧ z j=true := by
    by_contra! bad
    have nt : a T=a (p+1) := constant alt (by omega) le_rfl
      (fun j l h => by simpa using bad j l h)
    simp [endp,yes] at nt
  obtain ⟨q,qt,pq,hq,prior⟩ := first z ex'
  refine ⟨p,q,lt,pq,qt,hp,hq,?_,?_⟩
  · intro j l h ne
    rcases lt_or_gt_of_ne ne with a|a
    · exact no j l a
    exact prior j a h
  intro j l h
  exact (constant alt l (by omega) (fun k u v => prior k u (by omega))).trans yes

def tag (z : ℕ → Bool) (C i j b : ℕ) :=
  (b=0 ∧ j=i) ∨
  ∃ p, i < p ∧ p < j ∧ z p=true ∧ (∀ k, p < k → k < j → z k=false) ∧
    b=1+(p-i-1)%C ∧ j=p+1+(p-i-1)/C

lemma uniqueTag (_cp : 0 < C) {i' b : ℕ} (x : tag z C i j b) (y : tag z C i' j b) :
    i=i' := by
  rcases x with ⟨h,e⟩ | ⟨p,l,h,yes,blank,bc,jc⟩
  · rcases y with h' | ⟨p,_,_,_,_,_,_⟩ <;> omega
  rcases y with ⟨_,_⟩ | ⟨q,l',h',yes',blank',bc',jc'⟩
  · omega
  have eq : p=q := by
    rcases lt_trichotomy p q with a|a|a
    · have := blank q a h'; simp_all
    · exact a
    have := blank' p a h; simp_all
  subst q
  have d : (p-i-1)/C=(p-i'-1)/C := Nat.add_left_cancel (jc.symm.trans jc')
  have e : (p-i-1)%C=(p-i'-1)%C := Nat.add_left_cancel (bc.symm.trans bc')
  have w := Nat.mod_add_div (p-i-1) C
  rw [d,e,Nat.mod_add_div] at w
  omega

lemma count (alt : sync z a T) (endp : a T=false) (cp : 0 < C)
    (_ar : A ≤ R) (rt : R ≤ T)
    (pulse : ∃ j, R ≤ j ∧ j < T ∧ z j=true) :
    R-A ≤ (sites z A R T C).card + lost z a A T*(C+1) := by
  let U := (Ico A R).filter (fun i => ¬shortPair z T C i)
  let P := (Ico A T).filter fun i => z i=true ∨ a i=true
  let V := P ×ˢ range (C+1)
  have give : ∀ i ∈ U, ∃ y ∈ V, tag z C i y.1 y.2 := by
    intro i iu
    obtain ⟨rangeI,notin⟩ := mem_filter.mp iu
    obtain ⟨l,h⟩ := mem_Ico.mp rangeI
    by_cases marked : z i=true ∨ a i=true
    · refine ⟨(i,0),mem_product.mpr ⟨?_,mem_range.mpr (by omega)⟩,Or.inl ⟨rfl,rfl⟩⟩
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,marked⟩
    obtain ⟨k,lo,hi,y⟩ := pulse
    simp only [not_or,Bool.not_eq_true] at marked
    obtain ⟨p,q,ip,pq,qt,hp,hq,no,yes⟩ :=
      two alt endp marked.2 marked.1 ⟨k,by omega,hi,y⟩
    have dist : p-i ≤ C*(q-p) := le_of_not_gt fun bad =>
      notin ⟨p,q,ip,pq,qt,hp,hq,no,bad⟩
    rw [Nat.mul_comm] at dist
    have v := (Nat.div_lt_iff_lt_mul cp).mpr (by omega : p-i-1 < (q-p)*C)
    let j := p+1+(p-i-1)/C
    have left : p < j := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_add_right _ _)
    have right : j ≤ q := by unfold j; omega
    have jm : j ∈ P := mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr (yes j left right)⟩
    have := Nat.mod_lt (p-i-1) cp
    refine ⟨(j,1+(p-i-1)%C),mem_product.mpr ⟨jm,mem_range.mpr (by omega)⟩,
      Or.inr ⟨p,ip,left,hp,?_,rfl,rfl⟩⟩
    intro i' u v'
    exact no i' (by omega) (by omega) (by omega)
  choose! b hb good using give
  have inject : U.card ≤ V.card := by
    apply card_le_card_of_injOn b hb
    intro i li j lj eq
    exact uniqueTag cp (good i li) (by rw [eq]; exact good j lj)
  rw [show V=P ×ˢ range (C+1) from rfl,card_product,card_range] at inject
  have part := card_filter_add_card_filter_not (s:=Ico A R) (p:=shortPair z T C)
  rw [Nat.card_Ico] at part
  change (sites z A R T C).card + U.card = R-A at part
  exact part.ge.trans (Nat.add_le_add_left inject _)


def toggle (z : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => false
  | i,a+1 => if z i then !toggle z (i+1) a else toggle z (i+1) a

def phase (z : ℕ → Bool) (T i : ℕ) := toggle z i (T-i)

lemma synched (z : ℕ → Bool) (T : ℕ) : sync z (phase z T) T := by
  intro i hi
  unfold phase
  rw [show T-i=T-(i+1)+1 by omega,toggle]
  cases z i <;> simp

open Tower
variable {α : Type}
def block (m : ℕ) := 2^(m/2+1)
def width (m v : ℕ) := 2^(m-v)
def rate (v : ℕ) := 2^(v-8)
def right (n m : ℕ) := n-(2*block m+1)

noncomputable def marks (t : α → ℕ) (d m v : ℕ) (w : List α) : ℕ → Bool :=
  bits (fun x => decide (mark t d (Tower.base m v) x)) w

def skew (t : α → ℕ) (w : List α) (n d m v e : ℕ) :=
  let R := right n m
  let H := width m v
  let T := R+e-block m
  7*H ≤ 8*(sites (marks t d m v w) (R-H) R T (rate v)).card

def check (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (w : List α) :=
  128 ≤ v → 8*v < m →
  ∀ e r D, Ready f t w n d e r D → 4*cap m v ≤ e → e < 16*cap m v →
    3*block m+2 ≤ d-r →
    ∀ hu : n+e < w.length, ¬mark t d (Tower.base m v) w[n+e] →
    ∀ ht : n+D < w.length, mark t d (Tower.base m v) w[n+D] →
    skew t w n d m v e

lemma install (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ)
    (hf : ∀ i a, i+1 ≤ f i a) (lo : d+1+2^m ≤ n) :
    Forces f n d (400*Packed.fee m v) (check f t n d m v) := by
  by_cases band : 128 ≤ v ∧ 8*v < m
  swap
  · exact Forces.pure (fun w a b => False.elim (band ⟨a,b⟩))
  let H := width m v
  let B := block m
  let K := 2^(m-v-(m/2+1))
  let R := right n m
  let b : α → Bool := fun x => decide (mark t d (Tower.base m v) x)
  have bp : 0 < B := Nat.two_pow_pos _
  have cp : 0 < rate v := Nat.two_pow_pos _
  have kp : K*B=H := by
    unfold K B block H width
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have ks : K ≤ 2*B := by
    unfold K B block
    rw [←pow_succ']
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have bc : B ≤ cap m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hw : 16*cap m v ≤ H := by
    unfold cap H width
    rw [show (16:ℕ)=2^4 by decide,←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hn : 2*H ≤ 2^m := by
    unfold H width
    rw [←pow_succ']
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have pay : H ≤ Packed.fee m v := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have rn : R+2*B+1=n := by change n-(2*B+1)+2*B+1=n; omega
  have ar : H ≤ R := by omega
  have sparsity : 8*(16*cap m v*(rate v+1)) ≤ H := by
    have high : 256*(cap m v*rate v)=H := by
      unfold cap rate H width
      rw [show (256:ℕ)=2^8 by decide,←pow_add,←pow_add]
      congr 1
      omega
    have pos : cap m v ≤ cap m v*rate v := by
      simpa using Nat.mul_le_mul_left (cap m v) (show 1 ≤ rate v from cp)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 16]
    omega
  have test := op_3013_alternating_gap_concentration f t b n d (R-H) K B R
    (16*cap m v) hf (by omega) bp (by omega) rn ks (by omega)
  refine test.mono (by omega) ?_
  intro w rule _ _ e r D ready lower upper spare hu miss ht hit
  let T := R+e-B
  let z := bits b w
  have alt := synched z T
  have last : phase z T T=false := by simp [phase,toggle]
  have good : b w[n+e]=false := by simp [b,miss]
  have loss := rule e r D ready upper.le (by omega) (by omega) hu good _ last alt
  have bal := ready.eqn
  have lt : n+D < T := by unfold T; omega
  have pulse : z (n+D)=true := by simp [z,bits,b,ht,hit]
  have cnt := count alt last cp (A:=R-H) (R:=R) (by omega) (by omega)
    ⟨n+D,by omega,lt,pulse⟩
  have paid := Nat.mul_le_mul_right (rate v+1) (loss.le.trans upper.le)
  change 7*H ≤ 8*(sites z (R-H) R T (rate v)).card
  change lost z (phase z T) (R-H) T * (rate v+1) ≤ _ at paid
  omega

lemma enough {d r m : ℕ} (huge : 2^32 ≤ m-Nat.log 2 (d-r))
    (small : m-Nat.log 2 (d-r) ≤ 8*Nat.log 2 m) (rd : r < d) :
    3*block m+2 ≤ d-r := by
  have ll : 10 ≤ Nat.log 2 m := by omega
  have mult (u : ℕ) (ge : 10 ≤ u) : 32*u ≤ 2^u := by
    induction u,ge using Nat.le_induction with
    | base => decide
    | succ u ge ih => rw [pow_succ]; omega
  have jm := (mult _ ll).trans (Nat.pow_log_le_self 2 (show m≠0 by omega))
  have a : 8*block m ≤ 2^Nat.log 2 (d-r) := by
    unfold block
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have := a.trans (Nat.pow_log_le_self 2 (by omega))
  have b : 0 < block m := Nat.two_pow_pos _
  omega
end GateWidth.Paired

open GateWidth GateWidth.Paired GateWidth.Tower in

theorem op_3013_skew_marker_reduction {α : Type} (f : ℕ → α → ℕ)
    (t : α → ℕ) (n d : ℕ) (hf : ∀ i a, i+1 ≤ f i a) :
    Forces f n d (25600*n) (fun w =>
      ∀ e r D, Ready f t w n d e r D → r < d →
        ∀ ht : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
        Tower.late t w n d e r →
        let m := Nat.log 2 (n-(d+1))
        ∃ v, 128 ≤ v ∧ 8*v < m-Nat.log 2 (d-r) ∧
          d-r < Tower.base m v ∧ 4*cap m v ≤ e ∧ e < 16*cap m v ∧
          skew t w n d m v e) := by
  let m := Nat.log 2 (n-(d+1))
  by_cases empty : n-(d+1)=0
  · exact Forces.pure fun w e r D _ _ _ _ _ h => by
      obtain ⟨a,_⟩ := h
      simp [empty] at a
  have lo : 2^m ≤ n-(d+1) := Nat.pow_log_le_self 2 empty
  have all := Forces.budget (m+1) (fun v => 400*Packed.fee m v)
    (fun v => Paired.check f t n d m v) (fun v _ => install f t n d m v hf (by omega))
  refine all.mono ?_ ?_
  · rw [← Finset.mul_sum]
    have := Packed.sum_fee m
    omega
  intro w pay e r D ready rd ht rt td late
  obtain ⟨huge,small,v,hv,vv,fit,low,high,miss,_⟩ := late
  change 8*v < m-Nat.log 2 (d-r) at vv
  have spare := enough huge small rd
  have hu : n+e < w.length := by have := ready.len; omega
  have hit : mark t d (Tower.base m v) w[n+D] := by
    change d-r < Tower.base m v at fit
    exact ⟨by omega,td⟩
  exact ⟨v,hv,vv,fit,low,high,pay v (by omega) hv (by omega) e r D ready low high
    spare hu (miss hu) ht hit⟩
