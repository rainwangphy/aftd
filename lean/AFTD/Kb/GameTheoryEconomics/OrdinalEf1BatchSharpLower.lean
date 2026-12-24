import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchSymmetry
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRotationTests
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourse
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchBinBound
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourseBounds
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ordinal_ef1_batch_sharp_lower

Topic: fair_division   Node: 9d2d72f9d96e

Provenance: original. Related work: OP-4259, IN-2688. AFTD's question about lotteries after batch changes of the common ranking. The deterministic repair problem in arXiv:2612.18859, Section 2 and Theorem 3, imposes no prescribed replacement law. The previous ordinal_ef1_batch_restart_bound is an upper bound only. Uses the conditional cut area bound and the comparison test for rotations from the previous sprint.

For every natural number h at least one and every real number c strictly less than the square root of (h minus one half), for all sufficiently large natural numbers k, the ordinal EF1 batch recourse with edit budget h on 2k goods divided by the square root of 2k is at least c.
-/

open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
namespace OrdinalEF1CutPath
noncomputable section
open scoped Classical
variable {N m W h : ℕ} {R : ℝ}
abbrev Word (m : ℕ) := Fin m → Fin 2
abbrev Law (m : ℕ) := Word m → ℝ
abbrev Rule (p : Law m) (h : ℕ) (R : ℝ) :=
  ordinal_ef1_batch_rule h R (fun π a => p (a ∘ π))
variable {p : Law m}


def prior (E : Finset (Fin N)) (i : Fin N) := (E.filter (· < i)).card

lemma rising (E : Finset (Fin N)) :
    (E.filter fun i => prior E i % 2 = 0).card = (E.card+1)/2 := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert a s hi ih =>
    have na : a ∉ s := fun h => lt_irrefl a (hi _ h)
    have u : prior (insert a s) a = s.card := by
      unfold prior
      rw [filter_insert,if_neg (lt_irrefl a),filter_true_of_mem hi]
    have v : (s.filter fun i => prior (insert a s) i % 2 = 0) =
        s.filter fun i => prior s i % 2 = 0 := by
      apply filter_congr
      intro i e
      unfold prior
      rw [filter_insert,if_neg (not_lt.mpr (hi i e).le)]
    rw [filter_insert,u,v,card_insert_of_notMem na]
    split
    · rw [card_insert_of_notMem (fun a' => na (mem_filter.mp a').1)]
      omega
    omega

def phase (E : Finset (Fin N)) (c : Fin N → ℕ) (x : ℕ) :=
  (E.filter fun i => c i ≤ x).card % 2

lemma phase_in (E : Finset (Fin N)) {c : Fin N → ℕ} (_inc : StrictMono c)
    {i : Fin N} {x : ℕ} (lo : ∀ j, j < i → c j ≤ x)
    (hi : ∀ j, i < j → x < c j) :
    phase E c x = (prior E i + if i ∈ E ∧ c i ≤ x then 1 else 0) % 2 := by
  have eq : (E.filter fun j => c j ≤ x) =
      if i ∈ E ∧ c i ≤ x then insert i (E.filter (· < i)) else E.filter (· < i) := by
    ext j
    rcases lt_trichotomy j i with g|rfl|g
    · split <;> simp [lo j g,g,g.ne]
    · split <;> simp_all
    · split <;> simp [not_le.mpr (hi j g),g.ne',not_lt.mpr g.le]
  unfold phase prior
  rw [eq]
  split
  · rw [card_insert_of_notMem (by simp)]
  simp

lemma toggle (E : Finset (Fin N)) (c : Fin N → ℕ) (inc : StrictMono c)
    (hc0 : ∀ i, 0 < c i) (hc : ∀ i, c i < m) (sz : E.card = 2*h) :
    ∃ σ : Equiv.Perm (Fin m), ordinal_ef1_batch_neighbors h 1 σ ∧
      ∀ x : Fin m, (∀ i ∈ E, prior E i % 2 = 0 → c i ≠ x.val) →
        (σ.symm x).val = x.val - phase E c x.val := by
  classical
  let D := (E.filter fun i => prior E i % 2 = 0).image (fun i => (⟨c i,hc i⟩ : Fin m))
  have size : D.card ≤ h := by
    refine card_image_le.trans ?_
    rw [rising,sz]
    omega
  let f := fun x : Fin m => (⟨x.val - phase E c x.val, by omega⟩ : Fin m)
  have mono : StrictMonoOn f {x | x ∉ D} := by
    intro x _ y hy xy
    change y ∉ D at hy
    change x.val - phase E c x.val < y.val - phase E c y.val
    by_cases eq : ∃ i ∈ E, c i = y.val
    · obtain ⟨i,ie,cy⟩ := eq
      have ne : prior E i % 2 ≠ 0 := by
        intro z
        exact hy (mem_image.mpr ⟨i,mem_filter.mpr ⟨ie,z⟩,Fin.ext cy⟩)
      have val := phase_in E inc (i:=i) (x:=y.val)
        (fun j l => (inc l).le.trans_eq cy) (fun j l => cy ▸ inc l)
      rw [if_pos ⟨ie,cy.le⟩] at val
      omega
    have x0 : x.val = 0 → phase E c x.val = 0 := by
      intro zero
      have q : (E.filter fun i => c i ≤ x.val) = ∅ := by
        ext i
        simp [zero,(hc0 i).ne']
      simp [phase,q]
    have z : phase E c y.val ≤ 1 := by unfold phase; omega
    by_cases n : y.val = x.val+1
    · have same : phase E c x.val = phase E c y.val := by
        unfold phase
        congr 2
        apply filter_congr
        intro i ie
        have a : c i ≠ y.val := fun w => eq ⟨i,ie,w⟩
        omega
      rw [same]
      omega
    omega
  obtain ⟨τ,t⟩ := Equiv.Perm.exists_extending_pair
    (fun x : {x : Fin m // x ∉ D} => x.val) (fun x => f x.val)
    Subtype.val_injective (fun x y e => Subtype.ext (mono.injOn x.property y.property e))
  have v (x) (hx : x ∉ D) : τ x = f x := t ⟨x,hx⟩
  refine ⟨τ.symm, ⟨D,size,?_⟩,?_⟩
  · intro x hx y hy
    change x < y ↔ τ x < τ y
    rw [v x hx,v y hy]
    exact (mono.lt_iff_lt hx hy).symm
  intro x xl
  have out : x ∉ D := by
    intro z
    obtain ⟨i,ii,e⟩ := mem_image.mp z
    exact xl i (mem_filter.mp ii).1 (mem_filter.mp ii).2 (congrArg Fin.val e)
  exact congrArg Fin.val (v x out)

def readBit (a : Word m) (x : ℕ) := if u : x < m then a ⟨x,u⟩ else 0

def same (p : Law m) (x y : ℕ) :=
  ∑ a, p a * (if readBit a x = readBit a y then (1:ℝ) else 0)

def F (p : Law m) (i : ℕ) := ∑ j ∈ range i, same p (2*j+1) (2*j+2)

lemma valid (u : Rule p h R) : ordinal_ef1_pair_lottery 1 p := u.1 1

lemma prob (u : Rule p h R) : ∀ x y, 0 ≤ same p x y := by
  intro x y
  refine sum_nonneg fun a _ => mul_nonneg ((valid u).1.1 a) ?_
  split <;> norm_num

lemma monoF (u : Rule p h R) : Monotone (F p) := by
  intro x y xy
  exact sum_le_sum_of_subset_of_nonneg (range_mono xy) (fun i _ _ => prob u _ _)

lemma split_zero (u : Rule p h R) (i : ℕ) (hi : 2*i+1 < m) : same p (2*i) (2*i+1) = 0 := by
  apply sum_eq_zero
  intro a _
  rcases ((valid u).1.1 a).eq_or_lt with z|z
  · rw [← z,zero_mul]
  have d : a ⟨2*i,by omega⟩ ≠ a ⟨2*i+1,hi⟩ := (valid u).2.2 a z i hi
  simp [readBit,hi,show 2*i < m by omega,d]

lemma triangle (u : Rule p h R) (x y z : ℕ) :
    |same p x y + same p x z - 1| ≤ same p y z := by
  have one : ∑ a, p a = 1 := (valid u).1.2
  unfold same
  rw [← one,← sum_add_distrib,← sum_sub_distrib]
  simp_rw [one]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have nn := (valid u).1.1 a
  have two : readBit a x = readBit a y ∨ readBit a x = readBit a z ∨ readBit a y = readBit a z := by omega
  split_ifs <;> first | (rw [abs_le]; constructor <;> linarith) | omega

lemma interval (u : Rule p h R) {x y : ℕ} (xy : x ≤ y) (hy : y < m) :
    |same p x y - (if x%2 = y%2 then (1:ℝ) else 0)| ≤ F p (y/2) - F p (x/2) := by
  induction y,xy using Nat.le_induction with
  | base =>
    have one : ∑ a, p a = 1 := (valid u).1.2
    simp [same,one]
  | succ y h ih =>
    have a := abs_le.mp (ih (by omega))
    have b := abs_le.mp (triangle u x y (y+1))
    have c : F p ((y+1)/2) = F p (y/2) + same p y (y+1) := by
      by_cases e : y%2=0
      · have t := split_zero u (y/2) (by omega)
        rw [show 2*(y/2)+1=y+1 by omega,show 2*(y/2)=y by omega] at t
        rw [t,add_zero,show (y+1)/2=y/2 by omega]
      unfold F
      rw [show (y+1)/2=y/2+1 by omega,sum_range_succ,
          show 2*(y/2)+1=y by omega,show 2*(y/2)+2=y+1 by omega]
    rw [c,abs_le]
    split_ifs at a ⊢ <;> first | omega | constructor <;> linarith

lemma flip (u : Rule p h R) {x y v w : ℕ} (xy : x ≤ y) (hy : y < m)
    (vw : v ≤ w) (hw : w < m) (opp : (x%2=y%2) ↔ v%2≠w%2) :
    1-((F p (y/2)-F p (x/2))+(F p (w/2)-F p (v/2))) ≤
        |same p x y - same p v w| := by
  have a := abs_le.mp (interval u xy hy)
  have b := abs_le.mp (interval u vw hw)
  by_cases z : x%2=y%2
  · rw [if_pos z] at a
    rw [if_neg (opp.mp z)] at b
    exact le_trans (by linarith) (le_abs_self _)
  rw [if_neg z] at a
  rw [if_pos (not_ne_iff.mp (mt opp.mpr z))] at b
  exact le_trans (by linarith) (neg_le_abs _)

lemma slide (G : ℕ → ℝ) (inc : Monotone G) {n a b w : ℕ} (ab : a ≤ b)
    (hi : n+b ≤ w) :
    (∑ j ∈ range n, (G (j+b) - G (j+a))) ≤ ((b:ℝ)-a)*(G (w-1) - G 0) := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have step : (∑ j ∈ range n, (G (j+(b+1))-G (j+b))) = G (n+b) - G b := by
      simpa only [← add_assoc,show ∀ j : ℕ, j + 1 + b = j + b + 1 from fun j => by omega,zero_add] using sum_range_sub (fun j => G (j+b)) n
    have eq (j : ℕ) : G (j+(b+1))-G (j+a) =
        (G (j+b)-G (j+a)) + (G (j+(b+1))-G (j+b)) := by ring
    simp_rw [eq,sum_add_distrib,step]
    push_cast
    linarith [ih (by omega), inc (show n+b ≤ w-1 by omega),inc (Nat.zero_le b)]

def cost (G : ℕ → ℝ) (l e j r : ℕ) :=
   (G (j+l+1+(r+e)/2) - G (j+1+r/2)) +
   (G (j+l+1+r/2) - G (j+(1+r+e)/2))

def localPay (W : ℕ) (a : ℝ) (l : ℕ) :=
   2*(l:ℝ)*(1-((2*(l:ℝ)+1)*a)/((W:ℝ)-(2*(l:ℝ)+1)))

lemma choose_cut (G : ℕ → ℝ) (inc : Monotone G) {l e : ℕ} (he : e ≤ 1)
    (valid : 2*l+1<W) :
    ∃ j < W-(2*l+1), localPay W (G (W-1)-G 0) l ≤
      ∑ r ∈ range (2*l), (1-cost G l e j r) := by
  let n := W-(2*l+1)
  let a := G (W-1) - G 0
  have cost_sum (r : ℕ) (hr : r ∈ range (2*l)) :
      (∑ j ∈ range n, cost G l e j r) ≤ (2*(l:ℝ)+1)*a := by
    rw [mem_range] at hr
    let b := l+1+(r+e)/2
    let c := 1+r/2
    let d := l+1+r/2
    let f := (1+r+e)/2
    have u := slide G inc (n:=n) (w:=W) (show c ≤ b by dsimp [b,c]; omega)
      (by dsimp [n,b]; omega)
    have v := slide G inc (n:=n) (w:=W) (show f ≤ d by dsimp [d,f]; omega)
      (by dsimp [n,d]; omega)
    have t : ((b:ℝ)-c)+((d:ℝ)-f) ≤ 2*l+1 := by
      have z : b+d ≤ 2*l+1+c+f := by dsimp [b,c,d,f]; omega
      have y : (b:ℝ)+d ≤ 2*l+1+c+f := by exact_mod_cast z
      linarith
    have cover (j) : cost G l e j r = (G (j+b)-G (j+c))+(G (j+d)-G (j+f)) := by
      simp only [cost,b,c,d,f,add_assoc]
    simp_rw [cover,sum_add_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr (inc (Nat.zero_le _))))
    rw [add_mul]
    exact add_le_add u v
  have bound := sum_le_sum (s:=range (2*l)) cost_sum
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at bound
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨j,hj,lo⟩ := exists_min_image (range n)
    (fun t => ∑ r ∈ range (2*l), cost G l e t r) (nonempty_range_iff.mpr hn.ne')
  have low := sum_le_sum lo
  rw [sum_const,card_range,nsmul_eq_mul] at low
  refine ⟨j,mem_range.mp hj,?_⟩
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have nval : (n:ℝ) = W-(2*(l:ℝ)+1) := by
    dsimp [n]
    rw [Nat.cast_sub valid.le]
    push_cast
    rfl
  unfold localPay
  rw [← nval]
  have pos : 0 < (n:ℝ) := by positivity
  have cap := (le_div_iff₀ pos).mpr (by simpa only [mul_comm (n:ℝ)] using low.trans bound :
      (∑ r ∈ range (2*l), cost G l e j r) * (n:ℝ) ≤ (↑(2*l : ℕ) : ℝ) * ((2*(l:ℝ)+1)*a))
  push_cast at *
  dsimp [a] at cap
  rw [mul_sub,← mul_div_assoc]
  linarith


structure Block (p : Law m) (W d : ℕ) (f : ℕ → ℕ) (v : ℝ) where
  n : ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  inside : ∀ r < n, 2*d ≤ x r ∧ x r < y r ∧ y r < 2*(d+W)
  apart : ∀ r < n, ∀ s < n, r ≠ s → x r ≠ x s ∧ x r ≠ y s ∧ y r ≠ x s ∧ y r ≠ y s
  paid : v ≤ ∑ r ∈ range n, |same p (x r) (y r) - same p (f (x r)) (f (y r))|

def mass (p : Law m) (W d : ℕ) := F p (d+(W-1)) - F p d

lemma endpoint (u : Rule p h R) {d l e : ℕ} (he : e ≤ 1)
    (room : 2*(d+W) ≤ m) (len : 2*l+1 < W) :
    ∃ t, 2*d < t ∧ t < 2*(d+W) ∧ ∀ f : ℕ → ℕ,
      (∀ x, 2*d < x → x < t → f x + (1-e) = x) →
      (∀ y, t+e ≤ y → y < 2*(d+W) → f y + e = y) →
      Nonempty (Block p W d f (localPay W (mass p W d) l)) := by
  let G := fun j => F p (d+j)
  obtain ⟨j,hj,hs⟩ := choose_cut G (fun _ _ ij => monoF u (Nat.add_le_add_left ij d)) he len
  let t := 2*(d+j+l+1)
  let x := fun r => 2*(d+j+1)+r
  let y := fun r => t+r+e
  have bounds (r) (hr : r < 2*l) :
      2*d < x r ∧ x r < t ∧ t+e ≤ y r ∧ y r < 2*(d+W) := by
    dsimp [x,y,t];omega
  refine ⟨t,by dsimp [t];omega,by dsimp [t];omega,?_⟩
  intro f front back
  refine ⟨⟨2*l,x,y,?_,?_,?_⟩⟩
  · intro r hr
    have := bounds r hr
    omega
  · intro r hr s ht ne
    dsimp [x,y,t]
    omega
  change localPay W (G (W-1)-G 0) l ≤ _
  refine hs.trans (sum_le_sum fun r hr => ?_)
  obtain ⟨a,b,c,g⟩ := bounds r (mem_range.mp hr)
  have v := front (x r) a b
  have w := back (y r) c g
  have k : (x r%2 = y r%2) ↔ f (x r)%2 ≠ f (y r)%2 := by omega
  have q := flip u (show x r ≤ y r by omega) (by omega)
    (show f (x r) ≤ f (y r) by omega) (by omega) k
  have xh : x r/2 = d+(j+1+r/2) := by dsimp [x]; omega
  have yh : y r/2 = d+(j+l+1+(r+e)/2) := by dsimp [y,t]; omega
  have vh : f (x r)/2 = d+(j+(1+r+e)/2) := by
    have z : x r = 2*(d+j+1)+r := rfl
    omega
  have wh : f (y r)/2 = d+(j+l+1+r/2) := by
    have z : y r = 2*(d+j+l+1)+r+e := rfl
    omega
  rw [xh,yh,vh,wh] at q
  exact q

lemma inner (u : Rule p h R) {d : ℕ} (room : 2*(d+W) ≤ m) (f : ℕ → ℕ)
    (down : ∀ x, 2*d < x → x < 2*(d+W) → f x + 1 = x) :
    Nonempty (Block p W d f (mass p W d)) := by
  let x := fun r => 2*(d+r)+1
  let y := fun r => 2*(d+r)+2
  refine ⟨⟨W-1,x,y,?_,?_,?_⟩⟩
  · intro r hr
    dsimp [x,y];omega
  · intro r hr s ht ne
    dsimp [x,y];omega
  unfold mass F
  rw [sum_range_add,add_sub_cancel_left]
  apply sum_le_sum
  intro r hr
  rw [mem_range] at hr
  have a := down (x r) (by dsimp [x];omega) (by dsimp [x];omega)
  have b := down (y r) (by dsimp [y];omega) (by dsimp [y];omega)
  dsimp [x,y] at *
  rw [show f (2*(d+r)+1) = 2*(d+r) by omega,
      show f (2*(d+r)+2) = 2*(d+r)+1 by omega,
      split_zero u _ (by omega),sub_zero]
  exact le_abs_self _

lemma idle (p : Law m) (W d : ℕ) (f : ℕ → ℕ) :
    Nonempty (Block p W d f 0) := by
  exact ⟨⟨0,id,id,by simp,by simp,by simp⟩⟩

def place (σ : Equiv.Perm (Fin m)) (x : ℕ) :=
  if k : x < m then (σ.symm ⟨x,k⟩).val else 0

lemma separate {i j : Fin N} (lt : i < j) (W : ℕ) :
    i.val*W+W ≤ j.val*W := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

lemma collect (u : Rule p h R) (room : 2*(N*W) ≤ m)
    (σ : Equiv.Perm (Fin m)) (near : ordinal_ef1_batch_neighbors h 1 σ)
    (v : Fin N → ℝ)
    (blocks : ∀ i, Nonempty (Block p W (i.val*W) (place σ) (v i))) :
    ∑ i, v i ≤ R := by
  classical
  let B (i) := Classical.choice (blocks i)
  let T := Σ i : Fin N, Fin (B i).n
  have loc (t : T) := (B t.1).inside t.2.val t.2.isLt
  have fits (i : Fin N) : 2*(i.val*W+W) ≤ m := by
    have a := Nat.mul_le_mul_right W i.isLt
    rw [Nat.succ_mul] at a
    omega
  let x (t : T) : Fin m := ⟨(B t.1).x t.2.val,by have := loc t;have := fits t.1;omega⟩
  let y (t : T) : Fin m := ⟨(B t.1).y t.2.val,by have := loc t;have := fits t.1;omega⟩
  have dis : Pairwise fun i j => x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j := by
    rintro ⟨i,r⟩ ⟨j,s⟩ ne
    have a := (B i).inside r.val r.isLt
    have b := (B j).inside s.val s.isLt
    simp only [x,y,ne_eq,Fin.mk.injEq]
    rcases lt_trichotomy i j with ij|rfl|ji
    · have z := separate ij W
      omega
    · exact (B i).apart _ r.isLt _ s.isLt (fun e => ne (by rw [Fin.ext e]))
    have z := separate ji W
    omega
  let d := fun a b : Fin m =>
    |same p a.val b.val - same p (place σ a.val) (place σ b.val)|
  have z : (∑ t : T, d (x t) (y t)) ≤ R := by
    have ch := BatchComparisons.charge p u σ near x y dis
    have idn (a b : Fin m) : same p a.val b.val =
        ∑ s, p s * BatchComparisons.test a b s := by
      simp [same,readBit,BatchComparisons.test]
    have pe (a : Fin m) : place σ a.val = (σ.symm a).val := by simp [place]
    simpa only [d,pe,idn] using ch
  refine le_trans ?_ z
  unfold T
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun i _ => (B i).paid.trans ?_
  dsimp only [x,y,d]
  rw [← Fin.sum_univ_eq_sum_range]

lemma total_mass (u : Rule p h R) (hh : 0 < h) (room : 2*(N*W) ≤ m) (hm : 0 < m) :
    ∑ i : Fin N, mass p W (i.val*W) ≤ R := by
  let z : Fin m := ⟨0,hm⟩
  let last : Fin m := ⟨m-1,by omega⟩
  obtain ⟨σ,near,_,down,_⟩ := ordinal_ef1_batch_forward_rotations
    (h:=h) {z} (fun _ => last) (by simp;omega)
      (by simp [z,last]) (by simp)
  refine collect u room σ near _ fun i => ?_
  have fit : 2*(i.val*W+W) ≤ m := by
    have a := Nat.mul_le_mul_right W i.isLt
    rw [Nat.succ_mul] at a
    omega
  apply inner u fit
  intro x l r
  have xm : x < m := by omega
  rw [place,dif_pos xm]
  exact down z (mem_singleton_self _) ⟨x,xm⟩ (by change 0 < x;omega) (by change x ≤ m-1;omega)

lemma batch (u : Rule p h R) (room : 2*(N*W) ≤ m)
    (l : Fin N → ℕ) (len : ∀ i, 2*l i + 1 < W) (E : Finset (Fin N)) (sz : E.card = 2*h) :
    (∑ i ∈ E, localPay W (mass p W (i.val*W)) (l i)) +
      (∑ i ∈ univ.filter (fun i => i ∉ E ∧ prior E i % 2 = 1), mass p W (i.val*W)) ≤ R := by
  classical
  let a := fun i : Fin N => mass p W (i.val*W)
  let b := fun i => localPay W (a i) (l i)
  let e := fun i => 1 - prior E i % 2
  let v := fun i => (if i ∈ E then b i else 0) +
    (if i ∉ E ∧ prior E i % 2 = 1 then a i else 0)
  have fit (i : Fin N) : 2*(i.val*W+W) ≤ m := by
    have z := Nat.mul_le_mul_right W i.isLt
    rw [Nat.succ_mul] at z
    omega
  have bit (i) : e i ≤ 1 := by dsimp [e];omega
  choose c lo hi prepare using fun i => endpoint u (bit i) (fit i) (len i)
  have inc : StrictMono c := by
    intro i j ij
    have g := separate ij W
    have x := hi i
    have y := lo j
    omega
  obtain ⟨σ,near,action⟩ := toggle E c inc (fun i => (Nat.zero_le _).trans_lt (lo i))
    (fun i => (hi i).trans_le (fit i)) sz
  have val (i : Fin N) (x : ℕ) (s : 2*i.val*W ≤ x) (t : x < 2*(i.val*W+W))
      (avoid : i ∈ E → prior E i%2=0 → c i ≠ x) :
      place σ x = x - ((prior E i + if i ∈ E ∧ c i ≤ x then 1 else 0) % 2) := by
    rw [Nat.mul_assoc] at s
    have front (j) (ij : j < i) : c j < x := by
      have z := separate ij W
      have w := hi j
      omega
    have back (j) (ij : i < j) : x < c j := by
      have z := separate ij W
      have w := lo j
      omega
    have xm := t.trans_le (fit i)
    have fresh (j) (je : j ∈ E) (z : prior E j%2=0) : c j ≠ x := by
      rcases lt_trichotomy j i with ji|rfl|ij
      · exact (front _ ji).ne
      · exact avoid je z
      exact (back _ ij).ne'
    rw [place,dif_pos xm,action ⟨x,xm⟩ fresh]
    exact congrArg (x - ·) (phase_in E inc (fun j ij => (front j ij).le) back)
  have eq : ∑ i, v i = (∑ i ∈ E, b i) +
      ∑ i ∈ univ.filter (fun i => i ∉ E ∧ prior E i % 2 = 1), a i := by
    unfold v
    rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter]
  change (∑ i ∈ E, b i) + (∑ i ∈ univ.filter (fun i => i ∉ E ∧ prior E i%2=1),a i) ≤ R
  rw [← eq]
  apply collect u room σ near v
  intro i
  have bound : 2*i.val*W = 2*(i.val*W) := Nat.mul_assoc ..
  by_cases ie : i ∈ E
  · have vb : v i = b i := by simp [v,ie]
    rw [vb]
    apply prepare i
    · intro x lx rx
      have q := val i x (by omega) (rx.trans (hi i)) (fun _ _ => rx.ne')
      rw [if_neg (fun t => (not_le.mpr rx) t.2)] at q
      dsimp [e]
      omega
    intro y ly ry
    have cy := lo i
    have q := val i y (by omega) ry (by dsimp [e] at ly;intro _ pr;omega)
    rw [if_pos ⟨ie,by omega⟩] at q
    dsimp [e] at *
    omega
  by_cases mid : prior E i%2 = 1
  · have va : v i = a i := by simp [v,ie,mid]
    rw [va]
    apply inner u (fit i)
    intro x lx rx
    have q := val i x (by omega) rx (fun k => False.elim (ie k))
    rw [if_neg (fun t => ie t.1),add_zero,mid] at q
    omega
  have vz : v i = 0 := by simp [v,ie,mid]
  rw [vz]
  exact idle _ _ _ _

lemma light {t : ℕ} (ht : 2 ≤ t) (a : Fin (t^3) → ℝ)
    (pos : ∀ i, 0 ≤ a i) (tot : (∑ i, a i) ≤ R) :
    ∃ U : Finset (Fin (t^3) × Fin (t^3)), U.Nonempty ∧ U.card ≤ t^2 ∧
      (∀ w ∈ U, (Icc w.1 w.2).card = t) ∧
      (∀ w ∈ U, (∑ i ∈ Icc w.1 w.2, (a i+1)) ≤ (R+(t:ℝ)^3)/t) ∧
      t^3 - t^2 ≤ (U.biUnion (fun w => Icc w.1 w.2)).card := by
  classical
  have up (j : Fin (t^2)) : j.val*t + t ≤ t^3 := by
    rw [← Nat.succ_mul,show t^3=t^2*t by ring]
    exact Nat.mul_le_mul_right t j.isLt
  let w := fun j : Fin (t^2) =>
    ((⟨j.val*t,by have := up j;omega⟩ : Fin (t^3)),
     (⟨j.val*t+t-1,by have := up j;omega⟩ : Fin (t^3)))
  let z := fun j : Fin (t^2) => Icc (w j).1 (w j).2
  have size (j) : (z j).card = t := by
    rw [show z j = Icc (w j).1 (w j).2 from rfl,Fin.card_Icc]
    dsimp [w]
    omega
  have dis : Pairwise fun i j => Disjoint (z i) (z j) := by
    have earlier (i j : Fin (t^2)) (ij : i < j) : Disjoint (z i) (z j) := by
      have q := Nat.mul_le_mul_right t (show i.val+1 ≤ j.val from ij)
      rw [Nat.succ_mul] at q
      rw [disjoint_left]
      intro x b c
      have g := (mem_Icc.mp b).2
      have k := (mem_Icc.mp c).1
      simp only [w,Fin.le_def] at g k
      omega
    intro i j ne
    rcases lt_or_gt_of_ne ne with g|g
    · exact earlier i j g
    exact (earlier j i g).symm
  let ε := (R+(t:ℝ)^3)/t
  let s := fun j => ∑ i ∈ z j, (a i+1)
  let L := univ.filter (fun j => s j ≤ ε)
  have total : (∑ j, s j) ≤ R+(t:ℝ)^3 := by
    unfold s
    rw [← sum_biUnion (fun i _ j _ ne => dis ne)]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => by linarith [pos i])) ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow]
    exact add_le_add_left tot _
  have small : (univ \ L).card ≤ t := by
    have cap : (∑ _j ∈ univ \ L, ε) ≤ R+(t:ℝ)^3 := by
      refine le_trans (sum_le_sum (g:=s) fun j mj => ?_) (le_trans ?_ total)
      · exact (not_le.mp (fun e => (mem_sdiff.mp mj).2 (mem_filter.mpr ⟨mem_univ _,e⟩))).le
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ =>
        sum_nonneg fun i _ => by linarith [pos i])
    rw [sum_const,nsmul_eq_mul] at cap
    have p : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have d : 0 < R+(t:ℝ)^3 :=
      add_pos_of_nonneg_of_pos ((sum_nonneg fun i _ => pos i).trans tot) (by positivity)
    have e : 0 < ε := div_pos d p
    have idn : (t:ℝ)*ε = R+(t:ℝ)^3 := mul_div_cancel₀ _ p.ne'
    rw [← idn] at cap
    exact Nat.cast_le.mp (le_of_mul_le_mul_right cap e)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at small
  have ne : L.Nonempty := card_pos.mp (by nlinarith [show t^2 ≤ t+L.card by omega])
  refine ⟨L.image w,ne.image _,card_image_le.trans (by simpa using card_le_univ L),?_,?_,?_⟩
  · rintro _ m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact size j
  · rintro _ m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp hj).2
  have cells : (L.image w).biUnion (fun q => Icc q.1 q.2) = L.biUnion z := by
    ext x
    simp [z,mem_biUnion]
  rw [cells]
  rw [card_biUnion (fun i _ j _ ne => dis ne)]
  simp_rw [size,sum_const,smul_eq_mul]
  have z := Nat.mul_le_mul_right t (show t^2 ≤ L.card+t by omega)
  rw [Nat.sub_le_iff_le_add]
  linarith only [z]

lemma budget (u : Rule p (h+1) R) {t : ℕ} (ht : 2*h+2 ≤ t) (hw : 2 ≤ W)
    (room : 2*(t^3*W) ≤ m) :
    (2*(h:ℝ)+1)*W*((t:ℝ)^3 - (2*h+2)*(t:ℝ)^2) ≤
      (R+(t:ℝ)^3+4*(h+1:ℝ)+3*((R+t^3)/t))^2 := by
  classical
  let a := fun i : Fin (t^3) => mass p W (i.val*W)
  have pos (i) : 0 ≤ a i := sub_nonneg.mpr (monoF u (Nat.le_add_right _ _))
  have t0 : 0 < t := by omega
  have hm : 0 < m := lt_of_lt_of_le (by have : 0 < W := (by omega); positivity) room
  have tot : (∑ i, a i) ≤ R := total_mass u (by omega) room hm
  obtain ⟨U,ne,uc,sz,small,vc⟩ := light (by omega : 2 ≤ t) a pos tot
  let L := (range W).filter fun l => 2*l+1 < W
  have ok : 0 ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  choose l hl best using fun i => exists_max_image L (localPay W (a i)) ⟨0,ok⟩
  have len i := (mem_filter.mp (hl i)).2
  let b := fun i => localPay W (a i) (l i)
  have bn (i) : 0 ≤ b i := by
    simpa [b,localPay] using best i 0 ok
  have test (i) (k : ℕ) (hk : 2*(k:ℝ)+1 < W) :
      2*(k:ℝ)*(1-((2*(k:ℝ)+1)*a i)/((W:ℝ)-(2*(k:ℝ)+1))) ≤ b i := by
    have y : 2*k+1<W := by exact_mod_cast hk
    exact best i k (mem_filter.mpr ⟨mem_range.mpr (by omega),y⟩)
  have ev (E : Finset (Fin (t^3))) (e : E.card = 2*h+2) := batch u room l len E (by omega)
  have rr : 0 ≤ R := (sum_nonneg fun i _ => pos i).trans tot
  have x := ordinal_ef1_batch_bin_bound h a b R W ((R+t^3)/t) U pos bn (by exact_mod_cast hw)
    (by positivity) ne (fun w hw => (sz w hw).symm ▸ ht) small test ev
  dsimp only at x
  rw [Fintype.card_fin,Nat.cast_pow] at x
  refine le_trans ?_ x
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have cu : (U.card:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast uc
  have cv : (t:ℝ)^3 ≤ ((U.biUnion fun w => Icc w.1 w.2).card:ℝ) + t^2 := by
    exact_mod_cast (Nat.sub_le_iff_le_add.mp vc)
  linarith [mul_le_mul_of_nonneg_left cu (show 0 ≤ (2*(h:ℝ)+1) by positivity)]

def coeff (h : ℕ) (t : ℝ) := (2*h+1)*(1-(2*h+2)/t)
def factor (t : ℝ) := 1 + 3/t
def loss (h : ℕ) (t : ℝ) := t^3 + 4*(h+1:ℝ) + 3*(t^3/t) + √(coeff h t * t^3)

lemma slope (u : Rule p (h+1) R) {t k : ℕ} (ht : 2*h+2 ≤ t)
    (hm : m = 2*k) (hk : 2*t^3 ≤ k) :
    √(coeff h t) * √(k:ℝ) ≤ factor t * R + loss h t := by
  let W := k/t^3
  have ht0 : 0 < t := by omega
  have tp : 0 < t^3 := by positivity
  have hw : 2 ≤ W := (Nat.le_div_iff_mul_le tp).mpr hk
  have room : 2*(t^3*W) ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le k _)
  have b := budget u ht hw room
  have tpos : 0 < (t:ℝ) := by positivity
  have cp : 0 ≤ coeff h t := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    rw [div_le_iff₀ tpos,one_mul]
    exact_mod_cast ht
  have fits : (k:ℝ)-(t:ℝ)^3 ≤ t^3*(W:ℝ) := by
    have q := Nat.mod_add_div k (t^3)
    have e : k ≤ t^3*W+t^3 := by
      dsimp [W]
      have g := Nat.mod_lt k tp
      omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast e)
  have eq : coeff h t * ((t:ℝ)^3*W) =
      (2*(h:ℝ)+1)*W*((t:ℝ)^3 - (2*h+2)*(t:ℝ)^2) := by
    unfold coeff
    field_simp
  let Q := R+(t:ℝ)^3+4*(h+1:ℝ)+3*((R+t^3)/t)
  have rr := PairRecourse.zero_le u
  have qp : 0 ≤ Q := by unfold Q;positivity
  have q : coeff h t * ((k:ℝ)-t^3) ≤ Q^2 :=
    (mul_le_mul_of_nonneg_left fits cp).trans (eq.le.trans b)
  have ee : factor t * R + loss h t = Q + √(coeff h t * (t:ℝ)^3) := by
    unfold factor loss Q
    ring
  rw [ee]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt cp,Real.sq_sqrt (by positivity),add_sq,
      Real.sq_sqrt (mul_nonneg cp (by positivity))]
  linarith only [q,show 0 ≤ 2*Q*√(coeff h t*(t:ℝ)^3) by positivity]

open Filter Topology

lemma pick_t (h : ℕ) (c : ℝ) (hc : c < √(((h:ℝ)+1)-1/2)) :
    ∃ t : ℕ, 2*h+2 ≤ t ∧ factor t * c * √2 < √(coeff h t) := by
  have inv : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have fac : Tendsto (fun t : ℕ => factor t) atTop (𝓝 1) := by
    simpa [factor,div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).add (inv.const_mul 3)
  have co : Tendsto (fun t : ℕ => coeff h t) atTop (𝓝 (2*(h:ℝ)+1)) := by
    simpa [coeff,div_eq_mul_inv] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (inv.const_mul (2*(h:ℝ)+2))).const_mul (2*(h:ℝ)+1)
  have gap : 1*c*√2 < √(2*(h:ℝ)+1) := by
    rw [one_mul,show 2*(h:ℝ)+1 = ((h:ℝ)+1-1/2)*2 by ring,Real.sqrt_mul (by linarith [Nat.cast_nonneg (α:=ℝ) h])]
    exact mul_lt_mul_of_pos_right hc (by positivity)
  obtain ⟨t,lo,hi⟩ := ((eventually_ge_atTop (2*h+2)).and
    (Filter.Tendsto.eventually_lt ((fac.mul_const c).mul_const (√2)) co.sqrt gap)).exists
  exact ⟨t,lo,hi⟩

end
end OrdinalEF1CutPath
open OrdinalEF1CutPath Filter Topology

theorem ordinal_ef1_batch_sharp_lower :
    ∀ h : ℕ, 1 ≤ h → ∀ c : ℝ, c < Real.sqrt ((h:ℝ)-1/2) →
      ∀ᶠ k : ℕ in Filter.atTop,
        c ≤ ordinal_ef1_batch_recourse h (2*k) / Real.sqrt (2*(k:ℝ)) := by
  rintro (_|h) hh c hc
  · omega
  rw [Nat.cast_succ] at hc
  obtain ⟨t,ht,gap⟩ := pick_t h c hc
  let d := √(coeff h t) - factor t*c*√2
  have dp : 0 < d := sub_pos.mpr gap
  have large : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*t^3),large.eventually (eventually_ge_atTop (loss h t/d))]
    with k hk hz
  have kp : 0 < k := lt_of_lt_of_le (by have : 0 < t := (by omega);positivity) hk
  have fp : 0 < factor t := by unfold factor;positivity
  rw [le_div_iff₀ (by positivity)]
  unfold ordinal_ef1_batch_recourse
  refine le_csInf ⟨_,_,PairRecourse.feasible (h+1) (2*k)⟩ ?_
  intro R has
  obtain ⟨p,u⟩ := (ordinal_ef1_batch_symmetry _ _ _).mp has
  have b := slope u ht rfl hk
  have big := (div_le_iff₀ dp).mp hz
  dsimp [d] at big
  rw [Real.sqrt_mul (by norm_num)]
  exact le_of_mul_le_mul_left (by linarith only [b,big]) fp
