import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_rank_two_reply_obstruction

Topic: social_choice   Node: 4abf443515f2

Provenance: original. Related work: OP-4157, IN-2651. Original result on the two sequential rank replies. The question concerns repeated uniform replies to four candidates, motivated by the four-seat opposition model in https://hexagonmath.org/pdf/2611.00898v1 and the independent-sampling upper bound in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/two_replies.md.

For each positive integer k there is a finite weighted table D of total weight 20000 and a family X of seven natural ranks per row and offset. For every row code and each of the 60k offsets, each rank is less than 20k. Summing row weights over all offsets, for each cutoff t≤20k every single rank is below t on weight 60000t, and every subset S is simultaneously below t on at least 20000 times 60k times (t/(20k)) to the power |S|. For any natural-valued replies Y,Z on row codes and offsets, if the weight with Y≥15k is at most 300000k and the weight with Z≥12k is at most 480000k, the weight of wins counting both Y at least the maximum of ranks indexed 3,4,5,6 and Z at least the maximum of Y and ranks indexed 0,1,2 is at most 1196340k.
-/

open Finset
namespace RankDouble

abbrev Table := List (ℕ × ℕ)
abbrev Scores := ℕ → ℕ → Fin 7 → ℕ
abbrev Reply := ℕ → ℕ → ℕ

def weight : Table → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | (w,r)::D, f => w * f r + weight D f

def sumRows (D : Table) (k : ℕ) (f : Reply) : ℕ :=
  ∑ h ∈ range (60*k), weight D (fun r => f r h)

def joint (D : Table) (k : ℕ) (X : Scores) (S : Finset (Fin 7)) (t : ℕ) : ℕ :=
  sumRows D k (fun r h => if ∀ i ∈ S, X r h i < t then 1 else 0)

def first (X : Scores) (r h : ℕ) :=
  max (max (X r h 3) (X r h 4)) (max (X r h 5) (X r h 6))
def last3 (X : Scores) (r h : ℕ) := max (X r h 0) (max (X r h 1) (X r h 2))
def wins (X : Scores) (Y Z : Reply) (r h : ℕ) : ℕ :=
  (if first X r h ≤ Y r h then 1 else 0) +
    if max (Y r h) (last3 X r h) ≤ Z r h then 1 else 0

def cell (r : ℕ) (i : Fin 7) : ℕ := r / 10^i.val % 10 % 3
def level (k h j : ℕ) : ℕ :=
  if j=0 then h/5 else if j=1 then 12*k+h/20 else 15*k+h/12
def marks (k : ℕ) : Scores := fun r h i => level k h (cell r i)

def cnt (b : Fin 7 → Bool) : ℕ := ∑ i, if b i then 1 else 0
def base (D : Table) (b : Fin 7 → Bool) (j : ℕ) : ℕ :=
  weight D (fun r => if ∀ i : Fin 7, b i = true → cell r i < j then 1 else 0)

def gate (r : ℕ) : Prop := cell r 0=0 ∧ cell r 1=0 ∧ cell r 2=0
def good (r j : ℕ) : Prop := cell r 3<j ∧ cell r 4<j ∧ cell r 5<j ∧ cell r 6<j
instance (r : ℕ) : Decidable (gate r) := by unfold gate; infer_instance
instance (r j : ℕ) : Decidable (good r j) := by unfold good; infer_instance

def fee (r : ℕ) : ℕ :=
  (if gate r ∨ good r 2 then 1 else 0) + if gate r ∧ good r 1 then 1 else 0

def table : Table := [
  (561,0), (691,1000000), (691,100000), (691,10000), (691,1000), (995,1111000),
  (592,100), (592,10), (592,1),
  (812,2000200), (812,200200), (812,20200), (812,2200),
  (812,2000020), (812,200020), (812,20020), (812,2020),
  (812,2000002), (812,200002), (812,20002), (812,2002),
  (282,111), (2126,2222111), (438,2111222), (438,1211222), (438,1121222), (438,1112222)]

def Test (b : Fin 7 → Bool) (j x : ℕ) : Prop :=
  20000*x^cnt b ≤ base table b j * 20^cnt b ∧
  (cnt b = 1 → base table b j = 1000*x)
instance (b : Fin 7 → Bool) (j x : ℕ) : Decidable (Test b j x) := by unfold Test;infer_instance

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
lemma tot : weight table (fun _ => 1) = 20000 := by decide +kernel
lemma sumfee : weight table fee = 6939 := by decide +kernel

lemma checked (b : Fin 7 → Bool) :
    Test b 0 0 ∧ Test b 1 12 ∧ Test b 2 15 ∧ Test b 3 20 := by
  have allbits : ∀ a b c d e f g : Bool,
      let v := ![a,b,c,d,e,f,g]
      Test v 0 0 ∧ Test v 1 12 ∧ Test v 2 15 ∧ Test v 3 20 := by decide +kernel
  have e : ![b 0,b 1,b 2,b 3,b 4,b 5,b 6] = b := by
    funext i
    fin_cases i <;> rfl
  simpa only [e] using allbits (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)

def sel (S : Finset (Fin 7)) (i : Fin 7) : Bool := decide (i ∈ S)
lemma cnt_sel (S : Finset (Fin 7)) : cnt (sel S) = S.card := by
  simp [cnt,sel]

lemma split (k t : ℕ) (ht : t ≤ 20*k) (b : Fin 7 → Bool) :
    ∃ j l r z : ℕ, Test b j l ∧ Test b (j+1) r ∧ z ≤ 60*k ∧
      (60*k-z)*l + z*r = 60*t ∧
      ∀ h < 60*k, ∀ x : ℕ, x < 3 →
        (level k h x < t ↔ x < (if h < z then j+1 else j)) := by
  obtain ⟨p,q,u,v⟩ := checked b
  by_cases a : t ≤ 12*k
  · refine ⟨0,0,12,5*t,p,q,by omega,by omega,?_⟩
    intro h hh x hx
    interval_cases x <;> simp [level] <;> split_ifs <;> omega
  by_cases c : t ≤ 15*k
  · refine ⟨1,12,15,20*(t-12*k),q,u,by omega,by omega,?_⟩
    intro h hh x hx
    interval_cases x <;> simp [level] <;> split_ifs <;> omega
  refine ⟨2,15,20,12*(t-15*k),u,v,by omega,by omega,?_⟩
  intro h hh x hx
  interval_cases x <;> simp [level] <;> split_ifs <;> omega

lemma piece (n z u v : ℕ) (hz : z ≤ n) :
    (∑ h ∈ range n, if h < z then v else u) = (n-z)*u + z*v := by
  conv_lhs => rw [← Nat.add_sub_of_le hz, sum_range_add]
  rw [sum_const_nat (s:=range z) (m:=v) (fun i hi => if_pos (mem_range.mp hi)),
      sum_const_nat (s:=range (n-z)) (m:=u) (fun i _ => if_neg (by omega)),
      card_range,card_range,Nat.add_comm]

lemma interp (D : Table) (S : Finset (Fin 7)) (k t j z : ℕ) (hz : z ≤ 60*k)
    (rule : ∀ h < 60*k, ∀ x : ℕ, x < 3 →
      (level k h x < t ↔ x < (if h < z then j+1 else j))) :
    joint D k (marks k) S t =
      (60*k-z) * base D (sel S) j + z * base D (sel S) (j+1) := by
  unfold joint sumRows
  have step (h : ℕ) (hh : h ∈ range (60*k)) :
      weight D (fun r => if ∀ i ∈ S, marks k r h i < t then 1 else 0) =
        if h<z then base D (sel S) (j+1) else base D (sel S) j := by
    rw [← apply_ite (base D (sel S))]
    unfold base
    apply congrArg (weight D)
    funext r
    have a (i : Fin 7) : marks k r h i < t ↔ cell r i < (if h < z then j+1 else j) :=
      rule h (mem_range.mp hh) _ (Nat.mod_lt _ (by decide))
    simp only [a,sel,decide_eq_true_eq]
  rw [sum_congr rfl step]
  exact piece _ _ _ _ hz

lemma endpoints {b : Fin 7 → Bool} {j x : ℕ} (a : Test b j x) :
    20000 * ((x:ℝ)/20)^cnt b ≤ (base table b j : ℝ) := by
  have h : (20000:ℝ)*x^cnt b ≤ (base table b j : ℝ)*20^cnt b := by exact_mod_cast a.1
  rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]

lemma profile (S : Finset (Fin 7)) (k t : ℕ) (hk : 0 < k) (ht : t ≤ 20*k) :
    (20000:ℝ)*(60*k)*((t:ℝ)/(20*k))^S.card ≤ joint table k (marks k) S t ∧
    (S.card = 1 → joint table k (marks k) S t = 60000*t) := by
  obtain ⟨j,l,r,z,a,b,zs,law,cond⟩ := split k t ht (sel S)
  rw [interp table S k t j z zs cond]
  constructor
  · have he : ((60*k-z:ℕ):ℝ)*l + (z:ℝ)*r = 60*t := by exact_mod_cast law
    let p : ℝ := (60*k-z:ℕ)/(60*(k:ℝ))
    let q : ℝ := (z:ℝ)/(60*k)
    have pp : 0 ≤ p := by unfold p; positivity
    have qp : 0 ≤ q := by unfold q; positivity
    have ps : p+q = 1 := by
      unfold p q
      rw [← add_div,← Nat.cast_add,Nat.sub_add_cancel zs]
      push_cast
      exact div_self (by positivity)
    have h := (convexOn_pow (𝕜:=ℝ) S.card).2
      (show (l:ℝ)/20 ∈ Set.Ici 0 from show (0:ℝ) ≤ l/20 by positivity)
      (show (r:ℝ)/20 ∈ Set.Ici 0 from show (0:ℝ) ≤ r/20 by positivity) pp qp ps
    have h1 := endpoints a
    have h2 := endpoints b
    rw [cnt_sel] at h1 h2
    simp only [smul_eq_mul] at h
    have f : p*(l/20)+q*(r/20) = (t:ℝ)/(20*k) := by
      unfold p q
      field_simp
      linarith
    rw [f] at h
    have m : (20000:ℝ)*((t:ℝ)/(20*k))^S.card ≤
        p * (base table (sel S) j : ℝ) + q * (base table (sel S) (j+1) : ℝ) := by
      linarith only [h,mul_le_mul_of_nonneg_left h1 pp,mul_le_mul_of_nonneg_left h2 qp]
    rw [mul_right_comm]
    push_cast
    unfold p q at m
    field_simp at m
    linarith only [m]
  · intro c
    have h := (cnt_sel S).trans c
    rw [a.2 h,b.2 h]
    linarith only [law]

lemma range_level (k h j : ℕ) (hh : h < 60*k) (hj : j < 3) :
    level k h j < 20*k ∧ (level k h j < 12*k ↔ j=0) ∧
    (level k h j < 15*k ↔ j<2) := by
  interval_cases j <;> simp [level] <;> omega

lemma band (k r h : ℕ) (hh : h < 60*k) (i : Fin 7) :
    marks k r h i < 20*k ∧ (marks k r h i < 12*k ↔ cell r i=0) ∧
    (marks k r h i < 15*k ↔ cell r i<2) :=
  range_level k h _ hh (Nat.mod_lt _ (by decide))

lemma row_price (k r h : ℕ) (hh : h < 60*k) (Y Z : Reply) :
    wins (marks k) Y Z r h ≤ fee r + (if 15*k ≤ Y r h then 1 else 0) +
      (if 12*k ≤ Z r h then 1 else 0) := by
  have g : last3 (marks k) r h < 12*k ↔ gate r := by
    unfold last3 gate
    rw [max_lt_iff,max_lt_iff,(band k r h hh 0).2.1,(band k r h hh 1).2.1,
      (band k r h hh 2).2.1]
  have u : first (marks k) r h < 15*k ↔ good r 2 := by
    unfold first good
    simp only [max_lt_iff,(band k r h hh 3).2.2,(band k r h hh 4).2.2,
      (band k r h hh 5).2.2,(band k r h hh 6).2.2,and_assoc]
  have v : first (marks k) r h < 12*k ↔ good r 1 := by
    unfold first good
    simp only [max_lt_iff,(band k r h hh 3).2.1,(band k r h hh 4).2.1,
      (band k r h hh 5).2.1,(band k r h hh 6).2.1,Nat.lt_one_iff,and_assoc]
  unfold wins fee
  simp only [← g,← u,← v,max_le_iff]
  split_ifs <;> omega

lemma weight_le (D : Table) (f p q g : ℕ → ℕ) (h : ∀ r, f r ≤ p r + q r + g r) :
    weight D f ≤ weight D p + weight D q + weight D g := by
  induction D with
  | nil => simp [weight]
  | cons a D ih =>
    rcases a with ⟨w,r⟩
    simp only [weight]
    have u := Nat.mul_le_mul_left w (h r)
    simp only [Nat.left_distrib] at u
    omega

lemma bill (k : ℕ) (Y Z : Reply)
    (hy : sumRows table k (fun r h => if 15*k ≤ Y r h then 1 else 0) ≤ 300000*k)
    (hz : sumRows table k (fun r h => if 12*k ≤ Z r h then 1 else 0) ≤ 480000*k) :
    sumRows table k (wins (marks k) Y Z) ≤ 1196340*k := by
  have t := sum_le_sum (s:=range (60*k)) (fun h hh =>
    weight_le table (fun r => wins (marks k) Y Z r h) fee
      (fun r => if 15*k ≤ Y r h then 1 else 0) (fun r => if 12*k ≤ Z r h then 1 else 0)
      (fun r => row_price k r h (mem_range.mp hh) Y Z))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,sumfee] at t
  unfold sumRows at hy hz ⊢
  dsimp only at hy hz
  omega
end RankDouble

open RankDouble

theorem condorcet_rank_two_reply_obstruction (k : ℕ) (hk : 0<k) :
    ∃ (D : RankDouble.Table) (X : RankDouble.Scores), RankDouble.weight D (fun _ => 1)=20000 ∧
      (∀ r h : ℕ, h < 60*k → ∀ i, X r h i < 20*k) ∧
      (∀ i : Fin 7, ∀ t ≤ 20*k, RankDouble.joint D k X {i} t = 60000*t) ∧
      (∀ S : Finset (Fin 7), ∀ t ≤ 20*k,
        (20000:ℝ)*(60*k)*((t:ℝ)/(20*k))^S.card ≤ RankDouble.joint D k X S t) ∧
      ∀ Y Z : RankDouble.Reply,
        RankDouble.sumRows D k (fun r h => if 15*k ≤ Y r h then 1 else 0) ≤ 300000*k →
        RankDouble.sumRows D k (fun r h => if 12*k ≤ Z r h then 1 else 0) ≤ 480000*k →
        RankDouble.sumRows D k (RankDouble.wins X Y Z) ≤ 1196340*k := by
  refine ⟨table,marks k,tot,fun r h hh i => (band k r h hh i).1,?_,
    fun S t ht => (profile S k t hk ht).1,bill k⟩
  exact fun i t ht => (profile {i} k t hk ht).2 (card_singleton _)
