import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedPrice

/-!
# condorcet_rank_capped_allocation

Topic: social_choice   Node: bd3e0ab913e2

Provenance: helper lemma. OP-4157, IN-2670. For condorcet_rank_shared_reserve in the independent attempt on condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/bin_caps.md and the opposition problem in https://hexagonmath.org/pdf/2611.00898v1.

On n bins with nonnegative row masses p summing to one, positive u with nu=1 and reserve polygon W above iu−.499 at every prefix mass Gᵢ for i≤n, every k≤n admits a nonnegative allocation of the first k columns of size u with the cap and outstanding-mass invariants of CapRun.Build at every intermediate cutoff.
-/

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}

def init : ℝ := 4577/10000
def G (p : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, p j
@[simp] lemma G_zero : G p 0=0 := by simp [G]
lemma step (p : ℕ → ℝ) (i : ℕ) : G p (i+1)=G p i+p i := sum_range_succ ..
lemma cut (p : ℕ → ℝ) (ij : i ≤ j) : G p i+(∑ l ∈ Ico i j, p l)=G p j :=
  sum_range_add_sum_Ico p ij
lemma ordered (hp : ∀ i < n, 0 ≤ p i) (ij : i ≤ j) (jn : j ≤ n) : G p i ≤ G p j := by
  rw [← cut p ij]
  exact le_add_of_nonneg_right (sum_nonneg fun _ h => hp _ ((mem_Ico.mp h).2.trans_le jn))
lemma pos (hp : ∀ i < n, 0 ≤ p i) (jn : j ≤ n) : 0 ≤ G p j :=
  sum_nonneg fun _ h => hp _ ((mem_range.mp h).trans_le jn)

def W (v : ℝ) := min (P v) (v/4+251/1000)
def inc (F : ℝ → ℝ) (p : ℕ → ℝ) (i : ℕ) := F (G p (i+1))-F (G p i)
lemma telesc (F : ℝ → ℝ) (p : ℕ → ℝ) (i : ℕ) :
    G (inc F p) i=F (G p i)-F 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [step,ih,inc]; ring

lemma slopes {a b : ℝ} (ab : a ≤ b) :
    2/5*(b-a) ≤ P b-P a ∧ P b-P a ≤ b-a := by
  have e (l r s t d D : ℝ) (h : d ≤ l-r ∧ l-r ≤ D) (g : d ≤ s-t ∧ s-t ≤ D) :
      d ≤ min l s-min r t ∧ min l s-min r t ≤ D := by
    constructor
    · rw [le_sub_iff_add_le]
      exact le_min (by linarith [min_le_left r t]) (by linarith [min_le_right r t])
    rw [sub_le_iff_le_add]
    rcases le_total r t with h'|h'
    · rw [min_eq_left h']; linarith [min_le_left l s]
    rw [min_eq_right h']; linarith [min_le_right l s]
  unfold P
  repeat' first | apply e | constructor
  all_goals linarith

lemma widths (pi : 0 ≤ p i) : 0 ≤ inc W p i ∧ inc W p i ≤ inc P p i ∧ inc P p i ≤ p i := by
  have e := step p i
  have a := slopes (show G p i ≤ G p (i+1) by linarith)
  unfold inc W
  refine ⟨sub_nonneg.mpr (min_le_min (by linarith) (by linarith)),?_,by linarith⟩
  rcases le_total (P (G p i)) (G p i / 4 + 251 / 1000) with h|h
  · rw [min_eq_left h]; exact sub_le_sub (min_le_left _ _) le_rfl
  rw [min_eq_right h]
  linarith [min_le_right (P (G p (i+1))) (G p (i+1)/4+251/1000)]

def debt (p c : ℕ → ℝ) (i : ℕ) := max 0 (inc P p i-c i*p i)
def S (n : ℕ) (p c : ℕ → ℝ) (t : ℝ) (i : ℕ) :=
  t - ∑ j ∈ Ico i n, debt p c j

structure Trace (n : ℕ) (p : ℕ → ℝ) (u : ℝ) (k : ℕ) (c h : ℕ → ℝ) : Prop where
  up : Monotone c
  low : ∀ i, 0 ≤ c i
  free : ∀ i, k ≤ i → c i=1
  time : ∀ i < n, (∀ j < i, c j < c i) → 0 < c i →
    S n p c (max init (k*u)) i ≤ max init (i*u)
  zero : ∀ i < n, 0 ≤ h i
  orig : ∀ i < n, h i ≤ inc P p i
  rem : ∀ i < n, h i ≤ c i*p i
  wait : ∀ i < n, k ≤ i → inc W p i ≤ h i
  mass : G h n=1-max init (k*u)

lemma stale (T : Trace n p u k c h) (i : ℕ) (hi : i < n) :
    h i ≤ inc P p i-debt p c i := by
  rw [le_sub_comm,debt,max_le_iff]; constructor <;> linarith [T.orig i hi,T.rem i hi]

lemma diffS (hi : i < n) : S n p c t (i+1) = S n p c t i + debt p c i := by
  unfold S
  have e := cut (debt p c) hi
  have a := cut (debt p c) hi.le
  rw [step] at e
  linarith

lemma upperS : S n p c t i ≤ t :=
  sub_le_self _ (sum_nonneg fun _ _ => le_max_left ..)

lemma monoS (ij : i ≤ j) (jn : j ≤ n) : S n p c t i ≤ S n p c t j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [diffS jn]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (le_max_left ..))

end
end CapRun

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}

def adjust (p h : ℕ → ℝ) (k : ℕ) (v : ℝ) (i : ℕ) : ℝ :=
  if i < k then min (h i) (max 0 v*p i)
  else h i + min 0 v*(h i-inc W p i)

lemma slot (hp : ∀ i < n, 0 ≤ p i) (T : Trace n p u k c h)
    (ku : k+1 ≤ n) (hu : 0 < u) (_bound : (k+1:ℕ)*u ≤ 1)
    (floor : (k+1:ℕ)*u-499/1000 ≤ W (G p (k+1))) (one : G p n=1) :
    ∃ v ∈ Set.Icc (-1:ℝ) 1, G (adjust p h (k+1) v) n=1-max init ((k+1:ℕ)*u) := by
  have left : G (adjust p h (k+1) (-1)) n = 501/1000-W (G p (k+1)) := by
    rw [← cut _ ku]
    have e : G (adjust p h (k+1) (-1)) (k+1)=0 := by
      apply sum_eq_zero
      intro i hi
      have ik := mem_range.mp hi
      simp only [adjust,if_pos ik,max_eq_left (by norm_num : (-1:ℝ) ≤ 0),zero_mul,
        min_eq_right (T.zero i (ik.trans_le ku))]
    rw [e,zero_add]
    have q := cut (inc W p) ku
    rw [telesc,telesc,one] at q
    have eq : (∑ i ∈ Ico (k+1) n, adjust p h (k+1) (-1) i)=
        ∑ i ∈ Ico (k+1) n, inc W p i := by
      apply sum_congr rfl
      intro i hi
      rw [adjust,if_neg (not_lt.mpr (mem_Ico.mp hi).1),min_eq_right (by norm_num : (-1:ℝ) ≤ 0)]
      ring
    rw [eq]
    linarith [show W 1=501/1000 by norm_num [W,P]]
  have right : G (adjust p h (k+1) 1) n=G h n := by
    apply sum_congr rfl
    intro i hi
    have l := (T.orig i (mem_range.mp hi)).trans (widths (hp i (mem_range.mp hi))).2.2
    simp [adjust,l]
  have cont : Continuous (fun v => G (adjust p h (k+1) v) n) := by
    unfold G
    apply continuous_finsetSum
    intro i _
    simp only [adjust]
    split <;> fun_prop
  have le : 0 ≤ W (G p (k+1)) := by
    have e := pos (n:=n) (p:=inc W p) (fun i hi => (widths (hp i hi)).1) ku
    rw [telesc,show W 0=0 by norm_num [W,P]] at e
    linarith
  apply intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num) cont.continuousOn
  simp only [Set.mem_Icc,left,right,T.mass]
  constructor
  · rcases le_total init ((k+1:ℕ)*u) with l|l
    · rw [max_eq_right l]; linarith
    rw [max_eq_left l]; unfold init; linarith
  exact sub_le_sub_left (max_le_max le_rfl (by push_cast; linarith)) _

def lower (c : ℕ → ℝ) (k : ℕ) (v : ℝ) (i : ℕ) :=
  if i < k then min (c i) (max 0 v) else c i


lemma serves (T : Trace n p u k c h) (hp : ∀ i < n, 0 ≤ p i)
    (v : ℝ) (lo : -1 ≤ v) (_hi : v ≤ 1) (in' : i < n) :
    0 ≤ adjust p h (k+1) v i ∧ adjust p h (k+1) v i ≤ h i ∧
    adjust p h (k+1) v i ≤ lower c (k+1) v i*p i ∧
    (k+1 ≤ i → inc W p i ≤ adjust p h (k+1) v i) := by
  unfold adjust lower
  by_cases e : i < k+1
  · rw [if_pos e,if_pos e]
    refine ⟨le_min (T.zero i in') (mul_nonneg (le_max_left ..) (hp i in')), min_le_left ..,
      ?_,fun he => False.elim (by omega)⟩
    rw [min_mul_of_nonneg _ _ (hp i in')]
    exact min_le_min (T.rem i in') le_rfl
  rw [if_neg e,if_neg e]
  have a := sub_nonneg.mpr (T.wait i in' (by omega))
  have r := mul_le_mul_of_nonneg_right (min_le_left (0:ℝ) v) a
  have l := mul_le_mul_of_nonneg_right (le_min (by norm_num : (-1:ℝ) ≤ 0) lo) a
  refine ⟨by linarith [(widths (hp i in')).1],by linarith,by linarith [T.rem i in'],fun _ => by linarith⟩

lemma pays (T : Trace n p u k c h) (hp : ∀ i < n, 0 ≤ p i)
    {v : ℝ} (vp : 0 ≤ v) (in' : i < n) :
    h i-adjust p h (k+1) v i ≤ debt p (lower c (k+1) v) i - debt p c i := by
  by_cases e : i < k+1
  · have r : debt p c i ≤ debt p (lower c (k+1) v) i := by
      apply max_le_max le_rfl
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by rw [lower,if_pos e]; exact min_le_left ..)
        (hp i in')) _
    have b : inc P p i - max 0 v*p i ≤ debt p (lower c (k+1) v) i := by
      apply le_trans _ (le_max_right _ _)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by rw [lower,if_pos e]; exact min_le_right ..)
        (hp i in')) _
    rw [adjust,if_pos e,sub_le_comm]
    apply le_min <;> linarith only [r,b,stale T i in']
  simp [adjust,debt,lower,e,min_eq_left vp]

lemma advance (T : Trace n p u k c h) (hp : ∀ i < n, 0 ≤ p i)
    {v : ℝ} (lo : -1 ≤ v) (hi : v ≤ 1)
    (full : G (adjust p h (k+1) v) n=1-max init ((k+1:ℕ)*u)) (hu : 0 < u) :
    Trace n p u (k+1) (lower c (k+1) v) (adjust p h (k+1) v) := by
  refine ⟨?_,?_,?_,?_,fun i h' => (serves T hp v lo hi h').1,
    fun i h' => (serves T hp v lo hi h').2.1.trans (T.orig i h'),
    fun i h' => (serves T hp v lo hi h').2.2.1,fun i h' => (serves T hp v lo hi h').2.2.2,full⟩
  · intro i j ij
    unfold lower
    split <;> split
    · exact min_le_min (T.up ij) le_rfl
    · exact (min_le_left ..).trans (T.up ij)
    · omega
    exact T.up ij
  · intro i
    unfold lower
    split
    · exact le_min (T.low _) (le_max_left ..)
    exact T.low _
  · intro i ii
    rw [lower,if_neg (by omega),T.free i (by omega)]
  intro i hin jump pp
  by_cases ik : k+1 ≤ i
  · exact upperS.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ik) hu.le))
  rw [lower,if_pos (not_le.mp ik),lt_min_iff] at pp
  have vp : 0 < v := (lt_max_iff.mp pp.2).resolve_left (lt_irrefl _)
  have old (j : ℕ) (ji : j < i) : c j < c i ∧ c j < max 0 v := by
    have e := jump j ji
    rw [lower,lower,if_pos (by omega),if_pos (by omega)] at e
    have w : c j < min (c i) (max 0 v) :=
      (min_lt_iff.mp e).resolve_right (not_lt.mpr (min_le_right ..))
    exact lt_min_iff.mp w
  have lost : G (fun j => h j-adjust p h (k+1) v j) i=0 := by
    apply sum_eq_zero
    intro j hj
    have ji := mem_range.mp hj
    have a := (T.rem j (ji.trans hin)).trans
      (mul_le_mul_of_nonneg_right (old j ji).2.le (hp j (ji.trans hin)))
    rw [adjust,if_pos (by omega),min_eq_left a,sub_self]
  have b := cut (fun j => h j-adjust p h (k+1) v j) hin.le
  rw [lost,zero_add] at b
  change _ = ∑ j ∈ range n, (h j-adjust p h (k+1) v j) at b
  rw [sum_sub_distrib (s:=range n),← G,← G,full,T.mass] at b
  have e : (∑ j ∈ Ico i n, (h j-adjust p h (k+1) v j)) ≤
      ∑ j ∈ Ico i n, (debt p (lower c (k+1) v) j-debt p c j) :=
    sum_le_sum fun _ hj => pays T hp vp.le (mem_Ico.mp hj).2
  rw [b,sum_sub_distrib] at e
  have z := T.time i hin (fun j hj => (old j hj).1) pp.1
  unfold S at z ⊢
  linarith only [e,z]

end
end CapRun

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}

def mix (p : ℕ → ℝ) (u : ℝ) (k i : ℕ) :=
  (p i-inc P p i)*(min init (k*u)/init)+inc P p i

lemma mix_bound (hi : 0 ≤ p i) (hu : 0 < u) :
    mix p u k i ≤ p i ∧ mix p u k i ≤ mix p u (k+1) i := by
  have hz : 0 < init := by norm_num [init]
  have m := sub_nonneg.mpr (widths hi).2.2
  unfold mix
  constructor
  · linarith only [mul_le_of_le_one_right m ((div_le_one hz).mpr (min_le_left init (k*u)))]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (min_le_min le_rfl (by push_cast; linarith : (k:ℝ)*u ≤ (↑(k+1:ℕ):ℝ)*u)) hz.le) m) _

lemma mix_sum (one : G p n=1) (k : ℕ) :
    (∑ i ∈ range n, mix p u k i) = min init (k*u)+1-init := by
  simp only [mix,sum_add_distrib,← sum_mul,sum_sub_distrib]
  rw [← G,← G,telesc,one]
  rw [show P 1=5423/10000 by norm_num [P],show P 0=0 by norm_num [P]]
  unfold init
  ring

lemma begin_trace (hp : ∀ i < n, 0 ≤ p i) (one : G p n=1) :
    Trace n p u 0 (fun _ => 1) (inc P p) := by
  refine ⟨monotone_const,fun _ => zero_le_one,fun _ _ => rfl,?_,
    fun i hi => (widths (hp i hi)).1.trans (widths (hp i hi)).2.1,fun _ _ => le_rfl,
    fun i hi => by simpa using (widths (hp i hi)).2.2,fun i hi _ => (widths (hp i hi)).2.1,?_⟩
  · intro i _ jump _
    have : i=0 := by
      by_contra! hi
      exact lt_irrefl (1:ℝ) (jump 0 (by omega))
    subst i
    exact upperS
  rw [telesc,one]
  norm_num [init,P]


def Build (n : ℕ) (p : ℕ → ℝ) (u : ℝ) (k : ℕ) (J : ℕ → ℕ → ℝ) :=
  (∀ i < n, ∀ j < k, 0 ≤ J i j) ∧
  (∀ j < k, (∑ i ∈ range n, J i j)=u) ∧
  ∀ l ≤ k, ∃ c h, Trace n p u l c h ∧ ∀ i < n, G (J i) l=mix p u l i-h i

end
end CapRun

open CapRun

theorem condorcet_rank_capped_allocation {n k : ℕ} {p : ℕ → ℝ} {u : ℝ}
    (hp : ∀ i < n, 0 ≤ p i) (one : G p n=1)
    (hu : 0 < u) (tot : n*u=1) (floor : ∀ i≤n, i*u-499/1000 ≤ W (G p i))
    (kn : k ≤ n) : ∃ J, Build n p u k J := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0,fun _ _ _ hj => by omega,fun _ hj => by omega,?_⟩
    intro l ll
    have : l=0 := by omega
    subst l
    refine ⟨_,_,begin_trace hp one,fun i hi => ?_⟩
    norm_num [mix,init]
  | succ k ih =>
    obtain ⟨J,posJ,col,hist⟩ := ih (by omega)
    obtain ⟨c,h,T,e⟩ := hist k le_rfl
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kn) hu.le
    obtain ⟨v,⟨lo,hi⟩,full⟩ := slot hp T kn hu (b.trans_eq tot) (floor _ kn) one
    let w := adjust p h (k+1) v
    let y := fun i => mix p u (k+1) i-w i-(mix p u k i-h i)
    let K := fun i j => if j=k then y i else J i j
    have keep (i l : ℕ) (hl : l≤k) : G (K i) l=G (J i) l := by
      apply sum_congr rfl
      intro j hj
      exact if_neg ((mem_range.mp hj).trans_le hl).ne
    refine ⟨K,?_,?_,?_⟩
    · intro i hi' j hj
      by_cases jk : j=k
      · simp only [K,jk,if_true,y,w]
        linarith only [(mix_bound (k:=k) (hp i hi') hu).2,(serves T hp v lo hi hi').2.1]
      simpa only [K,if_neg jk] using posJ i hi' j (by omega)
    · intro j hj
      by_cases jk : j=k
      · simp only [K,jk,if_true,y,w,sum_sub_distrib,mix_sum one]
        rw [← G,← G,full,T.mass]
        have a := min_add_max init ((k+1:ℕ)*u)
        have d := min_add_max init (k*u)
        push_cast at a ⊢
        linarith only [a,d]
      simpa only [K,if_neg jk] using col j (by omega)
    intro l hl
    by_cases lk : l≤k
    · obtain ⟨c',h',ts,vv⟩ := hist l lk
      exact ⟨_,_,ts,fun i hin => (keep i l lk).trans (vv i hin)⟩
    have : l=k+1 := by omega
    subst l
    refine ⟨_,_,advance T hp lo hi full hu,fun i hin => ?_⟩
    rw [step,keep i k le_rfl,e i hin]
    simp only [K,if_true,y,w]
    ring
