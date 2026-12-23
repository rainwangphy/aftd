import AFTD.Prelude

/-!
# condorcet_rank_prefix_transport

Topic: social_choice   Node: 6be0b09c0993

Provenance: helper lemma. OP-4157, IN-2587. Adaptive rank transmission test after the fixed fold approach to https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/rank_transmission.md for the model and exact witnesses.

Let a maximum rank have distribution d on n ordered bins, with positive mass at the top. Draw a cutoff and a fallback no larger than the cutoff, independently of this rank. Copy the rank through the cutoff and use the fallback above it. The output can be uniform exactly when the upper tail of d divided by the corresponding uniform tail is nondecreasing. Then one rule simultaneously maximizes copying at every input rank and matches cutoffs to fallbacks in increasing order.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 2500
noncomputable section
namespace RankTransport

def accum (a : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, a j
def remn (d : ℕ → ℝ) (i : ℕ) := 1-accum d i
def slot (u : ℝ) (d q : ℕ → ℝ) (i : ℕ) := u-q i*d i
def loss (d q : ℕ → ℝ) (t : ℕ) := (q t-q (t+1))*remn d (t+1)
def allocation (a b : ℕ → ℝ) (t i : ℕ) :=
  (min (accum a (t+1)) (accum b (i+1))-min (accum a (t+1)) (accum b i)) -
    (min (accum a t) (accum b (i+1))-min (accum a t) (accum b i))

variable {d a b q : ℕ → ℝ} {n : ℕ} {u : ℝ}

lemma z (a) : accum a 0 = 0 := by simp [accum]
lemma plus (a i) : accum a (i+1) = accum a i+a i := sum_range_succ _ _
lemma ordering (a : ℕ → ℝ) (p : ∀ i < n, 0 ≤ a i) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    accum a i ≤ accum a j :=
  sum_le_sum_of_subset_of_nonneg (range_mono ij) (fun r hr _ => p _ ((mem_range.mp hr).trans_le jn))

lemma arrange (ha : ∀ t < n, 0 ≤ a t) (hb : ∀ i < n, 0 ≤ b i)
    (dom : ∀ i ≤ n, accum a i ≤ accum b i) (eq : accum a n = accum b n) :
    (∀ t < n, ∀ i < n, 0 ≤ allocation a b t i ∧ (t < i → allocation a b t i = 0)) ∧
    (∀ t < n, (∑ i ∈ range n, allocation a b t i) = a t) ∧
    (∀ i < n, (∑ t ∈ range n, allocation a b t i) = b i) ∧
    (∀ t < n, ∀ s < n, t < s → ∀ i < n, ∀ j < n, j < i →
         allocation a b t i = 0 ∨ allocation a b s j = 0) := by
  have h (t i : ℕ) (ht : t < n) (hi : i < n) :
      accum a (t+1) ≤ accum b i ∨ accum b (i+1) ≤ accum a t → allocation a b t i = 0 := by
    have p := ordering a ha (Nat.le_succ t) ht
    have q := ordering b hb (Nat.le_succ i) hi
    unfold allocation
    rintro (l|l)
    · rw [min_eq_left (l.trans q),min_eq_left l,min_eq_left (p.trans (l.trans q)),min_eq_left (p.trans l)]
      ring
    rw [min_eq_right (l.trans p),min_eq_right (q.trans (l.trans p)),min_eq_right l,min_eq_right (q.trans l)]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht i hi
    refine ⟨?_,fun l => h t i ht hi (Or.inl ((dom _ ht).trans (ordering b hb l hi.le)))⟩
    have p := ordering a ha (Nat.le_succ t) ht
    have q := ordering b hb (Nat.le_succ i) hi
    unfold allocation
    simp only [min_def]
    split_ifs <;> linarith
  · intro t ht
    have l := ordering a ha (Nat.le_succ t) ht
    have r := (ordering a ha (show t+1 ≤ n from ht) le_rfl).trans_eq eq
    have g : 0 ≤ accum a t := (z a).symm.trans_le (ordering a ha (Nat.zero_le _) ht.le)
    unfold allocation
    rw [sum_sub_distrib,sum_range_sub (fun i => min (accum a (t+1)) (accum b i)),
      sum_range_sub (fun i => min (accum a t) (accum b i)),z,
      min_eq_left r,min_eq_left (l.trans r),min_eq_right (g.trans l),min_eq_right g, plus]
    ring
  · intro i hi
    have l := ordering b hb (Nat.le_succ i) hi
    have r := (ordering b hb (show i+1 ≤ n from hi) le_rfl).trans_eq eq.symm
    have g : 0 ≤ accum b i := (z b).symm.trans_le (ordering b hb (Nat.zero_le _) hi.le)
    unfold allocation
    rw [sum_range_sub (fun t => min (accum a t) (accum b (i+1))-min (accum a t) (accum b i)),
      z,min_eq_right r,min_eq_right (l.trans r),min_eq_left (g.trans l),min_eq_left g,plus]
    ring
  intro t ht s hs ts i hi j hj ji
  rcases le_total (accum a (t+1)) (accum b i) with l|l
  · exact Or.inl (h t i ht hi (Or.inl l))
  exact Or.inr (h s j hs hj (Or.inr ((ordering b hb ji hi.le).trans
    (l.trans (ordering a ha ts hs.le)))))

def Accept (n : ℕ) (u : ℝ) (d q : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :=
  q 0 = 1 ∧ q n = 0 ∧
  (∀ t < n, ∀ i < n, 0 ≤ w t i ∧ (t < i → w t i = 0)) ∧
  (∀ t < n, (∑ i ∈ range n, w t i) = q t-q (t+1)) ∧
  ∀ i < n, q i*d i + (∑ t ∈ range n, w t i*remn d (t+1)) = u

def Bound (n : ℕ) (u : ℝ) (d q : ℕ → ℝ) :=
  q 0 = 1 ∧ q n = 0 ∧ (∀ t < n, q (t+1) ≤ q t) ∧
  ∀ i < n, q i*d i ≤ u

structure Source (n : ℕ) (u : ℝ) (d : ℕ → ℝ) : Prop where
  hn : 0 < n
  hu : 0 < u
  tot : (n:ℝ)*u = 1
  pos : ∀ i < n, 0 ≤ d i
  full : accum d n = 1
  live : ∀ i < n, 0 < remn d i

variable (x : Source n u d)
include x

lemma Source.rem (i : ℕ) (hi : i ≤ n) : 0 ≤ remn d i :=
  sub_nonneg.mpr ((ordering d x.pos hi le_rfl).trans_eq x.full)

lemma Source.endpt : remn d n = 0 := by rw [remn,x.full,sub_self]

lemma Source.identity (s : Bound n u d q) (i : ℕ) :
    accum (slot u d q) i - accum (loss d q) i =
      q i * remn d i - ((n:ℝ)-i)*u := by
  induction i with
  | zero => simp only [z,s.1,remn,Nat.cast_zero]; linarith only [x.tot]
  | succ i ih =>
    rw [plus,plus]
    unfold slot loss at ih ⊢
    rw [Nat.cast_succ]
    have h : remn d (i+1) = remn d i-d i := by unfold remn; rw [plus]; ring
    rw [h]
    linarith only [ih]

lemma Source.cost {w : ℕ → ℕ → ℝ} (p : Accept n u d q w) : Bound n u d q := by
  obtain ⟨a,b,c,r,l⟩ := p
  refine ⟨a,b,fun t ht => sub_nonneg.mp ((r t ht) ▸
    sum_nonneg (s:=range n) (f:=w t) (fun i hi => (c t ht i (mem_range.mp hi)).1)),?_⟩
  intro i hi
  exact (le_add_of_nonneg_right (sum_nonneg (s:=range n) (f:=fun t => w t i*remn d (t+1))
    (fun t ht => mul_nonneg (c t (mem_range.mp ht) i hi).1 (x.rem _ (mem_range.mp ht))))).trans_eq (l i hi)
lemma Source.necessary {w : ℕ → ℕ → ℝ} (p : Accept n u d q w) :
    ∀ i < n, ((n:ℝ)-i)*d i ≤ remn d i := by
  intro i hi
  let H t j := w t j*remn d (t+1)
  have h (t : ℕ) (ht : t < n) (j : ℕ) (hj : j < n) : 0 ≤ H t j :=
    mul_nonneg (p.2.2.1 t ht j hj).1 (x.rem _ ht)
  have r (t) (ht : t < i) : loss d q t = ∑ j ∈ range i, H t j := by
    have tN := ht.trans hi
    unfold loss H
    rw [←p.2.2.2.1 t tN, ←sum_mul]
    congr 1
    symm
    exact sum_subset (range_mono hi.le) (fun j hj l => (p.2.2.1 t tN j (mem_range.mp hj)).2
      (ht.trans_le (Nat.le_of_not_gt (fun a => l (mem_range.mpr a)))))
  have z : accum (loss d q) i ≤ accum (slot u d q) i := by
    unfold accum
    rw [sum_congr rfl (fun t ht => r t (mem_range.mp ht)),sum_comm]
    refine sum_le_sum fun j hj => ?_
    have jy := (mem_range.mp hj).trans hi
    have c : slot u d q j = ∑ t ∈ range n, H t j := by
      unfold slot H
      linarith only [p.2.2.2.2 j jy]
    rw [c]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi.le)
      (fun t ht _ => h t (mem_range.mp ht) j jy)
  have a := x.cost p
  have e := x.identity a i
  apply le_of_mul_le_mul_left _ x.hu
  linarith only [mul_le_mul_of_nonneg_right (show ((n:ℝ)-i)*u ≤ q i*remn d i by
      linarith only [e,z]) (x.pos i hi),mul_le_mul_of_nonneg_right (a.2.2.2 i hi) (x.rem i hi.le)]

omit x
def recq (d : ℕ → ℝ) (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => if d i ≤ 0 then recq d u i else min (recq d u i) (u/d i)

def best (n : ℕ) (d : ℕ → ℝ) (u : ℝ) (i : ℕ) := if i<n then recq d u (i+1) else 0

include x
lemma Source.limit (i : ℕ) (hi : i < n) :
    0 ≤ recq d u (i+1) ∧ recq d u (i+1) ≤ recq d u i ∧ recq d u (i+1)*d i ≤ u := by
  induction i with
  | zero =>
    rw [recq,recq]
    split
    next l => exact ⟨zero_le_one,le_rfl,by rw [recq]; linarith [x.hu]⟩
    next l =>
      have v := lt_of_not_ge l
      exact ⟨le_min zero_le_one (div_nonneg x.hu.le v.le),min_le_left _ _,
        (le_div_iff₀ v).mp (min_le_right _ _)⟩
  | succ i ih =>
    have p := (ih (by omega)).1
    rw [recq]
    split
    next l => exact ⟨p,le_rfl,(mul_nonpos_of_nonneg_of_nonpos p l).trans x.hu.le⟩
    next l =>
      have v := lt_of_not_ge l
      exact ⟨le_min p (div_nonneg x.hu.le v.le),min_le_left _ _,
        (le_div_iff₀ v).mp (min_le_right _ _)⟩

lemma Source.greatest (c : Bound n u d q) (i : ℕ) (hi : i < n) : q i ≤ best n d u i := by
  rw [best,if_pos hi]
  induction i with
  | zero =>
    have l : q 0 ≤ recq d u 0 := by rw [recq,c.1]
    rw [recq]
    split
    · exact l
    next b => exact le_min l ((le_div_iff₀ (lt_of_not_ge b)).mpr (c.2.2.2 _ hi))
  | succ i ih =>
    have l := (c.2.2.1 i (by omega)).trans (ih (by omega))
    rw [recq]
    split
    · exact l
    next b => exact le_min l ((le_div_iff₀ (lt_of_not_ge b)).mpr (c.2.2.2 _ hi))

lemma Source.optimal (ratio : ∀ i < n, ((n:ℝ)-i)*d i ≤ remn d i) :
    Bound n u d (best n d u) ∧
    ∀ i ≤ n, ((n:ℝ)-i)*u ≤ best n d u i*remn d i := by
  have e : best n d u 0=1 := by
    have a := ratio 0 x.hn
    simp only [Nat.cast_zero,sub_zero,remn,z] at a
    have c : d 0 ≤ u := le_of_mul_le_mul_left (a.trans_eq x.tot.symm)
      (by exact_mod_cast x.hn : 0 < (n:ℝ))
    rw [best,if_pos x.hn,recq,recq]
    split
    · rfl
    next l => exact min_eq_left ((le_div_iff₀ (lt_of_not_ge l)).mpr (by simpa using c))
  have f : best n d u n=0 := by simp [best]
  have b : Bound n u d (best n d u) := by
    refine ⟨e,f,?_,?_⟩
    · intro i hi
      rw [best,best,if_pos hi]
      split
      next l => exact (x.limit _ l).2.1
      exact (x.limit _ hi).1
    intro i hi
    rw [best,if_pos hi]
    exact (x.limit _ hi).2.2
  refine ⟨b,?_⟩
  intro i hi
  induction i with
  | zero => simp only [e,Nat.cast_zero,sub_zero,x.tot,remn,z,one_mul,le_refl]
  | succ i ih =>
    have h : i < n := hi
    have l := ih h.le
    by_cases j : i+1<n
    · have c : ((n:ℝ)-(↑(i+1:ℕ):ℝ))*u ≤ best n d u i * remn d (i+1) := by
        have a : remn d (i+1) = remn d i - d i := by unfold remn; rw [plus]; ring
        rw [a,Nat.cast_succ]
        linarith only [l,b.2.2.2 i h]
      rw [best,if_pos h] at c
      rw [best,if_pos j,recq]
      split
      · exact c
      next z =>
        rw [min_mul_of_nonneg _ _ (x.rem _ hi)]
        apply le_min c
        rw [div_mul_eq_mul_div,le_div_iff₀ (lt_of_not_ge z)]
        linarith only [mul_le_mul_of_nonneg_left (ratio (i+1) j) x.hu.le]
    rw [show i+1=n by omega,f]
    simp

lemma Source.realize (c : Bound n u d q)
    (l : ∀ i ≤ n, ((n:ℝ)-i)*u ≤ q i*remn d i) :
    ∃ w, Accept n u d q w ∧ (∀ t < n, ∀ s < n, t < s → ∀ i < n, ∀ j < n, j < i →
      w t i=0 ∨ w s j=0) := by
  let a := loss d q
  let b := slot u d q
  have ha (t) (ht : t < n) : 0 ≤ a t := mul_nonneg (sub_nonneg.mpr (c.2.2.1 t ht)) (x.rem _ ht)
  have hb (i) (hi : i < n) : 0 ≤ b i := sub_nonneg.mpr (c.2.2.2 i hi)
  have dom (i) (hi : i ≤ n) : accum a i ≤ accum b i := by
    unfold a b
    linarith only [x.identity c i,l i hi]
  have eq : accum a n = accum b n := by
    have h := x.identity c n
    rw [c.2.1] at h
    unfold a b
    linarith only [h]
  obtain ⟨non,r,col,cross⟩ := arrange ha hb dom eq
  let w (t i : ℕ) := if t+1<n then allocation a b t i / remn d (t+1)
      else if t=i then q t-q (t+1) else 0
  have product (t i) (ht : t < n) (hi : i < n) :
      w t i*remn d (t+1) = allocation a b t i := by
    unfold w
    split
    next lt => exact div_mul_cancel₀ _ (x.live _ lt).ne'
    next lt =>
      have z : remn d (t+1) = 0 := by rw [show t+1=n by omega,x.endpt]
      have h : allocation a b t i ≤ a t := (single_le_sum (f:=allocation a b t)
        (fun j hj => (non t ht j (mem_range.mp hj)).1) (mem_range.mpr hi)).trans_eq (r t ht)
      have p : a t=0 := by unfold a loss; rw [z,mul_zero]
      rw [z,mul_zero]
      exact le_antisymm (non t ht i hi).1 (h.trans_eq p)
  refine ⟨w,⟨c.1,c.2.1,?_,?_,?_⟩,?_⟩
  · intro t ht i hi
    unfold w
    split
    next h =>
      exact ⟨div_nonneg (non t ht i hi).1 (x.rem _ h.le),fun l => by rw [(non t ht i hi).2 l,zero_div]⟩
    split
    next e => exact ⟨sub_nonneg.mpr (c.2.2.1 t ht),by omega⟩
    exact ⟨le_rfl,fun _ => rfl⟩
  · intro t ht
    unfold w
    by_cases p : t+1<n
    · simp only [if_pos p,←sum_div,r t ht,a,loss]
      exact mul_div_cancel_right₀ _ (x.live _ p).ne'
    simp [p,mem_range.mpr ht]
  · intro i hi
    rw [sum_congr rfl (fun t ht => product t i (mem_range.mp ht) hi),col i hi]
    unfold b slot
    ring
  intro t ht s hs ts i hi j hj ji
  have st : t+1<n := by omega
  by_cases k : s+1<n
  · simp only [w,if_pos st,if_pos k]
    exact (cross t ht s hs ts i hi j hj ji).imp
      (fun h => by rw [h,zero_div]) (fun h => by rw [h,zero_div])
  right
  simp [w,k,show s ≠ j by omega]
end RankTransport
end
open RankTransport

theorem condorcet_rank_prefix_transport
    (n : ℕ) (u : ℝ) (d : ℕ → ℝ) (hn : 0 < n) (hu : 0 < u) (tot : (n:ℝ)*u=1)
    (pos : ∀ i < n, 0 ≤ d i) (full : (∑ i ∈ Finset.range n, d i)=1)
    (live : ∀ i < n, (∑ j ∈ Finset.range i, d j) < 1) :
    let tail := fun i => 1 - ∑ j ∈ Finset.range i, d j
    let legal := fun (q : ℕ → ℝ) (w : ℕ → ℕ → ℝ) =>
      q 0=1 ∧ q n=0 ∧
      (∀ t < n, ∀ i < n, 0 ≤ w t i ∧ (t < i → w t i=0)) ∧
      (∀ t < n, (∑ i ∈ Finset.range n, w t i)=q t-q (t+1)) ∧
      ∀ i < n, q i*d i+(∑ t ∈ Finset.range n, w t i*tail (t+1))=u
    ((∀ i < n, ((n:ℝ)-i)*d i ≤ tail i) ↔
      (∃ q w, legal q w)) ∧
      ((∀ i < n, ((n:ℝ)-i)*d i ≤ tail i) →
      (∃ q w, legal q w ∧
        (∀ t < n, ∀ s < n, t < s → ∀ i < n, ∀ j < n, j < i → w t i=0 ∨ w s j=0) ∧
        (∀ q' w', legal q' w' → ∀ i < n, q' i ≤ q i))) := by
  intro tail legal
  have x : RankTransport.Source n u d := ⟨hn,hu,tot,pos,full,fun i hi => sub_pos.mpr (live i hi)⟩
  suffices e : (∀ i < n, ((n:ℝ)-i)*d i ≤ tail i) →
      (∃ q w, legal q w ∧
        (∀ t < n, ∀ s < n, t < s → ∀ i < n, ∀ j < n, j < i → w t i=0 ∨ w s j=0) ∧
        (∀ q' w', legal q' w' → ∀ i < n, q' i ≤ q i)) by
    refine ⟨⟨?_,?_⟩,e⟩
    · intro r
      obtain ⟨q,w,p,_⟩ := e r
      exact ⟨q,w,p⟩
    rintro ⟨q,w,p⟩
    exact x.necessary p
  intro r
  obtain ⟨c,l⟩ := x.optimal r
  obtain ⟨w,ok,sc⟩ := x.realize c l
  exact ⟨_,w,ok,sc,fun q' w' p i hi => x.greatest (x.cost p) i hi⟩
