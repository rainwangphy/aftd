import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_mixed_manna_remaining_buyer

Topic: fair_division   Node: 02a21f439754

Provenance: helper lemma. OP-13, IN-3183. Three-agent mixed manna price-window route. Compare arXiv:1807.10684. Experiments 86067, 86078, 86084, 86087, 86090.

There exists a residual price square for which no choice of a buyer works. The assumptions are exactly those of mixed_manna_price_window_remaining, including its four exclusions. For buyer k, every item is priced at the higher of the two other bids and must go to k or a maximizing nonbuyer. A working choice requires a complete allocation satisfying actual EF1 and the three corner floors. For the bundle demand test alone, if g and c have the same owner, increase the price of g and decrease the price of c by a common amount R ≥ 0 of one's choice. Every agent must find every weakly preferred bundle at least as expensive as its own, with a strict increase on strict preference.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3600

namespace MannaBlocks
open Finset MixedManna MannaWindow MannaBuyer
abbrev I := Fin 3
abbrev G := Fin 18
abbrev Alloc := G → I
abbrev Row := Fin 5 → ℤ

def bids : I → Row :=
  ![![79941,-300000,-30001,9990,9500],
    ![79741,-89941,-30000,9989,10000],
    ![79941,-89941,-40000,9600,9990]]
def prices : I → Row :=
  ![![79941,-89941,-30000,9989,10000],
    ![79941,-89941,-30001,9990,9990],
    ![79941,-89941,-30000,9990,10000]]
def X : Finset G := {3,4,5,6,7}
def Y : Finset G := {8,9,10,11,12,13,14,15,16,17}

def item (r : Row) (t : G) : ℤ :=
  (if t = 0 then r 0 else 0) + (if t = 1 then r 1 else 0) +
  (if t = 2 then r 2 else 0) + (if t ∈ X then r 3 else 0) +
  (if t ∈ Y then r 4 else 0)
noncomputable def v (i : I) (t : G) : ℝ := item (bids i) t
def A : Corners 18 := fun a b t =>
  if t = 0 then (if a then 0 else 2)
  else if t = 1 then (if b then 1 else 2)
  else if t ∈ X then 0 else 1
def E : Alloc := fun t => if t = 8 then 2 else A false false t

structure Parcel where
  g : Bool
  c : Bool
  d : Bool
  x : ℕ
  y : ℕ
  deriving DecidableEq

def tally (S : Finset G) : Parcel :=
  ⟨decide (0 ∈ S), decide (1 ∈ S), decide (2 ∈ S),
    (S ∩ X).card, (S ∩ Y).card⟩
def dot (r : Row) (z : Parcel) : ℤ :=
  (if z.g then r 0 else 0) + (if z.c then r 1 else 0) +
  (if z.d then r 2 else 0) + z.x * r 3 + z.y * r 4

theorem add_up (r : Row) (S : Finset G) :
    (∑ t ∈ S, (item r t : ℝ)) = (dot r (tally S) : ℝ) := by
  have hx : S.filter (· ∈ X) = S ∩ X := by ext; simp
  have hy : S.filter (· ∈ Y) = S ∩ Y := by ext; simp
  rw [← Int.cast_sum]
  simp only [item, sum_add_distrib, sum_ite_eq']
  simp only [← sum_filter, hx, hy, sum_const,
    nsmul_eq_mul, dot, tally, decide_eq_true_eq]

def bag (B : Alloc) (i : I) := tally (allocation_bundle B i)
def evalB (B : Alloc) (i j : I) := dot (bids i) (bag B j)
theorem cv (B : Alloc) (i j : I) :
    value v B i j = (evalB B i j : ℝ) := add_up _ _

def badB (B : Alloc) (i j : I) :=
  evalB B i i < evalB B i j ∧ ∀ t : G,
    evalB B i i - (if B t = i then item (bids i) t else 0) <
    evalB B i j - (if B t = j then item (bids i) t else 0)

theorem failure (B : Alloc) (i j : I) (h : badB B i j) : MannaSplit.fails v B i j := by
  refine ⟨by rw [cv,cv]; exact_mod_cast h.1, ?_⟩
  intro t _
  rw [erase_value,erase_value,cv,cv]
  unfold v
  exact_mod_cast h.2 t

theorem levels :
    evalB (A false false) 0 0 = 49950 ∧ evalB (A false false) 1 1 = 70000 ∧
    evalB (A false false) 2 2 = -10000 ∧ evalB (A true true) 1 1 = -19941 ∧
    evalB (A true false) 2 2 = -89941 := by decide +kernel

theorem qualifies : residual v 0 1 A := by
  have base :
      (∀ i t, if t = (1:G) ∨ t = 2 then item (bids i) t ≤ 0 else 0 ≤ item (bids i) t) ∧
      (∀ a b, A a b 0 = (if a then 0 else 2)) ∧
      (∀ a b, A a b 1 = (if b then 1 else 2)) ∧
      (∀ a b t, t ≠ 0 → t ≠ 1 → A a b t = A false false t) ∧
      (∀ a b t i, item (bids i) t ≤ item (bids (A a b t)) t) ∧
      0 < item (bids 2) 0 ∧ item (bids 2) 1 < 0 ∧
      badB (A false false) 0 1 ∧ badB (A false true) 1 2 ∧
      badB (A true false) 2 0 ∧ badB (A true true) 1 0 := by
    unfold badB
    decide +kernel
  obtain ⟨sg,ag,ac,fixB,top,pg,qc,f0,f1,f2,f3⟩ := base
  obtain ⟨x,y,z,_,_⟩ := levels
  refine ⟨⟨fun t => decide (¬(t = 1 ∨ t = 2)),?_⟩,⟨by decide,ag,ac,fixB,?_⟩,?_,?_,
    ⟨failure _ _ _ f0,Or.inr (failure _ _ _ f1),Or.inl (failure _ _ _ f2),
      Or.inl (failure _ _ _ f3)⟩,?_,?_,?_,?_⟩
  · intro i t
    have h := sg i t
    simp only [decide_eq_true_eq,ite_not]
    unfold v
    split_ifs at h ⊢ <;> exact_mod_cast h
  · intro a b t i
    unfold v
    exact_mod_cast top a b t i
  · unfold v
    exact_mod_cast pg
  · unfold v
    exact_mod_cast qc
  · rintro ⟨t,ht,_,_,gain,h,_⟩
    have l : ∀ t, A false false t = 2 → 70000 ≤ 49950 + item (bids 0) t →
        -10000 - item (bids 2) t < 70000 := by decide +kernel
    rw [cv,cv,y,x] at gain
    rw [cv, cv, y, z] at h
    unfold v at h gain
    exact (l t ht (by exact_mod_cast gain)).not_ge (by exact_mod_cast h)
  · rintro ⟨t,D,ht,hn,_,_,_,h,⟨_,l,_⟩,_⟩
    have e : ∀ t, A false false t = 2 → item (bids 2) t ≤ 0 →
        70000 + item (bids 1) t < -10000 - item (bids 1) t + item (bids 2) t := by
      decide +kernel
    have t1 : value v (A false false) 2 2 - v 1 t + v 2 t ≤
        value v (A false false) 1 1 + v 1 t := (add_le_add h le_rfl).trans l
    rw [cv,cv,z,y] at t1
    unfold v at t1 hn
    exact (e t ht (by exact_mod_cast hn)).not_ge (by exact_mod_cast t1)
  · intro agg
    have h := agg.2.1
    have e : -item (bids 1) 1 ≤ ∑ t ∈ (univ.erase (0:G)).erase 1, |item (bids 1) t| := by
      decide +kernel
    unfold MannaWalk.spread v at h
    exact e.not_gt (by exact_mod_cast h)
  · rintro ⟨_,_,_,_,_,_,h⟩
    have b := h (insert 1 Y) (by decide) (by decide)
    rw [cv,z] at b
    unfold v at b
    rw [add_up] at b
    have e : -10000 ≤ dot (bids 2) (tally (insert 1 Y)) := by decide +kernel
    exact e.not_gt (by exact_mod_cast b)


def leftX : I → I := ![1,0,0]
def leftY : I → I := ![1,2,1]
def splitCount (k j i : I) (n x : ℕ) : ℕ :=
  if i = k then x else if i = j then n - x else 0
def give (k g c d : I) (x y : ℕ) (i : I) : Parcel :=
  ⟨decide (g = i), decide (c = i), decide (d = i),
    splitCount k (leftX k) i 5 x, splitCount k (leftY k) i 10 y⟩

theorem counted (B : Alloc) (S : Finset G) (k j i : I) (ne : j ≠ k)
    (h : ∀ t ∈ S, B t ≠ k → B t = j) :
    (allocation_bundle B i ∩ S).card =
      splitCount k j i S.card (allocation_bundle B k ∩ S).card := by
  unfold splitCount
  split_ifs with e f
  · rw [e]
  · subst i
    have eq : allocation_bundle B j ∩ S = S \ (allocation_bundle B k ∩ S) := by
      ext t
      simp only [allocation_bundle,mem_filter,mem_univ,true_and,mem_inter,mem_sdiff]
      exact ⟨fun ⟨r,s⟩ => ⟨s,fun m => ne (r.symm.trans m.1)⟩,
        fun ⟨s,r⟩ => ⟨h t s fun q => r ⟨q,s⟩,s⟩⟩
    rw [eq,card_sdiff_of_subset inter_subset_right]
  · rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨m,s⟩ := mem_inter.mp ht
    have r : B t = i := (mem_filter.mp m).2
    exact f (r.symm.trans (h t s (by rwa [r])))

theorem counts (B : Alloc) (k : I) (win : ∀ t, B t ≠ k →
    item (bids (B t)) t = item (prices k) t) :
    ∃ (x : Fin 6) (y : Fin 11), bag B = give k (B 0) (B 1) (B 2) x y := by
  have nx : X.card = 5 := by decide +kernel
  have ny : Y.card = 10 := by decide +kernel
  have sub (s : Finset G) : (allocation_bundle B k ∩ s).card ≤ s.card :=
    card_le_card inter_subset_right
  have rules : ∀ k : I, leftX k ≠ k ∧ leftY k ≠ k ∧
      ∀ t i, i ≠ k → item (bids i) t = item (prices k) t →
        (t ∈ X → i = leftX k) ∧ (t ∈ Y → i = leftY k) := by decide +kernel
  obtain ⟨neX,neY,rr⟩ := rules k
  refine ⟨⟨_,Nat.lt_succ_of_le ((sub X).trans_eq nx)⟩,
    ⟨_,Nat.lt_succ_of_le ((sub Y).trans_eq ny)⟩,?_⟩
  funext i
  have sx := counted B X k (leftX k) i neX (fun t s n => (rr t _ n (win t n)).1 s)
  have sy := counted B Y k (leftY k) i neY (fun t s n => (rr t _ n (win t n)).2 s)
  rw [nx] at sx
  rw [ny] at sy
  simp only [bag,tally,give,sx,sy]
  simp [allocation_bundle]

def repair (g c d i j : I) : ℤ :=
  max (max 10000 (if g = j then bids i 0 else 0))
    (max (if c = i then -bids i 1 else 0) (if d = i then -bids i 2 else 0))

theorem relaxed (B : Alloc) (hf : fair v B) (i j : I) :
    evalB B i j ≤ evalB B i i + repair (B 0) (B 1) (B 2) i j := by
  have pos : ∀ g c d i j, 0 ≤ repair g c d i j := by decide +kernel
  have lim : ∀ (g c d i j a : I) (t : G), (t = 0 → a = g) →
      (t = 1 → a = c) → (t = 2 → a = d) →
      (if a = j then item (bids i) t else 0) - (if a = i then item (bids i) t else 0)
        ≤ repair g c d i j := by decide +kernel
  rcases hf i j with h|⟨t,_,h⟩
  · rw [cv,cv] at h
    exact le_add_of_le_of_nonneg (by exact_mod_cast h) (pos _ _ _ _ _)
  rw [erase_value,erase_value,cv,cv] at h
  unfold v at h
  have hh : evalB B i j - (if B t = j then item (bids i) t else 0) ≤
      evalB B i i - (if B t = i then item (bids i) t else 0) := by exact_mod_cast h
  have b := lim (B 0) (B 1) (B 2) i j (B t) t (congrArg B) (congrArg B) (congrArg B)
  omega

abbrev Test := I × Parcel
def cuts (k : I) (high : Bool) : List Test :=
  if k = 0 then
    if high then [(0,⟨false,false,false,5,1⟩),(0,⟨false,false,false,5,2⟩),
      (1,⟨false,true,false,5,10⟩),(1,⟨false,true,false,5,9⟩)]
    else [(0,⟨true,false,true,1,0⟩),(0,⟨true,false,true,1,1⟩)]
  else if k = 1 then
    [(1,⟨false,true,false,1,10⟩),(1,⟨false,true,true,2,10⟩),
     (1,⟨false,true,true,3,10⟩),(1,⟨false,true,false,2,10⟩),
     (1,⟨false,true,false,4,10⟩),(1,⟨false,true,true,1,10⟩),
     (1,⟨false,true,false,3,10⟩),(1,⟨false,true,false,5,10⟩),
     (1,⟨false,true,false,0,10⟩),(1,⟨false,true,true,4,10⟩),
     (1,⟨false,false,true,0,10⟩),(1,⟨false,true,false,0,9⟩),(1,⟨false,false,true,1,10⟩)]
  else (List.range 7).map fun y => (2,⟨false,false,false,0,y⟩)

def extra (high : Bool) (z : Parcel) : ℤ :=
  if z.g then 4 else if high ∧ z.c then -4 else 0
def beats (k : I) (high : Bool) (z : I → Parcel) (e : Test) :=
  let i := e.1
  let u := dot (bids i) (z i)
  let w := dot (bids i) e.2
  let p := dot (prices k) (z i)
  let q := dot (prices k) e.2 + extra high e.2
  u ≤ w ∧ q ≤ p ∧ (u < w ∨ q < p)

def reject (k g c d : I) (x : Fin 6) (y : Fin 11) :=
  let z := give k g c d x y
  (g = k ∨ bids g 0 = prices k 0) →
  (c = k ∨ bids c 1 = prices k 1) →
  (d = k ∨ bids d 2 = prices k 2) →
  49950 ≤ dot (bids 0) (z 0) →
  -19941 ≤ dot (bids 1) (z 1) →
  -89941 ≤ dot (bids 2) (z 2) →
  (∀ i j, dot (bids i) (z j) ≤ dot (bids i) (z i) + repair g c d i j) →
  ∀ high, ∃ e ∈ cuts k high, beats k high z e

theorem check0 : ∀ g c d x y, reject 0 g c d x y := by
  unfold reject beats
  decide +kernel
theorem check1 : ∀ g c d x y, reject 1 g c d x y := by
  unfold reject beats
  decide +kernel
theorem check2 : ∀ g c d x y, reject 2 g c d x y := by
  unfold reject beats
  decide +kernel


def pick (z : Parcel) : Finset G := univ.filter fun t =>
  (t = 0 ∧ z.g) ∨ (t = 1 ∧ z.c) ∨ (t = 2 ∧ z.d) ∨
  (t ∈ X ∧ t.val < 3 + z.x) ∨ (t ∈ Y ∧ t.val < 8 + z.y)

theorem picks : ∀ k high, ∀ e ∈ cuts k high,
    tally (pick e.2) = e.2 ∧ (high = true → e.2.g = false) := by decide +kernel

theorem total_quote (k : I) (R : ℝ) (S : Finset G) :
    (∑ t ∈ S, quote (fun t => (item (prices k) t : ℝ)) 0 1 R t) =
      (dot (prices k) (tally S) : ℝ) +
        (if (tally S).g then R else 0) - (if (tally S).c then R else 0) := by
  simp only [quote,sum_sub_distrib,sum_add_distrib,add_up,sum_ite_eq']
  simp [tally]

theorem refute (k : I) : ¬ works v 0 1 A k := by
  rintro ⟨B,p,R,top,won,nR,sep,h0,h1,h2,hf,demand⟩
  have table : ∀ k t, (∀ i, i ≠ k → item (bids i) t ≤ item (prices k) t) ∧
      ∃ i, i ≠ k ∧ item (bids i) t = item (prices k) t := by decide +kernel
  have hp : p = fun t => (item (prices k) t : ℝ) := by
    funext t
    obtain ⟨l,i,ne,e⟩ := table k t
    obtain ⟨h,j,n,r⟩ := top t
    apply le_antisymm
    · rw [← r]
      unfold v
      exact_mod_cast l j n
    rw [← e]
    exact h i ne
  subst p
  have win (t : G) (n : B t ≠ k) : item (bids (B t)) t = item (prices k) t := by
    have h := won t n
    change (item (bids (B t)) t : ℝ) = (item (prices k) t : ℝ) at h
    exact_mod_cast h
  have special : ∀ (k i : I) (t : Fin 3),
      item (bids i) ⟨t.val,by omega⟩ = item (prices k) ⟨t.val,by omega⟩ →
        bids i ⟨t.val,by omega⟩ = prices k ⟨t.val,by omega⟩ := by decide +kernel
  have sp (t : Fin 3) : B ⟨t.val,by omega⟩ = k ∨
      bids (B ⟨t.val,by omega⟩) ⟨t.val,by omega⟩ = prices k ⟨t.val,by omega⟩ :=
    or_iff_not_imp_left.mpr fun n => special k _ t (win _ n)
  obtain ⟨x,y,e⟩ := counts B k win
  have check : ∀ g c d x y, reject k g c d x y := by
    fin_cases k
    · exact check0
    · exact check1
    exact check2
  have rejectB := check (B 0) (B 1) (B 2) x y
  unfold reject at rejectB
  dsimp only at rejectB
  rw [← e] at rejectB
  obtain ⟨r0,_,_,r1,r2⟩ := levels
  rw [cv,cv,r0] at h0
  rw [cv,cv,r1] at h1
  rw [cv,cv,r2] at h2
  have possible := rejectB (sp 0) (sp 1) (sp 2)
    (by exact_mod_cast h0) (by exact_mod_cast h1) (by exact_mod_cast h2) (relaxed B hf)
  let high := decide (4 ≤ R)
  obtain ⟨⟨i,z⟩,mem,hb⟩ := possible high
  obtain ⟨eq,hg⟩ := picks _ _ _ mem
  change tally (pick z) = z at eq
  change high = true → z.g = false at hg
  have bill : (if (bag B i).g then R else 0) = (if (bag B i).c then R else 0) := by
    by_cases h : B 0 = B 1
    · simp [bag,tally,allocation_bundle,h]
    simp [sep h]
  have delta : (if z.g then R else 0) - (if z.c then R else 0) ≤ (extra high z : ℝ) := by
    by_cases h : 4 ≤ R
    · have b : high = true := decide_eq_true h
      have r := hg b
      cases hc : z.c <;> simp [extra,b,r,hc]
      linarith only [h]
    have b : high = false := decide_eq_false h
    cases ha : z.g <;> cases hc : z.c <;> simp [extra,b,ha,hc] <;> linarith only [h,nR]
  have dd := demand i (pick z)
  rw [total_quote,total_quote,eq,cv] at dd
  unfold v at dd
  rw [add_up,eq] at dd
  have same : tally (allocation_bundle B i) = bag B i := rfl
  simp only [same,bill,add_sub_cancel_right] at dd
  change evalB B i i ≤ dot (bids i) z ∧
    dot (prices k) z + extra high z ≤ dot (prices k) (bag B i) ∧
    (evalB B i i < dot (bids i) z ∨ dot (prices k) z + extra high z < dot (prices k) (bag B i)) at hb
  have upper : (dot (prices k) z : ℝ) + (if z.g then R else 0) - (if z.c then R else 0) ≤
      ((dot (prices k) z + extra high z : ℤ) : ℝ) := by
    rw [Int.cast_add,add_sub_assoc]
    exact add_le_add le_rfl delta
  rcases hb.2.2 with lt|lt
  · exact hb.2.1.not_gt (by exact_mod_cast (dd.2 (by exact_mod_cast lt)).trans_le upper)
  exact lt.not_ge (by exact_mod_cast (dd.1 (by exact_mod_cast hb.1)).trans upper)
end MannaBlocks

theorem not_mixed_manna_remaining_buyer : ¬ MannaBuyer.selection := by
  intro h
  obtain ⟨k,hk⟩ := h 18 MannaBlocks.v 0 1 MannaBlocks.A MannaBlocks.qualifies
  exact MannaBlocks.refute k hk
