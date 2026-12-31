import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstGainChores
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstPeakBound
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_first_parked_rank

Topic: fair_division   Node: a7c98f9e1fe6

Provenance: helper lemma. OP-13, IN-3693. First step on the common order criterion, using mixed_manna_first_threshold_obstruction and the split argument from mixed_manna_first_gain_chores. Compare arXiv:1807.10684 Theorem 2 and arXiv:2607.17811 Theorem 4.3.

For three additive real agents, fix a set P of weak goods and suppose every other item is strictly costly to all. Use raw cost, ignoring all goods. Let X be a low witness with source i, target j and parked agent k, and W a low witness with source k, target i and parked agent j, with utility floors minus b. A low witness meets the floors, has an EF1 failure from source to target, strictly beats the target floor and admits no reassignment strictly improving the source while preserving the parked utility and strictly beating the target floor. Take any subset A of the chores parked at k in X. Suppose the negative of i's own utility at X, plus i's value of all goods outside k's bundle there, plus i's raw cost of A, is at most b i. Then j's raw cost of the bundle parked at j in W is strictly smaller than j's raw cost of the bundle parked at k in X after removing A.
-/

namespace PeakMix
open Finset MixedManna MannaSplit MannaGain MannaFirst
open PeakChores (Job Row bag cost ds cu cd cp partition restore_utility)
variable {m : ℕ}
structure Signs (v : Row m) (P : Job m) : Prop where
  good : ∀ r t, t ∈ P → 0 ≤ v r t
  chore : ∀ r t, t ∉ P → v r t < 0
def raw (v : Row m) (P : Job m) : Row m := fun r t => if t ∈ P then 0 else v r t
def frame (P : Job m) (j : Fin 3) (X : Assignment m) : Assignment m :=
  fun t => if t ∈ P then j else X t
noncomputable def bonus (v : Row m) (P : Job m) (i k : Fin 3) (X : Assignment m) : ℝ :=
  ∑ t ∈ P \ bag X k, v i t
structure Witness (v : Row m) (b : Fin 3 → ℝ) (i j k : Fin 3) (X : Assignment m) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  fail : fails v X i j
  le : ∀ r, -b r ≤ Utility v X r
  below : -b j < Utility v X j
  stop : ∀ D : Assignment m, Utility v X i < Utility v D i →
    Utility v X k ≤ Utility v D k → Utility v D j ≤ -b j
variable {v : Row m} {b : Fin 3 → ℝ} {i j k : Fin 3} {X Y W : Assignment m}
  {P A B C J N : Job m}
set_option maxHeartbeats 2500000

def nonPos (v : Row m) : Prop := ∀ i t, v i t ≤ 0
lemma cm (p : nonPos v) (i : Fin 3) (ab : A ⊆ B) : cost v i A ≤ cost v i B :=
  sum_le_sum_of_subset_of_nonneg ab (fun g _ _ => neg_nonneg.mpr (p i g))

lemma Signs.np (p : Signs v P) : nonPos (raw v P) := by
  intro i t
  by_cases h : t ∈ P
  · simp [raw,h]
  simpa [raw,h] using (p.chore i t h).le

lemma Signs.cm (p : Signs v P) (i : Fin 3) (ab : A ⊆ B) :
    cost (raw v P) i A ≤ cost (raw v P) i B := PeakMix.cm p.np i ab

lemma whole (v : Row m) (r : Fin 3) (X : Assignment m) (ij : i ≠ j)
    (jk : j ≠ k) (ki : k ≠ i) :
    cost v r univ = cost v r (bag X i) + cost v r (bag X j) + cost v r (bag X k) := by
  simp only [cost,bag,allocation_bundle,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rcases show X t = i ∨ X t = j ∨ X t = k by omega with e|e|e <;>
    simp [e,ij,jk,ki,ij.symm,jk.symm,ki.symm]

lemma Witness.project (H : Witness v b i j k X) (_p : Signs v P)
    (ak : Disjoint A (bag X k)) (cheap : cost v j A < b j) :
    cost v i A ≤ -value v X i j := by
  let R := univ \ (A ∪ bag X k)
  have rc : Disjoint R (A ∪ bag X k) := sdiff_disjoint
  have rr := disjoint_union_right.mp rc
  have eq : R ∪ A ∪ bag X k = univ := by
    rw [union_assoc]; exact sdiff_union_of_subset (subset_univ _)
  obtain ⟨D,a,d,e⟩ := partition H.ij H.jk H.ki rr.1 rr.2 ak eq
  by_contra! n
  have s := cd v i (subset_univ (A ∪ bag X k))
  rw [cu v i ak] at s
  change cost v i R + _ = _ at s
  have val : cost v i (bag X j) = -value v X i j := cp _ _ _
  have gain : Utility v X i < Utility v D i := by
    rw [restore_utility,restore_utility,a]
    linarith only [s,whole v i X H.ij H.jk H.ki,n,val]
  have stop := H.stop D gain (by rw [restore_utility,restore_utility,e])
  rw [restore_utility,d] at stop
  linarith only [stop,cheap]
structure Edge (v : Row m) (b : Fin 3 → ℝ) (i j k : Fin 3)
    (X W : Assignment m) (a h : ℝ) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i
  floor : 0 ≤ h
  gap : h < cost v i (bag X i)
  small : ∀ {x}, x ∈ bag X i → -v i x + h < cost v i (bag X i)
  strict : ∀ {x}, x ∈ bag X i → ∀ r, v r x < 0
  bound : cost v i (bag X i) ≤ a
  le : a ≤ b i
  total : cost v i univ = a + h + cost v i (bag X k)
  stop : ∀ D : Assignment m, cost v i (bag D i) < a → cost v j (bag D j) < b j →
    cost v k (bag X k) < cost v k (bag D k)
  rank : ∀ {R}, R ⊆ bag X k → a + cost v i R ≤ b i →
    cost v j (bag W j) < cost v j (bag X k \ R)
  hit : ∀ {J N : Job m}, Disjoint J N → J ∪ N = univ → cost v i J ≤ b i →
    cost v j N ≤ b j → cost v j (N \ bag X k) < b j

variable {a₁ a₂ a₃ h₁ h₂ h₃ : ℝ}

lemma Edge.source (H : Edge v b i j k X W a₁ h₁) :
    cost v i (bag X j) ≤ h₁ + (a₁ - cost v i (bag X i)) := by
  linarith only [H.total,whole v i X H.ij H.jk H.ki]

lemma Edge.blocked (H : Edge v b i j k X W a₁ h₁) (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) (all : A ∪ B ∪ C = univ)
    (ha : cost v i A < a₁) (hb : cost v j B < b j) :
    cost v k (bag X k) < cost v k C := by
  obtain ⟨D,r,s,t⟩ := partition H.ij H.jk H.ki ab ac bc all
  rw [← r] at ha
  rw [← s] at hb
  rw [← t]
  exact H.stop D ha hb

lemma frame_mem {t : Fin m} :
    t ∈ bag (frame P j X) i ↔ (if t ∈ P then j else X t) = i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

-- Separate the goods from the cost of the chores in an arbitrary observation.
lemma reassign_value (v : Row m) (P : Job m) (D : Assignment m) (r q : Fin 3) :
    value v D r q + cost (raw v P) r (bag D q) = ∑ t ∈ P ∩ bag D q, v r t := by
  have eq : P ∩ bag D q = (bag D q).filter (fun t => t ∈ P) := by
    ext t
    simp only [mem_inter,mem_filter,and_comm]
  change (∑ t ∈ bag D q, v r t) + (∑ t ∈ bag D q, -raw v P r t) = _
  rw [eq,Finset.sum_filter (s := bag D q) (p := fun t => t ∈ P) (f := v r),← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases g : t ∈ P <;> simp [raw,g]

lemma reassign_cost (v : Row m) (P : Job m) (D E : Assignment m) (r q : Fin 3)
    (same : ∀ t, t ∉ P → D t = E t) :
    cost (raw v P) r (bag D q) = cost (raw v P) r (bag E q) := by
  simp only [cost,bag,allocation_bundle,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases g : t ∈ P
  · simp [raw,g]
  rw [same t g]

lemma Witness.block (H : Witness v b i j k X) (_p : Signs v P) (D : Assignment m)
    (a : cost (raw v P) i (bag D i) < -Utility v X i + bonus v P i k X)
    (d : cost (raw v P) j (bag D j) < b j) :
    cost (raw v P) k (bag (frame P j X) k) < cost (raw v P) k (bag D k) := by
  classical
  let E : Assignment m := fun t => if t ∈ P then (if X t = k then k else i) else D t
  have ec (r : Fin 3) := reassign_cost v P E D r r (by intro t h; simp [E,h])
  have kc := reassign_cost v P (frame P j X) X k k (by intro t h; simp [frame,h])
  have gi : P ∩ bag E i = P \ bag X k := by
    ext t
    by_cases g : t ∈ P <;> by_cases h : X t = k <;>
      simp [bag,allocation_bundle,E,g,h,H.ki]
  have gj : P ∩ bag E j = ∅ := by
    ext t
    by_cases g : t ∈ P <;> by_cases h : X t = k <;>
      simp [bag,allocation_bundle,E,g,h,H.ij,H.jk.symm]
  have gk : P ∩ bag E k = P ∩ bag X k := by
    ext t
    by_cases g : t ∈ P <;> by_cases h : X t = k <;>
      simp [bag,allocation_bundle,E,g,h,H.ki.symm]
  have ui : Utility v E i + cost (raw v P) i (bag D i) = bonus v P i k X := by
    rw [← ec i]
    unfold bonus
    rw [← gi]
    exact reassign_value v P E i i
  have uj : Utility v E j + cost (raw v P) j (bag D j) = 0 := by
    have h := reassign_value v P E j j
    rw [gj,sum_empty,ec j] at h
    exact h
  have uk : Utility v E k + cost (raw v P) k (bag D k) =
      Utility v X k + cost (raw v P) k (bag (frame P j X) k) := by
    rw [← ec k,kc]
    change value v E k k + _ = value v X k k + _
    rw [reassign_value,reassign_value,gk]
  by_contra! le
  have up : Utility v X i < Utility v E i := by linarith only [a,ui]
  have keep : Utility v X k ≤ Utility v E k := by linarith only [le,uk]
  linarith only [H.stop E up keep,d,uj]

lemma Witness.balance (H : Witness v b i j k X) (_p : Signs v P) :
    cost (raw v P) i univ = -Utility v X i + -value v X i j + bonus v P i k X +
      cost (raw v P) i (bag (frame P j X) k) := by
  classical
  have ij := H.ij
  have jk := H.jk
  have ki := H.ki
  have total : cost (raw v P) i univ =
      cost (raw v P) i (bag X i) + cost (raw v P) i (bag X j) +
        cost (raw v P) i (bag X k) := by
    simp only [cost,bag,allocation_bundle,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases show X t = i ∨ X t = j ∨ X t = k by omega with e|e|e <;>
      simp [e,ij,jk,ki,ij.symm,jk.symm,ki.symm]
  have split : P \ bag X k = (P ∩ bag X i) ∪ (P ∩ bag X j) := by
    ext t
    rcases show X t = i ∨ X t = j ∨ X t = k by omega with e|e|e <;>
      simp [bag,allocation_bundle,e,ij,jk,ki,ij.symm,jk.symm,ki.symm]
  have sep : Disjoint (P ∩ bag X i) (P ∩ bag X j) :=
    (ds X ij).mono inter_subset_right inter_subset_right
  have kc := reassign_cost v P (frame P j X) X i k (by intro t h; simp [frame,h])
  have ui : Utility v X i + cost (raw v P) i (bag X i) = ∑ t ∈ P ∩ bag X i, v i t :=
    reassign_value v P X i i
  unfold bonus
  rw [split,sum_union sep,kc]
  linarith only [total,ui,reassign_value v P X i j]

lemma touch_cost (p : Signs v P) (r : Fin 3) (T : Job m) :
    cost v r T ≤ cost (raw v P) r T := by
  apply sum_le_sum
  intro t _
  by_cases ht : t ∈ P
  · simpa only [raw,if_pos ht,neg_zero] using neg_nonpos.mpr (p.good r t ht)
  · simp [raw,ht]

lemma touch_clean (v : Row m) (P T : Job m) (r : Fin 3) :
    cost v r (T \ P) = cost (raw v P) r T := by
  simp only [cost,sdiff_eq_filter,sum_filter,raw]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ P <;> simp [ht]

lemma Witness.heavy (F : Witness v b k i j W) (p : Signs v P) (bp : 0 < b i) :
    2 * b i ≤ cost (raw v P) i univ := by
  have bound := MannaFirst.two_low (L := fun r => -b r) F.ij F.jk F.ki
    F.fail (neg_neg_of_pos bp) F.stop
  change value v W i k + Utility v W i ≤ 2 * -b i at bound
  rw [restore_utility] at bound
  have e : cost v i (bag W k) = -value v W i k := cp v i _
  have total := p.cm i (subset_univ (bag W k ∪ bag W i))
  rw [cu _ _ (ds W F.ij)] at total
  linarith only [bound,e,total,touch_cost p i (bag W k),touch_cost p i (bag W i)]

lemma Witness.touch_cover (H : Witness v b i j k X) (p : Signs v P)
    (ak : Disjoint A (bag X k)) (chores : ∀ t ∈ A, t ∉ P)
    (ai : b i ≤ cost v i A) (aj : cost v j A ≤ b j) : A ⊆ bag X j := by
  intro t ht
  have tk : t ∉ bag X k := fun h => disjoint_left.mp ak ht h
  have ti : t ∉ bag X i := by
    intro hi
    have remove (r : Fin 3) : cost v r (A.erase t) + -v r t = cost v r A :=
      sum_erase_add A (fun g => -v r g) ht
    have cheap : cost v j (A.erase t) < b j := by
      linarith only [aj,remove j,p.chore j t (chores t ht)]
    have low := H.project p (ak.mono_left (erase_subset t A)) cheap
    have tj : t ∉ bag X j := disjoint_left.mp (ds X H.ij) hi
    have f := H.fail.2 t (mem_union_left _ hi)
    change (∑ g ∈ (bag X i).erase t, v i g) < ∑ g ∈ (bag X j).erase t, v i g at f
    rw [erase_eq_of_notMem tj] at f
    have shift : Utility v X i < value v X i j + v i t := by
      change (∑ g ∈ bag X i, v i g) < (∑ g ∈ bag X j, v i g) + v i t
      linarith only [f,sum_erase_add _ (v i) hi]
    linarith only [low,ai,remove i,shift,H.le i]
  simp only [bag,allocation_bundle,mem_filter,mem_univ,true_and] at tk ti ⊢
  have ij := H.ij
  have jk := H.jk
  have ki := H.ki
  omega

lemma Witness.touch_target (H : Witness v b i j k X) (p : Signs v P)
    (ak : Disjoint A (bag X k)) (chores : ∀ t ∈ A, t ∉ P)
    (ai : b i ≤ cost v i A) (aj : cost v j A ≤ b j) {t : Fin m} (tj : t ∈ bag X j) :
    v i t ≤ 0 := by
  by_contra! pos
  have absent : t ∉ A := fun h => (p.chore i t (chores t h)).not_ge pos.le
  have jpos : 0 < v j t := by
    by_contra! nn
    have remove (r : Fin 3) :
        cost v r ((bag X j).erase t) + -v r t = cost v r (bag X j) :=
      sum_erase_add _ (fun g => -v r g) tj
    have below := H.below
    rw [restore_utility] at below
    have cheap : cost v j ((bag X j).erase t) < b j := by
      linarith only [below,nn,remove j]
    have low := H.project p ((ds X H.jk).mono_left (erase_subset t _)) cheap
    have e : cost v i (bag X j) = -value v X i j := cp v i _
    linarith only [low,e,remove i,pos]
  have sep : Disjoint (insert t A) (bag X k) := by
    refine disjoint_left.mpr ?_
    intro g hg hk
    rcases mem_insert.mp hg with h | h
    · subst g
      exact disjoint_left.mp (ds X H.jk) tj hk
    · exact disjoint_left.mp ak h hk
  have add (r : Fin 3) : cost v r (insert t A) = -v r t + cost v r A := by
    simp only [cost,sum_insert absent]
  have cheap : cost v j (insert t A) < b j := by linarith only [aj,add j,jpos]
  have low := H.project p sep cheap
  have ti : t ∉ bag X i := disjoint_left.mp (ds X H.ij.symm) tj
  have f := H.fail.2 t (mem_union_right _ tj)
  change (∑ g ∈ (bag X i).erase t, v i g) < ∑ g ∈ (bag X j).erase t, v i g at f
  rw [erase_eq_of_notMem ti] at f
  have shift : Utility v X i + v i t < value v X i j := by
    change (∑ g ∈ bag X i, v i g) + v i t < ∑ g ∈ bag X j, v i g
    linarith only [f,sum_erase_add _ (v i) tj]
  linarith only [H.le i,shift,low,add i,ai]

lemma Witness.locate (H : Witness v b i j k X) (F : Witness v b k i j W)
    (p : Signs v P) (bp : 0 < b i) (jn : Disjoint J N) (all : J ∪ N = univ)
    (j0 : cost (raw v P) i J ≤ b i) (n0 : cost (raw v P) j N ≤ b j) :
    cost (raw v P) j (N \ bag (frame P j X) k) < b j := by
  have ai : b i ≤ cost v i (N \ P) := by
    rw [touch_clean]
    have large := F.heavy p bp
    rw [← all,cu _ _ jn] at large
    linarith only [large,j0]
  have aj : cost v j (N \ P) ≤ b j := by rw [touch_clean]; exact n0
  have chores : ∀ t ∈ N \ P, t ∉ P := fun _ ht => (mem_sdiff.mp ht).2
  by_contra! no
  have sep : Disjoint (N \ P) (bag X k) := by
    refine disjoint_left.mpr ?_
    intro t ht hk
    obtain ⟨tn,tp⟩ := mem_sdiff.mp ht
    have tk : t ∈ bag (frame P j X) k := by
      rw [frame_mem,if_neg tp];exact (mem_filter.mp hk).2
    have sub : N \ bag (frame P j X) k ⊆ N.erase t :=
      subset_erase.mpr ⟨sdiff_subset,fun h => (mem_sdiff.mp h).2 tk⟩
    have e : cost (raw v P) j (N.erase t) + -raw v P j t = cost (raw v P) j N :=
      sum_erase_add _ (fun g => -raw v P j g) tn
    rw [show raw v P j t = v j t from if_neg tp] at e
    linarith only [e,p.chore j t tp,p.cm j sub,no,n0]
  have cover := H.touch_cover p sep chores ai aj
  have bound : cost v i (N \ P) ≤ cost v i (bag X j) :=
    sum_le_sum_of_subset_of_nonneg cover
      (fun _ ht _ => neg_nonneg.mpr (H.touch_target p sep chores ai aj ht))
  have e : cost v i (bag X j) = -value v X i j := cp v i _
  have gap : Utility v X i < value v X i j := H.fail.1
  linarith only [bound,e,gap,H.le i,ai]

-- Temporarily ignore A at j, and B at both j and k. B consists of goods
-- already parked at j in W, so the comparisons of k in W are unchanged.
def mskRow (v : Row m) (j k : Fin 3) (A B : Job m) : Row m :=
  fun r t => if (r = j ∧ t ∈ A) ∨ ((r = j ∨ r = k) ∧ t ∈ B)
    then 0 else v r t

lemma mskSum (T : Job m) (f : Fin m → ℝ) :
    (∑ t ∈ T, f t) = ∑ t : Fin m, if t ∈ T then f t else 0 := by
  have e : univ.filter (fun t : Fin m => t ∈ T) = T := by ext; simp
  rw [← sum_filter, e]

lemma mskCost (v : Row m) (r : Fin 3) (T : Job m) :
    cost v r T = ∑ t : Fin m, if t ∈ T then -v r t else 0 :=
  mskSum T (fun t => -v r t)

lemma mskValue (v : Row m) (D : Assignment m) (r s : Fin 3) :
    value v D r s = ∑ t : Fin m, if D t = s then v r t else 0 := by
  simp only [value, allocation_bundle, sum_filter]

lemma mskUtility (v : Row m) (D : Assignment m) (r : Fin 3) :
    Utility v D r = ∑ t : Fin m, if D t = r then v r t else 0 :=
  mskValue v D r r

lemma mskCross (w : Row m) (same : MannaCycle.same w)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (fx : fails w X i j) (fw : fails w W k i) :
    ∃ D, Utility w W k < Utility w D k ∧ Utility w X i < Utility w D i ∧
      min (Utility w W j) (value w X j k) ≤ Utility w D j := by
  let Y := Equiv.swap j k ∘ X
  have yi : allocation_bundle Y i = allocation_bundle X i := by
    simpa only [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using
      MannaBoundary.bundle_relabel (Equiv.swap j k) X i
  have yk : allocation_bundle Y k = allocation_bundle X j := by
    simpa only [Equiv.swap_apply_left] using MannaBoundary.bundle_relabel (Equiv.swap j k) X j
  have yj : allocation_bundle Y j = allocation_bundle X k := by
    simpa only [Equiv.swap_apply_right] using MannaBoundary.bundle_relabel (Equiv.swap j k) X k
  have fy : fails w Y i k := by simpa only [fails,value,yi,yk] using fx
  obtain ⟨D,hk,hi,hj⟩ := MannaCycle.crossing w same k i j ki ij jk W Y fw fy
  refine ⟨D,hk,?_,?_⟩
  · simpa only [MannaBoundary.own,Utility,value,yi] using hi
  · simpa only [MannaBoundary.own,Utility,value,yj] using hj

lemma mskRepair (p : Signs v P) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (an : ∀ t ∈ A, t ∉ P) (bp : B ⊆ P) (R : Assignment m) :
    ∃ D, Utility (mskRow v j k A B) R k ≤ Utility v D k ∧
      Utility (mskRow v j k A B) R j + (∑ t ∈ B, v j t) ≤ Utility v D j ∧
      Utility (mskRow v j k A B) R i ≤
        Utility v D i + (∑ t ∈ B, v i t) + cost (raw v P) i A := by
  let D : Assignment m := fun t =>
    if t ∈ B then j else if t ∈ A ∧ R t = j then i else R t
  refine ⟨D,?_,?_,?_⟩
  · rw [mskUtility,mskUtility]
    apply sum_le_sum
    intro t _
    by_cases tb : t ∈ B
    · simp [mskRow,D,tb,jk]
    by_cases r : R t = j
    · by_cases ta : t ∈ A <;> simp [D,tb,ta,r,jk,ki.symm]
    simp [mskRow,D,tb,r,jk.symm]
  · rw [mskUtility,mskSum B (v j),mskUtility,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases tb : t ∈ B
    · simp [mskRow,D,tb]
    by_cases ta : t ∈ A <;> by_cases r : R t = j <;> simp [mskRow,D,tb,ta,r,ij]
  · rw [mskUtility,mskUtility,mskSum B (v i),mskCost,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases tb : t ∈ B
    · have tp := bp tb
      have ta : t ∉ A := fun e => an t e tp
      by_cases r : R t = i <;>
        simp [mskRow,D,ij,ij.symm,ki.symm,tb,ta,r,p.good i t tp]
    by_cases ta : t ∈ A
    · have tn := an t ta
      by_cases r : R t = j
      · simp [D,tb,ta,r,tn,raw,ij.symm]
      simp [mskRow,D,ij,ki.symm,tb,ta,r,tn,raw,(p.chore i t tn).le]
    simp [mskRow,D,ij,ki.symm,tb,ta]


end PeakMix
open PeakMix MixedManna MannaSplit MannaGain
open PeakChores (Job Row bag cost)
open Finset

theorem mixed_manna_first_parked_rank {m : ℕ} {v : Row m} {b : Fin 3 → ℝ}
    {i j k : Fin 3} {X W : Assignment m} {P A : Job m}
    (H : Witness v b i j k X) (F : Witness v b k i j W) (p : Signs v P)
    (sub : A ⊆ bag (frame P j X) k)
    (aff : -Utility v X i + bonus v P i k X + cost (raw v P) i A ≤ b i) :
    cost (raw v P) j (bag (frame P i W) j) <
      cost (raw v P) j (bag (frame P j X) k \ A) := by
  classical
  have ij := H.ij
  have jk := H.jk
  have ki := H.ki
  let B := univ.filter (fun t : Fin m => t ∈ P ∧ W t = j ∧ X t ≠ k)
  have mb (t : Fin m) : t ∈ B ↔ t ∈ P ∧ W t = j ∧ X t ≠ k := by simp [B]
  have bp : B ⊆ P := fun t h => ((mb t).mp h).1
  have an (t : Fin m) (a : t ∈ A) : t ∉ P := by
    intro tp
    have e : frame P j X t = k := (mem_filter.mp (sub a)).2
    exact jk (by simpa [frame,tp] using e)
  let w := mskRow v j k A B
  have wi : w i = v i := by ext t; simp [w,mskRow,ij,ki.symm]
  have signs : MannaCycle.same w := by
    refine ⟨fun t => decide (t ∈ P),?_⟩
    intro r t
    have cond : (decide (t ∈ P) = true) ↔ t ∈ P := by simp
    by_cases tp : t ∈ P
    · rw [if_pos (cond.mpr tp)]
      unfold w mskRow
      split
      · exact le_rfl
      · exact p.good r t tp
    · rw [if_neg (mt cond.mp tp)]
      unfold w mskRow
      split
      · exact le_rfl
      · exact (p.chore r t tp).le
  have fx : fails w X i j := by simpa only [fails,value,wi] using H.fail
  have eq (S : Job m) (ss : S ⊆ bag W k ∪ bag W i) :
      (∑ t ∈ S, w k t) = ∑ t ∈ S, v k t := by
    apply sum_congr rfl
    intro t ht
    have nb : t ∉ B := by
      intro tb
      have e := ((mb t).mp tb).2.1
      rcases mem_union.mp (ss ht) with h|h
      · exact jk (e.symm.trans (mem_filter.mp h).2)
      · exact ij ((mem_filter.mp h).2.symm.trans e)
    simp [w,mskRow,nb,jk.symm]
  have fw : fails w W k i := by
    constructor
    · unfold value
      rw [eq _ subset_union_left,eq _ subset_union_right]
      exact F.fail.1
    intro t ht
    rw [eq _ ((erase_subset t _).trans subset_union_left),
      eq _ ((erase_subset t _).trans subset_union_right)]
    exact F.fail.2 t ht
  obtain ⟨R,hk,hi,hj⟩ := mskCross w signs ij jk ki fx fw
  obtain ⟨D,dk,dj,di⟩ := mskRepair p ij jk ki an bp R
  have gain : Utility v W k < Utility v D k := by
    have e : Utility w W k = Utility v W k := eq _ subset_union_left
    rw [e] at hk
    exact hk.trans_le dk
  have above : -b i < Utility v D i := by
    have e : Utility w X i = Utility v X i := by simp only [Utility,value,wi]
    rw [e] at hi
    have bb : (∑ t ∈ B, v i t) ≤ bonus v P i k X := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        have z := (mb t).mp ht
        exact mem_sdiff.mpr ⟨z.1,fun bad => z.2.2 (mem_filter.mp bad).2⟩
      · exact fun t ht _ => p.good i t (mem_sdiff.mp ht).1
    have up := hi.trans_le di
    linarith only [aff,bb,up]
  by_contra! no
  have left : Utility v W j ≤ Utility w W j + ∑ t ∈ B, v j t := by
    rw [mskUtility,mskUtility,mskSum B (v j),← sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases tb : t ∈ B
    · simp [w,mskRow,tb,((mb t).mp tb).2.1]
    by_cases ta : t ∈ A
    · by_cases r : W t = j <;> simp [w,mskRow,tb,ta,r,(p.chore j t (an t ta)).le]
    simp [w,mskRow,tb,ta]
  have right : Utility v W j + cost (raw v P) j (bag (frame P i W) j) ≤
      value w X j k + cost (raw v P) j (bag (frame P j X) k \ A) + ∑ t ∈ B, v j t := by
    rw [mskUtility,mskCost,mskValue,mskCost,mskSum B (v j)]
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    by_cases tp : t ∈ P
    · have na : t ∉ A := fun e => an t e tp
      by_cases wt : W t = j <;> by_cases xt : X t = k <;>
        simp [w,mskRow,raw,frame_mem,mb,tp,na,wt,xt,p.good j t tp]
    have nb : t ∉ B := fun e => tp (bp e)
    by_cases wt : W t = j <;> by_cases xt : X t = k <;> by_cases ta : t ∈ A <;>
      simp [w,mskRow,raw,frame_mem,tp,nb,wt,xt,ta]
  have keep : Utility v W j ≤ Utility v D j := by
    have low := (add_le_add hj (le_refl (∑ t ∈ B, v j t))).trans dj
    rcases le_total (Utility w W j) (value w X j k) with e|e
    · rw [min_eq_left e] at low
      exact left.trans low
    · rw [min_eq_right e] at low
      exact le_trans (by linarith only [right,no]) low
  exact above.not_ge (F.stop D gain keep)
