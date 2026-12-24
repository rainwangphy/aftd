import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankAvoidanceOrder
import AFTD.Kb.GameTheoryEconomics.CondorcetRankAvoidanceSquare
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# condorcet_rank_layer_square

Topic: social_choice   Node: 68ad494b9037

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/square.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. Conditional association in directed percolation is discussed in https://arxiv.org/abs/math/0408176 (Theorems 1.2 and 3.1).

Let n be natural and let C assign each k in Fin n a finite set of at most four elements of Fin n, all strictly below k. Let e,q be functions on Fin n with real values in [0,1]. For every finite subset S of Fin n, (0.34 to the power of the cardinality of S) times the cube of RankLayerLaw.cdf C e q S 2 is at most RankLayerLaw.cdf C e q S 0 times the square of RankLayerLaw.cdf C e q S 1. The CDF is the sum of the masses defined by the four-label reply rule, restricted to ranks at most the indicated bound on S.
-/

namespace RankLayerLaw

noncomputable def rate (e q : ℝ) (seed : Bool) (m j : ℕ) : ℝ :=
  if seed then
    if j = 3 then e
    else (1-e)*(if j = 0 then 0.61 else if j = 1 then 0.14 else 0.25)
  else if m = 0 then if j = 0 then 1 else 0
  else
    let d := if m = 1 then (0.34:ℝ) else if m = 2 then 0.635 else q
    if j = 0 then d else if j = m then 1-d else 0

noncomputable def mass {n : ℕ} (C : Fin n → Finset (Fin n)) (e q : Fin n → ℝ)
    (x : Fin n → Fin 4) : ℝ :=
  ∏ k : Fin n, rate (e k) (q k) (decide (C k = ∅))
    ((C k).sup (fun i => (x i).val)) (x k).val

noncomputable def cdf {n : ℕ} (C : Fin n → Finset (Fin n)) (e q : Fin n → ℝ)
    (S : Finset (Fin n)) (j : ℕ) : ℝ :=
  ∑ x : Fin n → Fin 4, if S.sup (fun i => (x i).val) ≤ j then mass C e q x else 0

end RankLayerLaw

open Finset RankOrder
noncomputable section
namespace RankBridge

inductive Kind | stuck | seed | gate

abbrev Law := ℕ → Obs →ₗ[ℝ] ℝ

def r : Kind → ℝ | .stuck => 1 | .seed => 0.75 | .gate => 0.635
def t : Kind → ℝ | .stuck => 0 | .seed => 0 | .gate => 0.365
def q (b : Kind) (C : Finset ℕ) (x : State) := r b + t b * av C x
def m (b : Kind) (C : Finset ℕ) (x : State) : ℝ :=
  match b with
  | .stuck => 0
  | .seed => 14/75
  | .gate => 0.66 * av C x * (1 - cold C x)

def put (k j : ℕ) (x : State) : State := fun i => if i = k then j else x i
def G (k : ℕ) (b : Kind) (C : Finset ℕ) (f : Obs) (x : State) :=
  blend (m b C x) (f (put k 1 x)) (f (put k 2 x))
def F (k : ℕ) (b : Kind) (C : Finset ℕ) (f : Obs) (x : State) :=
  blend (q b C x) (f (put k 0 x)) (G k b C f x)

def B (E : Law) (k : ℕ) (S : Finset ℕ) := E k (av S)
def L (E : Law) (k : ℕ) (S : Finset ℕ) := E k (av S * cold S)
def Q (E : Law) : Cond := fun k S f => E k (av S * f) / B E k S

structure Runs (n : ℕ) (E : Law) (b : ℕ → Kind) (C : ℕ → Finset ℕ) : Prop where
  unit : ∀ k ≤ n, E k 1 = 1
  order : ∀ k ≤ n, Monotone (E k)
  dag : ∀ k < n, C k ⊆ range k
  size : ∀ k < n, (C k).card ≤ 4
  recurrence : ∀ k < n, ∀ f, E (k+1) f = E k (F k (b k) (C k) f)

lemma bits (S : Finset ℕ) (x : State) :
    (av S x = 0 ∨ av S x = 1) ∧ (cold S x = 0 ∨ cold S x = 1) := by
  constructor
  · unfold av
    split <;> simp
  · unfold cold
    split <;> simp

lemma rb (b : Kind) : 0 < r b ∧ 0 ≤ t b := by cases b <;> norm_num [r,t]

lemma qb (b : Kind) (C : Finset ℕ) (x : State) : 0 ≤ q b C x ∧ q b C x ≤ 1 := by
  rcases (bits C x).1 with h|h <;> cases b <;> norm_num [q,r,t,h]

lemma mb (b : Kind) (C : Finset ℕ) (x : State) : 0 ≤ m b C x ∧ m b C x ≤ 1 := by
  cases b with
  | stuck => norm_num [m]
  | seed => norm_num [m]
  | gate =>
    rcases (bits C x).1 with h|h <;> rcases (bits C x).2 with j|j <;> norm_num [m,h,j]

lemma inc (b : Kind) (C : Finset ℕ) : Monotone (q b C) ∧ Monotone (m b C) := by
  constructor
  · intro x y h; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (av_inc C h) (rb b).2)
  intro x y h
  cases b with
  | stuck => exact le_rfl
  | seed => exact le_rfl
  | gate =>
    have n : 0 ≤ av C x := by rcases (bits C x).1 with e|e <;> norm_num [e]
    have p : cold C x ≤ 1 := by rcases (bits C x).2 with e|e <;> norm_num [e]
    have d : cold C y ≤ cold C x := neg_le_neg_iff.mp (cold_inc C h)
    unfold m
    exact mul_le_mul (mul_le_mul_of_nonneg_left (av_inc C h) (by norm_num))
      (sub_le_sub_left d _) (sub_nonneg.mpr p)
      (mul_nonneg (by norm_num) (n.trans (av_inc C h)))

lemma put_le {x y : State} {a b : ℕ} (k : ℕ) (h : x ≤ y) (g : a ≤ b) :
    put k a x ≤ put k b y := by
  intro i
  unfold put
  split
  · exact g
  · exact h i

lemma blend_le {x y a b c d : ℝ} (xl : 0 ≤ x) (xu : x ≤ 1) (h : x ≤ y)
    (ab : a ≤ c) (cd : b ≤ d) (p : c ≤ d) :
    blend x a b ≤ blend y c d := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr xu),
    mul_le_mul_of_nonneg_left cd xl,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr p)]

lemma laws (k : ℕ) (b : Kind) (C : Finset ℕ) (f : Obs) (hf : Monotone f) :
    Monotone (F k b C f) ∧ Monotone (G k b C f) ∧ F k b C f ≤ G k b C f := by
  have up (x : State) : f (put k 0 x) ≤ G k b C f x := by
    have d := hf (put_le (a:=0) (b:=1) k (le_refl x) (by decide))
    have e := hf (put_le (a:=1) (b:=2) k (le_refl x) (by decide))
    unfold G blend
    linarith only [d,mul_le_mul_of_nonneg_left e (mb b C x).1]
  have hg : Monotone (G k b C f) := by
    intro x y h
    exact blend_le (mb b C x).1 (mb b C x).2 ((inc b C).2 h)
      (hf (put_le k h le_rfl)) (hf (put_le k h le_rfl))
      (hf (put_le k (le_refl y) (by decide)))
  refine ⟨?_,hg,?_⟩
  · intro x y h
    exact blend_le (qb b C x).1 (qb b C x).2 ((inc b C).1 h)
      (hf (put_le k h le_rfl)) (hg h) (up y)
  · intro x
    unfold F blend
    linarith only [mul_le_mul_of_nonneg_left (up x) (sub_nonneg.mpr (qb b C x).2)]

end RankBridge
end

open Finset RankOrder
noncomputable section
namespace RankBridge

lemma av_union (S C : Finset ℕ) (x : State) :
    av (S ∪ C) x = av S x * av C x := by
  classical
  simp only [av,Finset.forall_mem_union]
  split_ifs <;> norm_num <;> tauto

lemma cold_union (S C : Finset ℕ) (x : State) :
    cold (S ∪ C) x = cold S x * cold C x := by
  classical
  simp only [cold,Finset.forall_mem_union]
  split_ifs <;> norm_num <;> tauto

lemma same {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (j : ℕ) (x : State) :
    av S (put k j x) = av S x ∧ cold S (put k j x) = cold S x := by
  have h (i : ℕ) (hi : i ∈ S) : put k j x i = x i :=
    if_neg (ne_of_lt (mem_range.mp (s hi)))
  have a : (∀ i ∈ S, 1 ≤ put k j x i) ↔ ∀ i ∈ S, 1 ≤ x i :=
    ⟨fun f i e => (h i e) ▸ (f i e),fun f i e => by rw [h i e]; exact f i e⟩
  have c : (∀ i ∈ S, put k j x i ≤ 1) ↔ ∀ i ∈ S, x i ≤ 1 :=
    ⟨fun f i e => (h i e) ▸ (f i e),fun f i e => by rw [h i e]; exact f i e⟩
  simp only [av,cold,a,c,and_self]

lemma head {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (j : ℕ) (x : State) :
    av (insert k S) (put k j x) = (if 1 ≤ j then av S x else 0) ∧
    cold (insert k S) (put k j x) = (if j ≤ 1 then cold S x else 0) := by
  have u : put k j x k = j := if_pos rfl
  rw [← (same s j x).1,← (same s j x).2]
  by_cases a : 1 ≤ j <;> by_cases b : j ≤ 1 <;>
    simp [av,cold,Finset.forall_mem_insert,u,a,b]

lemma skip {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (b : Kind) (C : Finset ℕ) (f : Obs) :
    F k b C (av S * f) = av S * F k b C f := by
  funext x
  simp only [Pi.mul_apply,F,G,blend,(same s _ _).1]
  ring

lemma split {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (b : Kind) (C : Finset ℕ) (f : Obs) :
    F k b C (av (insert k S) * f) =
      r b • (av S * G k b C f) + t b • (av (S ∪ C) * G k b C f) := by
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,F,G,blend,q,
    (head s _ _).1,av_union]
  norm_num
  ring

variable {n : ℕ} {E : Law} {b : ℕ → Kind} {C : ℕ → Finset ℕ}
variable (h : Runs n E b C)
include h

lemma free {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) (f : Obs) :
    E (k+1) (av S * f) = E k (av S * F k (b k) (C k) f) := by
  rw [h.recurrence k hk,skip s]

lemma expand {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) (f : Obs) :
    E (k+1) (av (insert k S) * f) =
      r (b k) * E k (av S * G k (b k) (C k) f) +
      t (b k) * E k (av (S ∪ C k) * G k (b k) (C k) f) := by
  rw [h.recurrence k hk,split s,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma unchanged {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) :
    B E (k+1) S = B E k S ∧ L E (k+1) S = L E k S := by
  have a : F k (b k) (C k) 1 = 1 := by
    funext x
    simp only [F,G,blend,Pi.one_apply]; ring
  have z : F k (b k) (C k) (cold S) = cold S := by
    funext x
    simp only [F,G,blend,(same s _ _).2]; ring
  exact ⟨by simpa only [B,a,mul_one] using free h hk s 1,
    by simpa only [L,z] using free h hk s (cold S)⟩

lemma recurB {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) :
    B E (k+1) (insert k S) =
      r (b k) * B E k S + t (b k) * B E k (S ∪ C k) := by
  have a : G k (b k) (C k) 1 = 1 := by
    funext x
    simp only [G,blend,Pi.one_apply]; ring
  simpa only [B,a,mul_one] using expand h hk s 1

lemma positive {k : ℕ} (hk : k≤n) : ∀ S ⊆ range k, 0 < B E k S := by
  induction k with
  | zero =>
    intro S hs
    have : S = ∅ := by simpa using hs
    rw [this,B,show av ∅ = 1 from by funext x; simp [av],h.unit _ hk]
    norm_num
  | succ k ih =>
    intro S hs
    have a : k<n := hk
    have hn := Nat.le_of_lt a
    rw [range_add_one] at hs
    by_cases j : k ∈ S
    · let T := S.erase k
      have e : insert k T = S := insert_erase j
      have t0 : T ⊆ range k := fun i hi =>
        (mem_insert.mp (hs (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
      rw [← e,recurB h a t0]
      exact add_pos_of_pos_of_nonneg (mul_pos (rb (b k)).1 (ih hn T t0))
        (mul_nonneg (rb (b k)).2 (ih hn _ (union_subset t0 (h.dag k a))).le)
    · have l : S ⊆ range k := fun _ hi =>
        (mem_insert.mp (hs hi)).resolve_left (fun e => j (e ▸ hi))
      rw [(unchanged h a l).1]
      exact ih hn S l

end RankBridge
end

open Finset RankOrder
noncomputable section
namespace RankBridge

def weight (b : Kind) (z : ℝ) : ℝ :=
  (t b * max z 0) / (r b + t b * max z 0)

lemma bounded (b : Kind) (z : ℝ) : 0 ≤ weight b z ∧ weight b z ≤ 1 := by
  let x := t b * max z 0
  have hx : 0 ≤ x := mul_nonneg (rb b).2 (le_max_right _ _)
  have den : 0 < r b + x := add_pos_of_pos_of_nonneg (rb b).1 hx
  exact ⟨div_nonneg hx den.le,(div_le_one den).mpr (le_add_of_nonneg_left (rb b).1.le)⟩

lemma increasing (b : Kind) : Monotone (weight b) := by
  intro x y hxy
  have a (z : ℝ) := add_pos_of_pos_of_nonneg (rb b).1
      (mul_nonneg (rb b).2 (le_max_right z 0))
  apply (div_le_div_iff₀ (a x) (a y)).mpr
  have z := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (max_le_max hxy (le_refl 0)) (rb b).2)
    (rb b).1.le
  linarith only [z]

lemma mix (b : Kind) (x y f g : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (r b * f + t b * g) / (r b * x + t b * y) =
      blend (weight b (y/x)) (f/x) (g/y) := by
  have pos := add_pos_of_pos_of_nonneg (mul_pos (rb b).1 hx)
      (mul_nonneg (rb b).2 hy.le)
  have eq : weight b (y/x) = t b * y / (r b * x + t b * y) := by
    unfold weight
    have a := add_pos_of_pos_of_nonneg (rb b).1 (mul_nonneg (rb b).2 (div_nonneg hy.le hx.le))
    rw [max_eq_left (div_nonneg hy.le hx.le)]
    apply (div_eq_div_iff a.ne' pos.ne').mpr
    field_simp <;> ring
  rw [eq]
  unfold blend
  field_simp
  <;> ring

variable {n : ℕ} {E : Law} {b : ℕ → Kind} {C : ℕ → Finset ℕ}
variable (h : Runs n E b C)
include h

lemma transition {k : ℕ} (hk : k<n) : Transition (Q E) k := by
  have hn := Nat.le_of_lt hk
  constructor
  · intro S s f g le
    apply div_le_div_of_nonneg_right _ (positive h hn S s).le
    apply h.order k hn
    intro x
    have a : 0 ≤ av S x := by rcases (bits S x).1 with u|u <;> norm_num [u]
    exact mul_le_mul_of_nonneg_left (le x) a
  refine ⟨C k,weight (b k),F k (b k) (C k),G k (b k) (C k),
    h.dag k hk,increasing _,bounded _,laws _ _ _,?_,?_⟩
  · intro S s f
    unfold Q
    rw [free h hk s,(unchanged h hk s).1]
  · intro S s f
    have u : av S * av (C k) = av (S ∪ C k) := by
      funext x
      exact (av_union S _ x).symm
    unfold Q
    rw [expand h hk s,recurB h hk s,u]
    exact mix _ _ _ _ _ (positive h hn S s) (positive h hn _ (union_subset s (h.dag k hk)))

lemma sign {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) :
    E k (av (S ∪ C k) * cold S) * B E k S ≤ L E k S * B E k (S ∪ C k) := by
  have hn := Nat.le_of_lt hk
  have u := union_subset s (h.dag k hk)
  have z := (condorcet_rank_avoidance_order k (Q E)
    (fun j hj => transition h (hj.trans hk))).2 S (C k) s (h.dag k hk)
  change E k (av S * (-cold S)) / B E k S ≤
    E k (av (S ∪ C k) * (-cold S)) / B E k (S ∪ C k) at z
  rw [mul_neg,mul_neg,map_neg,map_neg,neg_div,neg_div,neg_le_neg_iff] at z
  exact (div_le_div_iff₀ (positive h hn _ u) (positive h hn S s)).mp z

end RankBridge
end

open Finset RankOrder
noncomputable section
namespace RankBridge

lemma low {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (b : Kind) (C : Finset ℕ) (x : State) :
    F k b C (av (insert k S) * cold (insert k S)) x =
      (av S x * cold S x) * (q b C x * (1-m b C x)) := by
  simp only [F,G,blend,Pi.mul_apply,(head s _ _).1,(head s _ _).2]
  norm_num
  <;> ring

lemma lowPlain {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (b : Kind) (C : Finset ℕ)
    (z : ℝ) (p : ∀ x, q b C x * (1-m b C x) = z) :
    F k b C (av (insert k S) * cold (insert k S)) = z • (av S * cold S) := by
  funext x
  rw [low s,p]
  exact mul_comm _ _

lemma lowGate {k : ℕ} {S : Finset ℕ} (s : S ⊆ range k) (C : Finset ℕ) :
    F k .gate C (av (insert k S) * cold (insert k S)) =
      (0.635:ℝ) • (av S * cold S) - (0.295:ℝ) • (av (S ∪ C) * cold S) +
         (0.66:ℝ) • (av (S ∪ C) * cold (S ∪ C)) := by
  funext x
  rw [low s]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,av_union,cold_union]
  rcases (bits C x).1 with h|h <;> simp only [q,m,r,t,h] <;> ring

variable {n : ℕ} {E : Law} {b : ℕ → Kind} {C : ℕ → Finset ℕ}
variable (h : Runs n E b C)
include h

lemma stable {j k : ℕ} (hk : k≤n) (jk : j≤k) {S : Finset ℕ} (s : S ⊆ range j) :
    B E k S = B E j S ∧ L E k S = L E j S := by
  induction k, jk using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ k jk ih =>
    have a := unchanged h (k:=k) hk (s.trans (range_mono jk))
    exact ⟨a.1.trans (ih (Nat.le_of_lt hk)).1,a.2.trans (ih (Nat.le_of_lt hk)).2⟩

lemma step {k : ℕ} (hk : k<n) {S : Finset ℕ} (s : S ⊆ range k) :
    RankSquare.Step (B E n) (L E n) k S := by
  have hk0 := Nat.le_of_lt hk
  have ins : insert k S ⊆ range (k+1) := by
    rw [range_add_one]
    exact insert_subset_insert k s
  obtain ⟨be,le⟩ := stable h le_rfl hk ins
  obtain ⟨bo,lo⟩ := stable h le_rfl hk0 s
  have nz : 0 ≤ L E k S := by
    rw [L,← map_zero (E k)]
    apply h.order _ hk0
    intro x
    rcases bits S x with ⟨a|a,c|c⟩ <;> norm_num [a,c]
  cases j : b k with
  | stuck =>
    left
    rw [le,be,bo,lo,recurB h hk s,j]
    have ll : L E (k+1) (insert k S) = 1 * L E k S := by
      rw [L,h.recurrence _ hk,j,lowPlain s _ _ 1 (by intro x; norm_num [q,m,r,t]),map_smul,
        smul_eq_mul]
      rfl
    rw [ll]
    simp only [r,t]
    linarith only [mul_nonneg nz (sq_nonneg (B E k S))]
  | seed =>
    left
    rw [le,be,bo,lo,recurB h hk s,j]
    have ll : L E (k+1) (insert k S) = 0.61 * L E k S := by
      rw [L,h.recurrence _ hk,j,lowPlain s _ _ 0.61 (by intro x; norm_num [q,m,r,t]),map_smul,
        smul_eq_mul]
      rfl
    rw [ll]
    simp only [r,t]
    linarith only [mul_nonneg nz (sq_nonneg (B E k S))]
  | gate =>
    obtain ⟨bu,lu⟩ := stable h le_rfl hk0 (union_subset s (h.dag k hk))
    right
    refine ⟨C k,h.dag k hk,h.size k hk,E k (av (S ∪ C k) * cold S),?_,?_,?_⟩
    · rw [bo,lo,bu]
      exact sign h hk s
    · rw [be,bo,bu,recurB h hk s,j]
      rfl
    · rw [le,lo,lu,L,h.recurrence _ hk,j,lowGate s,map_add,map_sub]
      simp only [map_smul,smul_eq_mul,L]

lemma result (S : Finset ℕ) (s : S ⊆ range n) :
    0.34^S.card ≤ L E n S * B E n S^2 := by
  have a : av ∅ = 1 := by funext x; simp [av]
  have c : cold ∅ = 1 := by funext x; simp [cold]
  have unit : B E n ∅ = 1 ∧ L E n ∅ = 1 := by
    simp only [B,L,a,c,mul_one,h.unit n le_rfl,and_self]
  have anti (T : Finset ℕ) (_ : T ⊆ range n) (U : Finset ℕ) (e : U ⊆ T) :
      B E n T ≤ B E n U := by
    apply h.order n le_rfl
    intro x
    unfold av
    split_ifs with t u u
    · exact le_rfl
    · exact False.elim (u (fun i hi => t i (e hi)))
    · norm_num
    · exact le_rfl
  exact (condorcet_rank_avoidance_square n (B E n) (L E n) unit (positive h le_rfl) anti
    (fun _ hk _ sub => step h hk sub)).1 S s

end RankBridge
end

open Finset RankOrder
noncomputable section
namespace RankBridge

def K (k : ℕ) (b : Kind) (C : Finset ℕ) : Obs →ₗ[ℝ] Obs where
  toFun := F k b C
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,F,G,blend]
    ring
  map_smul' a f := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,F,G,blend]
    ring

def process (b : ℕ → Kind) (C : ℕ → Finset ℕ) : Law
  | 0 => { toFun := fun f => f (fun _ => 1)
           map_add' := by intros; rfl
           map_smul' := by intros; rfl }
  | k+1 => (process b C k).comp (K k (b k) (C k))

lemma proc_step (b : ℕ → Kind) (C : ℕ → Finset ℕ) (k : ℕ) (f : Obs) :
    process b C (k+1) f = process b C k (F k (b k) (C k) f) := by
  rw [process]; rfl

lemma run (n : ℕ) (b : ℕ → Kind) (C : ℕ → Finset ℕ)
    (dag : ∀ k<n, C k ⊆ range k) (deg : ∀ k<n, (C k).card ≤ 4) :
    Runs n (process b C) b C := by
  refine ⟨?_,?_,dag,deg,fun k _ f => proc_step _ _ _ _⟩
  · intro k _
    induction k with
    | zero => rw [process]; rfl
    | succ k ih =>
      have h : F k (b k) (C k) 1 = 1 := by
        funext x
        simp only [F,G,blend,Pi.one_apply]
        ring
      rw [proc_step,h,ih]
      <;> omega
  · intro k _
    induction k with
    | zero =>
      intro f g h
      rw [process]
      exact h (fun _ => 1)
    | succ k ih =>
      intro f g h
      rw [proc_step,proc_step]
      apply ih
      all_goals first | omega | skip
      intro x
      have blendMono (z a b c d : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) (ac : a ≤ c) (bd : b ≤ d) :
          blend z a b ≤ blend z c d :=
        add_le_add (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hz.2))
          (mul_le_mul_of_nonneg_left bd hz.1)
      exact blendMono _ _ _ _ _ (qb _ _ _) (h _) (blendMono _ _ _ _ _ (mb _ _ _) (h _) (h _))

abbrev Children (n : ℕ) := Fin n → Finset (Fin n)
abbrev Label (n : ℕ) := Fin n → Fin 4
abbrev Mask (n : ℕ) := Fin n → Bool

variable {n : ℕ}
def flat (S : Finset (Fin n)) := S.image Fin.val
def old (C : Children n) (k : ℕ) := if h : k<n then flat (C ⟨k,h⟩) else ∅
def typ (C : Children n) (D : Mask n) (k : ℕ) : Kind :=
  if hk : k<n then
    let i : Fin n := ⟨k,hk⟩
    if D i then .stuck
    else if C i = ∅ then .seed
    else if ∀ a ∈ C i, D a = false then .gate else .stuck
  else .stuck
def P (C : Children n) (D : Mask n) := process (typ C D) (old C)

lemma flats (S : Finset (Fin n)) : flat S ⊆ range n ∧ (flat S).card = S.card := by
  constructor
  · intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr i.isLt
  · exact card_image_of_injective _ Fin.val_injective

lemma prun (C : Children n) (D : Mask n)
    (dag : ∀ k, ∀ i ∈ C k, i < k) (deg : ∀ k, (C k).card ≤ 4) :
    Runs n (P C D) (typ C D) (old C) := by
  apply run
  · intro k hk i hi
    simp only [old,dif_pos hk,flat,mem_image] at hi
    obtain ⟨a,ha,rfl⟩ := hi
    exact mem_range.mpr (dag _ _ ha)
  · intro k hk
    rw [old,dif_pos hk,(flats _).2]
    exact deg _

def priority (C : Children n) (e v : Fin n → ℝ) (D : Mask n) (i : Fin n) : ℝ :=
  let p := if C i = ∅ then e i else if ∀ a ∈ C i, D a = false then 0 else 1-v i
  if D i then p else 1-p
def prior (C : Children n) (e v : Fin n → ℝ) (D : Mask n) : ℝ :=
  ∏ i, priority C e v D i

lemma prpos (C : Children n) (e v : Fin n → ℝ) (D : Mask n)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ prior C e v D := by
  apply prod_nonneg
  intro i _
  simp only [priority]
  split_ifs <;> linarith [(he i).1,(he i).2,(hv i).1,(hv i).2]

def flag (x : Label n) (i : Fin n) := decide (x i = 3)
def decode (b : Bool) (s : ℕ) : Fin 4 :=
  if b then 3 else if s=0 then 2 else if s=1 then 0 else 1
def out (D : Mask n) (s : State) (i : Fin n) := decode (D i) (s i.val)

lemma third (b : Bool) (s : ℕ) : decode b s = 3 ↔ b = true := by
  cases b <;> simp [decode] <;> split_ifs <;> decide

lemma flag_out (D : Mask n) (s : State) : flag (out D s) = D := by
  funext i
  simp [flag,out,third]

def agree (x : Label n) (k : ℕ) (s : State) := ∀ i : Fin n, i.val < k → out (flag x) s i = x i

def atom (x : Label n) (k : ℕ) (s : State) : ℝ := by
  classical
  exact if agree x k s then 1 else 0

open scoped Classical

lemma updateAtom (x : Label n) (i : Fin n) (j : ℕ) (s : State) :
    atom x (i.val+1) (put i.val j s) =
      if agree x i.val s then (if decode (flag x i) j = x i then 1 else 0) else 0 := by
  classical
  have g (a : Fin n) (ha : a.val < i.val) :
      out (flag x) (put i.val j s) a = out (flag x) s a := by
    simp [out,put,ne_of_lt ha]
  have h : agree x (i.val+1) (put i.val j s) ↔
      agree x i.val s ∧ decode (flag x i) j = x i := by
    constructor
    · intro t
      exact ⟨fun a ha => (g a ha).symm.trans (t a (by omega)),
        by simpa [out,put] using t i (by omega)⟩
    · rintro ⟨t,e⟩ a ha
      by_cases h : a = i
      · subst a; simpa [out,put] using e
      have f : a.val ≠ i.val := mt Fin.ext h
      have d : a.val < i.val := by omega
      exact (g a d).trans (t a d)
  simp only [atom,h,ite_and]

end RankBridge
end

open Finset RankOrder RankLayerLaw
open scoped Classical
noncomputable section
namespace RankBridge

variable {n : ℕ}

def clear (D : Mask n) (S : Finset (Fin n)) := ∀ i ∈ S, D i = false
def top (S : Finset (Fin n)) (x : Label n) := S.sup (fun i => (x i).val)

lemma thresholds (D : Mask n) (s : State) (S : Finset (Fin n)) :
    (top S (out D s) ≤ 2 ↔ clear D S) ∧
    (top S (out D s) ≤ 1 ↔ clear D S ∧ av (flat S) s = 1) ∧
    (top S (out D s) ≤ 0 ↔ clear D S ∧ av (flat S) s = 1 ∧ cold (flat S) s = 1) := by
  have aa : av (flat S) s = 1 ↔ ∀ i ∈ S, 1 ≤ s i.val := by
    simp [av,flat, Nat.one_le_iff_ne_zero]
  have cc : cold (flat S) s = 1 ↔ ∀ i ∈ S, s i.val ≤ 1 := by
    simp [cold,flat]
  have two (i : Fin n) : (out D s i).val ≤ 2 ↔ D i = false := by
    unfold out decode
    cases h : D i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> (try split_ifs) <;> norm_num <;> omega
  have one (i : Fin n) : (out D s i).val ≤ 1 ↔ D i = false ∧ 1 ≤ s i.val := by
    unfold out decode
    cases h : D i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> (try split_ifs) <;> norm_num <;> omega
  have zero (i : Fin n) : (out D s i).val ≤ 0 ↔
      D i = false ∧ 1 ≤ s i.val ∧ s i.val ≤ 1 := by
    unfold out decode
    cases h : D i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> (try split_ifs) <;> norm_num <;> omega
  simp only [top,Finset.sup_le_iff,two,one,zero,aa,cc,clear,forall_and,and_self]

lemma old_top (C : Children n) (dag : ∀ k, ∀ a ∈ C k, a < k)
    (x : Label n) (i : Fin n) (s : State) (hs : agree x i.val s) :
    top (C i) (out (flag x) s) = top (C i) x := by
  apply sup_congr rfl
  exact fun a ha => congrArg Fin.val (hs a (dag i a ha))

def localMass (C : Children n) (e v : Fin n → ℝ) (x : Label n) (i : Fin n) :=
  RankLayerLaw.rate (e i) (v i) (decide (C i = ∅)) (top (C i) x) (x i).val

def test (u : Fin 4) (j : ℕ) : ℝ :=
  if decode (decide (u=3)) j = u then 1 else 0

def pay (b : Kind) (a c : ℝ) (u : Fin 4) :=
  let p := r b + t b * a
  let z : ℝ := match b with
    | .stuck => 0
    | .seed => 14/75
    | .gate => 0.66*a*(1-c)
  blend p (test u 0) (blend z (test u 1) (test u 2))

lemma seeds (e v a c : ℝ) (h : ℕ) (u : Fin 4) :
    RankLayerLaw.rate e v true h u.val =
    (if u=3 then e else 1-e) * pay (if u=3 then .stuck else .seed) a c u := by
  fin_cases u <;> norm_num [RankLayerLaw.rate,pay,test,r,t,blend,decode,Fin.ext_iff] <;> ring

lemma high (e v a c : ℝ) (u : Fin 4) :
    RankLayerLaw.rate e v false 3 u.val =
      (if u=3 then 1-v else 1-(1-v)) * pay .stuck a c u := by
  fin_cases u <;> norm_num [RankLayerLaw.rate,pay,test,r,t,blend,decode,Fin.ext_iff] <;> ring

lemma lowrate (e v a c : ℝ) (h : ℕ) (u : Fin 4) (hh : h≤2)
    (ba : a=0 ∨ a=1) (bc : c=0 ∨ c=1)
    (ah : h≤1 ↔ a=1) (ch : h≤0 ↔ a=1 ∧ c=1) :
    RankLayerLaw.rate e v false h u.val =
      (if u=3 then 0 else 1-(0:ℝ)) * pay (if u=3 then .stuck else .gate) a c u := by
  interval_cases h <;> rcases ba with rfl|rfl <;> rcases bc with rfl|rfl <;>
    (try norm_num at ah)
  all_goals try norm_num at ch
  all_goals fin_cases u <;> norm_num [RankLayerLaw.rate,pay,test,r,t,blend,decode,Fin.ext_iff]

lemma payment (C : Children n) (dag : ∀ k, ∀ a ∈ C k, a < k)
    (e v : Fin n → ℝ) (x : Label n) (i : Fin n) (s : State) (hs : agree x i.val s) :
    localMass C e v x i = priority C e v (flag x) i *
      pay (typ C (flag x) i.val) (av (old C i.val) s) (cold (old C i.val) s) (x i) := by
  have zz := thresholds (flag x) s (C i)
  rw [old_top C dag x i s hs] at zz
  unfold clear at zz
  simp only [old,typ,dif_pos i.isLt,Fin.eta,priority,localMass]
  by_cases h : C i = ∅
  · simp only [h,flag,if_true,decide_true,decide_eq_true_eq]
    exact seeds _ _ _ _ _ _
  by_cases p : ∀ a ∈ C i, flag x a = false
  · have m := zz.1.mpr p
    have a : top (C i) x ≤ 1 ↔ av (flat (C i)) s = 1 := by
      exact ⟨fun t => (zz.2.1.mp t).2,fun t => zz.2.1.mpr ⟨p,t⟩⟩
    have c : top (C i) x ≤ 0 ↔ av (flat (C i)) s = 1 ∧ cold (flat (C i)) s = 1 := by
      exact ⟨fun t => (zz.2.2.mp t).2,fun t => zz.2.2.mpr ⟨p,t⟩⟩
    simp only [h,if_pos p,if_false,if_true,decide_false]
    simp only [flag,decide_eq_true_eq]
    exact lowrate _ _ _ _ _ _ m (bits _ _).1 (bits _ _).2 a c
  · have g : top (C i) x ≤ 3 := Finset.sup_le fun j _ => Nat.le_of_lt_succ (x j).isLt
    have z : top (C i) x = 3 := by have := mt zz.1.mp p; omega
    simp only [h,if_neg p,z,if_false,decide_false,ite_self]
    simp only [flag,decide_eq_true_eq]
    exact high _ _ _ _ _

lemma charge (C : Children n) (dag : ∀ k, ∀ a ∈ C k, a < k)
    (e v : Fin n → ℝ) (x : Label n) (i : Fin n) :
    priority C e v (flag x) i • F i.val (typ C (flag x) i.val) (old C i.val)
      (atom x (i.val+1)) = localMass C e v x i • atom x i.val := by
  funext s
  simp only [Pi.smul_apply,smul_eq_mul,F,G,updateAtom]
  by_cases hh : agree x i.val s
  · rw [payment C dag e v x i s hh]
    simp only [atom,hh,if_true,mul_one]
    rfl
  · simp [atom,hh,blend]

end RankBridge
end

open Finset RankOrder RankLayerLaw
open scoped Classical
noncomputable section
namespace RankBridge

variable {n : ℕ}
def before (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k
lemma before_next (i : Fin n) :
    before n (i.val+1) = insert i (before n i.val) := by
  ext j
  simp only [before,mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
  omega

lemma law (C : Children n) (dag : ∀ k, ∀ a ∈ C k, a < k)
    (e v : Fin n → ℝ) (x : Label n) :
    RankLayerLaw.mass C e v x = prior C e v (flag x) * P C (flag x) n (atom x n) := by
  have a (k : ℕ) (hk : k≤n) :
      (∏ i ∈ before n k, localMass C e v x i) =
      (∏ i ∈ before n k, priority C e v (flag x) i) * P C (flag x) k (atom x k) := by
    induction k with
    | zero =>
      have z : before n 0 = ∅ := by simp [before]
      have o : atom x 0 = 1 := by funext s; simp [atom,agree]
      rw [z,o,prod_empty,prod_empty,one_mul,P,process]
      rfl
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      have step : before n (k+1) = insert i (before n k) := before_next i
      have ni : i ∉ before n k := by simp [before,i]
      have y := congrArg (P C (flag x) k) (charge C dag e v x i)
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at y
      rw [step,prod_insert ni,prod_insert ni,ih (Nat.le_of_lt hk)]
      rw [P,proc_step]
      change priority C e v (flag x) i * process _ _ k (F k _ _ (atom x (k+1))) =
        localMass C e v x i * process _ _ k (atom x k) at y
      rw [mul_comm (priority C e v (flag x) i),mul_assoc,y]
      ring
  have u : before n n = univ := by ext i; simp [before,i.isLt]
  have h := a n le_rfl
  rw [u] at h
  exact h

def delta (D : Mask n) (x : Label n) (s : State) : ℝ :=
  if out D s = x then 1 else 0

lemma delta_same (x : Label n) : delta (flag x) x = atom x n := by
  funext s
  have h : agree x n s ↔ out (flag x) s = x :=
    ⟨fun e => funext fun i => e i i.isLt,fun e i _ => congrFun e i⟩
  simp only [delta,atom,h]

lemma delta_zero (x : Label n) (D : Mask n) (ne : D ≠ flag x) : delta D x = 0 := by
  funext s
  have h : out D s ≠ x := fun e => ne ((flag_out D s).symm.trans (congrArg flag e))
  simp [delta,h]

lemma distribute (C : Children n) (dag : ∀ k, ∀ a ∈ C k, a < k)
    (e v : Fin n → ℝ) (f : Label n → ℝ) :
    ∑ x, f x * RankLayerLaw.mass C e v x =
    ∑ D, prior C e v D * P C D n (fun s => f (out D s)) := by
  have exp (D : Mask n) :
      (fun s => f (out D s)) = ∑ x, f x • delta D x := by
    funext s
    simp [Finset.sum_apply,Pi.smul_apply,delta]
  simp_rw [exp,map_sum,map_smul,smul_eq_mul,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun D x =>
    prior C e v D * (f x * P C D n (delta D x)))]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (flag x)]
  · rw [delta_same,law C dag]
    ring
  · intro D _ ne; simp [delta_zero x D ne]
  · simp

def prob (C : Children n) (e v : Fin n → ℝ) (S : Finset (Fin n)) (D : Mask n) :=
  if clear D S then prior C e v D else 0

lemma weighted (C : Children n) (dag : ∀ k, ∀ a ∈ C k, a < k)
    (e v : Fin n → ℝ) (S : Finset (Fin n)) (j : ℕ) (f : Obs)
    (id : ∀ D : Mask n, ∀ s, (if top S (out D s) ≤ j then (1:ℝ) else 0) =
      if clear D S then f s else 0) :
    RankLayerLaw.cdf C e v S j = ∑ D, prob C e v S D * P C D n f := by
  let g (x : Label n) : ℝ := if top S x ≤ j then 1 else 0
  have u : RankLayerLaw.cdf C e v S j = ∑ x, g x * RankLayerLaw.mass C e v x := by
    apply sum_congr rfl
    intro x _
    simp [g,top,ite_mul]
  rw [u,distribute C dag]
  apply sum_congr rfl
  intro D _
  have z : (fun s => g (out D s)) = if clear D S then f else 0 := by
    funext s
    unfold g
    rw [id]
    split <;> rfl
  rw [z,prob]
  split <;> simp

end RankBridge
end

open Finset RankOrder RankLayerLaw
open scoped Classical
noncomputable section
namespace RankBridge

lemma average {ι : Type} [Fintype ι] (a : ℝ) (ha : 0 ≤ a)
    (p g b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 < b i)
    (good : ∀ i, a ≤ g i * b i^2) :
    a * (∑ i, p i)^3 ≤ (∑ i, p i * g i) * (∑ i, p i * b i)^2 := by
  let K := ∑ i, p i
  let H := ∑ i, p i * b i
  have k0 : 0 ≤ K := sum_nonneg fun i _ => hp i
  rcases k0.eq_or_lt with hz|hk
  · have z : ∀ i, p i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ => hp j)).mp hz.symm i (mem_univ i)
    simp [z]
  have h : 0 < H := by
    have e : ∃ i, 0 < p i := by
      by_contra! ee
      exact hk.not_ge (sum_nonpos fun i _ => ee i)
    obtain ⟨i,t⟩ := e
    have hi := mem_univ i
    exact sum_pos' (fun j _ => mul_nonneg (hp j) (hb j).le)
      ⟨i,hi,mul_pos t (hb i)⟩
  have row (i : ι) :
      p i * (3*a*K^2*H) - (p i * b i) * (2*a*K^3) ≤ (p i * g i) * H^3 := by
    have f : 3*a*K^2*H - b i * (2*a*K^3) ≤ g i * H^3 := by
      apply le_of_mul_le_mul_right _ (pow_pos (hb i) 2)
      have p0 := mul_nonneg (mul_nonneg ha (sq_nonneg (H-K*b i)))
        (show 0 ≤ H+2*K*b i by have := hb i; positivity)
      linarith only [mul_le_mul_of_nonneg_right (good i) (pow_pos h 3).le,p0]
    linarith only [mul_le_mul_of_nonneg_left f (hp i)]
  have l := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_sub_distrib,←sum_mul,←sum_mul,←sum_mul] at l
  change K * (3*a*K^2*H) - H * (2*a*K^3) ≤ (∑ i, p i * g i) * H^3 at l
  change a*K^3 ≤ (∑ i, p i * g i) * H^2
  apply le_of_mul_le_mul_right _ h
  linarith only [l]

lemma full {n : ℕ} (C : Children n) (e v : Fin n → ℝ)
    (dag : ∀ k, ∀ a ∈ C k, a < k) (deg : ∀ k, (C k).card ≤ 4)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (S : Finset (Fin n)) :
    0.34^S.card * RankLayerLaw.cdf C e v S 2 ^ 3 ≤ RankLayerLaw.cdf C e v S 0 * RankLayerLaw.cdf C e v S 1 ^ 2 := by
  have w (D : Mask n) := prun C D dag deg
  let f := prob C e v S
  have a0 : RankLayerLaw.cdf C e v S 0 = ∑ D, f D * L (P C D) n (flat S) := by
    apply weighted C dag e v S 0 (av (flat S) * cold (flat S))
    intro D s
    simp only [(thresholds D s S).2.2,Pi.mul_apply]
    rcases bits (flat S) s with ⟨i|i,j|j⟩ <;> norm_num [i,j]
  have a1 : RankLayerLaw.cdf C e v S 1 = ∑ D, f D * B (P C D) n (flat S) := by
    apply weighted C dag e v S 1 (av (flat S))
    intro D s
    simp only [(thresholds D s S).2.1]
    rcases (bits (flat S) s).1 with i|i <;> norm_num [i]
  have a2 : RankLayerLaw.cdf C e v S 2 = ∑ D, f D := by
    have z := weighted C dag e v S 2 1 (by
      intro D s
      simp only [(thresholds D s S).1,Pi.one_apply])
    rw [z]
    exact sum_congr rfl (fun D _ => by rw [(w D).unit _ le_rfl,mul_one])
  rw [a0,a1,a2]
  apply average _ (by positivity) f
    (fun D => L (P C D) n (flat S)) (fun D => B (P C D) n (flat S))
  · intro D
    unfold f prob
    split
    · exact prpos C e v D he hv
    · exact le_rfl
  · exact fun D => positive (w D) le_rfl _ (flats S).1
  · intro D
    rw [← (flats S).2]
    exact result (w D) _ (flats S).1

end RankBridge
end

theorem condorcet_rank_layer_square (n : ℕ) (C : Fin n → Finset (Fin n))
    (e q : Fin n → ℝ) (dag : ∀ k, ∀ i ∈ C k, i < k)
    (deg : ∀ k, (C k).card ≤ 4)
    (he : ∀ k, 0 ≤ e k ∧ e k ≤ 1) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1)
    (S : Finset (Fin n)) :
    0.34^S.card * RankLayerLaw.cdf C e q S 2 ^ 3 ≤
      RankLayerLaw.cdf C e q S 0 * RankLayerLaw.cdf C e q S 1 ^ 2 := by
  exact RankBridge.full C e q dag deg he hq S
