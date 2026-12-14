import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# op3440_interval_circumference

Topic: graphs   Node: 42ab7ece9445

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend the exterior fan argument of op3440_external_path_circumference by charging both ends of a position interval. Compare arXiv:2611.07145, Lemma 7.

Let C be a longest cycle of a finite simple graph. Let k≥2 and n≥0 be integers, and X a set of at least k vertices of C. Give each x in X a nonempty integer interval [f(x),g(x)] with nonnegative endpoints. At least k−1 intervals start at zero and at least one ends at n. Each integer between 0 and n belongs to at least k−3 intervals. In addition, either every such integer belongs to at least k−2 intervals or at least k−1 intervals end at n. For each ordered pair x,y of distinct members of X there is a simple path between them internally disjoint from C of length at least 2+max(0,g(x)−f(y)). Then the length of C strictly exceeds (k−1)(n+2).
-/

namespace OP3440.Fans.Strong.Paired.Sweep
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {k n m i : ℕ} {X Y : Finset V} {f g : V → ℕ} {j : V → V}

def visits (f g : V → ℕ) (x : V) (i : ℕ) : ℕ := if f x ≤ i ∧ i ≤ g x then 1 else 0
def late (n : ℕ) (f g : V → ℕ) (j : V → V) (x : V) (i : ℕ) : ℕ :=
  if f x + g x ≤ n+i ∧ n+i < f (j x) + g (j x) then 1 else 0

def rises (f g : V → ℕ) (j : V → V) (x : V) (i : ℕ) : ℕ :=
  if f x + g x < i ∧ i ≤ f (j x) + g (j x) then 1 else 0

lemma expense (hf : f x ≤ g x)
    (h1 : g x+2 ≤ m+f (j x)) (h2 : g (j x)+2 ≤ m+f x) (n : ℕ) :
    (∑ i ∈ range (n+1), (visits f g x i + rises f g j x i + late n f g j x i))+1+f x ≤ m + f (j x) := by
  unfold visits rises late
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  have h3 : (range (n+1)).filter (fun i => f x ≤ i ∧ i ≤ g x) ⊆ Icc (f x) (g x) :=
    fun _ h => mem_Icc.mpr (mem_filter.mp h).2
  let u := f x+g x
  let v := f (j x)+g (j x)
  have h4 : (range (n+1)).filter (fun i => u < i ∧ i ≤ v) ⊆ Ioc u (min n v) := by
    intro i hi
    obtain ⟨hi,hu,hv⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨hu,le_min (Nat.le_of_lt_succ (mem_range.mp hi)) hv⟩
  have h5 : (range (n+1)).filter (fun i => u ≤ n+i ∧ n+i < v) ⊆ Ico (u-n) (v-n) := by
    intro i hi
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h6 := card_le_card h3
  have h7 := card_le_card h4
  have h8 := card_le_card h5
  rw [Nat.card_Icc] at h6
  rw [Nat.card_Ioc] at h7
  rw [Nat.card_Ico] at h8
  unfold u v at h7 h8
  omega

lemma cross (hX : ∀ x ∈ X, x ∈ R.support)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (hlo : f x+g x < m) (hx : x ∈ X) (hhi : m ≤ f y+g y) (hy : y ∈ X) :
    1 ≤ (X.filter (fun z => f z+g z < m ∧ m ≤ f (j z)+g (j z))).card := by
  let F := X.filter fun v => f v+g v < m
  have hF : F ⊆ X := filter_subset _ _
  have hFX : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hlo⟩⟩
  have hyF : y ∉ F := fun h' => hhi.not_gt (mem_filter.mp h').2
  have h2 := switch_count hX (fun _ => x) j hF hj
    (fun _ _ => ⟨y,hy,.inl hyF⟩)
  have h3 : switches X F (fun _ => x) j ⊆
      X.filter (fun z => f z+g z < m ∧ m ≤ f (j z)+g (j z)) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hzX,hz0⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hzX,hz0,le_of_not_gt ?_⟩
    intro hlt
    exact (hz'.resolve_right (fun h => h rfl)) (mem_filter.mpr ⟨(hj _ hzX).1,hlt⟩)
  exact (card_pos.mpr (hFX.image (fun _ => x))).trans_le (h2.trans (card_le_card h3))

lemma level (hX : ∀ x ∈ X, x ∈ R.support)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (hi : i ≤ n) (h0 : k-1 ≤ (X.filter (fun x => f x = 0)).card)
    (hn : ∃ y ∈ X, g y = n) (hc : k-3 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card)
    (he : k-2 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card ∨
      k-1 ≤ (X.filter (fun x => g x = n)).card) :
    k-1 ≤ ∑ x ∈ X, (visits f g x i + rises f g j x i + late n f g j x i) := by
  unfold visits rises late
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  let A := X.filter fun x => f x = 0
  let B := X.filter fun x => f x ≤ i ∧ i ≤ g x
  by_cases h : k-1 ≤ B.card
  · exact (h.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have h1 : ¬A ⊆ B := fun hs => h (h0.trans (card_le_card hs))
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr h1
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hxx,hxf⟩ := mem_filter.mp hx
  have hxg : g x < i := by
    by_contra! h'
    exact hx' (mem_filter.mpr ⟨hxx,by omega,h'⟩)
  obtain ⟨y,hy,hgy⟩ := hn
  have h2 := cross (f := f) (g := g) (m := i) hX hj (by omega) hxx (by omega) hy
  rcases he with he|he
  · omega
  let D := X.filter fun x => g x = n
  have h3 : ¬D ⊆ B := fun hs => h (he.trans (card_le_card hs))
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr h3
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  obtain ⟨hzX,hzg⟩ := mem_filter.mp hz
  have hzf : i < f z := by
    by_contra! h'
    exact hz' (mem_filter.mpr ⟨hzX,h',by omega⟩)
  have h4 := cross (f := f) (g := g) (m := n+i+1) hX hj (by omega) hxx (by omega) hzX
  simp only [Nat.lt_succ_iff,Nat.succ_le_iff] at h4
  omega

lemma budget (hX : ∀ x ∈ X, x ∈ R.support)
    (hlo : ∀ x ∈ X, f x ≤ g x) (h0 : k-1 ≤ (X.filter (fun x => f x = 0)).card)
    (hn : ∃ y ∈ X, g y = n)
    (hc : ∀ i ≤ n, k-3 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card)
    (heither : (∀ i ≤ n, k-2 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card) ∨
      k-1 ≤ (X.filter (fun x => g x = n)).card)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (hi : Set.InjOn j ↑X) (l : V → ℕ)
    (hs : ∀ x ∈ X, g x+2 ≤ l x+f (j x) ∧ g (j x)+2 ≤ l x+f x) :
    (n+1)*(k-1)+X.card ≤ ∑ x ∈ X, l x := by
  have him : X.image j = X := eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ h => (hj _ h).1))
    (card_image_of_injOn hi).ge
  have h1 := sum_le_sum (s := range (n+1)) (fun i h =>
    level hX hj (Nat.le_of_lt_succ (mem_range.mp h)) h0 hn (hc i (Nat.le_of_lt_succ (mem_range.mp h)))
      (heither.imp_left (fun ho => ho i (Nat.le_of_lt_succ (mem_range.mp h)))))
  rw [sum_const,card_range,smul_eq_mul,sum_comm] at h1
  have h2 := sum_le_sum (s := X) (fun x h =>
    expense (j := j) (hlo x h) (hs x h).1 (hs x h).2 n)
  have h3 : ∑ x ∈ X, f (j x) = ∑ x ∈ X, f x := by rw [← sum_image hi,him]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,h3] at h2
  omega

lemma measure (hX : ∀ x ∈ X, x ∈ R.support) (hk : 2 ≤ k) (hm : k ≤ X.card)
    (hlo : ∀ x ∈ X, f x ≤ g x) (h0 : k-1 ≤ (X.filter (fun x => f x = 0)).card)
    (hn : ∃ y ∈ X, g y = n)
    (hc : ∀ i ≤ n, k-3 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card)
    (heither : (∀ i ≤ n, k-2 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card) ∨
      k-1 ≤ (X.filter (fun x => g x = n)).card)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → g x+2 ≤ span R x y+f y ∧ g y+2 ≤ span R x y+f x) :
    (k-1)*(n+2) < R.length+1 := by
  obtain ⟨j,hj,he,hi⟩ := next_map hX (hk.trans hm)
  have h2 := budget hX hlo h0 hn hc heither hj hi (fun x => span R x (j x))
    (fun x h => hs x h _ (hj _ h).1 (he _ h))
  have h4 := span_count hX (fun x => span R x (j x)) (fun _ h => (hj _ h).2)
  rw [show (k-1)*(n+2) = (n+1)*(k-1)+(k-1) by ring]
  omega

end OP3440.Fans.Strong.Paired.Sweep

open Finset in
theorem op3440_interval_circumference {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (k n : ℕ) (hk : 2 ≤ k) (X : Finset V) (hX : ∀ x ∈ X, x ∈ C.support) (hm : k ≤ X.card)
    (f g : V → ℕ) (hlo : ∀ x ∈ X, f x ≤ g x)
    (h0 : k-1 ≤ (X.filter (fun x => f x = 0)).card)
    (hn : ∃ y ∈ X, g y = n)
    (hc : ∀ i ≤ n, k-3 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card)
    (heither : (∀ i ≤ n, k-2 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card) ∨
      k-1 ≤ (X.filter (fun x => g x = n)).card)
    (hj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (g x-f y)+2 ≤ p.length ∧
        ∀ z ∈ p.support, z ∈ C.support → z = x ∨ z = y) :
    (k-1)*(n+2) < C.length := by
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hX' : ∀ x ∈ X, x ∈ C.dropLast.support := by simpa only [OP3440.mem_dl hC] using hX
  have h2 := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he hC.three_le_length hCmax
  have hr : OP3440.Long C.dropLast := ⟨hC.isPath_dropLast,h2⟩
  have hJ (x) (hx : x ∈ X) (y) (hy : y ∈ X) (hn : x ≠ y) :
      OP3440.Fans.Jump C.dropLast x y (g x-f y) := by
    simpa only [OP3440.Fans.Jump,OP3440.mem_dl hC] using hj x hx y hy hn
  rw [← he]
  apply OP3440.Fans.Strong.Paired.Sweep.measure hX' hk hm hlo h0 hn hc heither
  intro x hx y hy hne
  have h3 := OP3440.Fans.Strong.span_jump hr
    (fun x Q h => (hCmax x Q h).trans_eq he.symm) (hX' _ hx) (hX' _ hy) hne (hJ _ hx _ hy hne)
  have h4 := OP3440.Fans.Strong.span_jump hr
    (fun x Q h => (hCmax x Q h).trans_eq he.symm) (hX' _ hx) (hX' _ hy) hne (hJ _ hy _ hx hne.symm).rev
  omega
