import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_spine_extreme_pairs

Topic: combinatorics   Node: 1f1ccf4de160

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

For two families A,B of triples (L_i,P_i,J_i) in a commutative monoid with zero and cancellation by nonzero factors, define term(i,j)=L_i J_j times the product of P_k strictly between i,j. Suppose 0<u≤w<p, and the factors agree outside [u,w] up to p. Assume the products of all P_i at 0<i<p agree and are nonzero, L_0 and J_p are nonzero, and the L_u/P_u and J_w/P_w comparisons are unequal after cross multiplication. If integer depths begin at zero and have adjacent differences at least g>0 up to p, put H=max(d_w,d_p−d_u). The two pairs (0,w) and (u,p) have unequal terms and d_p≤2H. Every pair i<j≤p with unequal terms satisfies u≤j, i≤w and (j≤w or u≤i). Every such pair other than the two specified has d_j−d_i+g≤H.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiSpace
open Filter

def stable (u : ℕ → ℤ) : Prop :=
  (∃ z : ℤ, ∀ᶠ n in atTop, u n = z) ∨ Tendsto u atTop atTop ∨ Tendsto u atTop atBot

/-- Keeping both parts of a signed coordinate nondecreasing prevents a
change of sign after its first nonzero term. -/
lemma of_parts {u : ℕ → ℤ}
    (pos : Monotone fun n => (u n).toNat)
    (neg : Monotone fun n => (-u n).toNat) : stable u := by
  by_cases h : ∀ n, 0 ≤ u n
  · have mono : Monotone u := by
      intro a b e
      have hp := pos e
      dsimp only at hp
      have h1 := h a
      have h2 := h b
      omega
    rcases tendsto_atTop_of_monotone mono with div | ⟨z,hz⟩
    · exact .inr (.inl div)
    · rw [nhds_discrete,tendsto_pure] at hz
      exact .inl ⟨z,hz⟩
  push Not at h
  obtain ⟨k,hk⟩ := h
  have nonpos (n : ℕ) : u n ≤ 0 := by
    rcases le_total n k with e|e
    · have hp := pos e
      dsimp only at hp
      omega
    · have hp := neg e
      dsimp only at hp
      omega
  have anti : Antitone u := by
    intro a b e
    have hp := neg e
    dsimp only at hp
    have := nonpos b
    omega
  rcases tendsto_atTop_of_antitone anti with div | ⟨z,hz⟩
  · exact .inr (.inr div)
  · rw [nhds_discrete,tendsto_pure] at hz
    exact .inl ⟨z,hz⟩

lemma extract {ι : Type*} [Finite ι] (p : ℕ → ι → ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, stable (fun n => p (φ n) i) := by
  let v : ℕ → ι → ℕ × ℕ := fun n i => ((p n i).toNat,(-p n i).toNat)
  have w : WellQuasiOrdered (α := ι → ℕ × ℕ) (· ≤ ·) := wellQuasiOrdered_le
  obtain ⟨φ,hφ⟩ := w.exists_monotone_subseq v
  refine ⟨φ,φ.strictMono,fun i => of_parts ?_ ?_⟩
  · intro a b e
    exact (hφ a b e i).1
  · intro a b e
    exact (hφ a b e i).2

def boundedGap {ι : Type*} (p : ℕ → ι → ℤ) (i j : ι) : Prop :=
  ∃ b : ℤ, ∀ᶠ n in atTop, |p n i - p n j| ≤ b

lemma boundedGap_equivalence {ι : Type*} (p : ℕ → ι → ℤ) :
    Equivalence (boundedGap p) := by
  constructor
  · intro i
    exact ⟨0,Eventually.of_forall fun n => by simp⟩
  · rintro i j ⟨b,h⟩
    exact ⟨b,h.mono fun n hn => by rw [abs_sub_comm]; exact hn⟩
  · rintro i j k ⟨b,h⟩ ⟨c,g⟩
    refine ⟨b+c,?_⟩
    filter_upwards [h,g] with n hn gn
    exact (abs_sub_le _ (p n j) _).trans (add_le_add hn gn)

lemma boundedGap_iff {ι : Type*} {p : ℕ → ι → ℤ} {i j : ι}
    (h : stable (fun n => p n i - p n j)) :
    boundedGap p i j ↔ ∃ z : ℤ, ∀ᶠ n in atTop, p n i - p n j = z := by
  constructor
  · rintro ⟨b,hb⟩
    rcases h with fixed|up|down
    · exact fixed
    · obtain ⟨n,l,r⟩ := (hb.and (tendsto_atTop.1 up (b+1))).exists
      have := (abs_le.mp l).2
      omega
    · obtain ⟨n,l,r⟩ := (hb.and (tendsto_atBot.1 down (-b-1))).exists
      have := (abs_le.mp l).1
      omega
  · rintro ⟨z,hz⟩
    exact ⟨|z|,hz.mono fun n hn => by rw [hn]⟩

end BonsaiSpace

open BonsaiSpace in
theorem bonsai_spine_position_subsequence {ι : Type*} [Finite ι] (p : ℕ → ι → ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i j, stable (fun n => p (φ n) i - p (φ n) j)) ∧
      (∀ i j k l, stable (fun n =>
        (p (φ n) i - p (φ n) j) - (p (φ n) k - p (φ n) l))) := by
  let d : ℕ → ι × ι → ℤ := fun n a => p n a.1 - p n a.2
  let v : ℕ → ((ι × ι) ⊕ ((ι × ι) × (ι × ι))) → ℤ :=
    fun n => Sum.elim (d n) (fun a => d n a.1 - d n a.2)
  obtain ⟨φ,hφ,h⟩ := BonsaiSpace.extract v
  exact ⟨φ,hφ,fun i j => h (.inl (i,j)),fun i j k l => h (.inr ((i,j),(k,l)))⟩

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiEnds
open Finset
set_option maxHeartbeats 600000

/-- Group factors before the shifts by the path positions. -/
structure Factors (R : Type*) where
  L : ℕ → R
  P : ℕ → R
  J : ℕ → R

variable {R : Type*} [CommMonoidWithZero R] {A B : Factors R} {u w p : ℕ}

def term (A : Factors R) (i j : ℕ) : R :=
  A.L i * (∏ k ∈ Ioo i j, A.P k) * A.J j

/-- The two products agree. Outside the first and last unequal groups
all three factors agree separately. The discrepancies at u and w are
written without dividing by the middle factors. -/
structure Frame (A B : Factors R) (u w p : ℕ) : Prop where
  first : 0 < u
  order : u ≤ w
  last : w < p
  outside : ∀ k ≤ p, k < u ∨ w < k →
    A.L k = B.L k ∧ A.P k = B.P k ∧ A.J k = B.J k
  total : (∏ k ∈ Ioo 0 p, A.P k) = ∏ k ∈ Ioo 0 p, B.P k
  nz : (∏ k ∈ Ioo 0 p, A.P k) ≠ 0
  start : A.L 0 ≠ 0
  stop : A.J p ≠ 0
  atFirst : A.L u * B.P u ≠ B.L u * A.P u
  atLast : A.J w * B.P w ≠ B.J w * A.P w

variable [IsCancelMulZero R]

/-- All factors removed from the common product are equal and nonzero. -/
lemma Frame.middle (h : Frame A B u w p) (S : Finset ℕ)
    (small : S ⊆ Ioo 0 p) (large : Icc u w ⊆ S) :
    (∏ k ∈ S, A.P k) = (∏ k ∈ S, B.P k) ∧ (∏ k ∈ S, A.P k) ≠ 0 := by
  have rest : (∏ k ∈ Ioo 0 p \ S, A.P k) = ∏ k ∈ Ioo 0 p \ S, B.P k := by
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
    have out : k ∉ Icc u w := fun hs => hn (large hs)
    rw [mem_Icc] at out
    exact (h.outside k (mem_Ioo.mp hk).2.le (by omega)).2.1
  have eq := h.total
  have nz := h.nz
  rw [← prod_sdiff small, ← prod_sdiff small (f := B.P), ← rest] at eq
  rw [← prod_sdiff small] at nz
  exact ⟨mul_left_cancel₀ (left_ne_zero_of_mul nz) eq, right_ne_zero_of_mul nz⟩

lemma compareFactor {a b x y s t : R} (eq : s * a = t * b)
    (nz : s * a ≠ 0) (diff : x * t ≠ y * s) : a * x ≠ b * y := by
  intro e
  apply diff
  apply mul_left_cancel₀ (right_ne_zero_of_mul nz)
  calc
    a * (x * t) = a * x * t := (mul_assoc _ _ _).symm
    _ = b * y * t := by rw [e]
    _ = t * b * y := by ac_rfl
    _ = s * a * y := by rw [eq]
    _ = a * (y * s) := by ac_rfl

lemma Frame.edges (h : Frame A B u w p) :
    term A 0 w ≠ term B 0 w ∧ term A u p ≠ term B u p := by
  have hu := h.first
  have huw := h.order
  have hw := h.last
  constructor
  · obtain ⟨eq,nz⟩ := h.middle (insert w (Ioo 0 w))
      (by intro k; simp only [mem_insert,mem_Ioo]; omega)
      (by intro k; simp only [mem_insert,mem_Ioo,mem_Icc]; omega)
    have no : w ∉ Ioo 0 w := by simp
    rw [prod_insert no,prod_insert no] at eq
    rw [prod_insert no] at nz
    intro same
    unfold term at same
    rw [← (h.outside 0 (Nat.zero_le _) (Or.inl hu)).1,mul_assoc,mul_assoc] at same
    exact compareFactor eq nz h.atLast (mul_left_cancel₀ h.start same)
  · obtain ⟨eq,nz⟩ := h.middle (insert u (Ioo u p))
      (by intro k; simp only [mem_insert,mem_Ioo]; omega)
      (by intro k; simp only [mem_insert,mem_Ioo,mem_Icc]; omega)
    have no : u ∉ Ioo u p := by simp
    rw [prod_insert no,prod_insert no] at eq
    rw [prod_insert no] at nz
    intro same
    unfold term at same
    rw [← (h.outside p le_rfl (Or.inr hw)).2.2] at same
    have f := mul_right_cancel₀ h.stop same
    rw [mul_comm (A.L u),mul_comm (B.L u)] at f
    exact compareFactor eq nz h.atFirst f

/-- An interval strictly spanning all discrepancies cancels just as
an interval missing them does, by cancellation of the exterior product. -/
lemma Frame.support (h : Frame A B u w p) {i j : ℕ} (ij : i < j) (jp : j ≤ p)
    (ne : term A i j ≠ term B i j) : u ≤ j ∧ i ≤ w ∧ (j ≤ w ∨ u ≤ i) := by
  by_contra bad
  have l := (h.outside i (by omega) (by omega)).1
  have r := (h.outside j jp (by omega)).2.2
  have m : (∏ k ∈ Ioo i j, A.P k) = ∏ k ∈ Ioo i j, B.P k := by
    by_cases cover : i < u ∧ w < j
    · exact (h.middle (Ioo i j)
        (by intro k; simp only [mem_Ioo]; omega)
        (by intro k; simp only [mem_Ioo,mem_Icc]; omega)).1
    refine prod_congr rfl fun k hk => ?_
    rw [mem_Ioo] at hk
    exact (h.outside k (by omega) (by omega)).2.1
  exact ne (by unfold term; rw [l,m,r])

lemma spread {d : ℕ → ℤ} {g : ℤ} (hg : 0 < g)
    (step : ∀ i < p, d i + g ≤ d (i+1)) {i j : ℕ} (ij : i < j) (jp : j ≤ p) :
    d i + g ≤ d j := by
  change i + 1 ≤ j at ij
  induction j, ij using Nat.le_induction with
  | base => exact step i jp
  | succ k _ ih =>
    have prev := ih (by omega)
    have nextGap := step k jp
    omega

def longest (d : ℕ → ℤ) (u w p : ℕ) : ℤ := max (d w) (d p - d u)

lemma Frame.separate (h : Frame A B u w p) {d : ℕ → ℤ} {g : ℤ}
    (d0 : d 0 = 0) (hg : 0 < g) (step : ∀ i < p, d i + g ≤ d (i+1)) :
    d p ≤ 2 * longest d u w p ∧
    ∀ i j, i < j → j ≤ p → term A i j ≠ term B i j →
      (i = 0 ∧ j = w) ∨ (i = u ∧ j = p) ∨
        d j - d i + g ≤ longest d u w p := by
  have weak (i j : ℕ) (ij : i ≤ j) (jp : j ≤ p) : d i ≤ d j := by
    rcases ij.eq_or_lt with e|lt
    · rw [e]
    have := spread hg step lt jp
    omega
  have wl := h.last.le
  have a : d w ≤ longest d u w p := le_max_left _ _
  have b : d p - d u ≤ longest d u w p := le_max_right _ _
  constructor
  · have := weak u w h.order wl
    omega
  intro i j ij jp ne
  by_cases left : i = 0 ∧ j = w
  · exact Or.inl left
  by_cases right : i = u ∧ j = p
  · exact Or.inr (Or.inl right)
  right
  right
  rcases (h.support ij jp ne).2.2 with jw|ui
  · have hi := weak 0 i (Nat.zero_le _) (by omega)
    have hj := weak j w jw wl
    by_cases hi' : 0 < i
    · have := spread hg step hi' (by omega)
      omega
    have := spread hg step (show j < w by omega) wl
    omega
  · have hi := weak u i ui (by omega)
    have hj := weak j p jp le_rfl
    by_cases hui : u < i
    · have := spread hg step hui (by omega)
      omega
    have := spread hg step (show j < p by omega) le_rfl
    omega

open Filter in
/-- In a fixed-width band below the maximum, two distinct surviving pairs
eventually force the end displacements to differ by at most that width. -/
lemma Frame.eventual (h : Frame A B u w p) (D : ℕ → ℕ → ℤ)
    (d0 : ∀ n, D n 0 = 0)
    (grows : ∀ k < p, Tendsto (fun n => D n (k+1) - D n k) atTop atTop)
    (m : ℕ) :
    ∀ᶠ n in atTop, ∀ i j r s, i < j → j ≤ p → r < s → s ≤ p →
      term A i j ≠ term B i j → term A r s ≠ term B r s →
      (i ≠ r ∨ j ≠ s) →
      longest (D n) u w p ≤ D n j - D n i + m →
      longest (D n) u w p ≤ D n s - D n r + m →
      |D n w - (D n p - D n u)| ≤ (m : ℤ) := by
  have all : ∀ᶠ n in atTop, ∀ k ∈ range p, (m : ℤ) + 1 ≤ D n (k+1) - D n k :=
    (eventually_all_finset (range p)).2 fun k hk =>
      (grows k (mem_range.mp hk)).eventually (eventually_ge_atTop _)
  filter_upwards [all] with n hn
  intro i j r s ij jp rs sp ne₁ ne₂ diff hi hr
  have step (k : ℕ) (hk : k < p) : D n k + ((m : ℤ) + 1) ≤ D n (k+1) := by
    have := hn k (mem_range.mpr hk)
    omega
  have apart := (h.separate (d0 n) (by omega : 0 < (m : ℤ) + 1) step).2
  have a : D n w ≤ longest (D n) u w p := le_max_left _ _
  have b : D n p - D n u ≤ longest (D n) u w p := le_max_right _ _
  have zero := d0 n
  rw [abs_le]
  rcases apart i j ij jp ne₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|short
  · rcases apart r s rs sp ne₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|short <;> omega
  · rcases apart r s rs sp ne₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|short <;> omega
  · omega

end BonsaiEnds

open BonsaiEnds in
theorem bonsai_spine_extreme_pairs {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {A B : Factors R} {u w p : ℕ} (h : Frame A B u w p)
    (d : ℕ → ℤ) (d0 : d 0 = 0) (g : ℤ) (hg : 0 < g)
    (step : ∀ i < p, d i + g ≤ d (i+1)) :
    term A 0 w ≠ term B 0 w ∧ term A u p ≠ term B u p ∧
    d p ≤ 2 * longest d u w p ∧
    ∀ i j, i < j → j ≤ p → term A i j ≠ term B i j →
      u ≤ j ∧ i ≤ w ∧ (j ≤ w ∨ u ≤ i) ∧
      ((i = 0 ∧ j = w) ∨ (i = u ∧ j = p) ∨
        d j - d i + g ≤ longest d u w p) := by
  obtain ⟨half,apart⟩ := h.separate d0 hg step
  refine ⟨h.edges.1,h.edges.2,half,?_⟩
  intro i j ij jp ne
  obtain ⟨a,b,c⟩ := h.support ij jp ne
  exact ⟨a,b,c,apart i j ij jp ne⟩
