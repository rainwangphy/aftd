import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetEchoLayerProduct
import AFTD.Kb.GameTheoryEconomics.CondorcetEchoBound

/-!
# condorcet_echo_layer_crossing

Topic: social_choice   Node: 30fed1c53c76

Provenance: helper lemma. OP-4157, IN-2837. Conditional avoidance across adjacent ranks. Extends the rising conditional mean method of condorcet_rank_avoidance_order to masked rank kernels. See state/campaigns/condorcet_four_tools/square.md.

Let a finite acyclic system of nonnegative rank kernels have allowed sets D at all vertices. In every row compatible with the allowed child ranks, require constant allowed total weight Z(v). For a positive threshold j, suppose the allowed mass through j is Z(v) times u(v) plus an extra Z(v) times d(v) if all child ranks are at most j. Suppose allowed mass at j is Z(v) times b(v), c(v), or zero as the child maximum is below, equal to, or above j. Assume all five parameters nonnegative and b ≤ c ≤ u+d ≤ 1 pointwise. Let W(A,E) be the allowed joint mass with A strictly below j and E at most j. Whenever S ⊆ B, adjoining the test that T is at most j to the condition that B is at most j can only decrease the conditional probability that S is strictly below j, in cross-multiplied form.
-/

set_option maxHeartbeats 3000000
open Finset
noncomputable section
namespace EchoCross
open scoped Classical

variable {V : Type} [DecidableEq V] {n : ℕ}
def code (j y : ℕ) : ℕ := if y < j then 1 else if y = j then 2 else 0
def lab (j : ℕ) (s : V → Fin (n+1)) : V → ℕ := fun i => code j (s i).val
def clear (C : Finset V) (x : V → ℕ) : Prop := ∀ i ∈ C, 1 ≤ x i
def warm (C : Finset V) (x : V → ℕ) : Prop := ∃ i ∈ C, 2 ≤ x i
def ind (C : Finset V) (x : V → ℕ) : ℝ := if clear C x then 1 else 0
def prob (C : Finset V) (u d : ℝ) (x : V → ℕ) : ℝ := u + d * ind C x
def mid (C : Finset V) (b c : ℝ) (x : V → ℕ) : ℝ :=
  if clear C x then if warm C x then c else b else 0
def avg (v : V) (g : (V → ℕ) → ℝ) (x : V → ℕ) (q m : ℝ) : ℝ :=
  (1-q)*g (Function.update x v 0) + (q-m)*g (Function.update x v 1) + m*g (Function.update x v 2)
def free (v : V) (C : Finset V) (u d b c : ℝ) (g : (V → ℕ) → ℝ) (x : V → ℕ) :=
  avg v g x (prob C u d x) (mid C b c x)
def pin (v : V) (C : Finset V) (u d b c : ℝ) (g : (V → ℕ) → ℝ) (x : V → ℕ) :=
  avg v g x 1 (mid C b c x / (u+d))

lemma cls {C : Finset V} {x y : V → ℕ} (h : x ≤ y) (hx : clear C x) :
    clear C y := fun i hi => (hx i hi).trans (h i)
lemma wrm {C : Finset V} {x y : V → ℕ} (h : x ≤ y) (hx : warm C x) :
    warm C y := by
  obtain ⟨i,hi,hi'⟩ := hx
  exact ⟨i,hi,hi'.trans (h i)⟩
lemma inc (C : Finset V) : Monotone (ind C) := by
  intro x y h
  unfold ind
  split_ifs with hx hy hy
  · exact le_rfl
  · exact (hy (cls h hx)).elim
  · norm_num
  · exact le_rfl

variable {b c u d : ℝ} {g : (V → ℕ) → ℝ} {x y : V → ℕ}
lemma midinc (C : Finset V) (hb : 0 ≤ b) (hbc : b ≤ c) :
    Monotone (mid C b c) := by
  intro x y h
  unfold mid
  by_cases hx : clear C x
  · rw [if_pos hx, if_pos (cls h hx)]
    by_cases hw : warm C x
    · rw [if_pos hw, if_pos (wrm h hw)]
    · rw [if_neg hw]
      split <;> first | exact le_rfl | exact hbc
  · rw [if_neg hx]
    split_ifs <;> linarith

lemma mrange (C : Finset V) (x : V → ℕ)
    (hu : 0 ≤ u ∧ 0 ≤ d ∧ u + d ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ c ∧ c ≤ u + d) :
    0 ≤ mid C b c x ∧ mid C b c x ≤ prob C u d x ∧ prob C u d x ≤ 1 := by
  unfold mid prob ind
  split_ifs <;> constructor <;> try constructor
  all_goals linarith

lemma ainc (v : V) (hg : Monotone g) (hxy : x ≤ y) {q m r z : ℝ}
    (hm : 0 ≤ m) (hmq : m ≤ q) (hq : q ≤ 1)
    (hqr : q ≤ r) (hmz : m ≤ z) :
    avg v g x q m ≤ avg v g y r z := by
  have same (i : ℕ) : g (Function.update x v i) ≤ g (Function.update y v i) := by
    apply hg
    intro k
    by_cases h : k = v
    · simp [h]
    · simp [Function.update_of_ne h, hxy k]
  have later (i : ℕ) : g (Function.update y v i) ≤ g (Function.update y v (i+1)) := by
    apply hg
    intro k
    by_cases h : k = v <;> simp [h, Function.update_of_ne]
  apply le_trans (b := avg v g y q m)
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (same 0) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (same 1) (sub_nonneg.mpr hmq)))
      (mul_le_mul_of_nonneg_left (same 2) hm)
  · unfold avg
    linarith only [mul_nonneg (sub_nonneg.mpr hqr) (sub_nonneg.mpr (later 0)),
      mul_nonneg (sub_nonneg.mpr hmz) (sub_nonneg.mpr (later 1))]

lemma lifted (v : V) (C : Finset V)
    (hu : 0 ≤ u ∧ 0 ≤ d ∧ u + d ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ c ∧ c ≤ u + d) (hg : Monotone g) :
    Monotone (free v C u d b c g) ∧ Monotone (pin v C u d b c g) ∧
      free v C u d b c g ≤ pin v C u d b c g := by
  have hud := add_nonneg hu.1 hu.2.1
  have mm := midinc C hb.1 hb.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨h0,h1,h2⟩ := mrange C x hu hb
    exact ainc v hg h h0 h1 h2 (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (inc C h) hu.2.1)) (mm h)
  · intro x y h
    obtain ⟨h0,h1,h2⟩ := mrange C x hu hb
    have hm : mid C b c x ≤ u+d := by unfold mid; split_ifs <;> linarith
    exact ainc v hg h (div_nonneg h0 hud) (div_le_one_of_le₀ hm hud)
      le_rfl le_rfl (div_le_div_of_nonneg_right (mm h) hud)
  · intro x
    obtain ⟨h0,h1,h2⟩ := mrange C x hu hb
    apply ainc v hg le_rfl h0 h1 h2 h2
    by_cases he : u+d = 0
    · have hm : mid C b c x = 0 := by unfold mid; split_ifs <;> linarith
      simp [hm]
    exact (le_div_iff₀ (lt_of_le_of_ne hud (Ne.symm he))).mpr
      (mul_le_of_le_one_right h0 hu.2.2)

lemma clab (j : ℕ) (s : V → Fin (n+1)) (C : Finset V) :
    clear C (lab j s) ↔ EchoRank.top C s ≤ j := by
  simp only [clear, lab, EchoRank.top, Finset.sup_le_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  unfold code
  split_ifs <;> omega

lemma middle (j : ℕ) (hj : 0 < j) (s : V → Fin (n+1)) (C : Finset V) :
    mid C b c (lab j s) =
      if EchoRank.top C s < j then b else if EchoRank.top C s = j then c else 0 := by
  have hz : (⊥ : ℕ) < j := hj
  have hh : EchoRank.top C s < j ↔ ∀ i ∈ C, (s i).val < j := Finset.sup_lt_iff hz
  unfold mid
  rw [clab]
  rcases lt_trichotomy (EchoRank.top C s) j with h|h|h
  · have hm : ¬ warm C (lab j s) := by
      rintro ⟨i,hi,ht⟩
      simp [lab,code,hh.mp h i hi] at ht
    rw [if_pos h.le, if_neg hm, if_pos h]
  · have hm : warm C (lab j s) := by
      have hne := mt hh.mpr (not_lt.mpr h.ge)
      push Not at hne
      obtain ⟨i,hi,hi'⟩ := hne
      have hu : (s i).val ≤ j := le_trans (Finset.le_sup (f := fun k => (s k).val) hi) h.le
      exact ⟨i,hi,by simp [lab,code,le_antisymm hu hi']⟩
    rw [if_pos h.le, if_pos hm, if_neg (not_lt.mpr h.ge), if_pos h]
  · rw [if_neg h.not_ge, if_neg h.not_gt, if_neg h.ne']

lemma linear (k : Fin (n+1) → ℝ) (g : ℕ → ℝ) (j : ℕ) :
    (∑ y, k y * g (code j y.val)) =
      (∑ y, k y) * g 0 +
      (∑ y, if y.val ≤ j then k y else 0) * (g 1-g 0) +
      (∑ y, if y.val = j then k y else 0) * (g 2-g 1) := by
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro y _
  unfold code
  rcases lt_trichotomy y.val j with h|h|h
  · rw [if_pos h, if_pos h.le, if_neg h.ne]; ring
  · simp [h]; ring
  · simp [h.not_gt, h.ne', h.not_ge]

lemma lowLinear (k : Fin (n+1) → ℝ) (g : ℕ → ℝ) (j : ℕ) :
    (∑ y, if y.val ≤ j then k y * g (code j y.val) else 0) =
      (∑ y, if y.val ≤ j then k y else 0) * g 1 +
      (∑ y, if y.val = j then k y else 0) * (g 2-g 1) := by
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro y _
  unfold code
  rcases lt_trichotomy y.val j with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]; ring
  · simp [h.ne',h.not_ge]

lemma corr (v : V) (C : Finset V) (x : V → ℕ)
    (hu : 0 ≤ u ∧ 0 ≤ d ∧ u+d ≤ 1) (hb : 0 ≤ b ∧ b ≤ c ∧ c ≤ u+d) :
    prob C u d x * (mid C b c x / (u+d)) = mid C b c x := by
  unfold prob mid ind
  by_cases h : clear C x
  · simp only [if_pos h, mul_one]
    by_cases he : u+d = 0
    · split <;> simp [he] <;> linarith
    · rw [mul_div_cancel₀ _ he]
  · simp [h]

variable [Fintype V] {C : V → Finset V} {κ : V → ℕ → ℕ → ℝ} {D : V → Finset ℕ}
variable {j : ℕ} {Z U Dd Bm Cm : V → ℝ}
open EchoSlice

structure Rows (n j : ℕ) (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ)
    (D : V → Finset ℕ) (Z U Dd Bm Cm : V → ℝ) : Prop where
  hj : 0 < j
  hk : ∀ v m y, 0 ≤ κ v m y
  hz : ∀ v, 0 ≤ Z v
  hu : ∀ v, 0 ≤ U v ∧ 0 ≤ Dd v ∧ U v + Dd v ≤ 1
  hb : ∀ v, 0 ≤ Bm v ∧ Bm v ≤ Cm v ∧ Cm v ≤ U v + Dd v
  ht : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
    ∑ y : Fin (n+1), row κ D v (EchoRank.top (C v) s) y = Z v
  hlo : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
    (∑ y : Fin (n+1), if y.val ≤ j then row κ D v (EchoRank.top (C v) s) y else 0) =
      Z v * prob (C v) (U v) (Dd v) (lab j s)
  hm : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
    (∑ y : Fin (n+1), if y.val = j then row κ D v (EchoRank.top (C v) s) y else 0) =
      Z v * mid (C v) (Bm v) (Cm v) (lab j s)

def obs (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ)
    (D : V → Finset ℕ) (j n : ℕ) (A S : Finset V) (g : (V → ℕ) → ℝ) : ℝ :=
  ∑ s : V → Fin (n+1), if EchoRank.top S s ≤ j then wt C κ D A s * g (lab j s) else 0

lemma labupd (s : V → Fin (n+1)) (j : ℕ) (v : V) (y : Fin (n+1)) :
    lab j (Function.update s v y) = Function.update (lab j s) v (code j y.val) := by
  ext i
  by_cases h : i = v <;> simp [lab,h]

variable (r : Rows n j C κ D Z U Dd Bm Cm)
include r

lemma obsmono (A S : Finset V) {f g : (V → ℕ) → ℝ} (h : f ≤ g) :
    obs C κ D j n A S f ≤ obs C κ D j n A S g := by
  apply sum_le_sum
  intro s _
  split
  · apply mul_le_mul_of_nonneg_left (h _)
    apply prod_nonneg
    intro i _
    unfold row
    split
    · apply r.hk
    · exact le_rfl
  · exact le_rfl

lemma ononneg (A S : Finset V) : 0 ≤ obs C κ D j n A S 1 := by
  have h := obsmono r A S (f := 0) (g := 1) (fun _ => zero_le_one)
  simpa [obs] using h

lemma emptyobs (A S : Finset V) (f : (V → ℕ) → ℝ)
    (h : obs C κ D j n A S 1 = 0) : obs C κ D j n A S f = 0 := by
  unfold obs at *
  have hn (s : V → Fin (n+1)) : 0 ≤ wt C κ D A s := by
    apply prod_nonneg
    intro i _
    unfold row
    split
    · apply r.hk
    · exact le_rfl
  simp only [Pi.one_apply, mul_one] at h
  have hpos : ∀ s ∈ (univ : Finset (V → Fin (n+1))),
      0 ≤ if EchoRank.top S s ≤ j then wt C κ D A s else 0 := by
    intro s _
    split
    · exact hn _
    · exact le_rfl
  have h0 := (sum_eq_zero_iff_of_nonneg hpos).mp h
  refine sum_eq_zero ?_
  intro s hs
  specialize h0 s hs
  split_ifs at h0 ⊢ <;> simp [h0]

lemma free_step {v : V} {A S : Finset V} (hv : v ∉ A) (h : ∀ i ∈ A, v ∉ C i)
    (hc : C v ⊆ A) (hs : S ⊆ A) (g : (V → ℕ) → ℝ) :
    ((n:ℝ)+1) * obs C κ D j n (insert v A) S g =
    Z v * obs C κ D j n A S (free v (C v) (U v) (Dd v) (Bm v) (Cm v) g) := by
  unfold obs
  rw [resample v, mul_sum]
  refine sum_congr rfl ?_
  intro s _
  have hvS : v ∉ S := fun e => hv (hs e)
  have hvC : v ∉ C v := fun e => hv (hc e)
  simp only [topU S v s _ hvS, wtU C κ D A v s _ hv h hvC, labupd]
  by_cases he : EchoRank.top S s ≤ j
  · simp only [if_pos he]
    by_cases hw : wt C κ D A s = 0
    · simp [hw]
    have ha : ∀ i ∈ C v, (s i).val ∈ D i := fun i hi => support C κ D A s hw i (hc hi)
    have heq := linear (row κ D v (EchoRank.top (C v) s) : Fin (n+1) → ℝ)
      (fun z => g (Function.update (lab j s) v z)) j
    rw [r.ht v s ha, r.hlo v s ha, r.hm v s ha] at heq
    unfold free avg
    simp only [mul_right_comm _ (wt C κ D A s) _, ← sum_mul]
    rw [heq]
    ring
  · simp [he]

lemma pin_step {v : V} {A S : Finset V} (hv : v ∉ A) (h : ∀ i ∈ A, v ∉ C i)
    (hc : C v ⊆ A) (hs : S ⊆ A) (g : (V → ℕ) → ℝ) :
    ((n:ℝ)+1) * obs C κ D j n (insert v A) (insert v S) g =
    Z v * (U v * obs C κ D j n A S (pin v (C v) (U v) (Dd v) (Bm v) (Cm v) g) +
      Dd v * obs C κ D j n A (S ∪ C v) (pin v (C v) (U v) (Dd v) (Bm v) (Cm v) g)) := by
  unfold obs
  rw [resample v, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro s _
  have hvS : v ∉ S := fun e => hv (hs e)
  have hvC : v ∉ C v := fun e => hv (hc e)
  have ins (y : Fin (n+1)) : EchoRank.top (insert v S) (Function.update s v y) ≤ j ↔
      y.val ≤ j ∧ EchoRank.top S s ≤ j := by
    change (insert v S).sup (fun i => (Function.update s v y i).val) ≤ j ↔ _
    rw [sup_insert, Function.update_self]
    change max y.val (EchoRank.top S (Function.update s v y)) ≤ j ↔ _
    rw [topU S v s _ hvS, max_le_iff]
  have uni : EchoRank.top (S ∪ C v) s ≤ j ↔
      EchoRank.top S s ≤ j ∧ EchoRank.top (C v) s ≤ j := by
    unfold EchoRank.top
    rw [sup_union]
    exact max_le_iff
  simp only [ins, uni, wtU C κ D A v s _ hv h hvC, labupd]
  by_cases he : EchoRank.top S s ≤ j
  · simp only [he, true_and, and_true, if_true]
    by_cases hw : wt C κ D A s = 0
    · simp [hw]
    have ha : ∀ i ∈ C v, (s i).val ∈ D i := fun i hi => support C κ D A s hw i (hc hi)
    have heq := lowLinear (row κ D v (EchoRank.top (C v) s) : Fin (n+1) → ℝ)
      (fun z => g (Function.update (lab j s) v z)) j
    rw [r.hlo v s ha, r.hm v s ha] at heq
    have mulz (e : Prop) [Decidable e] (x y : ℝ) : (if e then x * wt C κ D A s * y else 0) =
        (if e then x*y else 0) * wt C κ D A s := by split <;> ring
    simp only [mulz, ← sum_mul]
    rw [heq]
    have hh := corr v (C v) (lab j s) (r.hu v) (r.hb v)
    unfold pin avg
    have lem : ∀ (x y z w a b c : ℝ), a*b=c →
        (z*a*x+z*c*(y-x))*w = z*(a*(w*((1-b)*x+b*y))) := by
      intro x y z w a b c ha
      rw [← ha]; ring
    rw [lem _ _ _ _ _ _ _ hh]
    simp only [prob, ind, clab]
    split <;> ring
  · simp [he]

omit r in
lemma avind (A S T : Finset V) :
    obs C κ D j n A S (ind T) = obs C κ D j n A (S ∪ T) 1 := by
  refine sum_congr rfl ?_
  intro s _
  simp only [ind, clab, EchoRank.top, sup_union, max_le_iff, Pi.one_apply, mul_one]
  split_ifs <;> simp_all

omit r in
lemma constant (v : V) (T : Finset V) (u d b c : ℝ) :
    free v T u d b c 1 = 1 ∧ pin v T u d b c 1 = 1 := by
  constructor <;> funext x <;> simp [free,pin,avg] <;> ring

omit r in
lemma mix (u d A B C D a b c e : ℝ)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (_ha : A = 0 → a = 0) (hb : B = 0 → b = 0)
    (hc : C = 0 → c = 0) (he : D = 0 → e = 0)
    (_hCA : C ≤ A) (hDB : D ≤ B) (hord : C * B ≤ D * A)
    (hab : a * B ≤ b * A) (_hac : a * C ≤ c * A)
    (hbe : b * D ≤ e * B) (hce : c * D ≤ e * C) :
    (u * a + d * c) * (u * B + d * D) ≤ (u * b + d * e) * (u * A + d * C) := by
  rcases hB.eq_or_lt with h | hB'
  · have hz : D = 0 := le_antisymm (hDB.trans h.ge) hD
    simp [hb h.symm, he hz, h.symm, hz]
  have hcross : 0 ≤ b * C + e * A - a * D - c * B := by
    rcases hD.eq_or_lt with h | hD'
    · have hz : C = 0 := le_antisymm (le_of_mul_le_mul_right
        (show C * B ≤ 0 * B by simpa [h.symm] using hord) hB') hC
      simp [hc hz, he h.symm, hz, h.symm]
    apply le_of_mul_le_mul_left _ (mul_pos hB' hD')
    rw [mul_zero]
    calc
      0 ≤ D ^ 2 * (b * A - a * B) + B ^ 2 * (e * C - c * D) +
          (D * A - C * B) * (e * B - b * D) :=
        add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab))
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hce)))
          (mul_nonneg (sub_nonneg.mpr hord) (sub_nonneg.mpr hbe))
      _ = B * D * (b * C + e * A - a * D - c * B) := by ring
  apply sub_nonneg.mp
  calc
    0 ≤ u ^ 2 * (b * A - a * B) + d ^ 2 * (e * C - c * D) +
        u * d * (b * C + e * A - a * D - c * B) :=
      add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab))
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hce)))
        (mul_nonneg (mul_nonneg hu hd) hcross)
    _ = _ := by ring

omit r in
lemma obs_union_le (h : ∀ v m y, 0 ≤ κ v m y) (A S T : Finset V) :
    obs C κ D j n A (S ∪ T) 1 ≤ obs C κ D j n A S 1 := by
  apply sum_le_sum
  intro s _
  have hn : 0 ≤ wt C κ D A s := by
    apply prod_nonneg
    intro i _
    unfold row
    split
    · apply h
    · exact le_rfl
  have hh : EchoRank.top (S ∪ T) s ≤ j → EchoRank.top S s ≤ j := by
    unfold EchoRank.top
    rw [sup_union]; exact fun e => (max_le_iff.mp e).1
  simp only [Pi.one_apply,mul_one]
  split_ifs with a b b
  · exact le_rfl
  · exact (b (hh a)).elim
  · exact hn
  · exact le_rfl

def Good (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ) (D : V → Finset ℕ)
    (j n : ℕ) (A : Finset V) :=
  ∀ S T : Finset V, S ⊆ T → T ⊆ A → ∀ g : (V → ℕ) → ℝ, Monotone g →
    obs C κ D j n A S g * obs C κ D j n A T 1 ≤
    obs C κ D j n A T g * obs C κ D j n A S 1

omit r in
lemma scaled (x z a b c e f g h i : ℝ) (hx : 0 < x)
    (ha : x*a=z*f) (hb : x*b=z*g) (hc : x*c=z*h) (he : x*e=z*i)
    (hle : f*g ≤ h*i) : a*b ≤ c*e := by
  apply (mul_le_mul_iff_right₀ (mul_pos hx hx)).mp
  rw [mul_mul_mul_comm x x a b, mul_mul_mul_comm x x c e,ha,hb,hc,he,
    mul_mul_mul_comm z f, mul_mul_mul_comm z h]
  exact mul_le_mul_of_nonneg_left hle (mul_self_nonneg _)

lemma grow {v : V} {A : Finset V} (hv : v ∉ A) (h : ∀ i ∈ A, v ∉ C i)
    (hc : C v ⊆ A) (ih : Good C κ D j n A) : Good C κ D j n (insert v A) := by
  intro S T st ta g hg
  have lt (X : Finset V) (xs : X ⊆ T) (hx : v ∉ X) : X ⊆ A := by
    intro i hi
    exact (mem_insert.mp (ta (xs hi))).resolve_left (fun e => hx (e ▸ hi))
  have pos : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨ff,gg,fg⟩ := lifted v (C v) (r.hu v) (r.hb v) hg
  obtain ⟨fc,gc⟩ := constant v (C v) (U v) (Dd v) (Bm v) (Cm v)
  have un (X : Finset V) (hX : X ⊆ A) := free_step r hv h hc hX
  have pn (X : Finset V) (hX : X ⊆ A) := pin_step r hv h hc hX
  have un' (X : Finset V) (hX : X ⊆ A) := (un X hX 1)
  have pn' (X : Finset V) (hX : X ⊆ A) := (pn X hX 1)
  simp only [fc] at un'
  simp only [gc] at pn'
  by_cases ht : v ∈ T
  · have t := lt (T.erase v) (erase_subset _ _) (notMem_erase _ _)
    rw [← insert_erase ht]
    by_cases hs : v ∈ S
    · have s := lt (S.erase v) ((erase_subset _ _).trans st) (notMem_erase _ _)
      have p := erase_subset_erase v st
      rw [← insert_erase hs]
      apply scaled _ _ _ _ _ _ _ _ _ _ pos (pn _ s g) (pn' _ t) (pn _ t g) (pn' _ s)
      have w := ih _ _ p t _ (inc (C v))
      rw [avind,avind] at w
      have m := union_subset_union p (Subset.refl (C v))
      exact mix _ _ _ _ _ _ _ _ _ _ (r.hu v).1 (r.hu v).2.1
        (ononneg r _ _) (ononneg r _ _) (ononneg r _ _) (ononneg r _ _)
        (emptyobs r _ _ _) (emptyobs r _ _ _) (emptyobs r _ _ _) (emptyobs r _ _ _)
        (obs_union_le r.hk _ _ _) (obs_union_le r.hk _ _ _) w
        (ih _ _ p t _ gg) (ih _ _ subset_union_left (union_subset s hc) _ gg)
        (ih _ _ subset_union_left (union_subset t hc) _ gg)
        (ih _ _ m (union_subset t hc) _ gg)
    · have s := lt S st hs
      have p : S ⊆ T.erase v := fun i hi => mem_erase.mpr ⟨fun e => hs (e ▸ hi), st hi⟩
      apply scaled _ _ _ _ _ _ _ _ _ _ pos (un _ s g) (pn' _ t) (pn _ t g) (un' _ s)
      apply le_trans (mul_le_mul_of_nonneg_right (obsmono r A S fg)
        (add_nonneg (mul_nonneg (r.hu v).1 (ononneg r _ _)) (mul_nonneg (r.hu v).2.1 (ononneg r _ _))))
      rw [mul_add, add_mul, mul_left_comm _ (U v), mul_left_comm _ (Dd v), mul_assoc, mul_assoc (Dd v)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ p t _ gg) (r.hu v).1)
        (mul_le_mul_of_nonneg_left (ih _ _ (p.trans subset_union_left) (union_subset t hc) _ gg) (r.hu v).2.1)
  · have t := lt T (Subset.refl _) ht
    have s := st.trans t
    exact scaled _ _ _ _ _ _ _ _ _ _ pos (un _ s g) (un' _ t) (un _ t g) (un' _ s)
      (ih _ _ st t _ ff)

lemma globalGood (R : V → ℕ) (hdag : ∀ v, ∀ i ∈ C v, R i < R v)
    (A : Finset V) (hc : ∀ v ∈ A, C v ⊆ A) : Good C κ D j n A := by
  revert hc
  refine Finset.strongInductionOn A ?_
  intro A ih hc
  rcases A.eq_empty_or_nonempty with h0 | h0
  · intro S T st ta g hg
    have ht : T = ∅ := subset_empty.mp (h0 ▸ ta)
    have hs : S = ∅ := subset_empty.mp (ht ▸ st)
    rw [hs,ht]
  obtain ⟨v,hv,hmax⟩ := A.exists_max_image R h0
  let W := A.erase v
  have hvw : v ∉ W := notMem_erase _ _
  have hsub (i) (hi : i ∈ A) : C i ⊆ W := by
    intro x hx
    apply mem_erase.mpr
    refine ⟨?_,hc i hi hx⟩
    intro e
    exact (ne_of_lt ((hdag i x hx).trans_le (hmax i hi))) (congrArg R e)
  have hw : ∀ i ∈ W, C i ⊆ W := fun i hi => hsub i (mem_of_mem_erase hi)
  have hstop : ∀ i ∈ W, v ∉ C i := fun i hi h => hvw (hw i hi h)
  have step := grow r hvw hstop (hsub _ hv) (ih W (erase_ssubset hv) hw)
  rwa [show insert v W = A from insert_erase hv] at step

omit r in
lemma wt_full (s : V → Fin (n+1)) : EchoSlice.wt C κ D Finset.univ s =
      if ∀ i, (s i).val ∈ D i then EchoRank.mass C κ s else 0 := by
  by_cases h : ∀ i, (s i).val ∈ D i
  · rw [if_pos h]
    simp only [EchoSlice.wt, EchoSlice.row, EchoRank.mass, h, if_true]
  · rw [if_neg h]
    by_contra hw
    exact h (fun i => EchoSlice.support C κ D _ s hw i (Finset.mem_univ i))

omit r in
lemma occupy (X Y : Finset V) (hs : X ⊆ Y) (hj : 0 < j) (s : V → Fin (n+1))
    (he : EchoRank.top Y s ≤ j) : ¬ warm X (lab j s) ↔ EchoRank.top X s < j := by
  rw [show EchoRank.top X s < j ↔ ∀ i ∈ X, (s i).val < j from
    Finset.sup_lt_iff (show (⊥:ℕ) < j from hj)]
  constructor
  · intro hn i hi
    by_contra! h
    have hle : (s i).val ≤ j := le_trans (Finset.le_sup (f := fun k => (s k).val) (hs hi)) he
    exact hn ⟨i,hi,by simp [lab, code, le_antisymm hle h]⟩
  · rintro hall ⟨i,hi,h⟩
    simp [lab,code,hall i hi] at h

def cold (S : Finset V) (x : V → ℕ) : ℝ := if warm S x then 0 else -1
omit r in
lemma coldinc (S : Finset V) : Monotone (cold S) := by
  intro x y h
  unfold cold
  by_cases hw : warm S x
  · rw [if_pos hw, if_pos (wrm h hw)]
  · rw [if_neg hw]; split <;> norm_num

def joint (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ)
    (D : V → Finset ℕ) (j n : ℕ) (X Y : Finset V) :=
  ∑ s : V → Fin (n+1), if (∀ i, (s i).val ∈ D i) ∧ EchoRank.top X s < j ∧ EchoRank.top Y s ≤ j
    then EchoRank.mass C κ s else 0

lemma cold_eq (X Y : Finset V) (hs : X ⊆ Y) :
    obs C κ D j n univ Y (cold X) = -joint C κ D j n X Y := by
  unfold obs joint
  rw [← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro s _
  rw [wt_full]
  unfold cold
  by_cases he : EchoRank.top Y s ≤ j
  · by_cases hw : warm X (lab j s)
    · have hn := mt (occupy X Y hs r.hj s he).mpr (not_not.mpr hw)
      simp [he,hw,hn]
    · have hy := (occupy X Y hs r.hj s he).mp hw
      by_cases ok : ∀ i, (s i).val ∈ D i <;> simp [ok,he,hw,hy]
  · simp [he]

lemma one_eq (Y : Finset V) : obs C κ D j n univ Y 1 = joint C κ D j n ∅ Y := by
  refine sum_congr rfl ?_
  intro s _
  have h : EchoRank.top ∅ s < j := by simpa [EchoRank.top] using r.hj
  rw [wt_full]
  by_cases he : EchoRank.top Y s ≤ j <;> simp [he,h]
end EchoCross
end

theorem condorcet_echo_layer_crossing
    {V : Type} [Fintype V] [DecidableEq V]
    (n j : ℕ) (hj : 0 < j) (C : V → Finset V) (r : V → ℕ)
    (κ : V → ℕ → ℕ → ℝ) (D : V → Finset ℕ) (Z u d b c : V → ℝ)
    (hdag : ∀ v, ∀ i ∈ C v, r i < r v)
    (hk : ∀ v m y, 0 ≤ κ v m y)
    (hz : ∀ v, 0 ≤ Z v)
    (hu : ∀ v, 0 ≤ u v ∧ 0 ≤ d v ∧ u v + d v ≤ 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ c v ∧ c v ≤ u v + d v)
    (ht : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val ∈ D v then κ v (EchoRank.top (C v) s) y.val else 0) = Z v)
    (hlo : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val ∈ D v ∧ y.val ≤ j then
         κ v (EchoRank.top (C v) s) y.val else 0) =
        Z v * (u v + if EchoRank.top (C v) s ≤ j then d v else 0))
    (hmid : ∀ v, ∀ s : V → Fin (n+1), (∀ i ∈ C v, (s i).val ∈ D i) →
      (∑ y : Fin (n+1), if y.val ∈ D v ∧ y.val = j then
         κ v (EchoRank.top (C v) s) y.val else 0) =
        Z v * (if EchoRank.top (C v) s < j then b v else
          if EchoRank.top (C v) s = j then c v else 0))
    (S B T : Finset V) (hs : S ⊆ B) :
    let W := fun A E : Finset V => ∑ s : V → Fin (n+1),
      if (∀ i, (s i).val ∈ D i) ∧ EchoRank.top A s < j ∧ EchoRank.top E s ≤ j
        then EchoRank.mass C κ s else 0
    W S (B ∪ T) * W ∅ B ≤ W S B * W ∅ (B ∪ T) := by
  classical
  have rr : EchoCross.Rows n j C κ D Z u d b c := by
    refine ⟨hj,hk,hz,hu,hb,ht,?_,?_⟩
    · intro v s h
      have he := hlo v s h
      simp only [EchoCross.prob, EchoCross.ind, EchoCross.clab, mul_ite, mul_one, mul_zero]
      rw [← he]
      apply Finset.sum_congr rfl
      intro y _
      unfold EchoSlice.row
      split_ifs <;> tauto
    · intro v s h
      rw [EchoCross.middle _ hj, ← hmid v s h]
      apply Finset.sum_congr rfl
      intro y _
      unfold EchoSlice.row
      split_ifs <;> tauto
  have m := EchoCross.globalGood rr r hdag Finset.univ (fun _ _ => Finset.subset_univ _)
      B (B ∪ T) Finset.subset_union_left (Finset.subset_univ _) _ (EchoCross.coldinc S)
  rw [EchoCross.cold_eq rr _ _ hs, EchoCross.cold_eq rr _ _ (hs.trans Finset.subset_union_left),
    EchoCross.one_eq rr, EchoCross.one_eq rr, neg_mul, neg_mul, neg_le_neg_iff] at m
  exact m
