import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoCandidateScore
import AFTD.Kb.Tcs.UlamDeterministicExposure
import AFTD.Kb.Tcs.UlamMarkedScoreBound
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth

/-!
# ulam_polynomial_routing

Topic: combinatorics   Node: a52a8a2dd30d

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/unified-3959.md and direct-3959.md, equations (1) to (3).

Fix a finite weighted experiment writing old and new tuples on at most N sites, with independent uniform letters elsewhere. Suppose that for each support S through degree r, on writes changing a site of S, the old marginal is bounded by u times ordinary and the new one is bounded by the sum of the single-block experiments touching S, extended uniformly off their blocks. These comparisons include the observed ensemble index and tests on S. With a,C and the cheaper candidate hypotheses of ulam_two_candidate_score, twice t times the mean squared change of the degree-r truncation is at most 2^(N+1) (2tu + (2ta+2a+t²C) 2^r) times the ordinary mean square, for t≥0. Also under any marginal bound c through degree r the written squared norm of any subsum of these components is at most 2^N c times its ordinary squared norm.
-/

set_option maxHeartbeats 2200000
namespace UWrite
open Finset UFans UFilter UChoose UPulse
open scoped BigOperators
noncomputable section
variable {ι A Ω Z D : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype D] [Nonempty D]

structure Edits (ι A Ω D : Type) (N : ℕ) where
  p : D → Ω
  w : D → ℝ
  R : D → Finset ι
  H : D → Finset ι
  x : D → ι → A
  y : D → ι → A
  pos : ∀ d, 0 ≤ w d
  size : ∀ d, (R d).card ≤ N
  same : ∀ d i, i ∉ H d → x d i = y d i

variable {N r : ℕ} {a C : ℝ} {B : Finset (Finset ι)}
  (W : Edits ι A Ω D N) (P : Test B Ω Z A a C)

def paid (v : D → ι → A) (S : Finset ι) (g : Ω → (ι → A) → ℝ) :=
  𝔼 d, if UFilter.touches (W.H d) S then W.w d * pin (W.R d) (g (W.p d)) (v d) else 0

def charge (S : Finset ι) (g : Ω → (ι → A) → ℝ) :=
  ∑ T ∈ B.filter (fun T => UFilter.touches T S),
    𝔼 z, P.w T z * pin T (g (P.p z)) (P.x T z)

def atom (f : Ω → (ι → A) → ℝ) (S : Finset ι) (o : Ω) (x : ι → A) :=
  (Coord (f o) S x)^2

def sqChange (r : ℕ) (f : Ω → (ι → A) → ℝ) :=
  𝔼 d, W.w d * 𝔼 z, (Low r (f (W.p d)) (mix (W.R d) (W.x d) z) -
    Low r (f (W.p d)) (mix (W.R d) (W.y d) z))^2

lemma local_atom (f : Ω → (ι → A) → ℝ) (S : Finset ι) : localized S (atom f S) := by
  refine ⟨fun _ _ => sq_nonneg _, ?_⟩
  intro o x y
  unfold atom
  rw [(clean (f o) S).1]

def meanSq (f : Ω → (ι → A) → ℝ) := 𝔼 o, 𝔼 x, f o x ^ 2

lemma sum_sq (f : Ω → (ι → A) → ℝ) (L : Finset (Finset ι)) :
    (∑ S ∈ L, 𝔼 o, 𝔼 x, atom f S o x) ≤ meanSq f := by
  rw [← expect_sum_comm]
  refine expect_le_expect fun o _ => ?_
  rw [← UFans.parseval (f o)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    expect_nonneg fun _ _ => sq_nonneg _

def upper (W : Edits ι A Ω D N) (r : ℕ) (C : ℝ) (v : D → ι → A) :=
  ∀ S ∈ UFilter.layer ι r, ∀ g : Ω → (ι → A) → ℝ, localized S g →
    (𝔼 d, W.w d * pin (W.R d) (g (W.p d)) (v d)) ≤ C * (𝔼 o, 𝔼 x, g o x)

def oldCost (W : Edits ι A Ω D N) (r : ℕ) (u : ℝ) :=
  ∀ S ∈ UFilter.layer ι r, ∀ g : Ω → (ι → A) → ℝ, localized S g →
    paid W W.x S g ≤ u * (𝔼 o, 𝔼 x, g o x)

def newCost (W : Edits ι A Ω D N) (P : Test B Ω Z A a C) (r : ℕ) :=
  ∀ S ∈ UFilter.layer ι r, ∀ g : Ω → (ι → A) → ℝ, localized S g →
    paid W W.y S g ≤ charge P S g

lemma grouped (L : Finset (Finset ι)) (R : Finset ι) (hR : R.card ≤ N)
    (g : Finset ι → (ι → A) → ℝ) (hg : ∀ S, Clean (S \ R) (g S)) :
    (𝔼 x, (∑ S ∈ L, g S x)^2) ≤ 2^N * ∑ S ∈ L, 𝔼 x, (g S x)^2 := by
  let row (U : Finset ι) := L.filter (fun S => S \ R = U)
  let G (U : Finset ι) (x : ι → A) := ∑ S ∈ row U, g S x
  have collect (k : Finset ι → ℝ) : (∑ U, ∑ S ∈ row U, k S) = ∑ S ∈ L, k S :=
    sum_fiberwise L (fun S => S \ R) k
  have size (U : Finset ι) : ((row U).card : ℝ) ≤ (2:ℝ)^N := by
    have h : (row U).card ≤ R.powerset.card := by
      refine card_le_card_of_injOn (fun S => S ∩ R) ?_ ?_
      · exact fun S _ => mem_powerset.mpr inter_subset_right
      intro S hs T ht eq
      have sd : S \ R = T \ R := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
      dsimp at eq
      rw [← sdiff_union_inter S R, ← sdiff_union_inter T R, sd, eq]
    rw [card_powerset] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hR)
  have cleanG (U : Finset ι) : Clean U (G U) := by
    have each (S : Finset ι) (hs : S ∈ row U) : Clean U (g S) := by
      rw [← (mem_filter.mp hs).2]
      exact hg S
    constructor
    · intro x y
      exact sum_congr rfl fun S hs => (each S hs).1 x y
    intro i hi x
    unfold G
    rw [expect_sum_comm]
    exact sum_eq_zero fun S hs => (each S hs).2 i hi x
  calc
    _ = 𝔼 x, (∑ U, G U x)^2 := by
      refine expect_congr rfl fun x _ => ?_
      exact congrArg (fun z : ℝ => z^2) (collect (fun S => g S x)).symm
    _ = ∑ U, 𝔼 x, (G U x)^2 := UFans.orthsum G cleanG univ
    _ ≤ ∑ U, (2:ℝ)^N * ∑ S ∈ row U, 𝔼 x, (g S x)^2 := by
      refine sum_le_sum fun U _ => ?_
      rw [← expect_sum_comm, mul_expect]
      refine expect_le_expect fun x _ => ?_
      exact (sq_sum_le_card_mul_sum_sq (s := row U) (f := fun S => g S x)).trans
        (mul_le_mul_of_nonneg_right (size U) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by rw [← mul_sum, collect]


private lemma change_sub_clean {S : Finset ι} {g h : (ι → A) → ℝ}
    (hg : Clean S g) (hh : Clean S h) : Clean S (fun z => g z - h z) := by
  constructor
  · intro u v
    simp only [hg.1, hh.1]
  intro i hi z
  simp only [expect_sub_distrib, hg.2 i hi z, hh.2 i hi z, sub_self]

private lemma change_sq_bound (u v : ℝ) : (u-v)^2 ≤ 2*(u^2+v^2) := by
  nlinarith only [sq_nonneg (u+v)]

lemma change_sum (r : ℕ) (f : Ω → (ι → A) → ℝ) :
    sqChange W r f ≤ 2^N * 2 * ∑ S ∈ UFilter.layer ι r,
      (paid W W.x S (atom f S) + paid W W.y S (atom f S)) := by
  let diff (d : D) (S : Finset ι) (z : ι → A) :=
    Coord (f (W.p d)) S (mix (W.R d) (W.x d) z) -
      Coord (f (W.p d)) S (mix (W.R d) (W.y d) z)
  let cost (v : D → ι → A) (S : Finset ι) (d : D) :=
    if UFilter.touches (W.H d) S then W.w d * pin (W.R d) (atom f S (W.p d)) (v d) else 0
  have hd (d : D) (S : Finset ι) : Clean (S \ W.R d) (diff d S) :=
    change_sub_clean (UFreeze.fix_rest_clean (W.R d) (f (W.p d)) S (W.x d))
      (UFreeze.fix_rest_clean (W.R d) (f (W.p d)) S (W.y d))
  have vanish (d : D) (S : Finset ι) (hn : ¬ UFilter.touches (W.H d) S) (z : ι → A) :
      diff d S z = 0 := by
    have dis : Disjoint (W.H d) S := not_not.mp hn
    have eq : mix S (mix (W.R d) (W.x d) z) z = mix S (mix (W.R d) (W.y d) z) z := by
      funext i
      by_cases hi : i ∈ S
      · have nh : i ∉ W.H d := fun hj => disjoint_left.mp dis hj hi
        simp [mix, hi, W.same d i nh]
      simp [mix, hi]
    have e := congrArg (Coord (f (W.p d)) S) eq
    rw [(clean (f (W.p d)) S).1, (clean (f (W.p d)) S).1] at e
    exact sub_eq_zero.mpr e
  have one (d : D) (S : Finset ι) :
      W.w d * (𝔼 z, diff d S z ^ 2) ≤ 2 * (cost W.x S d + cost W.y S d) := by
    unfold cost
    by_cases h : UFilter.touches (W.H d) S
    · rw [if_pos h, if_pos h, ← mul_add, mul_left_comm (2:ℝ) (W.w d)]
      refine mul_le_mul_of_nonneg_left ?_ (W.pos d)
      unfold pin
      rw [← expect_add_distrib, mul_expect]
      exact expect_le_expect fun z _ => change_sq_bound
        (Coord (f (W.p d)) S (mix (W.R d) (W.x d) z))
        (Coord (f (W.p d)) S (mix (W.R d) (W.y d) z))
    simp [h, vanish d S h]
  calc
    _ ≤ 𝔼 d, W.w d * (2^N * ∑ S ∈ UFilter.layer ι r, 𝔼 z, diff d S z ^ 2) := by
      unfold sqChange
      refine expect_le_expect fun d _ => mul_le_mul_of_nonneg_left ?_ (W.pos d)
      simpa only [diff, sum_sub_distrib, Low, UFilter.layer] using
        grouped (UFilter.layer ι r) (W.R d) (W.size d) (diff d) (hd d)
    _ = 2^N * ∑ S ∈ UFilter.layer ι r, 𝔼 d, W.w d * (𝔼 z, diff d S z ^ 2) := by
      rw [← expect_sum_comm, mul_expect]
      refine expect_congr rfl fun d _ => ?_
      rw [← mul_sum]
      exact mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_assoc ((2:ℝ)^N) 2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun S _ => ?_
      unfold paid
      rw [← expect_add_distrib, mul_expect]
      exact expect_le_expect fun d _ => one d S

lemma total_charge (r : ℕ) (f : Ω → (ι → A) → ℝ) :
    (∑ S ∈ UFilter.layer ι r, charge P S (atom f S)) ≤ totalLoss P r f := by
  have collapse (S T : Finset ι) (o : Ω) (x : ι → A) :
      pin T (atom f S o) x = pin (T ∩ S) (atom f S o) x := by
    have h : pin S (atom f S o) = atom f S o := by
      funext y
      simp only [pin, atom, (clean (f o) S).1, Fintype.expect_const]
    simpa only [h] using pin_pin T S (atom f S o) x
  let Q := fun I S T : Finset ι =>
    𝔼 z, P.w T z * pin I (atom f S (P.p z)) (P.x T z)
  calc
    _ ≤ ∑ S ∈ UFilter.layer ι r, ∑ I ∈ UFilter.active ι r, ∑ T ∈ B.filter (fun T => I ⊆ T),
        if I ⊆ S then Q I S T else 0 := by
      refine sum_le_sum fun S hs => ?_
      simp only [charge, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun T ht => ?_
      have pos (I : Finset ι) : 0 ≤ Q I S T :=
        expect_nonneg fun z _ => mul_nonneg (P.pos T ht z)
          (expect_nonneg fun _ _ => sq_nonneg _)
      let M := fun I : Finset ι =>
        if I ⊆ T then (if I ⊆ S then Q I S T else 0) else 0
      have nn (I : Finset ι) : 0 ≤ M I := by
        unfold M
        split_ifs <;> first | exact pos I | exact le_rfl
      by_cases h : UFilter.touches T S
      · rw [if_pos h]
        have hI : T ∩ S ∈ UFilter.active ι r := by
          refine mem_erase.mpr ⟨(not_disjoint_iff_nonempty_inter.mp h).ne_empty,
            mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          exact (card_le_card inter_subset_right).trans (mem_filter.mp hs).2
        have le := single_le_sum (s := UFilter.active ι r) (f := M) (fun I _ => nn I) hI
        have hm : M (T ∩ S) = Q (T ∩ S) S T := by
          unfold M
          rw [if_pos inter_subset_left, if_pos inter_subset_right]
        rw [hm] at le
        refine le_trans (le_of_eq ?_) le
        unfold Q
        refine expect_congr rfl fun z _ => ?_
        rw [collapse S T]
      · rw [if_neg h]
        exact sum_nonneg fun I _ => nn I
    _ = _ := by
      rw [sum_comm, totalLoss]
      refine sum_congr rfl fun I _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_filter]
      simp only [UChoose.loss, UFilter.score, UFilter.powerAt, mul_sum, expect_sum_comm, Q]
      rfl

lemma keep_norm {c : ℝ} (hc : 0 ≤ c) (f : Ω → (ι → A) → ℝ)
    (v : D → ι → A) (hv : upper W r c v) (L : Finset (Finset ι)) (hl : L ⊆ UFilter.layer ι r) :
    (𝔼 d, W.w d * 𝔼 z, (∑ S ∈ L, Coord (f (W.p d)) S (mix (W.R d) (v d) z))^2)
      ≤ 2^N * (c * ∑ S ∈ L, 𝔼 o, en (f o) S) := by
  have le (d : D) :
      W.w d * (𝔼 z, (∑ S ∈ L, Coord (f (W.p d)) S (mix (W.R d) (v d) z))^2) ≤
      2^N * ∑ S ∈ L, W.w d * pin (W.R d) (atom f S (W.p d)) (v d) := by
    have a := grouped L (W.R d) (W.size d)
      (fun S z => Coord (f (W.p d)) S (mix (W.R d) (v d) z))
      (fun S => UFreeze.fix_rest_clean _ _ _ _)
    rw [← mul_sum, mul_left_comm (2^N : ℝ)]
    exact mul_le_mul_of_nonneg_left a (W.pos d)
  refine le_trans (Finset.expect_le_expect fun d _ => le d) ?_
  rw [← mul_expect, expect_sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun S hs => hv S (hl hs) _ (local_atom f S)

lemma change {u t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hB : B ⊆ UFilter.active ι r) (f : Ω → (ι → A) → ℝ)
    (ho : oldCost W r u) (hn : newCost W P r)
    (hw : ∀ T ∈ B, ∀ z, 0 < P.w T z →
      UFilter.score r (f (P.p z)) T (P.x T z) ≤ UFilter.score r (f (P.p z)) T (P.y T z)) :
    2*t*sqChange W r f ≤
      2^N * 2 * ((2*t*u + (2*t*a + 2*a + t^2*C)*2^r) * meanSq f) := by
  have a1 := ulam_two_candidate_score ha hc ht hB P f hw
  have a2 : (∑ S ∈ UFilter.layer ι r, (paid W W.x S (atom f S) + paid W W.y S (atom f S))) ≤
      u * meanSq f + totalLoss P r f := by
    rw [sum_add_distrib]
    apply add_le_add
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sq f (UFilter.layer ι r)) hu)
      rw [mul_sum]
      exact sum_le_sum fun S hs => ho S hs _ (local_atom f S)
    · exact le_trans (sum_le_sum fun S hs => hn S hs _ (local_atom f S)) (total_charge P r f)
  refine (mul_le_mul_of_nonneg_left ((change_sum W r f).trans
    (mul_le_mul_of_nonneg_left a2 (by positivity))) (by positivity : 0 ≤ 2*t)).trans ?_
  rw [mul_left_comm (2*t)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add, add_mul, mul_assoc (2*t) u, mul_assoc _ (2^r : ℝ)]
  exact add_le_add le_rfl a1

end
end UWrite
open scoped BigOperators
open UWrite Finset UChoose UFilter UFans UPulse

theorem ulam_polynomial_routing {ι A Ω Z D : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    [Fintype D] [Nonempty D] {N r : ℕ} {a C u t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hu : 0 ≤ u) (ht : 0 ≤ t) {B : Finset (Finset ι)} (hB : B ⊆ UFilter.active ι r)
    (W : UWrite.Edits ι A Ω D N) (P : UChoose.Test B Ω Z A a C) (f : Ω → (ι → A) → ℝ)
    (ho : UWrite.oldCost W r u) (hn : UWrite.newCost W P r)
    (hw : ∀ T ∈ B, ∀ z, 0 < P.w T z →
      UFilter.score r (f (P.p z)) T (P.x T z) ≤ UFilter.score r (f (P.p z)) T (P.y T z)) :
    2*t*UWrite.sqChange W r f ≤
      2^N * 2 * ((2*t*u + (2*t*a + 2*a + t^2*C)*2^r) * UWrite.meanSq f) ∧
    ∀ c : ℝ, 0 ≤ c → ∀ v : D → ι → A, UWrite.upper W r c v →
    ∀ L : Finset (Finset ι), L ⊆ UFilter.layer ι r →
      (𝔼 d, W.w d * 𝔼 z, (∑ S ∈ L, Coord (f (W.p d)) S (mix (W.R d) (v d) z))^2)
        ≤ 2^N * (c * ∑ S ∈ L, 𝔼 o, en (f o) S) := by
  exact ⟨UWrite.change W P ha hc hu ht hB f ho hn hw,
    fun _ c v hv => UWrite.keep_norm W c f v hv⟩
