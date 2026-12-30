import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceUniformPrefixRounding
import AFTD.Kb.GameTheoryEconomics.NecklaceHighCountsRealization
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# necklace_two_values_per_color

Topic: fair_division   Node: ac035250e6da

Provenance: original. Related work: OP-3243, arXiv:2612.09956, Conjecture 1.2 and §6.2. The continuous input for three recipients is supplied outside Lean by arXiv:2608.04340 Theorem 3(1). The extra restriction for more recipients is explicit.

Let n,t,k be natural numbers with t at least two, color a map from the n ordered beads to the k ordered colors, high a Boolean on beads, q a natural number per color, and base and d two nonnegative real functions on the colors. Give each bead b the common value base(color(b)) plus, if high(b) is true, the sum of d(j) over all j at least color(b). Assume the following fractional splitting principle. For every continuous real function f on the space of real n-vectors there is a t by n matrix x of nonnegative real shares. Each bead column sums to one, and each row has share q(c) on every color c and the same f value as every other row. For each color there is a set of at most three recipients such that every recipient outside that set has an integer sum of shares of the high beads of that color. Every assignment using positive entries x(σ(b),b) has at most (t−1)(k+1) cuts. Then there is an assignment with at most (t−1)(k+1) cuts, equal counts of each color for every recipient, and EF1 for these common values.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace NeckLevels
open Finset NeckCirculation NeckRealize
noncomputable section
variable {n k t : ℕ}

def stair (m : ℕ) (ε x : ℝ) : ℝ :=
  ∑ r ∈ range m, min 1 (max 0 ((x - ((r : ℝ) + 1) + ε) / ε))

lemma continuous_stair (m : ℕ) (ε : ℝ) : Continuous (stair m ε) := by
  unfold stair
  refine continuous_finsetSum _ (fun r _ => ?_)
  exact continuous_const.min (continuous_const.max
    (((continuous_id.sub continuous_const).add continuous_const).div_const ε))

lemma between {m a : ℕ} (ha : a ≤ m) {ε x : ℝ} (he : 0 < ε)
    (h : |(a : ℝ) - x| < 1 - ε) :
    stair m ε x ≤ (a : ℝ) ∧ (a : ℝ) ≤ stair m ε x + 1 := by
  let w (r : ℕ) := min 1 (max 0 ((x - ((r : ℝ) + 1) + ε) / ε))
  have hw (r) : 0 ≤ w r := le_min zero_le_one (le_max_left _ _)
  obtain ⟨low,high⟩ := abs_lt.mp h
  constructor
  · have eq : ∑ r ∈ range a, w r = stair m ε x := by
      apply sum_subset (range_mono ha)
      intro r _ hr
      have har : (a : ℝ) ≤ r := by exact_mod_cast le_of_not_gt (mt mem_range.mpr hr)
      have h0 : (x - ((r : ℝ) + 1) + ε) / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
      unfold w
      rw [max_eq_left h0, min_eq_right zero_le_one]
    rw [← eq]
    calc
      _ ≤ ∑ _r ∈ range a, (1:ℝ) := sum_le_sum fun r _ => min_le_left _ _
      _ = _ := by simp
  · have lb : ((a - 1 : ℕ) : ℝ) ≤ stair m ε x := by
      calc
        _ = ∑ _r ∈ range (a - 1), (1:ℝ) := by simp
        _ ≤ ∑ r ∈ range (a - 1), w r := by
          apply sum_le_sum
          intro r hr
          have hr' := mem_range.mp hr
          have ra : (r:ℝ) + 2 ≤ a := by exact_mod_cast (show r + 2 ≤ a by omega)
          exact le_min le_rfl ((le_div_iff₀ he).mpr (by linarith) |>.trans (le_max_right _ _))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega : a-1 ≤ m))
          (fun r _ _ => hw r)
    by_cases pos : 1 ≤ a
    · rw [Nat.cast_sub pos,Nat.cast_one] at lb
      linarith
    · have eq : a = 0 := by omega
      simp [eq] at lb ⊢
      linarith

def cum (color : Fin n → Fin k) (high : Fin n → Bool) (x : Fin n → ℝ) (j : Fin k) : ℝ :=
  pref (fun c => ∑ b ∈ univ.filter (fun b => color b = c ∧ high b = true), x b) j

def score (t : ℕ) (color : Fin n → Fin k) (high : Fin n → Bool) (d : Fin k → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j, stair n (margin t k) (cum color high x j) * d j

lemma cont (t : ℕ) (color : Fin n → Fin k) (high : Fin n → Bool) (d : Fin k → ℝ) :
    Continuous (score t color high d) := by
  unfold score
  refine continuous_finsetSum _ fun j _ => Continuous.mul
    ((continuous_stair _ _).comp ?_) continuous_const
  unfold cum pref
  apply continuous_finsetSum
  intro c _
  by_cases h : c ≤ j
  · simp only [if_pos h]
    exact continuous_finsetSum _ fun b _ => continuous_apply b
  · simp only [if_neg h]
    exact continuous_const

def takeHigh (color : Fin n → Fin k) (high : Fin n → Bool) (s : Finset (Fin n))
    (j : Fin k) := s.filter (fun b => color b ≤ j ∧ high b = true)

lemma countHigh (color : Fin n → Fin k) (high : Fin n → Bool) (s : Finset (Fin n))
    (j : Fin k) :
    pref (fun c => ((s.filter (fun b => color b = c ∧ high b = true)).card : ℝ)) j =
      ((takeHigh color high s j).card : ℝ) := by
  unfold pref
  calc
    _ = ∑ c, ∑ b ∈ s, if c ≤ j ∧ color b = c ∧ high b = true then (1:ℝ) else 0 := by
      refine sum_congr rfl fun c _ => ?_
      by_cases h : c ≤ j
      · simp only [h,true_and,if_true,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      simp only [takeHigh, show ∀ c b, (c ≤ j ∧ color b = c ∧ high b = true) =
          (color b = c ∧ (c ≤ j ∧ high b = true)) by intros; exact propext (by tauto)]
      simp [ite_and, ← sum_filter, filter_filter]

/-- A common set of high-count bounds for every prefix of the colors. -/
lemma prefixes (color : Fin n → Fin k) (high : Fin n → Bool)
    (q : Fin k → ℕ) (x : Fin t → Fin n → ℝ)
    (hx : ∀ i b, 0 ≤ x i b) (hc : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ))
    (small : ∀ c, ∃ S : Finset (Fin t), S.card ≤ 3 ∧
      ∀ i, i ∉ S → ∃ z : ℕ, mass color high x i c = (z:ℝ)) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i j, let y := stair n (margin t k) (cum color high (x i) j)
             let a := ((takeHigh color high (bundle_of σ i) j).card : ℝ)
             y ≤ a ∧ a ≤ y+1 := by
  have whole (c) : ∃ z : ℕ, ∑ i, mass color high x i c = z := by
    refine ⟨(univ.filter (fun b => color b = c ∧ high b = true)).card, ?_⟩
    unfold mass
    rw [sum_comm]
    simp [hc]
  obtain ⟨a,tot,near,hp⟩ := necklace_uniform_prefix_rounding (mass color high x)
    (fun i _ => sum_nonneg fun b _ => hx i b) whole
  have few (c) : (univ.filter (fun i => (a i c : ℝ) ≠ mass color high x i c)).card ≤ 3 := by
    obtain ⟨S,hs,hi⟩ := small c
    refine le_trans (card_le_card ?_) hs
    intro i hm
    by_contra no
    obtain ⟨z,hz⟩ := hi i no
    have h := near i c
    rw [hz] at h
    exact (mem_filter.mp hm).2 (by rw [hz,eq_int h])
  obtain ⟨σ,po,quo,counts⟩ := necklace_high_counts_realization color high q x hx hc hq a tot near few
  refine ⟨σ,po,quo, fun i j => ?_⟩
  have bound : (takeHigh color high (bundle_of σ i) j).card ≤ n := by
    simpa using card_le_univ (takeHigh color high (bundle_of σ i) j)
  apply between bound (margin_pos t k)
  rw [← countHigh]
  simp_rw [counts]
  exact hp i j

end
end NeckLevels

namespace NeckLevels
open Finset NeckCirculation NeckRealize
noncomputable section
variable {n t k : ℕ}

def layerValue (color : Fin n → Fin k) (high : Fin n → Bool)
    (base d : Fin k → ℝ) (b : Fin n) :=
  base (color b) + ∑ j, if color b ≤ j ∧ high b = true then d j else 0

lemma total (color : Fin n → Fin k) (high : Fin n → Bool)
    (base d : Fin k → ℝ) (s : Finset (Fin n)) :
    ∑ b ∈ s, layerValue color high base d b =
      (∑ b ∈ s, base (color b)) + ∑ j, ((takeHigh color high s j).card : ℝ) * d j := by
  unfold layerValue
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma offset (color : Fin n → Fin k) (base : Fin k → ℝ)
    (s : Finset (Fin n)) (q : Fin k → ℕ)
    (hs : ∀ c, (s.filter (fun b => color b = c)).card = q c) :
    ∑ b ∈ s, base (color b) = ∑ c, (q c : ℝ) * base c := by
  calc
    _ = ∑ c, ∑ b ∈ s.filter (fun b => color b = c), base c := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp
    _ = _ := by simp [hs]

lemma pay (color : Fin n → Fin k) (high : Fin n → Bool)
    (s : Finset (Fin n)) (w : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, ((takeHigh color high s j).card : ℝ) ≤ w j + 1) :
    (∀ j, ((takeHigh color high s j).card : ℝ) ≤ w j) ∨
    ∃ a ∈ s, ∀ j, ((takeHigh color high (s.erase a) j).card : ℝ) ≤ w j := by
  let T := s.filter (fun b => high b = true)
  have free (j) (h : ¬(takeHigh color high s j).Nonempty) :
      ((takeHigh color high s j).card : ℝ) ≤ w j := by
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact hw _
  by_cases h : T.Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image T color h
    obtain ⟨as',ah⟩ := mem_filter.mp ha
    right
    refine ⟨a,as',fun j => ?_⟩
    have eq : takeHigh color high (s.erase a) j = (takeHigh color high s j).erase a :=
      filter_erase _ _ _
    rw [eq]
    by_cases ne : (takeHigh color high s j).Nonempty
    · have mem : a ∈ takeHigh color high s j := by
        obtain ⟨b,hb⟩ := ne
        obtain ⟨bs,bj,bh⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨as',(hmin b (mem_filter.mpr ⟨bs,bh⟩)).trans bj,ah⟩
      rw [card_erase_of_mem mem, Nat.cast_sub (card_pos.mpr ne), Nat.cast_one]
      exact sub_le_iff_le_add.mpr (hu j)
    · simpa [not_nonempty_iff_eq_empty.mp ne] using hw j
  · left
    intro j
    apply free
    rintro ⟨b,hb⟩
    obtain ⟨bs,_,bh⟩ := mem_filter.mp hb
    exact h ⟨b,mem_filter.mpr ⟨bs,bh⟩⟩

lemma ef (color : Fin n → Fin k) (high : Fin n → Bool) (base d : Fin k → ℝ)
    (hb : ∀ c, 0 ≤ base c) (hd : ∀ c, 0 ≤ d c)
    (σ : Fin n → Fin t) (q : Fin k → ℕ)
    (quota : ∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c)
    (w : Fin t → Fin k → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (est : ∀ i j, let a := ((takeHigh color high (bundle_of σ i) j).card : ℝ)
                  w i j ≤ a ∧ a ≤ w i j + 1)
    (same : ∀ i r, ∑ j, w i j * d j = ∑ j, w r j * d j) :
    is_ef1_necklace_splitting (layerValue color high base d) σ := by
  have lb (i) : (∑ c, (q c : ℝ) * base c) + ∑ j, w i j * d j ≤
      ∑ b ∈ bundle_of σ i, layerValue color high base d b := by
    rw [total,offset _ _ _ _ (quota i)]
    exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (est i j).1 (hd j))
  intro i r
  have goal (s : Finset (Fin n)) (sub : s ⊆ bundle_of σ r)
      (hu : ∀ j, ((takeHigh color high s j).card : ℝ) ≤ w r j) :
      ∑ b ∈ s, layerValue color high base d b ≤
        ∑ b ∈ bundle_of σ i, layerValue color high base d b := by
    apply le_trans _ (lb i)
    rw [total, same i r, ← offset _ _ _ _ (quota r)]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => hb _))
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hu j) (hd j))
  rcases pay color high (bundle_of σ r) (w r) (hw r) (fun j => (est r j).2) with all|⟨a,ha,u⟩
  · exact .inl (goal _ (Subset.refl _) all)
  · exact .inr ⟨a,ha,goal _ (erase_subset _ _) u⟩

end
end NeckLevels

open Finset NeckLevels NeckCirculation NeckRealize in
theorem necklace_two_values_per_color {n t k : ℕ} (_ht : 2 ≤ t)
    (color : Fin n → Fin k) (high : Fin n → Bool) (q : Fin k → ℕ)
    (base d : Fin k → ℝ) (hb : ∀ c, 0 ≤ base c) (hd : ∀ c, 0 ≤ d c)
    (split : ∀ f : (Fin n → ℝ) → ℝ, Continuous f →
      ∃ x : Fin t → Fin n → ℝ, (∀ i b, 0 ≤ x i b) ∧ (∀ b, ∑ i, x i b = 1) ∧
        (∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = (q c : ℝ)) ∧
        (∀ c, ∃ S : Finset (Fin t), S.card ≤ 3 ∧
          ∀ i, i ∉ S → ∃ z : ℕ, mass color high x i c = (z:ℝ)) ∧
        (∀ i r, f (x i) = f (x r)) ∧
        ∀ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) →
          open_necklace_cuts σ ≤ (t-1)*(k+1)) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*(k+1) ∧
      is_fair_necklace_splitting color σ ∧
      is_ef1_necklace_splitting (layerValue color high base d) σ := by
  obtain ⟨x,hx,hc,hq,small,same,cuts⟩ := split _ (cont t color high d)
  obtain ⟨σ,po,quo,h⟩ := prefixes color high q x hx hc hq small
  refine ⟨σ,cuts σ po,fun i r c => (quo i c).trans (quo r c).symm,?_⟩
  exact ef color high base d hb hd σ q quo
    (fun i j => stair n (margin t k) (cum color high (x i) j))
    (fun _ _ => sum_nonneg fun _ _ => le_min zero_le_one (le_max_left _ _)) h same
