import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# fair_ef1_necklace_of_convex_score

Topic: fair_division   Node: 613e2b4d9620

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.1. Reduces the one-color branch to the continuous nonalternation input from the planar convex partition theorem, arXiv:1804.03057 Theorem 1.1. Only the finite implication is formalized.

Fix natural n,t,m with 1 ≤ t, 0 < m, and n=t*m. There is one color, given by a map from Fin n to Fin 1. Take nonnegative real bead values v. Assume the following splitting principle for these n,t,m. For every continuous real function f on real n-vectors, there exists a t by n matrix x of nonnegative real entries with every row sum m, every column sum one, and f equal on every two rows. For this matrix, every assignment σ of the n ordered beads to the t recipients with x(σ(b),b)>0 for every b avoids any four indices a<b<c<d with σ(a)=σ(c), σ(b)=σ(d) and σ(a)≠σ(b). Then there exists an assignment with at most twice the natural predecessor of t cuts, fair for the given color map and EF1 for v.
-/

namespace NecklaceLayer
open Finset
variable {n t m : ℕ}

/-- Subtract the smallest value from each entry and recurse on the shorter tuple. -/
private lemma weights (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x) (ha : Antitone w) :
    ∃ d : Fin n → ℝ, (∀ j, 0 ≤ d j) ∧
      ∀ x, w x = ∑ j, if x ≤ j then d j else 0 := by
  induction n with
  | zero => exact ⟨w, hw, fun x => Fin.elim0 x⟩
  | succ n ih =>
    let b := w (Fin.last n)
    let f (i : Fin n) := w i.castSucc - b
    have hf (i : Fin n) : 0 ≤ f i := sub_nonneg.mpr (ha (Fin.le_last i.castSucc))
    have hfa : Antitone f := by
      intro i j h
      exact sub_le_sub (ha (Fin.castSucc_le_castSucc_iff.mpr h)) le_rfl
    obtain ⟨d, dh, de⟩ := ih f hf hfa
    let D : Fin (n+1) → ℝ := Fin.snoc d b
    have Dl : D (Fin.last n) = b := by simp [D]
    have Dc (i : Fin n) : D i.castSucc = d i := by simp [D]
    refine ⟨D, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Dl]; exact hw _
      · intro i; rw [Dc]; exact dh i
    intro x
    refine Fin.lastCases ?_ ?_ x
    · have ht (i : Fin n) : ¬ Fin.last n ≤ i.castSucc :=
        not_le.mpr (Fin.castSucc_lt_last i)
      rw [Fin.sum_univ_castSucc]
      simp [ht, Dl, b]
    intro i
    rw [Fin.sum_univ_castSucc]
    simp only [Dc, Dl, Fin.castSucc_le_castSucc_iff, Fin.le_last, if_true]
    rw [← de i]
    exact (sub_add_cancel _ _).symm

lemma decompose (v : Fin n → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ∃ (p : Fin n ≃ Fin n) (d : Fin n → ℝ), (∀ j, 0 ≤ d j) ∧
      ∀ x, v (p x) = ∑ j, if x ≤ j then d j else 0 := by
  let p := Tuple.sort (fun x => -v x)
  have ha : Antitone (fun x => v (p x)) := by
    intro i j hij
    have h : -v (p i) ≤ -v (p j) := Tuple.monotone_sort (fun x => -v x) hij
    exact neg_le_neg_iff.mp h
  exact ⟨p, weights (fun x => v (p x)) (fun x => hv (p x)) ha⟩

def alloc (p : Fin n ≃ Fin n) (e : Fin n ≃ Fin t × Fin m) (x : Fin n) : Fin t :=
  (e (p.symm x)).1

def count (e : Fin n ≃ Fin t × Fin m) (i : Fin t) (j : Fin n) : ℕ :=
  (univ.filter fun g => g ≤ j ∧ (e g).1 = i).card

private def ranks (e : Fin n ≃ Fin t × Fin m) (i : Fin t) : Finset (Fin n) :=
  univ.filter fun g => (e g).1 = i

private lemma bundle_eq (p : Fin n ≃ Fin n) (e : Fin n ≃ Fin t × Fin m) (i : Fin t) :
    bundle_of (alloc p e) i = (ranks e i).image p := by
  ext x
  constructor
  · intro h
    have y : alloc p e x = i := (mem_filter.mp h).2
    exact mem_image.mpr ⟨p.symm x,mem_filter.mpr ⟨mem_univ _,y⟩,p.apply_symm_apply x⟩
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    have y : (e g).1 = i := (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa [alloc] using y⟩

private lemma card_ranks (e : Fin n ≃ Fin t × Fin m) (i : Fin t) :
    (ranks e i).card = m := by
  let f (j : Fin m) := e.symm (i,j)
  have inj : Function.Injective f := by
    intro j k h
    exact congrArg Prod.snd (e.symm.injective h)
  have eq : ranks e i = univ.image f := by
    ext x
    simp only [ranks, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      exact ⟨(e x).2, by simp [f, ← hx]⟩
    · rintro ⟨j, rfl⟩
      simp [f]
  rw [eq, card_image_of_injective _ inj, card_fin]

lemma card_alloc (p : Fin n ≃ Fin n) (e : Fin n ≃ Fin t × Fin m) (i : Fin t) :
    (bundle_of (alloc p e) i).card = m := by
  rw [bundle_eq, card_image_of_injective _ p.injective, card_ranks]

private lemma count_eq (e : Fin n ≃ Fin t × Fin m) (i : Fin t) (j : Fin n) :
    count e i j = ((ranks e i).filter fun g => g ≤ j).card := by
  unfold count
  congr 1
  ext g
  simp [ranks, and_comm]

variable {p : Fin n ≃ Fin n} {v d : Fin n → ℝ}

private lemma sum_ranks (hd : ∀ x, v (p x) = ∑ j, if x ≤ j then d j else 0)
    (s : Finset (Fin n)) :
    ∑ x ∈ s.image p, v x = ∑ j, d j * (((s.filter fun g => g ≤ j).card) : ℝ) := by
  rw [sum_image p.injective.injOn]
  simp_rw [hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma sum_alloc (hd : ∀ x, v (p x) = ∑ j, if x ≤ j then d j else 0)
    (e : Fin n ≃ Fin t × Fin m) (i : Fin t) :
    ∑ x ∈ bundle_of (alloc p e) i, v x = ∑ j, d j * (count e i j : ℝ) := by
  rw [bundle_eq, sum_ranks hd]
  simp_rw [count_eq]

/-- Erasing the first rank removes one item from every nonempty prefix of the bundle. -/
lemma erase_alloc (hd : ∀ x, v (p x) = ∑ j, if x ≤ j then d j else 0)
    (e : Fin n ≃ Fin t × Fin m) (i : Fin t) :
    m = 0 ∨ ∃ a ∈ bundle_of (alloc p e) i,
      ∑ x ∈ (bundle_of (alloc p e) i).erase a, v x =
        ∑ j, d j * ((count e i j - 1 : ℕ) : ℝ) := by
  by_cases hm : m = 0
  · exact .inl hm
  have ne : (ranks e i).Nonempty := card_pos.mp (by rw [card_ranks]; omega)
  let b := (ranks e i).min' ne
  have hb : b ∈ ranks e i := min'_mem _ ne
  right
  rw [bundle_eq]
  refine ⟨p b, mem_image_of_mem p hb, ?_⟩
  rw [← image_erase p.injective, sum_ranks hd]
  apply sum_congr rfl
  intro j _
  rw [count_eq, filter_erase]
  by_cases h : b ≤ j
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hb, h⟩)]
  have emp : ((ranks e i).filter fun g => g ≤ j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨hg, le⟩ := mem_filter.mp hg
    exact h ((min'_le _ g hg).trans le)
  simp [emp]

end NecklaceLayer




namespace NeckHall
open Finset

/-- A perfect matching persists when the discarded entries have total mass below one. -/
theorem threshold {α β : Type*} [Fintype α] [Fintype β]
    (a : α → β → ℝ) {ε : ℝ} (hc : Fintype.card α = Fintype.card β)
    (he : 0 ≤ ε) (hs : (Fintype.card α : ℝ) * Fintype.card β * ε < 1)
    (ha : ∀ i j, 0 ≤ a i j) (hr : ∀ i, ∑ j, a i j = 1) (hq : ∀ j, ∑ i, a i j = 1) :
    ∃ e : α ≃ β, ∀ i, ε < a i (e i) := by
  classical
  have hall : ∀ s : Finset α, s.card ≤
      (univ.filter (fun j => ∃ i ∈ s, ε < a i j)).card := by
    intro s
    have hcol (j : β) : ∑ i ∈ s, a i j ≤
        (if ∃ i ∈ s, ε < a i j then (1 : ℝ) else 0) + Fintype.card α * ε := by
      by_cases h : ∃ i ∈ s, ε < a i j
      · rw [if_pos h]
        calc
          _ ≤ ∑ i, a i j := sum_le_sum_of_subset_of_nonneg (subset_univ s)
            (fun i _ _ => ha i j)
          _ ≤ _ := by rw [hq]; exact le_add_of_nonneg_right (by positivity)
      · rw [if_neg h, zero_add]
        calc
          _ ≤ ∑ _i ∈ s, ε := sum_le_sum fun i hi =>
            le_of_not_gt (fun h' => h ⟨i, hi, h'⟩)
          _ = (s.card : ℝ) * ε := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) he
    have hsum : (s.card : ℝ) ≤
        ((univ.filter (fun j => ∃ i ∈ s, ε < a i j)).card : ℝ) +
          (Fintype.card α : ℝ) * Fintype.card β * ε := by
      calc
        _ = ∑ j, ∑ i ∈ s, a i j := by rw [sum_comm]; simp [hr]
        _ ≤ ∑ j, ((if ∃ i ∈ s, ε < a i j then (1 : ℝ) else 0) +
              Fintype.card α * ε) := sum_le_sum fun j _ => hcol j
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          simp only [sum_const, nsmul_eq_mul, mul_one, card_univ]
          ring
    have hlt : (s.card : ℝ) <
        ((univ.filter (fun j => ∃ i ∈ s, ε < a i j)).card : ℝ) + 1 := by
      linarith only [hs, hsum]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  obtain ⟨f, hi, hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun i j => ε < a i j)).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hc⟩), hf⟩

/-- Length of the part of unit slot r below x. -/
private noncomputable def clip (r : ℕ) (x : ℝ) : ℝ :=
  max (x - (r : ℝ)) 0 - max (x - ((r + 1 : ℕ) : ℝ)) 0

private lemma clip_eq (r : ℕ) (x : ℝ) : clip r x = min (max (x - r) 0) 1 := by
  unfold clip
  rw [Nat.cast_add, Nat.cast_one]
  by_cases h : x ≤ (r : ℝ)
  · rw [max_eq_right (by linarith : x - (r : ℝ) ≤ 0),
        max_eq_right (by linarith : x - ((r : ℝ) + 1) ≤ 0)]
    norm_num
  · rw [max_eq_left (by linarith : 0 ≤ x - (r : ℝ))]
    by_cases h' : x ≤ (r : ℝ) + 1
    · rw [max_eq_right (by linarith : x - ((r : ℝ) + 1) ≤ 0),
          min_eq_left (by linarith : x - (r : ℝ) ≤ 1), sub_zero]
    · rw [max_eq_left (by linarith : 0 ≤ x - ((r : ℝ) + 1)),
          min_eq_right (by linarith : 1 ≤ x - (r : ℝ))]
      ring

private lemma clip_mono (r : ℕ) : Monotone (clip r) := by
  intro x y h
  rw [clip_eq, clip_eq]
  exact min_le_min (max_le_max (sub_le_sub_right h _) le_rfl) le_rfl

private lemma clip_total {m : ℕ} {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ m) :
    (∑ r : Fin m, clip r.val x) = x := by
  rw [Fin.sum_univ_eq_sum_range (fun r => clip r x) m]
  unfold clip
  rw [sum_range_sub' (fun k : ℕ => max (x - (k : ℝ)) 0)]
  simp [max_eq_left hl, max_eq_right (sub_nonpos.mpr hu)]

private lemma clip_step {x y ε : ℝ} {r : ℕ} (he : 0 ≤ ε)
    (h : ε < clip r y - clip r x) :
    x + ε < y ∧ (r : ℝ) + ε < y ∧ x + ε < (r : ℝ) + 1 := by
  have hx : 0 ≤ clip r x := by
    rw [clip_eq]
    exact le_min (le_max_right _ _) zero_le_one
  have hy : clip r y ≤ 1 := by rw [clip_eq]; exact min_le_right _ _
  have hcy : clip r y ≤ y - r := by
    have h' : clip r y ≤ max (y - r) 0 := by rw [clip_eq]; exact min_le_left _ _
    rcases max_choice (y - (r : ℝ)) 0 with ha | ha <;> linarith
  have hcx : x - r ≤ clip r x := by
    have h' : min (x - r) 1 ≤ clip r x := by
      rw [clip_eq]
      exact min_le_min (le_max_left _ _) le_rfl
    rcases min_choice (x - (r : ℝ)) 1 with ha | ha <;> linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Assign beads in the supplied order to unit slots in the recipients' cumulative masses.
The assigned bead and slot overlap by more than the threshold. -/
theorem slots {t m n : ℕ} {ε : ℝ} (z : Fin t → ℕ → ℝ) (hn : n = t * m)
    (he : 0 ≤ ε) (hs : (n : ℝ) * n * ε < 1) (hz : ∀ i, z i 0 = 0)
    (hm : ∀ i, z i n = m) (hmono : ∀ i, Monotone (z i))
    (hstep : ∀ j : Fin n, ∑ i, (z i (j.val + 1) - z i j.val) = 1) :
    ∃ e : Fin n ≃ Fin t × Fin m, ∀ j,
      let i := (e j).1
      let r : ℝ := (e j).2.val
      z i j.val + ε < z i (j.val + 1) ∧ r + ε < z i (j.val + 1) ∧
        z i j.val + ε < r + 1 := by
  let a (j : Fin n) (b : Fin t × Fin m) :=
    clip b.2.val (z b.1 (j.val + 1)) - clip b.2.val (z b.1 j.val)
  have hc : Fintype.card (Fin n) = Fintype.card (Fin t × Fin m) := by simpa using hn
  have hs' : (Fintype.card (Fin n) : ℝ) * Fintype.card (Fin t × Fin m) * ε < 1 := by
    rw [← hc, Fintype.card_fin]
    exact hs
  have ha (j : Fin n) (b : Fin t × Fin m) : 0 ≤ a j b :=
    sub_nonneg.mpr (clip_mono _ (hmono b.1 (Nat.le_succ j.val)))
  have ht (i : Fin t) (k : ℕ) (hk : k ≤ n) :
      (∑ r : Fin m, clip r.val (z i k)) = z i k :=
    clip_total ((hz i).symm.le.trans (hmono i (Nat.zero_le k)))
      ((hmono i hk).trans (hm i).le)
  have hr (j : Fin n) : ∑ b, a j b = 1 := by
    rw [Fintype.sum_prod_type, ← hstep j]
    refine sum_congr rfl fun i _ => ?_
    change (∑ r : Fin m, (clip r.val (z i (j.val + 1)) - clip r.val (z i j.val))) = _
    rw [sum_sub_distrib, ht i _ j.isLt, ht i _ j.isLt.le]
  have hq (b : Fin t × Fin m) : ∑ j, a j b = 1 := by
    let g (k : ℕ) := clip b.2.val (z b.1 k)
    change (∑ j : Fin n, (g (j.val + 1) - g j.val)) = 1
    rw [Fin.sum_univ_eq_sum_range (fun j => g (j + 1) - g j) n, sum_range_sub g]
    dsimp only [g]
    rw [hz, hm, clip_eq, clip_eq]
    have hle : (b.2.val : ℝ) + 1 ≤ m := by exact_mod_cast b.2.isLt
    have h0 : (0 : ℝ) ≤ b.2.val := by positivity
    rw [max_eq_left (by linarith : 0 ≤ (m : ℝ) - b.2.val),
        min_eq_right (by linarith : 1 ≤ (m : ℝ) - b.2.val),
        max_eq_right (by linarith : (0 : ℝ) - b.2.val ≤ 0)]
    norm_num
  obtain ⟨e, h⟩ := threshold a hc he hs' ha hr hq
  exact ⟨e, fun j => clip_step he (h j)⟩

end NeckHall




namespace NeckHall
open Finset

/-- A continuous count of unit slots, rising just before each integer. -/
noncomputable def stair (m : ℕ) (ε x : ℝ) : ℝ :=
  ∑ r : Fin m, min 1 (max 0 ((x - ((r.val : ℝ) + 1) + ε) / ε))

theorem continuous_stair (m : ℕ) (ε : ℝ) : Continuous (stair m ε) := by
  unfold stair
  refine continuous_finsetSum _ (fun r _ => ?_)
  exact continuous_const.min (continuous_const.max
    (((continuous_id.sub continuous_const).add continuous_const).div_const ε))

/-- At most one occupied slot has its right endpoint beyond the prefix. -/
private lemma stair_between {m : ℕ} {ε x : ℝ} (he : 0 < ε) (s : Finset (Fin m))
    (hin : ∀ r ∈ s, (r.val : ℝ) + ε < x)
    (hout : ∀ r ∉ s, x + ε < (r.val : ℝ) + 1) :
    stair m ε x ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ stair m ε x + 1 := by
  let w (r : Fin m) := min 1 (max 0 ((x - ((r.val : ℝ) + 1) + ε) / ε))
  have hw (r : Fin m) : 0 ≤ w r := le_min zero_le_one (le_max_left _ _)
  have hz : stair m ε x = ∑ r ∈ s, w r := by
    refine (sum_subset (s₁ := s) (s₂ := univ) (f := w) (subset_univ s) ?_).symm
    intro r _ hr
    have h : (x - ((r.val : ℝ) + 1) + ε) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hout r hr]) he.le
    unfold w
    rw [max_eq_left h, min_eq_right zero_le_one]
  rw [hz]
  constructor
  · calc
      _ ≤ ∑ _r ∈ s, (1 : ℝ) := sum_le_sum fun r _ => min_le_left _ _
      _ = _ := by simp
  have hsmall (r : Fin m) (hr : r ∈ s.filter (fun r => w r < 1)) :
      x < (r.val : ℝ) + 1 := by
    by_contra! h
    apply not_le_of_gt (mem_filter.mp hr).2
    refine le_min le_rfl (le_trans ?_ (le_max_right _ _))
    exact (le_div_iff₀ he).mpr (by linarith)
  have hone : (s.filter (fun r => w r < 1)).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have hab : (a.val : ℝ) < (b.val : ℝ) + 1 := by
      linarith [hin a (mem_filter.mp ha).1, hsmall b hb]
    have hba : (b.val : ℝ) < (a.val : ℝ) + 1 := by
      linarith [hin b (mem_filter.mp hb).1, hsmall a ha]
    have hab' : a.val < b.val + 1 := by exact_mod_cast hab
    have hba' : b.val < a.val + 1 := by exact_mod_cast hba
    exact Fin.ext (by omega)
  have hdiff : (s.card : ℝ) - (∑ r ∈ s, w r) ≤ 1 := by
    calc
      _ = ∑ r ∈ s, (1 - w r) := by rw [sum_sub_distrib]; simp
      _ ≤ ∑ r ∈ s, (if w r < 1 then (1 : ℝ) else 0) := by
        refine sum_le_sum fun r _ => ?_
        split <;> linarith [hw r]
      _ = ((s.filter (fun r => w r < 1)).card : ℝ) := by rw [← sum_filter]; simp
      _ ≤ _ := by exact_mod_cast hone
  linarith only [hdiff]

/-- The number of beads assigned to one recipient within any prefix is between
its staircase score and that score plus one. -/
theorem stair_prefix {t m n : ℕ} {ε : ℝ} (z : Fin t → ℕ → ℝ) (he : 0 < ε)
    (hmono : ∀ i, Monotone (z i)) (e : Fin n ≃ Fin t × Fin m)
    (h : ∀ j,
      let i := (e j).1
      let r : ℝ := (e j).2.val
      z i j.val + ε < z i (j.val + 1) ∧ r + ε < z i (j.val + 1) ∧
        z i j.val + ε < r + 1)
    (i : Fin t) (j : Fin n) :
    let b := (univ.filter (fun g : Fin n => g ≤ j ∧ (e g).1 = i)).card
    stair m ε (z i (j.val + 1)) ≤ (b : ℝ) ∧
      (b : ℝ) ≤ stair m ε (z i (j.val + 1)) + 1 := by
  let s := univ.filter (fun r : Fin m => e.symm (i, r) ≤ j)
  have hb : (univ.filter (fun g : Fin n => g ≤ j ∧ (e g).1 = i)).card = s.card := by
    refine card_bij (fun g _ => (e g).2) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hgj, hgi⟩ := (mem_filter.mp hg).2
      have hp : (i, (e g).2) = e g := Prod.ext hgi.symm rfl
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hp, e.symm_apply_apply]
      exact hgj
    · intro a ha b hb' hab
      exact e.injective (Prod.ext
        ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb').2.2.symm) hab)
    · intro r hr
      refine ⟨e.symm (i, r), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2, ?_⟩, ?_⟩ <;>
        simp
  dsimp only
  rw [hb]
  refine stair_between he s ?_ ?_
  · intro r hr
    have hcut := h (e.symm (i, r))
    simp only [e.apply_symm_apply] at hcut
    have hle : (e.symm (i, r)).val ≤ j.val := (mem_filter.mp hr).2
    exact lt_of_lt_of_le hcut.2.1 (hmono i (Nat.succ_le_succ hle))
  · intro r hr
    have hcut := h (e.symm (i, r))
    simp only [e.apply_symm_apply] at hcut
    have hlt : j < e.symm (i, r) := lt_of_not_ge fun hle =>
      hr (mem_filter.mpr ⟨mem_univ _, hle⟩)
    have hle : z i (j.val + 1) ≤ z i (e.symm (i, r)).val := hmono i hlt
    linarith only [hle, hcut.2.2]

end NeckHall


namespace NecklaceLayer
open Finset NeckHall
variable {n t m : ℕ}
noncomputable section

def prefixMass (p : Fin n ≃ Fin n) (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ g : Fin n, if g.val < j then x (p g) else 0

lemma prefix_inc (p : Fin n ≃ Fin n) (x : Fin n → ℝ) (j : Fin n) :
    prefixMass p x (j.val + 1) - prefixMass p x j.val = x (p j) := by
  unfold prefixMass
  rw [← sum_sub_distrib, sum_eq_single j]
  · simp
  · intro b _ h
    have ne : b.val ≠ j.val := fun e => h (Fin.ext e)
    simp [show b.val < j.val + 1 ↔ b.val < j.val by omega]
  · simp

def rating (p : Fin n ≃ Fin n) (d : Fin n → ℝ) (m : ℕ) (ε : ℝ) (x : Fin n → ℝ) :=
  ∑ j : Fin n, d j * stair m ε (prefixMass p x (j.val+1))

lemma rating_cont (p : Fin n ≃ Fin n) (d : Fin n → ℝ) (m : ℕ) (ε : ℝ) :
    Continuous (rating p d m ε) := by
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  apply (continuous_stair m ε).comp
  unfold prefixMass
  apply continuous_finsetSum
  intro g _
  by_cases h : g.val < j.val+1
  · simp only [if_pos h]; exact continuous_apply (p g)
  · simp only [if_neg h]; exact continuous_const

lemma stair_ge (m : ℕ) (ε x : ℝ) : 0 ≤ stair m ε x := by
  unfold stair
  exact sum_nonneg fun r _ => le_min zero_le_one (le_max_left _ _)

lemma rating_bound (p : Fin n ≃ Fin n) (d v : Fin n → ℝ)
    (hd : ∀ x, v (p x) = ∑ j, if x ≤ j then d j else 0)
    (hp : ∀ j, 0 ≤ d j) (hn : n = t * m) (mpos : 0 < m)
    {ε : ℝ} (he : 0 < ε) (hs : (n : ℝ)*n*ε < 1)
    (x : Fin t → Fin n → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (row : ∀ i, ∑ j, x i j = m) (col : ∀ j, ∑ i, x i j = 1) :
    ∃ σ : Fin n → Fin t, (∀ j, ε < x (σ j) j) ∧
      ∀ i, (bundle_of σ i).card = m ∧
        rating p d m ε (x i) ≤ ∑ b ∈ bundle_of σ i, v b ∧
        ∃ a ∈ bundle_of σ i, ∑ b ∈ (bundle_of σ i).erase a, v b ≤ rating p d m ε (x i) := by
  let z (i : Fin t) (r : ℕ) := prefixMass p (x i) r
  have hz (i) : z i 0 = 0 := by simp [z,prefixMass]
  have hm (i) : z i n = m := by
    simp only [z, prefixMass, Fin.isLt, if_true]
    exact (Equiv.sum_comp p (x i)).trans (row i)
  have mono (i) : Monotone (z i) := by
    intro a b hab
    unfold z prefixMass
    refine sum_le_sum fun g _ => ?_
    by_cases h : g.val < a
    · simp [h, lt_of_lt_of_le h hab]
    · rw [if_neg h]
      split <;> first | apply hx | exact le_rfl
  have hstep (j : Fin n) : ∑ i, (z i (j.val+1) - z i j.val) = 1 := by
    simp only [z,prefix_inc,col]
  obtain ⟨e,u⟩ := slots z hn he.le hs hz hm mono hstep
  refine ⟨alloc p e, ?_, fun i => ⟨card_alloc p e i, ?_, ?_⟩⟩
  · intro j
    have a := (u (p.symm j)).1
    have t := lt_sub_iff_add_lt'.mpr a
    simp only [z,prefix_inc,Equiv.apply_symm_apply] at t
    exact t
  · rw [sum_alloc hd e i]
    unfold rating
    exact sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (stair_prefix z he mono e u i j).1 (hp j)
  · obtain bad|⟨a,ha,eq⟩ := erase_alloc hd e i
    · omega
    refine ⟨a,ha,?_⟩
    rw [eq]
    unfold rating
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hp j)
    have hh : (count e i j : ℝ) ≤ stair m ε (z i (j.val+1)) + 1 :=
      (stair_prefix z he mono e u i j).2
    by_cases h : 1 ≤ count e i j
    · rw [Nat.cast_sub h, Nat.cast_one]
      exact sub_le_iff_le_add.mpr hh
    · rw [Nat.sub_eq_zero_of_le (by omega : count e i j ≤ 1), Nat.cast_zero]
      exact stair_ge _ _ _

end
end NecklaceLayer

lemma necklace_continuous_rounding {n t m : ℕ} (hn : n = t * m) (hm : 0 < m)
    (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ f : (Fin n → ℝ) → ℝ, Continuous f ∧
      ∀ x : Fin t → Fin n → ℝ, (∀ i j, 0 ≤ x i j) →
        (∀ i, ∑ j, x i j = m) → (∀ j, ∑ i, x i j = 1) →
        ∃ σ : Fin n → Fin t, (∀ j, ε < x (σ j) j) ∧
          ∀ i, (bundle_of σ i).card = m ∧ f (x i) ≤ ∑ b ∈ bundle_of σ i, v b ∧
          ∃ a ∈ bundle_of σ i, ∑ b ∈ (bundle_of σ i).erase a, v b ≤ f (x i) := by
  obtain ⟨p,d,hp,hd⟩ := NecklaceLayer.decompose v hv
  let ε : ℝ := 1 / ((n:ℝ)*n + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hs : (n:ℝ)*n*ε < 1 := by
    unfold ε
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one (by positivity : 0 < (n:ℝ)*n+1)).mpr (by linarith)
  exact ⟨ε,he,NecklaceLayer.rating p d m ε,NecklaceLayer.rating_cont p d m ε,
    NecklaceLayer.rating_bound p d v hd hp hn hm he hs⟩

namespace NeckHall
open Finset

private lemma count_except {n t : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin t)
    (x : Fin t) (hd : ∀ i ∈ s, ∀ j ∈ s, i < j → f i ≠ f j)
    (hx : ∀ i ∈ s, f i ≠ x) : s.card ≤ t - 1 := by
  have hinj : Set.InjOn f ↑s := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact (hd i hi j hj h heq).elim
    · exact h
    · exact (hd j hj i hi h heq.symm).elim
  have hsub : s.image f ⊆ univ.erase x := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨hx i hi, mem_univ _⟩
  calc
    s.card = (s.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ.erase x).card := card_le_card hsub
    _ = t - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- Without an alternating subsequence, every cut either ends the last run
of its old label or starts the first run of its new label. -/
theorem noAltBound {n t : ℕ} (ht : 1 ≤ t) (σ : Fin n → Fin t)
    (hno : ∀ a b c d : Fin n, a < b → b < c → c < d →
      σ a = σ c → σ b = σ d → σ a ≠ σ b → False) :
    open_necklace_cuts σ ≤ 2 * (t - 1) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [open_necklace_cuts]
  let left : Fin n := ⟨0, by omega⟩
  let right : Fin n := ⟨n - 1, by omega⟩
  have hlast (i : Fin n) : i ≤ right := by
    change i.val ≤ n - 1
    omega
  let cuts := univ.filter fun i : Fin n =>
    if h : i.val + 1 < n then σ i ≠ σ ⟨i.val + 1, h⟩ else false
  let nxt (i : Fin n) : Fin n := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i
  have hcut {i : Fin n} (hi : i ∈ cuts) : i < nxt i ∧ σ i ≠ σ (nxt i) := by
    have hne := (mem_filter.mp hi).2
    by_cases h : i.val + 1 < n
    · rw [dif_pos h] at hne
      unfold nxt
      rw [dif_pos h]
      exact ⟨Nat.lt_succ_self _, hne⟩
    · simp [h] at hne
  have hnxt {i j : Fin n} (hij : i < j) : nxt i ≤ j := by
    have h : i.val + 1 < n := lt_of_le_of_lt (show i.val + 1 ≤ j.val from hij) j.isLt
    unfold nxt
    rw [dif_pos h]
    exact hij
  let ends (i : Fin n) := ∀ j, i < j → σ i ≠ σ j
  let starts (i : Fin n) := ∀ j, j ≤ i → σ j ≠ σ (nxt i)
  have hsplit (i : Fin n) (hi : i ∈ cuts) : ends i ∨ starts i := by
    obtain ⟨hin, hne⟩ := hcut hi
    by_cases he : ends i
    · exact Or.inl he
    refine Or.inr ?_
    intro a hai hac
    apply he
    intro d hid hbd
    have hai' : a < i := lt_of_le_of_ne hai fun h =>
      hne ((congrArg σ h).symm.trans hac)
    have hnd : nxt i < d := lt_of_le_of_ne (hnxt hid) fun h =>
      hne (hbd.trans (congrArg σ h).symm)
    exact hno a i (nxt i) d hai' hin hnd hac hbd fun h => hne (h.symm.trans hac)
  have hcover : cuts ⊆ cuts.filter ends ∪ cuts.filter starts := by
    intro i hi
    rcases hsplit i hi with he | hs
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi, he⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi, hs⟩))
  have he : (cuts.filter ends).card ≤ t - 1 := by
    refine count_except _ σ (σ right) ?_ ?_
    · intro i hi j _ hij
      exact (mem_filter.mp hi).2 j hij
    · intro i hi
      exact (mem_filter.mp hi).2 right
        (lt_of_lt_of_le (hcut (mem_filter.mp hi).1).1 (hlast _))
  have hs : (cuts.filter starts).card ≤ t - 1 := by
    refine count_except _ (fun i => σ (nxt i)) (σ left) ?_ ?_
    · intro i _ j hj hij
      exact (mem_filter.mp hj).2 (nxt i) (hnxt hij)
    · intro i hi
      exact ((mem_filter.mp hi).2 left (Nat.zero_le i.val)).symm
  change cuts.card ≤ 2 * (t - 1)
  calc
    _ ≤ (cuts.filter ends ∪ cuts.filter starts).card := card_le_card hcover
    _ ≤ (cuts.filter ends).card + (cuts.filter starts).card := card_union_le _ _
    _ ≤ _ := by omega

end NeckHall

theorem fair_ef1_necklace_of_convex_score {n t m : ℕ} (ht : 1 ≤ t) (hn : n = t * m) (hm : 0 < m)
    (color : Fin n → Fin 1) (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (split : ∀ f : (Fin n → ℝ) → ℝ, Continuous f →
      ∃ x : Fin t → Fin n → ℝ, (∀ i j, 0 ≤ x i j) ∧
        (∀ i, ∑ j, x i j = m) ∧ (∀ j, ∑ i, x i j = 1) ∧
        (∀ i k, f (x i) = f (x k)) ∧
        ∀ σ : Fin n → Fin t, (∀ j, 0 < x (σ j) j) →
          ∀ a b c d : Fin n, a < b → b < c → c < d →
            σ a = σ c → σ b = σ d → σ a ≠ σ b → False) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*2 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  obtain ⟨ε,he,f,cf,round⟩ := necklace_continuous_rounding hn hm v hv
  obtain ⟨x,hx,r,c,e,g⟩ := split f cf
  obtain ⟨σ,use,all⟩ := round x hx r c
  have cuts := NeckHall.noAltBound ht σ (g σ (fun j => he.trans (use j)))
  refine ⟨σ,by rwa [Nat.mul_comm],?_,?_⟩
  · intro i j b
    simpa [show ∀ a, color a = b from fun _ => Subsingleton.elim _ _] using
      ((all i).1.trans (all j).1.symm)
  · intro i j
    obtain ⟨b,m,h⟩ := (all j).2.2
    exact Or.inr ⟨b,m,h.trans ((e j i).le.trans (all i).2.1)⟩
