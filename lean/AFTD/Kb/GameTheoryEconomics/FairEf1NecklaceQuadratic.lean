import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceQuadraticRounding
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceQuestionSix
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceExtraCuts
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting

/-!
# fair_ef1_necklace_quadratic

Topic: fair_division   Node: 6c5fdaec17ef

Provenance: original. Related work: OP-3243, arXiv:2612.09956, Question 6.1 in Section 6.2. Refines the cubic allowance by permitting new owners only for fractional beads in the residual rounding step.

For an open necklace of n beads in k colors, a common nonnegative real valuation and an integer t at least two dividing each color count, there is an assignment to t recipients with at most (t−1)(k+1)+12t² transitions between consecutive beads. Every recipient receives the same number of beads of each color. For every ordered pair i,j the value held by i is at least the value held by j after removing at most one bead from j.
-/

set_option maxHeartbeats 800000

namespace NeckReserve
open Finset NeckRepair

lemma cuts_change {n t : ℕ} (G : Finset (Fin n)) (σ τ : Fin n → Fin t)
    (heq : ∀ b ∉ G, τ b = σ b) :
    open_necklace_cuts τ ≤ open_necklace_cuts σ + 2 * G.card := by
  let prev (b : Fin n) : Fin n := ⟨b.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  let cuts (ρ : Fin n → Fin t) := univ.filter fun i : Fin n =>
    if h : i.val + 1 < n then ρ i ≠ ρ ⟨i.val + 1, h⟩ else false
  have hsub : cuts τ ⊆ cuts σ ∪ (G ∪ G.image prev) := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    simp only [mem_union]
    by_cases hiG : i ∈ G
    · exact Or.inr (Or.inl hiG)
    by_cases h : i.val + 1 < n
    · rw [dif_pos h] at hne
      by_cases hj : (⟨i.val + 1, h⟩ : Fin n) ∈ G
      · refine Or.inr (Or.inr (mem_image.mpr ⟨_, hj, ?_⟩))
        exact Fin.ext (Nat.add_sub_cancel i.val 1)
      · refine Or.inl (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [dif_pos h]
        rw [heq i hiG, heq _ hj] at hne
        exact hne
    · simp [h] at hne
  change (cuts τ).card ≤ (cuts σ).card + 2 * G.card
  have hp : (G.image prev).card ≤ G.card := card_image_le
  calc
    _ ≤ (cuts σ ∪ (G ∪ G.image prev)).card := card_le_card hsub
    _ ≤ (cuts σ).card + (G ∪ G.image prev).card := card_union_le _ _
    _ ≤ _ := by
      have hu := card_union_le G (G.image prev)
      omega

set_option maxHeartbeats 500000
lemma active {n k t : ℕ} (color : Fin n → Fin k) (A : Finset (Fin n))
    (f : Fin n → ℝ) (q : Fin k → ℕ) (w u : ℝ) (hw : 0 ≤ w)
    (hf : ∀ b ∈ A, 0 ≤ f b ∧ f b ≤ w)
    (x : Fin t → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hcol : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ A.filter (fun b => color b = c), x i b = q c)
    (hu : ∀ i, ∑ b ∈ A, f b * x i b = u) :
    ∃ σ : Fin n → Fin t,
      (∃ G : Finset (Fin n), G.card ≤ t*(t-1) ∧ ∀ b, b ∉ G → 0 < x (σ b) b) ∧
      (∀ i c, ((part A σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i j, |load f A σ i - load f A σ j| ≤ 2 * w := by
  classical
  let N := Fintype.card ↥A
  let p : Fin N ≃ ↥A := (Fintype.equivFin ↥A).symm
  let g : Fin N → Fin n := fun r => (p r).val
  have inj : Function.Injective g := fun _ _ e => p.injective (Subtype.ext e)
  have cover : univ.image g = A := by
    ext b
    constructor
    · intro hb
      obtain ⟨r, _, rfl⟩ := mem_image.mp hb
      exact (p r).property
    · intro hb
      exact mem_image.mpr ⟨p.symm ⟨b, hb⟩, mem_univ _, by simp [g]⟩
  have quota (i : Fin t) (c : Fin k) :
      ∑ r ∈ univ.filter (fun r => color (g r) = c), x i (g r) = q c := by
    have h := hq i c
    rwa [← cover, filter_image, sum_image inj.injOn] at h
  have mass (i : Fin t) : ∑ r, f (g r) * x i (g r) = u := by
    have h := hu i
    rwa [← cover, sum_image inj.injOn] at h
  obtain ⟨τ, ⟨U,hU,hτ⟩, hc, hd⟩ := necklace_quadratic_rounding
    (fun r => color (g r)) (fun r => f (g r)) q w u hw
    (fun r => hf (g r) (p r).property) (fun i r => x i (g r))
    (fun i r => hx i (g r)) (fun r => hcol (g r)) quota mass
  have pos (b : Fin n) : ∃ i, 0 < x i b := by
    by_contra! h
    have s : ∑ i, x i b ≤ 0 := sum_nonpos fun i _ => h i
    rw [hcol] at s
    exact one_pos.not_ge s
  choose a ha using pos
  let σ (b : Fin n) := if hb : b ∈ A then τ (p.symm ⟨b, hb⟩) else a b
  have onG (r : Fin N) : σ (g r) = τ r := by simp [σ, g, (p r).property]
  have eq (i : Fin t) : part A σ i = (bundle_of τ i).image g := by
    unfold part
    rw [← cover, filter_image]
    simp only [onG, bundle_of]
  have cost (i : Fin t) : load f A σ i = ∑ r ∈ bundle_of τ i, f (g r) := by
    unfold load
    rw [eq, sum_image inj.injOn]
  refine ⟨σ, ?_, ?_, ?_⟩
  · refine ⟨U.image g,(card_image_of_injective U inj).le.trans hU,?_⟩
    intro b hbU
    by_cases hb : b ∈ A
    · obtain ⟨r, _, rfl⟩ := mem_image.mp (show b ∈ univ.image g by rwa [cover])
      rw [onG]
      exact hτ r (fun h => hbU (mem_image_of_mem g h))
    · simpa [σ, hb] using ha b
  · intro i c
    rw [eq, filter_image, card_image_of_injective _ inj]
    exact hc i c
  · intro i j
    rw [cost i, cost j]
    exact hd i j

set_option maxHeartbeats 500000
lemma initial {n k t B : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (ht : 2 ≤ t) (ci : ContinuousInput t B color)
    (A : Finset (Fin n)) (ha : Counts t color A) (w : ℝ) (hw : 0 ≤ w)
    (hwid : Wide color v A w) :
    ∃ σ : Fin n → Fin t, Fair color A σ ∧ open_necklace_cuts σ ≤ B + 2*(t*(t-1)) ∧
      ∀ i j, |load v A σ i - load v A σ j| ≤ 2 * w := by
  classical
  have base (c : Fin k) : ∃ a : ℝ, ∀ b ∈ A, color b = c →
      0 ≤ v b - a ∧ v b - a ≤ w := by
    by_cases h : (A.filter (fun b => color b = c)).Nonempty
    · obtain ⟨d, hd, least⟩ := exists_min_image _ v h
      obtain ⟨hdA, hdc⟩ := mem_filter.mp hd
      exact ⟨v d, fun b hb e => ⟨sub_nonneg.mpr (least b (mem_filter.mpr ⟨hb, e⟩)),
        hwid b hb d hdA (e.trans hdc.symm)⟩⟩
    · exact ⟨0, fun b hb e => (h ⟨b, mem_filter.mpr ⟨hb, e⟩⟩).elim⟩
  choose a ha' using base
  let f (b : Fin n) := max (v b - a (color b)) 0
  have nonneg (b : Fin n) : 0 ≤ f b := le_max_right _ _
  have eq (b : Fin n) (hb : b ∈ A) : f b = v b - a (color b) :=
    max_eq_left (ha' _ b hb rfl).1
  have hf (b : Fin n) (hb : b ∈ A) : 0 ≤ f b ∧ f b ≤ w := by
    rw [eq b hb]
    exact ha' _ b hb rfl
  obtain ⟨x, hx, hcol, hq, heq, cuts⟩ := ci A f ha nonneg
  let q (c : Fin k) := (A.filter (fun b => color b = c)).card / t
  let i₀ : Fin t := ⟨0, by omega⟩
  obtain ⟨σ, hs, hc, hd⟩ := active color A f q w (∑ b ∈ A, f b * x i₀ b)
    hw hf x hx hcol hq (fun i => heq i i₀)
  obtain ⟨G,hG,hs⟩ := hs
  have pos (b : Fin n) : ∃ i, 0 < x i b := by
    by_contra! h
    have s : ∑ i, x i b ≤ 0 := sum_nonpos fun i _ => h i
    rw [hcol] at s
    exact one_pos.not_ge s
  choose d hd' using pos
  let τ (b : Fin n) := if b ∈ G then d b else σ b
  have hτ (b : Fin n) : 0 < x (τ b) b := by
    by_cases h : b ∈ G
    · simpa [τ,h] using hd' b
    · simpa [τ,h] using hs b h
  have same (b : Fin n) (hb : b ∉ G) : σ b = τ b := by simp [τ,hb]
  refine ⟨σ, fun i j c => (hc i c).trans (hc j c).symm,
    (cuts_change G τ σ same).trans
      (Nat.add_le_add (cuts τ hτ) (Nat.mul_le_mul_left 2 hG)), ?_⟩
  have offset (i : Fin t) : (∑ b ∈ part A σ i, a (color b)) = ∑ c, (q c : ℝ) * a c := by
    calc
      _ = ∑ c, ∑ _b ∈ (part A σ i).filter (fun b => color b = c), a c := by
        simp_rw [sum_filter]
        rw [sum_comm]
        simp
      _ = _ := by simp_rw [sum_const, nsmul_eq_mul, hc]
  have shift (i : Fin t) : load f A σ i = load v A σ i - ∑ c, (q c : ℝ) * a c := by
    unfold load
    rw [← offset i, ← sum_sub_distrib]
    exact sum_congr rfl fun b hb => eq b (mem_filter.mp hb).1
  intro i j
  have h := hd i j
  rw [shift i, shift j, sub_sub_sub_cancel_right] at h
  exact h

noncomputable section

def up (w C g : ℝ) : ℝ := if C < g then w + 2*g else 0

def down (w C u : ℝ) : ℝ := if w ≤ 2*C ∧ C < u then u else 0

def charge (w C g u : ℝ) : ℝ := up w C g + down w C u

lemma up_pos {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (g : ℝ) :
    0 ≤ up w C g := by
  unfold up
  split <;> linarith

lemma down_pos {w C : ℝ} (hC : 0 ≤ C) (u : ℝ) : 0 ≤ down w C u := by
  unfold down
  split
  · next h => exact hC.trans h.2.le
  · exact le_rfl

set_option maxHeartbeats 400000
lemma charge_mono {w W C : ℝ} (hw : 0 < w) (h : w ≤ W) (hC : 0 ≤ C) (g u : ℝ) :
    charge W C g u / W ≤ charge w C g u / w := by
  have hW := hw.trans_le h
  unfold charge
  rw [add_div,add_div]
  apply add_le_add
  · unfold up
    by_cases hg : C < g
    · rw [if_pos hg, if_pos hg, div_le_div_iff₀ hW hw]
      nlinarith only [mul_nonneg (hC.trans hg.le) (sub_nonneg.mpr h)]
    · simp [hg]
  · by_cases hu : W ≤ 2*C ∧ C < u
    · have hu' := And.intro (h.trans hu.1) hu.2
      simp only [down,if_pos hu,if_pos hu']
      exact div_le_div_of_nonneg_left (hC.trans hu.2.le) hw h
    · have dz : down W C u = 0 := if_neg hu
      rw [dz,zero_div]
      exact div_nonneg (down_pos hC _) hw.le

set_option maxHeartbeats 400000
lemma charge_init {w C g u : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hg : g ≤ 2*w) (hu : u ≤ 2*w) (ht : g+u ≤ 2*w) :
    charge w C g u ≤ 5*w := by
  unfold charge up down
  by_cases e : w ≤ 2*C ∧ C < u
  · rw [if_pos e]
    split <;> linarith [e.2]
  · rw [if_neg e]
    split <;> linarith

set_option maxHeartbeats 400000
lemma charge_low {w C g u g' u' d D : ℝ} (hC : 0 ≤ C)
    (hg : C < g) (hu : u ≤ 0) (eg : g' = g-d) (eu : u' ≤ d)
    (hd : 0 ≤ d) (hdw : d ≤ w)
    (hs : w ≤ 2*C → D ≤ d)
    (hl : ¬ w ≤ 2*C → D ≤ w ∧ D ≤ 2*d) :
    charge w C g' u' + D ≤ charge w C g u := by
  have no : ¬ (w ≤ 2*C ∧ C < u) := fun h => h.2.not_ge (hu.trans hC)
  unfold charge up down
  rw [if_pos hg,if_neg no]
  by_cases small : w ≤ 2*C
  · have pay := hs small
    have paid : (if w ≤ 2*C ∧ C < u' then u' else 0) ≤ d := by
      split
      · exact eu
      · exact hd
    by_cases e : C < g'
    · rw [if_pos e]
      linarith only [paid,pay,eg]
    · rw [if_neg e]
      linarith only [paid,pay,hdw,hg,small]
  · have no' : ¬ (w ≤ 2*C ∧ C < u') := fun h => small h.1
    rw [if_neg no']
    obtain ⟨p,q⟩ := hl small
    split <;> linarith

set_option maxHeartbeats 400000
lemma charge_high {w C g u g' u' D : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hg : g' ≤ g ∨ g' ≤ C) (hu : u' ≤ u)
    (hp : D ≤ 0 ∨ (w ≤ 2*C ∧ C < u ∧ D ≤ u ∧ D ≤ u-u')) :
    charge w C g' u' + D ≤ charge w C g u := by
  have top : up w C g' ≤ up w C g := by
    by_cases he : C < g'
    · have l := hg.resolve_right he.not_ge
      simp only [up,if_pos he,if_pos (he.trans_le l)]
      linarith only [l]
    · rw [up,if_neg he]
      exact up_pos hw hC _
  have bot : down w C u' + D ≤ down w C u := by
    rcases hp with hp|⟨hs,hcu,hD,hD'⟩
    · by_cases he : w ≤ 2*C ∧ C < u'
      · have he' := And.intro he.1 (he.2.trans_le hu)
        simp only [down,if_pos he,if_pos he']
        linarith only [hu,hp]
      · rw [down,if_neg he,zero_add]
        exact hp.trans (down_pos hC _)
    · have he := And.intro hs hcu
      unfold down
      rw [if_pos he]
      split <;> linarith
  unfold charge
  linarith only [top,bot]

variable {t : ℕ}

def potential (w C : ℝ) (x : Fin t → ℝ) (i j : Fin t) : ℝ :=
  (∑ p, charge w C (x j - x p) (x p - x i)) / w

lemma potential_nonneg {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (x : Fin t → ℝ) (i j : Fin t) : 0 ≤ potential w C x i j := by
  unfold potential charge
  exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (up_pos hw hC _)
    (down_pos (w := w) hC _)) hw.le

lemma potential_mono {w W C : ℝ} (hw : 0 < w) (h : w ≤ W) (hC : 0 ≤ C)
    (x : Fin t → ℝ) (i j : Fin t) : potential W C x i j ≤ potential w C x i j := by
  unfold potential
  rw [Finset.sum_div,Finset.sum_div]
  exact sum_le_sum fun _ _ => charge_mono hw h hC _ _

set_option maxHeartbeats 400000
lemma potential_init {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (x : Fin t → ℝ) (i j : Fin t) (d : ∀ r s, |x r - x s| ≤ 2*w) :
    potential w C x i j < 5*(t:ℝ) := by
  have gap (r s) : x r - x s ≤ 2*w := (le_abs_self _).trans (d r s)
  unfold potential
  rw [div_lt_iff₀ hw]
  calc
    _ < ∑ _p : Fin t, 5*w := by
      apply sum_lt_sum
      · intro p _
        exact charge_init hw hC (gap j p) (gap p i) (by linarith only [gap j i])
      · refine ⟨j,mem_univ _,?_⟩
        have h : ¬ C < x j - x j := by linarith
        unfold charge up down
        rw [if_neg h]
        split <;> linarith [gap j i]
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

set_option maxHeartbeats 600000
lemma potential_step {x a : Fin t → ℝ} (ha : ∀ i, 0 ≤ a i)
    (rev : ∀ i j, x i < x j → a j ≤ a i)
    (b c : Fin t) (hbig : ∀ r, a r ≤ a b) (hsmall : ∀ r, a c ≤ a r)
    (i j : Fin t) {C w : ℝ} (hw : 0 < w) (wid : a b - a c = w)
    (hj : a j ≤ C) (he : C < (x j + a j) - (x i + a i)) :
    potential w C (x+a) i j + 1 ≤ potential w C x i j := by
  have hC := (ha j).trans hj
  obtain ⟨hd,ji⟩ := from_ahead rev i j hj (ha i) he
  have ij : x i < x j := by linarith only [hC,hd]
  obtain ⟨z,hz,hz'⟩ : ∃ z, x z ≤ x i ∧ a b ≤ a z := by
    rcases le_or_gt (x b) (x i) with h|h
    · exact ⟨b,h,le_rfl⟩
    · exact ⟨i,le_rfl,rev i b h⟩
  obtain ⟨y,hy,hy'⟩ : ∃ y, x j ≤ x y ∧ a y ≤ a c := by
    rcases le_or_gt (x j) (x c) with h|h
    · exact ⟨c,h,le_rfl⟩
    · exact ⟨j,le_rfl,rev c j h⟩
  let Z := if w ≤ 2*C then a b - a j else w
  let D (p : Fin t) := (if z = p then Z else 0) + (if y = p then w-Z else 0)
  have total : ∑ p, D p = w := by
    simp [D,sum_add_distrib] <;> ring
  have gain (p : Fin t) :
      charge w C ((x+a) j - (x+a) p) ((x+a) p - (x+a) i) + D p ≤
        charge w C (x j - x p) (x p - x i) := by
    simp only [Pi.add_apply]
    rcases le_or_gt (x p) (x i) with hp|hp
    · have ny : y ≠ p := by
        intro e
        rw [e] at hy
        exact ij.not_ge (hy.trans hp)
      have d := rev p j (hp.trans_lt ij)
      refine charge_low (d := a p - a j) hC ?_ (sub_nonpos.mpr hp) ?_ ?_
        (sub_nonneg.mpr d) ?_ ?_ ?_
      · linarith only [hd,hp]
      · ring
      · linarith only [hp,ji]
      · linarith only [wid,hbig p,hsmall j]
      · intro h
        simp only [D,if_neg ny,Z,if_pos h,add_zero]
        split
        · rename_i e
          rw [← e]
          linarith only [hz']
        · exact sub_nonneg.mpr d
      · intro h
        simp only [D,if_neg ny,Z,if_neg h,add_zero]
        split
        · rename_i e
          rw [← e]
          constructor
          · exact le_rfl
          · linarith only [h,hz',wid,hj,ha c]
        · constructor <;> linarith only [hw,d]
    · have nz : z ≠ p := by
        intro e
        rw [e] at hz
        exact hp.not_ge hz
      apply charge_high hw hC
      · rcases lt_or_ge (x p) (x j) with h|h
        · left; linarith only [rev p j h]
        · right; linarith only [h,hj,ha p]
      · linarith only [rev i p hp]
      · by_cases e : y = p
        · subst p
          by_cases h : w ≤ 2*C
          · right
            simp only [D,if_neg nz,if_pos (rfl : y = y),if_true,zero_add,Z,if_pos h]
            refine ⟨h,by linarith only [hd,hy],?_,?_⟩
            · linarith only [hd,hy,wid,hj,ha c]
            · linarith only [wid,ji,hy']
          · left; simp [D,nz,Z,h]
        · left; simp [D,nz,e]
  have hsum := sum_le_sum (s := univ) fun p _ => gain p
  rw [sum_add_distrib,total] at hsum
  unfold potential
  rw [← div_self hw.ne', ← add_div]
  exact div_le_div_of_nonneg_right hsum hw.le

end

set_option maxHeartbeats 650000
lemma recover {n k t B : ℕ} (color : Fin n → Fin k) (v : Fin n → ℝ)
    (ht : 2 ≤ t) (hv : ∀ r, 0 ≤ v r) (ci : ContinuousInput t B color) (L : ℕ)
    (A : Finset (Fin n)) (hA : Counts t color A) :
    ∃ σ : Fin n → Fin t, Fair color A σ ∧ open_necklace_cuts σ ≤ B + 2*(t*(t-1)) + L*(2*t) ∧
      ∀ i j C, 0 ≤ C → (∀ b ∈ part A σ j, v b ≤ C) →
        C < load v A σ j - load v A σ i →
        ∀ W, 0 < W → Wide color v A W →
          potential W C (load v A σ) i j + (L:ℝ) < 5*(t:ℝ) := by
  induction L generalizing A with
  | zero =>
    obtain ⟨w,hw,range,least,_⟩ := width color v A
    obtain ⟨σ,fair,cut,d⟩ := initial color v ht ci A hA w hw range
    refine ⟨σ,fair,by simpa using cut,?_⟩
    intro i j C hC _ _ W hW r
    have bound (i j) := (d i j).trans (mul_le_mul_of_nonneg_left (least W hW.le r)
      (by positivity : (0:ℝ) ≤ 2))
    simpa using potential_init hW hC (load v A σ) i j bound
  | succ L ih =>
    obtain ⟨w,hw,range,least,get⟩ := width color v A
    rcases hw.eq_or_lt with zero|pos
    · obtain ⟨σ,fair,cut,d⟩ := initial color v ht ci A hA w hw range
      refine ⟨σ,fair,cut.trans (Nat.le_add_right _ _),?_⟩
      intro i j C hC _ he
      have e := (le_abs_self _).trans (d j i)
      rw [← zero, mul_zero] at e
      exact (he.not_ge (e.trans hC)).elim
    obtain ⟨b,hb,c,hc,bc,eq⟩ := get pos
    obtain ⟨G,hsub,hcard,mono,bG,cG,cnt⟩ :=
      pick ht hA v hb hc bc (eq.symm ▸ pos)
    obtain ⟨σ,fair,cut,old⟩ := ih (A \ G) cnt
    let x := load v (A \ G) σ
    obtain ⟨f,rev⟩ := NeckRepair.reverse x v hcard
    let a (r : Fin t) := v (f r)
    obtain ⟨τ,full,cuts,ext⟩ := restore color v A G (color b) f σ hsub mono fair
    have loads : load v A τ = x + a := funext fun r => (ext r).2
    refine ⟨τ,full,?_,?_⟩
    · rw [Nat.succ_mul L (2*t), ← Nat.add_assoc]
      exact cuts.trans (Nat.add_le_add_right cut _)
    intro i j C hC hmax he W hW r
    rw [loads] at he ⊢
    simp only [Pi.add_apply] at he
    rw [(ext j).1] at hmax
    have hj : a j ≤ C := hmax _ (mem_insert_self _ _)
    have bad : C < x j - x i := (from_ahead (a := a) rev i j hj (hv _) he).1
    have prev := old i j C hC (fun g hg => hmax _ (mem_insert_of_mem hg)) bad w pos
      (fun g hg d hd => range g (mem_sdiff.mp hg).1 d (mem_sdiff.mp hd).1)
    let p := f.symm ⟨b,bG⟩
    let q := f.symm ⟨c,cG⟩
    have pe : a p = v b := by simp [a,p]
    have qe : a q = v c := by simp [a,q]
    have hbig (s : Fin t) : a s ≤ a p := by
      have h := range (f s) (hsub (f s).property) c hc ((mono _ (f s).property).trans bc)
      rw [pe]
      unfold a
      linarith
    have hsmall (s : Fin t) : a q ≤ a s := by
      have h := range b hb (f s) (hsub (f s).property) (mono _ (f s).property).symm
      rw [qe]
      unfold a
      linarith
    have step := potential_step (x := x) (a := a) (fun s => hv _) rev p q hbig hsmall i j pos
      (by rw [pe,qe,eq]) hj he
    have liftW := potential_mono pos (least W hW.le r) hC (x+a) i j
    change potential w C x i j + (L:ℝ) < _ at prev
    rw [Nat.cast_succ]
    linarith only [prev,step,liftW]

end NeckReserve

set_option maxHeartbeats 500000

open NeckRepair NeckReserve Finset in
theorem fair_ef1_necklace_quadratic {n t k : ℕ} (ht : 2 ≤ t)
    (color : Fin n → Fin k) (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hc : ∀ c, t ∣ (univ.filter (fun b => color b = c)).card) :
    ∃ σ : Fin n → Fin t, open_necklace_cuts σ ≤ (t-1)*(k+1) + 12*t^2 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  have ci := NeckAnswers.additive (by omega : 0 < t) color
  obtain ⟨σ,fair,cuts,bad⟩ := recover color v ht hv ci (5*t) univ hc
  have budget : open_necklace_cuts σ ≤ (t-1)*(k+1) + 12*t^2 := by
    calc
      _ ≤ (t-1)*(k+1) + 2*(t*(t-1)) + (5*t)*(2*t) := cuts
      _ ≤ (t-1)*(k+1) + 2*(t*t) + (5*t)*(2*t) := by
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (Nat.sub_le t 1))) _) _
      _ = _ := by ring
  refine ⟨σ,budget,fair,?_⟩
  intro i j
  obtain ⟨C,hC,best⟩ := exists_max_image (insert (0:ℝ) ((part univ σ j).image v)) id
    ⟨0,mem_insert_self _ _⟩
  have pos : 0 ≤ C := best 0 (mem_insert_self _ _)
  have bound : load v univ σ j - load v univ σ i ≤ C := by
    by_contra! edge
    obtain ⟨w,hw,r,_,_⟩ := width color v univ
    have hw' : 0 < w+1 := by linarith
    have hr : Wide color v univ (w+1) :=
      fun b hb c hc he => (r b hb c hc he).trans (by linarith)
    have e := bad i j C pos (fun g hg => best _ (mem_insert_of_mem (mem_image_of_mem v hg)))
      edge (w+1) hw' hr
    push_cast at e
    linarith only [e,potential_nonneg hw' pos (load v univ σ) i j]
  change (∑ b ∈ bundle_of σ j, v b) - (∑ b ∈ bundle_of σ i, v b) ≤ C at bound
  rcases mem_insert.mp hC with e|e
  · left; linarith
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp e
    change b ∈ bundle_of σ j at hb
    right
    refine ⟨b,hb,?_⟩
    rw [sum_erase_eq_sub hb]
    linarith
