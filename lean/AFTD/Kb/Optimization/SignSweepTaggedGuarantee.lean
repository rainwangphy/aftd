import AFTD.Prelude
import AFTD.Kb.Optimization.SignSweepGridStability
import AFTD.Kb.Optimization.SignSweepPrefixProcess
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# sign_sweep_tagged_guarantee

Topic: submodular   Node: f3d5c776f5ec

Provenance: helper lemma. OP-4635, IN-3594. Step towards refuting tightness for Algorithm 2 in arXiv:2612.43047, the question after Lemma 3.8. Finite argument in state/campaigns/op_4635_sign_sweep_sqrt_two_sub_one_tight/grid.md.

For a normalized instance with uniform independent element tags and modular lower bounds tight on tag prefixes as in SSCore.Run, the expected function value on the set of strictly positive coefficients is at least 4142135623730951/10^16.
-/

namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
def al : ℕ := 4400000000000000
def mi : ℕ := 5000000000000000
def be : ℕ := 5600000000000000
def ga : ℕ := 5871067811865475
def Ib {n : ℕ} (t : Fin n → Fin gridSize) := cut be t \ cut al t
def Cb {n : ℕ} (O : Finset (Fin n)) (t : Fin n → Fin gridSize) := Ib t ∩ Oᶜ
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
lemma Run.budget (h : Run f O T g) (hc : W f g < gridTarget) :
    gridTarget - 4*d ≤ W f g ∧ x a - 2*τ ≤ p f T a ∧
    ∀ i : ℕ, a ≤ i → x i ≤ 3/5 →
      0 ≤ p f T i + x i * v f T i - x i ∧ p f T i + x i * v f T i - x i ≤ 2*τ ∧
      |p f T i - K * x i * (1-x i)| ≤ 20*τ := by
  obtain ⟨_,_,hi⟩ := sign_sweep_prefix_process h
  exact sign_sweep_grid_stability hi hc
end
end SSCore
namespace SSCore
open Finset SSTags SSGrid SSD
open scoped BigOperators
noncomputable section

variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)}
variable {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
variable {Q D Y : Finset (Fin gridSize)} {i : ℕ}

def part (O : Finset (Fin n)) (D : Finset (Fin gridSize)) (t : Fin n → Fin gridSize) :=
  O.filter fun j => t j ∈ D

@[simp] lemma mem_part {t : Fin n → Fin gridSize} {j : Fin n} :
    j ∈ part O D t ↔ j ∈ O ∧ t j ∈ D :=
  mem_filter

lemma part_mono (h : Y ⊆ D) (O : Finset (Fin n)) (t : Fin n → Fin gridSize) :
    part O Y t ⊆ part O D t := by
  intro j hj
  exact mem_part.mpr ⟨(mem_part.mp hj).1, h (mem_part.mp hj).2⟩

lemma part_disjoint (O : Finset (Fin n)) (Q D : Finset (Fin gridSize)) (t : Fin n → Fin gridSize) :
    Disjoint (part O Q t) (part Oᶜ D t) := by
  refine disjoint_left.mpr ?_
  intro j hj hj'
  exact (mem_compl.mp (mem_part.mp hj').1) (mem_part.mp hj).1

def affineProfile (s y : ℝ) : ℝ := s + (K-1)*y - K*s*y

private lemma joint_mean (h : Run f O T g) (im : i ≤ gridSize)
    (hq : Q.card = i) (hd : D.card = i) (φ : Finset (Fin n) → ℝ) :
    (𝔼 ω, φ (part O Q (T ω) ∪ part Oᶜ D (T ω))) = 𝔼 ω, φ (cut i (T ω)) := by
  let slots : Fin n → Finset (Fin gridSize) := fun j => if j ∈ O then Q else D
  have hc (j : Fin n) : (slots j).card = i := by
    by_cases hj : j ∈ O <;> simp [slots, hj, hq, hd]
  have eq (t : Fin n → Fin gridSize) :
      part O Q t ∪ part Oᶜ D t = sample slots t := by
    ext j
    by_cases hj : j ∈ O <;> simp [slots, hj]
  calc
    _ = 𝔼 ω, φ (sample slots (T ω)) :=
      expect_congr rfl fun ω _ => congrArg φ (eq (T ω))
    _ = _ := h.uni.rule1 slots im hc φ

private lemma part_chord (h : Run f O T g) (im : i ≤ gridSize) (hq : Q.card = i) :
    x i ≤ 𝔼 ω, f (part O Q (T ω)) := by
  have eq (t : Fin n → Fin gridSize) :
      (part O Q t ∪ part Oᶜ Q t) ∩ O = part O Q t := by
    ext j
    by_cases hj : j ∈ O <;> simp [hj]
  have hm := joint_mean h im hq hq (fun S => f (S ∩ O))
  simp only [eq] at hm
  exact (h.chord im).trans_eq hm.symm

private def negB (f : Finset (Fin n) → ℝ) (O : Finset (Fin n))
    (T : Ω → Fin n → Fin gridSize) (i : ℕ) : ℝ :=
  𝔼 ω, ∑ j ∈ Oᶜ, max (-marg f j (cut i (T ω))) 0

private lemma negB_le (f : Finset (Fin n) → ℝ) (O : Finset (Fin n))
    (T : Ω → Fin n → Fin gridSize) (i : ℕ) :
    negB f O T i ≤ v f T i := by
  unfold negB v
  refine expect_le_expect fun ω _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _

private lemma part_marg_same (f : Finset (Fin n) → ℝ) (O : Finset (Fin n))
    (Q D : Finset (Fin gridSize)) (j : Fin n) (t s : Fin n → Fin gridSize)
    (eq : ∀ k, k ≠ j → t k = s k) :
    max (-marg f j (part O Q t ∪ part Oᶜ D t)) 0 =
    max (-marg f j (part O Q s ∪ part Oᶜ D s)) 0 := by
  have erase : (part O Q t ∪ part Oᶜ D t).erase j =
      (part O Q s ∪ part Oᶜ D s).erase j := by
    ext k
    by_cases hk : k = j
    · subst k
      simp
    simp [eq k hk]
  rw [← marg_erase f j (part O Q t ∪ part Oᶜ D t),
    ← marg_erase f j (part O Q s ∪ part Oᶜ D s), erase]

private lemma mean_cost (h : Run f O T g) (im : i ≤ gridSize)
    (hq : Q.card = i) (hd : D.card = i) (Y : Finset (Fin gridSize)) :
    (𝔼 ω, cost f (part O Q (T ω)) (part Oᶜ D (T ω)) (part Oᶜ Y (T ω))) =
      x Y.card * negB f O T i := by
  let w (j : Fin n) (t : Fin n → Fin gridSize) :=
    max (-marg f j (part O Q t ∪ part Oᶜ D t)) 0
  have row (t : Fin n → Fin gridSize) :
      cost f (part O Q t) (part Oᶜ D t) (part Oᶜ Y t) =
        ∑ j ∈ Oᶜ, if t j ∈ Y then w j t else 0 := by
    unfold cost
    change (∑ j ∈ (Oᶜ).filter (fun j => t j ∈ Y), w j t) = _
    rw [sum_filter]
  have frac : (Y.card : ℝ) / (gridSize : ℝ) = x Y.card := by
    norm_num [gridSize, x, d, div_eq_mul_inv]
  simp only [row, negB, expect_sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hit := h.uni.rule2 (by norm_num [gridSize] : 0 < gridSize) j Y (w j) (part_marg_same f O Q D j)
  have law : (𝔼 ω, w j (T ω)) = 𝔼 ω, max (-marg f j (cut i (T ω))) 0 :=
    joint_mean h im hq hd (fun S => max (-marg f j S) 0)
  rw [hit, frac, law]

private lemma mean_err (h : Run f O T g) (im : i ≤ gridSize)
    (hq : Q.card = i) (hd : D.card = i) :
    (𝔼 ω, err f (part O Q (T ω)) (part Oᶜ D (T ω))) =
      p f T i + (𝔼 ω, cost f (part O Q (T ω)) (part Oᶜ D (T ω)) (part Oᶜ D (T ω))) -
      (𝔼 ω, f (part O Q (T ω))) := by
  unfold err p
  rw [expect_sub_distrib, expect_add_distrib, joint_mean h im hq hd f]

theorem Run.est9 (h : Run f O T g) (ip : 0 < i) (im : i ≤ gridSize)
    (del : p f T i + x i * v f T i - x i ≤ 2*τ)
    (hq : Q.card = i) (hd : D.card = i) :
    (0 ≤ 𝔼 ω, err f (part O Q (T ω)) (part Oᶜ D (T ω))) ∧
    ((𝔼 ω, err f (part O Q (T ω)) (part Oᶜ D (T ω))) ≤ 2*τ) ∧
    (x i - p f T i ≤ 𝔼 ω, cost f (part O Q (T ω)) (part Oᶜ D (T ω)) (part Oᶜ D (T ω))) ∧
    ((𝔼 ω, cost f (part O Q (T ω)) (part Oᶜ D (T ω)) (part Oᶜ D (T ω))) ≤
      x i - p f T i + 2*τ) := by
  have nn : 0 ≤ 𝔼 ω, err f (part O Q (T ω)) (part Oᶜ D (T ω)) :=
    expect_nonneg fun ω _ => err_nonneg h.hf (part_disjoint O Q D (T ω))
  have xp : 0 < x i := by simpa only [xzero] using xmono ip
  have up : (𝔼 ω, cost f (part O Q (T ω)) (part Oᶜ D (T ω)) (part Oᶜ D (T ω))) ≤
      x i * v f T i := by
    rw [mean_cost h im hq hd D, hd]
    exact mul_le_mul_of_nonneg_left (negB_le f O T i) xp.le
  have e := mean_err h im hq hd
  have lo := part_chord h im hq
  exact ⟨nn, by linarith only [e, up, del, lo], by linarith only [e, nn, lo],
    by linarith only [up, del]⟩

private lemma interpolate {s y p₀ a₀ b₀ r₀ e₀ u₀ v₀ : ℝ}
    (sp : 0 < s) (yp : 0 ≤ y) (ys : y ≤ s)
    (close : |p₀ - K*s*(1-s)| ≤ 20*τ)
    (chord : s ≤ r₀) (budget : b₀ ≤ s - p₀ + 2*τ)
    (deficit : e₀ = p₀ + b₀ - r₀)
    (allB : b₀ = s * v₀) (someB : u₀ = y * v₀)
    (lo : r₀ - u₀ ≤ a₀) (hi : a₀ ≤ r₀ - u₀ + e₀) :
    |a₀ - affineProfile s y| ≤ 22*τ := by
  obtain ⟨lower, upper⟩ := abs_le.mp close
  have lim : s * v₀ ≤ s - p₀ + 2*τ := by linarith only [allB, budget]
  have low : s - y * v₀ ≤ a₀ := by linarith only [chord, someB, lo]
  have high : a₀ ≤ p₀ + (s-y) * v₀ := by linarith only [hi, someB, deficit, allB]
  unfold affineProfile
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ sp).mp
    linarith only [mul_le_mul_of_nonneg_left low sp.le,
      mul_le_mul_of_nonneg_left lim yp, mul_le_mul_of_nonneg_left lower yp,
      mul_le_mul_of_nonneg_right ys tpos.le]
  · apply (mul_le_mul_iff_right₀ sp).mp
    linarith only [mul_le_mul_of_nonneg_left high sp.le,
      mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr ys), mul_le_mul_of_nonneg_left upper yp,
      mul_le_mul_of_nonneg_right ys tpos.le, mul_nonneg sp.le tpos.le]

lemma extend_slots (hy : Y.card ≤ i) (im : i ≤ gridSize) :
    ∃ D : Finset (Fin gridSize), Y ⊆ D ∧ D.card = i := by
  have hi : i ≤ (univ : Finset (Fin gridSize)).card := by simpa only [card_univ, Fintype.card_fin] using im
  obtain ⟨D, yd, _, hd⟩ := exists_subsuperset_card_eq (subset_univ Y) hy hi
  exact ⟨D, yd, hd⟩

theorem Run.est10 (h : Run f O T g) (ip : 0 < i) (im : i ≤ gridSize)
    (del : p f T i + x i * v f T i - x i ≤ 2*τ)
    (close : |p f T i - K*x i*(1-x i)| ≤ 20*τ)
    (hq : Q.card = i) (hy : Y.card ≤ i) :
    |(𝔼 ω, f (part O Q (T ω) ∪ part Oᶜ Y (T ω))) - affineProfile (x i) (x Y.card)| ≤ 22*τ := by
  obtain ⟨D, yd, hd⟩ := extend_slots hy im
  let A := fun ω => part O Q (T ω)
  let B := fun ω => part Oᶜ D (T ω)
  let C := fun ω => part Oᶜ Y (T ω)
  have step (ω : Ω) := sandwich h.hf (part_disjoint O Q D (T ω)) (part_mono yd Oᶜ (T ω))
  have lo : (𝔼 ω, (f (A ω) - cost f (A ω) (B ω) (C ω))) ≤
      𝔼 ω, f (A ω ∪ C ω) := expect_le_expect fun ω _ => (step ω).1
  have hi : (𝔼 ω, f (A ω ∪ C ω)) ≤
      𝔼 ω, (f (A ω) - cost f (A ω) (B ω) (C ω) + err f (A ω) (B ω)) :=
    expect_le_expect fun ω _ => (step ω).2
  rw [expect_sub_distrib] at lo
  rw [expect_add_distrib, expect_sub_distrib] at hi
  have allB := mean_cost h im hq hd D
  rw [hd] at allB
  have xp : 0 < x i := by simpa only [xzero] using xmono ip
  exact interpolate xp (xpos Y.card) (xmono.monotone hy) close (part_chord h im hq)
    (h.est9 ip im del hq hd).2.2.2 (mean_err h im hq hd)
    allB (mean_cost h im hq hd Y) lo hi

end
end SSCore
namespace SSCore
open Finset SSTags SSGrid SSD
noncomputable section
open scoped BigOperators
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize}
    {g : Ω → Fin n → ℝ}

namespace ThreeColor

def slots (k : ℕ) : Finset (Fin gridSize) := univ.filter fun j => j.val < k
def stripe := slots be \ slots al

lemma slots_card {k : ℕ} (hk : k ≤ gridSize) : (slots k).card = k := by
  unfold slots
  rw [Fin.card_filter_val_lt, min_eq_right hk]

lemma slots_mono {k l : ℕ} (h : k ≤ l) : slots k ⊆ slots l := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩

lemma slots_part (O : Finset (Fin n)) (k : ℕ) (t : Fin n → Fin gridSize) :
    part O (slots k) t = cut k t ∩ O := by
  ext j
  simp only [mem_part,slots,mem_filter,mem_univ,true_and,mem_inter,mem_cut]
  exact and_comm

lemma stripe_part (O : Finset (Fin n)) (t : Fin n → Fin gridSize) :
    part Oᶜ stripe t = Cb O t := by
  ext j
  simp only [stripe,slots,Cb,Ib,mem_part,mem_sdiff,mem_filter,mem_univ,true_and,
    mem_inter,mem_cut]
  exact and_comm

lemma stripe_small : stripe.card ≤ a := by
  unfold stripe
  rw [card_sdiff_of_subset (slots_mono (by norm_num [al,be] : al ≤ be)),
    slots_card (by norm_num [be,gridSize] : be ≤ gridSize),slots_card (by norm_num [al,gridSize] : al ≤ gridSize)]
  norm_num [al,be,a]

lemma ag : a ≤ ga := by norm_num [a,ga]
lemma gm : ga ≤ gridSize := by norm_num [ga,gridSize]
lemma am : a ≤ gridSize := ag.trans gm
lemma aL : a ≤ al := by norm_num [a,al]
lemma Lg : al ≤ ga := by norm_num [al,ga]
lemma gtop : x ga ≤ 3/5 := by norm_num [x,ga,d]
lemma top {i : ℕ} (hi : i ≤ ga) : x i ≤ 3/5 := (xmono.monotone hi).trans gtop

private lemma cover1 {A X G : Prop} (u : A → X) (v : X → G) :
    (X ∨ A ∨ G ∧ ¬ X) ↔ G := by tauto

private lemma cover2 {H A X G : Prop} (u : A → X) (v : X → G) (w : H → A) :
    (X ∨ H ∨ G ∧ ¬ A) ↔ G := by tauto

private lemma cover3 {H A X G : Prop} (u : A → X) (v : X → G) (w : H → A) :
    ((A ∨ G ∧ ¬ X) ∨ H ∨ G ∧ ¬ A) ↔ G := by tauto

-- The three masks are obtained by omitting one of three equally sized
-- disjoint colors. Every two masks have union the full set of colors.
lemma masks :
    ∃ Y Z : Finset (Fin gridSize), Y.card = al ∧ Z.card = al ∧
      slots al ∪ Y = slots ga ∧ slots al ∪ Z = slots ga ∧ Y ∪ Z = slots ga := by
  let anchor := 2*a-al
  have hanc : anchor ≤ a := by norm_num [anchor,a,al]
  have hl := slots_mono aL
  have hg := slots_mono Lg
  have hf := slots_mono hanc
  refine ⟨slots a ∪ (slots ga \ slots al), slots anchor ∪ (slots ga \ slots a),
    ?_,?_,?_,?_,?_⟩
  · have dis : Disjoint (slots a) (slots ga \ slots al) :=
      disjoint_of_subset_left hl Finset.disjoint_sdiff
    rw [card_union_of_disjoint dis, card_sdiff_of_subset hg,
      slots_card am,slots_card gm,slots_card (Lg.trans gm)]
    norm_num [al,a,ga]
  · have dis : Disjoint (slots anchor) (slots ga \ slots a) :=
      disjoint_of_subset_left hf Finset.disjoint_sdiff
    rw [card_union_of_disjoint dis, card_sdiff_of_subset (hl.trans hg),
      slots_card (hanc.trans am),slots_card gm,slots_card am]
    norm_num [anchor,al,a,ga]
  · ext j
    simp only [mem_union,mem_sdiff]
    have h1 : j ∈ slots a → j ∈ slots al := fun hj => hl hj
    have h2 : j ∈ slots al → j ∈ slots ga := fun hj => hg hj
    exact cover1 h1 h2
  · ext j
    simp only [mem_union,mem_sdiff]
    have h1 : j ∈ slots a → j ∈ slots al := fun hj => hl hj
    have h2 : j ∈ slots al → j ∈ slots ga := fun hj => hg hj
    have h3 : j ∈ slots anchor → j ∈ slots a := fun hj => hf hj
    exact cover2 h1 h2 h3
  · ext j
    simp only [mem_union,mem_sdiff]
    have h1 : j ∈ slots a → j ∈ slots al := fun hj => hl hj
    have h2 : j ∈ slots al → j ∈ slots ga := fun hj => hg hj
    have h3 : j ∈ slots anchor → j ∈ slots a := fun hj => hf hj
    exact cover3 h1 h2 h3

lemma pair_inter {Q R : Finset (Fin gridSize)} (hq : Q.card = al) (hr : R.card = al)
    (hu : Q ∪ R = slots ga) : (Q ∩ R).card = a := by
  have h := card_union_add_card_inter Q R
  rw [hu,slots_card gm,hq,hr] at h
  have ar : ga + a = al + al := by norm_num [ga,a,al]
  exact Nat.add_left_cancel (h.trans ar.symm)

def valAt (f : Finset (Fin n) → ℝ) (O : Finset (Fin n)) (T : Ω → Fin n → Fin gridSize)
    (Q : Finset (Fin gridSize)) (Y : Ω → Finset (Fin n)) : ℝ :=
  𝔼 ω, f (part O Q (T ω) ∪ Y ω)

def rm (f : Finset (Fin n) → ℝ) (O : Finset (Fin n)) (T : Ω → Fin n → Fin gridSize)
    (P : Ω → Finset (Fin n)) (Q : Finset (Fin gridSize)) : ℝ :=
  𝔼 ω, removal f (part O Q (T ω)) (Cb O (T ω)) (P ω)

def splitAvg (f : Finset (Fin n) → ℝ) (O : Finset (Fin n)) (T : Ω → Fin n → Fin gridSize)
    (P : Ω → Finset (Fin n)) (Q : Finset (Fin gridSize)) : ℝ :=
  𝔼 ω, splitGap f (part O Q (T ω)) (Cb O (T ω)) (P ω)

lemma rm_identity (f : Finset (Fin n) → ℝ) (O : Finset (Fin n)) (T : Ω → Fin n → Fin gridSize)
    (P : Ω → Finset (Fin n)) (Q : Finset (Fin gridSize)) :
    rm f O T P Q = valAt f O T Q (fun ω => Cb O (T ω) \ P ω)
       - valAt f O T Q (fun ω => Cb O (T ω)) := by
  unfold rm removal valAt
  rw [expect_sub_distrib]

lemma gap_identity (f : Finset (Fin n) → ℝ) (O : Finset (Fin n)) (T : Ω → Fin n → Fin gridSize)
    (P : Ω → Finset (Fin n)) (Q : Finset (Fin gridSize)) :
    splitAvg f O T P Q = valAt f O T Q P + rm f O T P Q - valAt f O T Q (fun _ => ∅) := by
  simp only [splitAvg,rm,valAt,splitGap,removal,expect_sub_distrib,expect_add_distrib,union_empty]
  ring

lemma lattice_val (hf : is_submodular f) (O : Finset (Fin n))
    (T : Ω → Fin n → Fin gridSize) (Q R : Finset (Fin gridSize)) (Y : Ω → Finset (Fin n)) :
    valAt f O T (Q ∪ R) Y + valAt f O T (Q ∩ R) Y ≤
    valAt f O T Q Y + valAt f O T R Y := by
  unfold valAt
  rw [← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  have hu : part O (Q ∪ R) (T ω) ∪ Y ω =
      (part O Q (T ω) ∪ Y ω) ∪ (part O R (T ω) ∪ Y ω) := by
    ext j
    simp only [mem_union,mem_part]
    tauto
  have hi : part O (Q ∩ R) (T ω) ∪ Y ω =
      (part O Q (T ω) ∪ Y ω) ∩ (part O R (T ω) ∪ Y ω) := by
    ext j
    simp only [mem_inter,mem_union,mem_part]
    tauto
  rw [hu,hi]
  exact lattice hf _ _

variable {P : Ω → Finset (Fin n)} {Q R : Finset (Fin gridSize)}

lemma at_mask (h : Run f O T g) (hc : W f g < gridTarget)
    (hp : ∀ ω, P ω ⊆ Cb O (T ω)) {i : ℕ} (ai : a ≤ i) (ig : i ≤ ga) (hq : Q.card = i) :
    0 ≤ splitAvg f O T P Q ∧ splitAvg f O T P Q ≤ 2*τ ∧
    -(2*τ) ≤ rm f O T P Q ∧ rm f O T P Q ≤ x i - p f T i + 4*τ := by
  have ip := lt_of_lt_of_le (by norm_num [a] : 0 < a) ai
  obtain ⟨D,sd,hd⟩ := extend_slots (stripe_small.trans ai) (ig.trans gm)
  have del := ((h.budget hc).2.2 i ai (top ig)).2.1
  obtain ⟨_,he,_,hut⟩ := h.est9 ip (ig.trans gm) del hq hd
  have cd (ω : Ω) : Cb O (T ω) ⊆ part Oᶜ D (T ω) := by
    rw [← stripe_part]
    exact part_mono sd Oᶜ (T ω)
  have sp (ω : Ω) := split_bounds h.hf (part_disjoint O Q D (T ω)) (hp ω) (cd ω)
  have sb (ω : Ω) := removal_bounds h.hf (part_disjoint O Q D (T ω)) (hp ω) (cd ω)
  refine ⟨?_,?_,?_,?_⟩
  · unfold splitAvg
    exact expect_nonneg fun ω _ => (sp ω).1
  · unfold splitAvg
    refine le_trans ?_ he
    exact expect_le_expect fun ω _ => (sp ω).2
  · apply le_trans (neg_le_neg he)
    unfold rm
    rw [← expect_neg_distrib]
    exact expect_le_expect fun ω _ => (sb ω).1
  · have hm : rm f O T P Q ≤
        𝔼 ω, (cost f (part O Q (T ω)) (part Oᶜ D (T ω)) (part Oᶜ D (T ω)) +
          err f (part O Q (T ω)) (part Oᶜ D (T ω))) :=
      expect_le_expect fun ω _ => (sb ω).2
    rw [expect_add_distrib] at hm
    linarith only [hm,hut,he]

lemma at_value (h : Run f O T g) (hc : W f g < gridTarget) {Y : Finset (Fin gridSize)} (hy : Y.card ≤ a)
    {i : ℕ} (ai : a ≤ i) (ig : i ≤ ga) (hq : Q.card = i) :
    |valAt f O T Q (fun ω => part Oᶜ Y (T ω)) - affineProfile (x i) (x Y.card)| ≤ 22*τ := by
  have ip := lt_of_lt_of_le (by norm_num [a] : 0 < a) ai
  obtain ⟨_,del,close⟩ := (h.budget hc).2.2 i ai (top ig)
  exact h.est10 ip (ig.trans gm) del close hq (hy.trans ai)

lemma affine (y : ℝ) : 2*affineProfile (x al) y = affineProfile (x a) y + affineProfile (x ga) y := by
  have identity : x ga = 2*x al - x a := by norm_num [x,d,ga,al,a]
  rw [identity]
  unfold affineProfile
  ring

lemma val_gap (h : Run f O T g) (hc : W f g < gridTarget) {Y : Finset (Fin gridSize)} (hy : Y.card ≤ a)
    (hq : Q.card = al) (hr : R.card = al) (hu : Q ∪ R = slots ga) :
    valAt f O T Q (fun ω => part Oᶜ Y (T ω)) + valAt f O T R (fun ω => part Oᶜ Y (T ω)) -
      valAt f O T (Q ∩ R) (fun ω => part Oᶜ Y (T ω)) -
      valAt f O T (slots ga) (fun ω => part Oᶜ Y (T ω)) ≤ 88*τ := by
  have uq := (abs_le.mp (at_value h hc hy aL Lg hq)).2
  have ur := (abs_le.mp (at_value h hc hy aL Lg hr)).2
  have li := (abs_le.mp (at_value h hc hy le_rfl ag (pair_inter hq hr hu))).1
  have lg := (abs_le.mp (at_value h hc hy ag le_rfl (slots_card gm))).1
  linarith only [uq,ur,li,lg,affine (x Y.card)]

lemma pair_lower (h : Run f O T g) (hc : W f g < gridTarget)
    (hp : ∀ ω, P ω ⊆ Cb O (T ω))
    (hq : Q.card = al) (hr : R.card = al) (hu : Q ∪ R = slots ga) :
    -(90*τ) ≤ rm f O T P Q + rm f O T P R - rm f O T P (slots ga) := by
  have raw := lattice_val h.hf O T Q R (fun ω => Cb O (T ω) \ P ω)
  rw [hu] at raw
  have base := val_gap h hc stripe_small hq hr hu
  simp only [stripe_part] at base
  have li := (at_mask h hc hp le_rfl ag (pair_inter hq hr hu)).2.2.1
  rw [rm_identity] at li
  simp only [rm_identity]
  linarith only [raw,base,li]

lemma pair_upper (h : Run f O T g) (hc : W f g < gridTarget)
    (hp : ∀ ω, P ω ⊆ Cb O (T ω))
    (hq : Q.card = al) (hr : R.card = al) (hu : Q ∪ R = slots ga) :
    rm f O T P Q + rm f O T P R - rm f O T P (slots ga) ≤ 98*τ := by
  have raw := lattice_val h.hf O T Q R P
  rw [hu] at raw
  have base := val_gap h hc (show (∅ : Finset (Fin gridSize)).card ≤ a by simp) hq hr hu
  have empty (ω : Ω) : part Oᶜ ∅ (T ω) = ∅ := by ext j; simp
  simp only [empty] at base
  have lq := (at_mask h hc hp aL Lg hq).2.1
  have lr := (at_mask h hc hp aL Lg hr).2.1
  have lg := (at_mask h hc hp ag le_rfl (slots_card gm)).1
  obtain ⟨li,_,_,hi⟩ := at_mask h hc hp le_rfl ag (pair_inter hq hr hu)
  have start := (h.budget hc).2.1
  simp only [gap_identity] at lq lr lg li
  linarith only [raw,base,lq,lr,lg,li,hi,start]

lemma triple (h : Run f O T g) (hc : W f g < gridTarget) (hp : ∀ ω, P ω ⊆ Cb O (T ω)) :
    rm f O T P (slots ga) ≤ 2*rm f O T P (slots al) + 278*τ := by
  obtain ⟨Y,Z,hy,hz,hxy,hxz,hyz⟩ := masks
  have hx := slots_card (Lg.trans gm)
  linarith only [pair_lower h hc hp hx hy hxy, pair_lower h hc hp hx hz hxz,
    pair_upper h hc hp hy hz hyz]

lemma enlarge (h : Run f O T g) (hc : W f g < gridTarget) (hp : ∀ ω, P ω ⊆ Cb O (T ω)) :
    (𝔼 ω, removal f (cut ga (T ω) ∩ O) (cut be (T ω) ∩ Oᶜ) (P ω))
      ≤ rm f O T P (slots ga) + 2*τ := by
  have del := ((h.budget hc).2.2 ga ag gtop).2.1
  have he := (h.est9 (by norm_num [ga] : 0 < ga) gm del (slots_card gm) (slots_card gm)).2.1
  have cc (ω : Ω) : Cb O (T ω) ⊆ cut be (T ω) ∩ Oᶜ :=
    inter_subset_inter (sdiff_subset : cut be (T ω) \ cut al (T ω) ⊆ cut be (T ω))
      (Subset.refl _)
  have cd (ω : Ω) : cut be (T ω) ∩ Oᶜ ⊆ part Oᶜ (slots ga) (T ω) := by
    rw [← slots_part]
    exact part_mono (slots_mono (by norm_num [be,ga] : be ≤ ga)) Oᶜ (T ω)
  refine le_trans ?_ (add_le_add (le_refl (rm f O T P (slots ga))) he)
  unfold rm
  rw [← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  rw [← slots_part O ga]
  exact removal_extend h.hf (part_disjoint O (slots ga) (slots ga) (T ω))
    (hp ω) (cc ω) (cd ω)

end ThreeColor

open ThreeColor in
lemma Run.three (h : Run f O T g) (hc : W f g < gridTarget) (P : Ω → Finset (Fin n))
    (hp : ∀ ω, P ω ⊆ Cb O (T ω)) :
    (𝔼 ω, splitGap f (cut al (T ω) ∩ O) (Cb O (T ω)) (P ω)) ≤ 2*τ ∧
    (𝔼 ω, removal f (cut ga (T ω) ∩ O) (cut be (T ω) ∩ Oᶜ) (P ω)) ≤
      2 * (𝔼 ω, removal f (cut al (T ω) ∩ O) (Cb O (T ω)) (P ω)) + 305*τ := by
  have split := (at_mask h hc hp aL Lg (slots_card (Lg.trans gm))).2.1
  have bound := (enlarge h hc hp).trans
    (add_le_add (triple h hc hp) (le_refl (2*τ)))
  simp only [splitAvg,rm,slots_part] at split bound
  exact ⟨split,by linarith only [bound,tpos]⟩

end
end SSCore
namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
def gap (f : Finset (Fin n) → ℝ) (z : Fin n → ℝ) (S : Finset (Fin n)) :=
  f S - f ∅ - ∑ j ∈ S, z j

lemma Run.gap_pos (h : Run f O T g) (ω : Ω) (S) : 0 ≤ gap f (g ω) S := by
  unfold gap
  linarith only [h.low ω S]

lemma Run.gap_zero (h : Run f O T g) (ω : Ω) (i : ℕ) :
    gap f (g ω) (cut i (T ω)) = 0 := by
  unfold gap
  linarith only [h.tight ω i]

lemma Run.gap_sub (h : Run f O T g) (ω : Ω) (S D : Finset (Fin n)) :
    gap f (g ω) (S ∪ D) + gap f (g ω) (S ∩ D) ≤ gap f (g ω) S + gap f (g ω) D := by
  unfold gap
  have e : (∑ j ∈ S ∪ D, g ω j) + (∑ j ∈ S ∩ D, g ω j) =
      (∑ j ∈ S, g ω j) + ∑ j ∈ D, g ω j := sum_union_inter
  linarith only [lattice h.hf S D, e]

lemma Run.gap_rev (h : Run f O T g) (ω : Ω) (S : Finset (Fin n)) :
    gap (fun X => f Xᶜ) (fun j => -g ω j) S = gap f (g ω) Sᶜ := by
  simp only [gap, compl_empty, sum_neg_distrib]
  linarith only [h.full ω, sum_add_sum_compl S (g ω)]

lemma Run.insert (h : Run f O T g) (ω : Ω) (i : ℕ) {P : Finset (Fin n)}
    (hd : Disjoint (cut i (T ω)) P) :
    (∑ j ∈ P, g ω j) ≤ f (cut i (T ω) ∪ P) - f (cut i (T ω)) := by
  have z := h.low ω (cut i (T ω) ∪ P)
  rw [sum_union hd] at z
  linarith only [h.tight ω i,z]

def pay (f : Finset (Fin n) → ℝ) (g : Ω → Fin n → ℝ) (T : Ω → Fin n → Fin gridSize)
    (S : Ω → Finset (Fin n)) : ℝ := 𝔼 ω, gap f (g ω) (cut al (T ω) ∪ S ω)

lemma cut_up {i j : ℕ} (le : i ≤ j) (t : Fin n → Fin gridSize) : cut i t ⊆ cut j t :=
  fun _ hi => mem_cut.mpr ((mem_cut.mp hi).trans_le le)

lemma lo_be : al ≤ be := by norm_num [al,be]
lemma be_ga : be ≤ ga := by norm_num [be,ga]
lemma in_low (t : Fin n → Fin gridSize) : Disjoint (cut al t) (Ib t) :=
  Finset.disjoint_sdiff

lemma Run.local_step (h : Run f O T g) (hc : W f g < gridTarget)
    (P S : Ω → Finset (Fin n)) (hp : ∀ ω, P ω ⊆ Cb O (T ω))
    (hs : ∀ ω, S ω ⊆ Ib (T ω)) (hd : ∀ ω, Disjoint (S ω) (P ω))
    (hn : ∀ ω, ∀ j ∈ P ω, 0 ≤ g ω j) :
    pay f g T S ≤ pay f g T (fun ω => S ω ∪ P ω) + 310*τ := by
  let G (ω : Ω) := ∑ j ∈ P ω, g ω j
  let Z (ω : Ω) := splitGap f (cut al (T ω) ∩ O) (Cb O (T ω)) (P ω)
  let U (ω : Ω) := removal f (cut al (T ω) ∩ O) (Cb O (T ω)) (P ω)
  let V (ω : Ω) := removal f (cut ga (T ω) ∩ O) (cut be (T ω) ∩ Oᶜ) (P ω)
  have dis (ω : Ω) : Disjoint (cut al (T ω)) (P ω) :=
    disjoint_of_subset_right ((hp ω).trans inter_subset_left) (in_low _)
  have gl (ω : Ω) : G ω + 2*U ω ≤ 2*Z ω := by
    have le := (h.insert ω al (dis ω)).trans
      (block h.hf (inter_subset_left : cut al (T ω) ∩ O ⊆ cut al (T ω)) (dis ω))
    have pos : 0 ≤ G ω := sum_nonneg (fun j hj => hn ω j hj)
    change G ω ≤ _ at le
    unfold U Z removal splitGap
    linarith only [le,pos]
  have step (ω : Ω) : gap f (g ω) (cut al (T ω) ∪ S ω) -
      gap f (g ω) (cut al (T ω) ∪ (S ω ∪ P ω)) ≤ G ω + V ω := by
    let A := cut ga (T ω) ∩ O
    let B := cut be (T ω) ∩ Oᶜ
    have pa : Disjoint A (P ω) := by
      refine disjoint_left.mpr (fun j ja jp => ?_)
      exact mem_compl.mp (mem_inter.mp (hp ω jp)).2 (mem_inter.mp ja).2
    have pb : P ω ⊆ B := fun j hj => mem_inter.mpr
      ⟨(mem_sdiff.mp (mem_inter.mp (hp ω hj)).1).1,(mem_inter.mp (hp ω hj)).2⟩
    have di : Disjoint (A ∪ (B \ P ω)) (P ω) :=
      disjoint_union_left.mpr ⟨pa,sdiff_disjoint⟩
    have ds := disjoint_union_left.mpr ⟨dis ω,hd ω⟩
    have contain : cut al (T ω) ∪ S ω ⊆ A ∪ (B \ P ω) := by
      intro j hj
      have jb : j ∈ cut be (T ω) := (mem_union.mp hj).elim
        (fun e => cut_up lo_be _ e) (fun e => (mem_sdiff.mp (hs ω e)).1)
      by_cases jo : j ∈ O
      · exact mem_union_left _ (mem_inter.mpr ⟨cut_up be_ga _ jb,jo⟩)
      · exact mem_union_right _ (mem_sdiff.mpr
          ⟨mem_inter.mpr ⟨jb,mem_compl.mpr jo⟩,disjoint_left.mp ds hj⟩)
    have z := block h.hf contain di
    rw [union_assoc A, sdiff_union_of_subset pb] at z
    rw [← union_assoc, gap, gap, sum_union ds]
    change _ ≤ (∑ j ∈ P ω, g ω j) + (f (A ∪ (B \ P ω)) - f (A ∪ B))
    linarith only [z]
  obtain ⟨zc,vc⟩ := h.three hc P hp
  change (𝔼 ω, Z ω) ≤ 2*τ at zc
  change (𝔼 ω, V ω) ≤ 2 * (𝔼 ω, U ω) + 305*τ at vc
  have ga1 := expect_le_expect (s := univ) (fun ω _ => gl ω)
  have ga2 := expect_le_expect (s := univ) (fun ω _ => step ω)
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at ga1
  rw [expect_sub_distrib,expect_add_distrib] at ga2
  unfold pay
  linarith only [ga1,ga2,vc,zc,tpos]

end
end SSCore

namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
lemma rev_a (t : Fin n → Fin gridSize) : cut al (reverseTags t) = (cut be t)ᶜ := by
  rw [reverse_cut,show gridSize - al = be by norm_num [gridSize,al,be]]
  ext j
  simp

lemma rev_b (t : Fin n → Fin gridSize) : cut be (reverseTags t) = (cut al t)ᶜ := by
  rw [reverse_cut,show gridSize - be = al by norm_num [gridSize,al,be]]
  ext j
  simp

lemma rev_ib (t : Fin n → Fin gridSize) : Ib (reverseTags t) = Ib t := by
  unfold Ib
  rw [rev_a,rev_b]
  ext j
  simp [and_comm]

lemma Run.pay_rev (h : Run f O T g) (S : Ω → Finset (Fin n))
    (hs : ∀ ω, S ω ⊆ Ib (T ω)) :
    pay (fun D => f Dᶜ) (fun ω j => -g ω j) (fun ω => reverseTags (T ω))
      (fun ω => Ib (T ω) \ S ω) = pay f g T S := by
  refine expect_congr rfl (fun ω _ => ?_)
  rw [h.gap_rev,rev_a]
  congr 1
  ext j
  have e : j ∈ cut al (T ω) → j ∈ cut be (T ω) := fun p => cut_up lo_be _ p
  have u : j ∈ S ω → j ∈ cut be (T ω) := fun p => (mem_sdiff.mp (hs ω p)).1
  simp only [Ib,mem_compl,mem_union,mem_sdiff]
  tauto

lemma Run.pay_low (h : Run f O T g) (F : Ω → Finset (Fin n))
    (sel : ∀ ω j, j ∈ F ω ↔ 0 < g ω j) :
    pay f g T (fun ω => Ib (T ω) ∩ F ω) ≤ (𝔼 ω, f (F ω)) - W f g := by
  have point (ω : Ω) :
      gap f (g ω) (cut al (T ω) ∪ (Ib (T ω) ∩ F ω)) ≤
        f (F ω) - (f ∅ + ∑ j, max (g ω j) 0) := by
    have eq : cut al (T ω) ∪ (Ib (T ω) ∩ F ω) =
        cut al (T ω) ∪ (cut be (T ω) ∩ F ω) := by
      ext j
      simp only [Ib,mem_union,mem_inter,mem_sdiff]
      tauto
    have z : (∑ j, max (g ω j) 0) = ∑ j ∈ F ω, g ω j := by
      have e : F ω = univ.filter (fun j => 0 < g ω j) := by
        ext j
        simp [sel]
      rw [e,sum_filter]
      refine sum_congr rfl (fun j _ => ?_)
      split_ifs with hj
      · exact max_eq_left hj.le
      · exact max_eq_right (le_of_not_gt hj)
    rw [eq,z,← sub_sub]
    change _ ≤ gap f (g ω) (F ω)
    have l := h.gap_sub ω (cut al (T ω)) (cut be (T ω) ∩ F ω)
    have u := h.gap_sub ω (cut be (T ω)) (F ω)
    rw [h.gap_zero] at l u
    linarith only [l,u,h.gap_pos ω (cut al (T ω) ∩ (cut be (T ω) ∩ F ω)),
      h.gap_pos ω (cut be (T ω) ∪ F ω)]
  have z := expect_le_expect (s := univ) (fun ω _ => point ω)
  rw [expect_sub_distrib,expect_add_distrib,Fintype.expect_const] at z
  exact z

lemma Run.high (h : Run f O T g) (hc : W f g < gridTarget)
    (F : Ω → Finset (Fin n)) (sel : ∀ ω j, j ∈ F ω ↔ 0 < g ω j) :
    pay f g T (fun ω => Ib (T ω) ∩ O) ≤ (𝔼 ω, f (F ω)) - W f g + 620*τ := by
  let N (ω : Ω) := Ib (T ω) ∩ O
  let P (ω : Ω) := Cb O (T ω) ∩ F ω
  let P' (ω : Ω) := N ω \ F ω
  let S (ω : Ω) := Ib (T ω) \ (N ω ∪ P ω)
  have step := h.local_step hc P N (fun _ => inter_subset_left) (fun _ => inter_subset_left)
    (fun _ => disjoint_left.mpr fun _ jn jp =>
      mem_compl.mp (mem_inter.mp (mem_inter.mp jp).1).2 (mem_inter.mp jn).2)
    (fun ω j jp => ((sel ω j).mp (mem_inter.mp jp).2).le)
  have step' := h.reverse.local_step (by rw [h.wrev]; exact hc) P' S
    (by
      intro ω
      rw [Cb,rev_ib,compl_compl]
      exact sdiff_subset)
    (by intro ω; rw [rev_ib]; exact sdiff_subset)
    (by
      intro ω
      exact disjoint_left.mpr fun _ js jp =>
        (mem_sdiff.mp js).2 (mem_union_left _ (mem_sdiff.mp jp).1))
    (fun ω j jp => neg_nonneg.mpr
      (le_of_not_gt (fun e => (mem_sdiff.mp jp).2 ((sel ω j).mpr e))))
  have eq : (fun ω => S ω ∪ P' ω) = (fun ω => Ib (T ω) \ (Ib (T ω) ∩ F ω)) := by
    funext ω
    ext j
    simp only [P',N,S,P,Cb,mem_union,mem_sdiff,mem_inter,mem_compl]
    tauto
  rw [eq,h.pay_rev _ (fun _ => inter_subset_left)] at step'
  have e := h.pay_rev (fun ω => N ω ∪ P ω)
    (fun _ => union_subset inter_subset_left (inter_subset_left.trans inter_subset_left))
  unfold S at step'
  rw [e] at step'
  have fl := h.pay_low F sel
  change pay f g T N ≤ _
  linarith only [step, step', fl]

end
end SSCore

namespace SSCore
open scoped BigOperators
open Finset SSTags SSGrid SSD
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
open ThreeColor

def mix (O : Finset (Fin n)) (t : Fin n → Fin gridSize) (i j : ℕ) :=
  (cut i t ∩ O) ∪ (cut j t ∩ Oᶜ)

lemma Run.mix_bound (h : Run f O T g) (hc : W f g < gridTarget)
    {i j : ℕ} (l : a ≤ i) (r : i ≤ ga) (e : j ≤ i) :
    |(𝔼 ω, f (mix O (T ω) i j)) - affineProfile (x i) (x j)| ≤ 22*τ := by
  have ip : 0 < i := lt_of_lt_of_le (by norm_num [a] : 0 < a) l
  have im := r.trans gm
  obtain ⟨_,del,close⟩ := (h.budget hc).2.2 i l (top r)
  have eq := slots_card (e.trans im)
  have z := h.est10 ip im del close (slots_card im) (eq.trans_le e)
  simp only [slots_part, eq] at z
  exact z

lemma Run.midpoint (h : Run f O T g) (ω : Ω) :
    f (mix O (T ω) be al) - f (mix O (T ω) mi al) -
    f (mix O (T ω) be mi) + f (mix O (T ω) mi mi) ≤
    gap f (g ω) (cut al (T ω) ∪ (Ib (T ω) ∩ O)) := by
  let S := mix O (T ω) be al
  let R := cut mi (T ω)
  have self : mix O (T ω) mi mi = R := by
    ext j
    simp only [mix,R,mem_union,mem_inter,mem_compl]
    tauto
  have e : cut al (T ω) ∪ (Ib (T ω) ∩ O) = S := by
    ext j
    have p : j ∈ cut al (T ω) → j ∈ cut be (T ω) := fun q => cut_up lo_be _ q
    simp only [Ib,S,mix,mem_union,mem_inter,mem_sdiff,mem_compl]
    tauto
  have eq : S ∪ R = mix O (T ω) be mi ∧ S ∩ R = mix O (T ω) mi al := by
    constructor <;> ext j <;>
      have p : j ∈ cut al (T ω) → j ∈ cut mi (T ω) :=
        fun q => cut_up (by norm_num [al,mi] : al ≤ mi) _ q
    all_goals
      have q : j ∈ cut mi (T ω) → j ∈ cut be (T ω) :=
        fun u => cut_up (by norm_num [mi,be] : mi ≤ be) _ u
      simp only [S,R,mix,mem_union,mem_inter,mem_compl]
      tauto
  rw [self,e,← eq.1,← eq.2]
  change f S - _ - _ + f R ≤ gap f (g ω) S
  have a₀ := h.gap_pos ω (S ∪ R)
  have b₀ := h.gap_pos ω (S ∩ R)
  have r₀ : gap f (g ω) R = 0 := h.gap_zero _ _
  unfold gap at *
  have m : (∑ j ∈ S ∪ R, g ω j) + (∑ j ∈ S ∩ R, g ω j) =
      (∑ j ∈ S, g ω j) + ∑ j ∈ R, g ω j := sum_union_inter
  linarith only [a₀,b₀,r₀,m]

lemma Run.low_pay (h : Run f O T g) (hc : W f g < gridTarget) :
    36/10000 - 88*τ ≤ pay f g T (fun ω => Ib (T ω) ∩ O) := by
  have u : al ≤ mi := by norm_num [al,mi]
  have w : mi ≤ be := by norm_num [mi,be]
  have v₁ := (abs_le.mp (h.mix_bound hc (aL.trans lo_be) be_ga lo_be)).1
  have v₂ := (abs_le.mp (h.mix_bound hc (aL.trans u) (w.trans be_ga) u)).2
  have v₃ := (abs_le.mp (h.mix_bound hc (aL.trans lo_be) be_ga w)).2
  have v₄ := (abs_le.mp (h.mix_bound hc (aL.trans u) (w.trans be_ga) le_rfl)).1
  have val : (36:ℝ)/10000 ≤ affineProfile (x be) (x al) - affineProfile (x mi) (x al) -
      affineProfile (x be) (x mi) + affineProfile (x mi) (x mi) := by
    norm_num [affineProfile,x,al,be,mi,d]
    linarith only [Kbounds.1]
  have e := expect_le_expect (s := univ) (fun ω _ => h.midpoint ω)
  simp only [expect_add_distrib,expect_sub_distrib] at e
  unfold pay
  linarith only [e,v₁,v₂,v₃,v₄,val]


end
end SSCore
open Finset SSTags SSGrid SSD SSCore
open scoped BigOperators

theorem sign_sweep_tagged_guarantee {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {f : Finset (Fin n) → ℝ} {O : Finset (Fin n)} {T : Ω → Fin n → Fin gridSize} {g : Ω → Fin n → ℝ}
    (h : Run f O T g) (F : Ω → Finset (Fin n))
    (sel : ∀ ω j, j ∈ F ω ↔ 0 < g ω j) :
    gridTarget ≤ 𝔼 ω, f (F ω) := by
  have w : W f g ≤ 𝔼 ω, f (F ω) := by
    have e := h.pay_low F sel
    have nn : 0 ≤ pay f g T (fun ω => Ib (T ω) ∩ F ω) :=
      expect_nonneg (fun ω _ => h.gap_pos ω _)
    exact sub_nonneg.mp (nn.trans e)
  by_contra! fsmall
  have hc := w.trans_lt fsmall
  have e := (h.low_pay hc).trans (h.high hc F sel)
  have z := (h.budget hc).1
  unfold τ at e
  unfold d at z
  linarith only [z,e,fsmall]
