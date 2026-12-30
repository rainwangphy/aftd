import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# necklace_fair_rounding_discrepancy

Topic: fair_division   Node: c76ab1da2aa2

Provenance: original. Related work: OP-3243, arXiv:2612.09956 §6.2 Question 6.1. The continuous division theorem for additive measures supplies the input outside Lean. Discrepancy and restoration arguments are new here.

For any natural n, k, t (including zero), take a color map on n beads into k colors, a nonnegative integer quota q(c) for each color, a nonnegative real number M, a real u, and bead values v between 0 and M inclusive. A fractional assignment x is a t by n matrix of nonnegative real shares. Each column sums to 1, the sum in each row over the beads of color c equals q(c), and the sum in each row of v(b) times the share of b equals u. Then there exists a map σ from the beads to the t recipients with positive original share x(σ(b),b) for every bead b. For every i and c, exactly q(c) beads in bundle_of σ i have color c. For every i,j, the absolute difference between the sums of v over bundle_of σ i and bundle_of σ j is at most 2 times the natural predecessor of t (truncated at zero) times M.
-/

namespace NecklaceQuota
open Finset

/-- One slot for each required bead at each recipient and color. -/
abbrev Slot (t : ℕ) {k : ℕ} (q : Fin k → ℕ) :=
  Fin t × (Σ c : Fin k, Fin (q c))

lemma slot_count {t k : ℕ} {q : Fin k → ℕ} (S : Finset (Slot t q)) :
    (S.card : ℝ) = ∑ i : Fin t, ∑ c : Fin k, ∑ r : Fin (q c),
      if ((i, ⟨c,r⟩) : Slot t q) ∈ S then (1 : ℝ) else 0 := by
  calc
    _ = ∑ z : Slot t q, if z ∈ S then (1 : ℝ) else 0 := by simp
    _ = _ := by simp only [Slot, Fintype.sum_prod_type, Fintype.sum_sigma]

lemma slot_fiber {t k : ℕ} (q : Fin k → ℕ) (i : Fin t) (c : Fin k) :
    (∑ z : Slot t q, if z.1 = i ∧ z.2.1 = c then (1 : ℕ) else 0) = q c := by
  simp only [Slot, Fintype.sum_prod_type, Fintype.sum_sigma, ite_and,
    sum_ite_irrel, sum_const_zero]
  simp
  simp [apply_ite Finset.card]

end NecklaceQuota

open Finset NecklaceQuota in
lemma necklace_quota_rounding {t n k : ℕ} (q : Fin k → ℕ)
    (color : Fin n → Fin k) (x : Fin t → Fin n → ℝ)
    (hx : ∀ i b, 0 ≤ x i b)
    (hb : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ Finset.univ.filter (fun b => color b = c), x i b = (q c : ℝ)) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      ∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c := by
  classical
  have mass (S : Finset (Fin n)) :
      (S.card : ℝ) = ∑ i : Fin t, ∑ c : Fin k,
        ∑ b ∈ S.filter (fun b => color b = c), x i b := by
    simp only [sum_fiberwise]
    rw [sum_comm]
    simp [hb]
  let A : Fin n → Finset (Slot t q) := fun b =>
    univ.filter fun z => color b = z.2.1 ∧ 0 < x z.1 b
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion A).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [mass, slot_count]
    refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
    by_cases h : ∃ b ∈ S, color b = c ∧ 0 < x i b
    · obtain ⟨b,bs,bc,bx⟩ := h
      have allSlots (r : Fin (q c)) : ((i,⟨c,r⟩) : Slot t q) ∈ S.biUnion A :=
        mem_biUnion.mpr ⟨b,bs,mem_filter.mpr ⟨mem_univ _,bc,bx⟩⟩
      calc
        _ ≤ ∑ b ∈ univ.filter (fun b => color b = c), x i b := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => hx i b)
          intro b h
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
        _ = (q c : ℝ) := hq i c
        _ = _ := by simp [allSlots]
    · apply le_trans (b := (0 : ℝ))
      · apply sum_nonpos
        intro b bmem
        obtain ⟨bs,bc⟩ := mem_filter.mp bmem
        exact le_of_not_gt (fun bx => h ⟨b,bs,bc,bx⟩)
      · exact sum_nonneg fun _ _ => by split <;> norm_num
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
  have size : Fintype.card (Fin n) = Fintype.card (Slot t q) := by
    apply Nat.cast_injective (R := ℝ)
    rw [← Finset.card_univ, ← Finset.card_univ, mass, slot_count]
    simp [hq]
  let e : Fin n ≃ Slot t q := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,size⟩)
  have support (b : Fin n) : color b = (e b).2.1 ∧ 0 < x (e b).1 b :=
    (mem_filter.mp (hg b)).2
  let σ : Fin n → Fin t := fun b => (e b).1
  refine ⟨σ,fun b => (support b).2,?_⟩
  intro i c
  calc
    _ = ∑ b : Fin n, if (e b).1 = i ∧ (e b).2.1 = c then (1 : ℕ) else 0 := by
      simp [bundle_of, filter_filter, σ, fun b => (support b).1]
    _ = ∑ z : Slot t q, if z.1 = i ∧ z.2.1 = c then (1 : ℕ) else 0 :=
      Equiv.sum_comp e (fun z => if z.1 = i ∧ z.2.1 = c then (1 : ℕ) else 0)
    _ = q c := slot_fiber q i c

namespace NeckBound
open Finset

private lemma by_color {n k : ℕ} (color : Fin n → Fin k) (s : Finset (Fin n))
    (f : Fin n → ℝ) :
    (∑ b ∈ s, f b) = ∑ c, ∑ b ∈ s.filter (fun b => color b = c), f b := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

/-- A rounding inside the positive support that preserves the color quotas changes
each bundle value by at most half the maximum value per fractional bead. -/
theorem discrepancy {n k t : ℕ} {M : ℝ} (color : Fin n → Fin k) (q : Fin k → ℕ)
    (v : Fin n → ℝ) (x : Fin t → Fin n → ℝ) (σ : Fin n → Fin t)
    (hM : 0 ≤ M) (hv : ∀ b, 0 ≤ v b ∧ v b ≤ M)
    (hx : ∀ i b, 0 ≤ x i b) (hcol : ∀ b, ∑ i, x i b = 1)
    (hquota : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = q c)
    (heq : ∀ i j, ∑ b, v b * x i b = ∑ b, v b * x j b)
    (hfrac : ∀ i, (univ.filter (fun b => 0 < x i b ∧ x i b < 1)).card ≤ 2 * (t - 1))
    (hcount : ∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c)
    (hsupp : ∀ b, 0 < x (σ b) b) :
    ∀ i j, |(∑ b ∈ bundle_of σ i, v b) - (∑ b ∈ bundle_of σ j, v b)| ≤
      (2 * ((t - 1 : ℕ) : ℝ)) * M := by
  let y (i : Fin t) (b : Fin n) : ℝ := if σ b = i then 1 else 0
  let frac (i : Fin t) := univ.filter (fun b => 0 < x i b ∧ x i b < 1)
  have hy (i : Fin t) (f : Fin n → ℝ) :
      (∑ b, f b * y i b) = ∑ b ∈ bundle_of σ i, f b := by
    simp [y, bundle_of, sum_filter, mul_ite, eq_comm]
  have hmass (i : Fin t) : (∑ b, y i b) = ∑ b, x i b := by
    calc
      _ = ∑ b ∈ bundle_of σ i, (1 : ℝ) := by simpa using hy i (fun _ => 1)
      _ = ∑ c, (q c : ℝ) := by
        rw [by_color color (bundle_of σ i) (fun _ => 1)]
        simp [hcount]
      _ = ∑ b, x i b := by
        rw [by_color color univ (x i)]
        simp_rw [hquota]
  have hxle (i : Fin t) (b : Fin n) : x i b ≤ 1 := by
    rw [← hcol b]
    exact single_le_sum (f := fun j => x j b) (fun j _ => hx j b) (mem_univ i)
  have hforced (i : Fin t) (b : Fin n) (h : x i b = 1) : σ b = i := by
    by_contra hne
    have hpair : x (σ b) b + x i b ≤ ∑ j, x j b := by
      calc
        _ = ∑ j ∈ ({σ b, i} : Finset (Fin t)), x j b := by simp [hne]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hx j b)
    linarith only [hpair, h, hcol b, hsupp b]
  have hfixed (i : Fin t) (b : Fin n) (hn : b ∉ frac i) : y i b = x i b := by
    unfold y
    by_cases h : σ b = i
    · rw [if_pos h]
      have hpos : 0 < x i b := by rw [← h]; exact hsupp b
      exact le_antisymm (le_of_not_gt fun hl =>
        hn (mem_filter.mpr ⟨mem_univ _, hpos, hl⟩)) (hxle i b)
    · rw [if_neg h]
      have hlt := lt_of_le_of_ne (hxle i b) (fun he => h (hforced i b he))
      exact le_antisymm (hx i b) (le_of_not_gt fun hp =>
        hn (mem_filter.mpr ⟨mem_univ _, hp, hlt⟩))
  have hbound (i : Fin t) (b : Fin n) :
      |(v b - M / 2) * (y i b - x i b)| ≤ M / 2 := by
    have hv' : |v b - M / 2| ≤ M / 2 := by
      rw [abs_le]
      constructor <;> linarith only [(hv b).1, (hv b).2]
    have hy' : |y i b - x i b| ≤ 1 := by
      rw [abs_le]
      unfold y
      split <;> constructor <;> linarith only [hx i b, hxle i b]
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hv' hy' (abs_nonneg _) (by positivity)
  have herr (i : Fin t) :
      |(∑ b ∈ bundle_of σ i, v b) - (∑ b, v b * x i b)| ≤ ((t - 1 : ℕ) : ℝ) * M := by
    let d (b : Fin n) := (v b - M / 2) * (y i b - x i b)
    have hcenter : (∑ b, M / 2 * y i b) = ∑ b, M / 2 * x i b := by
      rw [← mul_sum, ← mul_sum, hmass i]
    have hd : (∑ b ∈ bundle_of σ i, v b) - (∑ b, v b * x i b) = ∑ b, d b := by
      simp only [d, sub_mul, mul_sub, sum_sub_distrib]
      rw [hcenter, hy i v]
      ring
    have hs : (∑ b, d b) = ∑ b ∈ frac i, d b := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro b _ hb
      simp [d, hfixed i b hb]
    have hf : ((frac i).card : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hfrac i
    rw [hd, hs]
    calc
      _ ≤ ∑ b ∈ frac i, |d b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ frac i, M / 2 := sum_le_sum fun b _ => hbound i b
      _ = ((frac i).card : ℝ) * (M / 2) := by simp
      _ ≤ (2 * ((t - 1 : ℕ) : ℝ)) * (M / 2) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by ring
  intro i j
  have hi := herr i
  have hj := herr j
  rw [heq i j] at hi
  rw [abs_le] at hi hj ⊢
  rw [mul_assoc]
  constructor <;> linarith only [hi.1, hi.2, hj.1, hj.2]

end NeckBound




namespace NecklacePivot
open Finset
variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J]

noncomputable def supp (x : E → ℝ) : Finset E :=
  univ.filter fun e => x e ≠ 0

@[simp] lemma mem_supp {x : E → ℝ} {e : E} : e ∈ supp x ↔ x e ≠ 0 := by
  simp [supp]

/-- A kernel direction on positive entries would allow moving up to the first
zero entry while keeping all coordinates nonnegative. -/
lemma pivot {ok : (E → ℝ) → Prop} {x : E → ℝ} {D : Finset E}
    (hx : 0 ≤ x)
    (hmin : ∀ z, ok z → 0 ≤ z → supp z ⊆ supp x → (supp x).card ≤ (supp z).card)
    (hD : D ⊆ supp x)
    (M : (↥D → ℝ) →ₗ[ℝ] (J → ℝ))
    (hM : ∀ u, M u = 0 → ∀ c : ℝ,
      ok (fun e => x e + c * (if h : e ∈ D then u ⟨e,h⟩ else 0))) :
    D.card ≤ Fintype.card J := by
  have pos (r : ↥D) : 0 < x r.val :=
    lt_of_le_of_ne (hx r.val) (mem_supp.mp (hD r.property)).symm
  have nonpos (u : ↥D → ℝ) (hu : M u = 0) (i : ↥D) : u i ≤ 0 := by
    by_contra! hi
    obtain ⟨j, _, best⟩ := exists_max_image (univ : Finset ↥D)
      (fun r => u r / x r.val) ⟨i, mem_univ i⟩
    let a := u j / x j.val
    have ha : 0 < a := (div_pos hi (pos i)).trans_le (best i (mem_univ i))
    let z : E → ℝ := fun e => x e + (-(1 / a)) * (if h : e ∈ D then u ⟨e,h⟩ else 0)
    have feasible : ok z := hM u hu (-(1 / a))
    have onD (r : ↥D) : z r.val = x r.val - u r / a := by
      simp [z, r.property] <;> ring
    have offD (e : E) (he : e ∉ D) : z e = x e := by simp [z, he]
    have hz : 0 ≤ z := by
      intro e
      change 0 ≤ z e
      by_cases he : e ∈ D
      · let r : ↥D := ⟨e, he⟩
        change 0 ≤ z r.val
        rw [onD, sub_nonneg, div_le_iff₀ ha, mul_comm]
        exact (div_le_iff₀ (pos r)).mp (best r (mem_univ r))
      rw [offD e he]
      exact hx e
    have sub : supp z ⊆ supp x := by
      intro e he
      by_cases h : e ∈ D
      · exact hD h
      rw [mem_supp] at he ⊢
      rwa [offD e h] at he
    have zero : z j.val = 0 := by
      rw [onD, sub_eq_zero, eq_div_iff ha.ne', mul_comm]
      exact div_mul_cancel₀ _ (pos j).ne'
    have same := eq_of_subset_of_card_le sub (hmin z feasible hz sub)
    have hj : j.val ∈ supp z := by rw [same]; exact hD j.property
    exact (mem_supp.mp hj) zero
  have inj : Function.Injective M := by
    intro u v huv
    have h : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have k : M (v - u) = 0 := by rw [map_sub, huv, sub_self]
    funext i
    exact le_antisymm (sub_nonpos.mp (nonpos _ h i)) (sub_nonpos.mp (nonpos _ k i))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end NecklacePivot


namespace NecklacePivot
open Finset
noncomputable section
variable {n t k : ℕ}
abbrev Site (t n : ℕ) := Fin t × Fin n
abbrev Shares (t n : ℕ) := Site t n → ℝ
def slot (color : Fin n → Fin k) (e : Site t n) := (e.1,color e.2)
def cells (color : Fin n → Fin k) (c : Fin k) := univ.filter fun b => color b = c

def mixed (x : Shares t n) := univ.filter fun e => 0 < x e ∧ x e < 1
def exceptRow (x : Shares t n) (i : Fin t) := (mixed x).filter fun e => e.1 ≠ i
def hot (x : Shares t n) (i : Fin t) := univ.filter fun b => 0 < x (i,b) ∧ x (i,b) < 1
def Fits (color : Fin n → Fin k) (q : Fin k → ℕ) (v : Fin n → ℝ)
    (u : ℝ) (x : Shares t n) :=
  (∀ b, ∑ i, x (i,b) = 1) ∧
  (∀ i c, ∑ b ∈ cells color c, x (i,b) = q c) ∧
  (∀ i, ∑ b, v b * x (i,b) = u)

lemma unit_bound {x : Shares t n} (hx : 0 ≤ x) (col : ∀ b, ∑ i, x (i,b) = 1)
    (i : Fin t) (b : Fin n) : x (i,b) ≤ 1 := by
  have le := single_le_sum (f := fun j => x (j,b)) (s := univ)
    (fun j _ => hx (j,b)) (mem_univ i)
  exact le.trans (col b).le

lemma twin {E : Type} [DecidableEq E] {s : Finset E} {f : E → ℝ} {a : E}
    (ha : a ∈ s) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (fa : 0 < f a ∧ f a < 1)
    {q : ℕ} (hs : ∑ i ∈ s, f i = (q : ℝ)) :
    ∃ b ∈ s, b ≠ a ∧ 0 < f b ∧ f b < 1 := by
  by_contra! h
  let r := s.erase a
  have eq : ∑ i ∈ r, f i = ((r.filter (fun j => f j = 1)).card : ℝ) := by
    calc
      _ = ∑ i ∈ r, if f i = 1 then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        split
        · assumption
        · next g =>
          have t := hf i mem
          have hh := h i mem ne
          by_contra hg
          exact g (le_antisymm t.2 (hh (lt_of_le_of_ne t.1 (Ne.symm hg))))
      _ = _ := by rw [← sum_filter]; simp
  have p : (q:ℝ) = f a + ∑ i ∈ r, f i := by rw [←hs]; exact (add_sum_erase _ _ ha).symm
  rw [eq] at p
  let z := (r.filter (fun j => f j = 1)).card
  change (q:ℝ) = f a + z at p
  have l : z < q := by exact_mod_cast (show (z:ℝ) < q by linarith [fa.1])
  have g : q < z + 1 := by exact_mod_cast (show (q:ℝ) < z + 1 by linarith [fa.2])
  omega

lemma two_image {A B : Type} [DecidableEq A] [DecidableEq B]
    (D : Finset A) (f : A → B)
    (tw : ∀ e ∈ D, ∃ a ∈ D, f a = f e ∧ a ≠ e) :
    2 * (D.image f).card ≤ D.card := by
  have le : ∑ _b ∈ D.image f, 2 ≤ ∑ b ∈ D.image f, (D.filter (fun a => f a = b)).card := by
    refine sum_le_sum fun b hb => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    obtain ⟨a,ha,hf,ne⟩ := tw e he
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,hf⟩,e,mem_filter.mpr ⟨he,rfl⟩,ne⟩
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm,←card_eq_sum_card_image] using le


variable {color : Fin n → Fin k} {q : Fin k → ℕ} {v : Fin n → ℝ}
    {u : ℝ} {x : Shares t n}

lemma degree (i : Fin t) (hx : 0 ≤ x) (h : Fits color q v u x) :
    2 * ((mixed x).image Prod.snd).card ≤ (mixed x).card ∧
    2 * ((exceptRow x i).image (slot color)).card + (hot x i).card ≤ (mixed x).card := by
  have ub := unit_bound hx h.1
  constructor
  · apply two_image
    rintro ⟨j,b⟩ hmem
    have z := (mem_filter.mp hmem).2
    have sum : ∑ r, x (r,b) = ((1:ℕ):ℝ) := by simpa using h.1 b
    obtain ⟨r,_,ne,s⟩ := twin (f := fun r => x (r,b)) (mem_univ j)
      (fun r _ => ⟨hx _,ub r b⟩) z sum
    exact ⟨(r,b),mem_filter.mpr ⟨mem_univ _,s⟩,rfl,fun e => ne (congrArg Prod.fst e)⟩
  have le : 2 * ((exceptRow x i).image (slot color)).card ≤ (exceptRow x i).card := by
    apply two_image
    rintro ⟨j,b⟩ e
    obtain ⟨m,nj⟩ := mem_filter.mp e
    have z := (mem_filter.mp m).2
    have hb : b ∈ cells color (color b) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    obtain ⟨a,ha,ne,s⟩ := twin (f := fun a => x (j,a)) hb
      (fun a _ => ⟨hx _,ub j a⟩) z (h.2.1 j (color b))
    exact ⟨(j,a),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,s⟩,nj⟩,
      Prod.ext rfl (mem_filter.mp ha).2,fun e => ne (congrArg Prod.snd e)⟩
  have ce : ((mixed x).filter (fun e => ¬ e.1 ≠ i)).card = (hot x i).card := by
    have eq : ((mixed x).filter (fun e => ¬ e.1 ≠ i)) = (hot x i).image (Prod.mk i) := by
      ext ⟨j,b⟩
      simp only [mixed, hot, mem_filter, mem_image, mem_univ,true_and, not_not,Prod.mk.injEq]
      constructor
      · rintro ⟨s,rfl⟩; exact ⟨b,s,rfl,rfl⟩
      · rintro ⟨a,s,rfl,rfl⟩; exact ⟨s,rfl⟩
    rw [eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  have eq := card_filter_add_card_filter_not (s := mixed x) (fun e => e.1 ≠ i)
  rw [ce] at eq
  exact (Nat.add_le_add_right le _).trans eq.le

abbrev Act (color : Fin n → Fin k) (x : Shares t n) (i : Fin t) :=
  (↥((mixed x).image Prod.snd)) ⊕
  (↥((exceptRow x i).image (slot color))) ⊕
  (↥(univ.erase i))

def lift (D : Finset (Site t n)) (z : ↥D → ℝ) (e : Site t n) :=
  if h : e ∈ D then z ⟨e,h⟩ else 0


def linear (color : Fin n → Fin k) (v : Fin n → ℝ) (x : Shares t n) (i : Fin t) :
    (↥(mixed x) → ℝ) →ₗ[ℝ] (Act color x i → ℝ) where
  toFun z := Sum.elim
    (fun b => ∑ j, lift (mixed x) z (j,b.val))
    (Sum.elim
      (fun a => ∑ b ∈ cells color a.val.2, lift (mixed x) z (a.val.1,b))
      (fun j => ∑ b, v b * lift (mixed x) z (j.val,b)))
  map_add' := by
    intro a b
    have e (s) : lift (mixed x) (a+b) s = lift (mixed x) a s + lift (mixed x) b s := by
      unfold lift; split <;> simp
    funext u
    rcases u with j | j | j <;> simp [e, mul_add, sum_add_distrib]
  map_smul' := by
    intro c a
    have e (s) : lift (mixed x) (c • a) s = c * lift (mixed x) a s := by
      unfold lift; split <;> simp
    funext u
    rcases u with j | j | j <;>
      simp [e, smul_eq_mul, mul_sum, mul_left_comm c]

lemma promote {i : Fin t} {f : Fin t → ℝ} (s : ∑ j, f j = 0)
    (h : ∀ j, j ≠ i → f j = 0) (j : Fin t) : f j = 0 := by
  by_cases hj : j = i
  · subst j
    rwa [sum_eq_single i (fun j _ e => h j e) (by simp)] at s
  · exact h j hj

lemma kernel (i : Fin t) (p : ↥(mixed x) → ℝ)
    (hp : linear color v x i p = 0) :
    (∀ b, ∑ j, lift (mixed x) p (j,b) = 0) ∧
    (∀ j c, ∑ b ∈ cells color c, lift (mixed x) p (j,b) = 0) ∧
    (∀ j, ∑ b, v b * lift (mixed x) p (j,b) = 0) := by
  have col (b : Fin n) : ∑ j, lift (mixed x) p (j,b) = 0 := by
    by_cases hb : b ∈ (mixed x).image Prod.snd
    · exact congrFun hp (Sum.inl ⟨b,hb⟩)
    apply sum_eq_zero
    intro j _
    have hm : (j,b) ∉ mixed x := fun e => hb (mem_image_of_mem Prod.snd e)
    exact dif_neg hm
  refine ⟨col, ?_, ?_⟩
  · intro j c
    apply promote (i := i) (f := fun r => ∑ b ∈ cells color c, lift (mixed x) p (r,b)) _ _ j
    · rw [sum_comm]; exact sum_eq_zero fun b _ => col b
    · intro r hr
      by_cases h : (r,c) ∈ (exceptRow x i).image (slot color)
      · exact congrFun hp (Sum.inr (Sum.inl ⟨(r,c),h⟩))
      apply sum_eq_zero
      intro b hb
      have neg : (r,b) ∉ mixed x := by
        intro e
        exact h (mem_image.mpr ⟨(r,b),mem_filter.mpr ⟨e,hr⟩,Prod.ext rfl (mem_filter.mp hb).2⟩)
      exact dif_neg neg
  · apply promote (i := i)
    · rw [sum_comm]
      exact sum_eq_zero fun b _ => by rw [← mul_sum, col b, mul_zero]
    · intro j hj
      exact congrFun hp (Sum.inr (Sum.inr ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩))


lemma slim (i : Fin t) (hx : 0 ≤ x) (h : Fits color q v u x)
    (hmin : ∀ z : Shares t n, Fits color q v u z → 0 ≤ z → supp z ⊆ supp x →
       (supp x).card ≤ (supp z).card) : (hot x i).card ≤ 2*(t-1) := by
  have sub : mixed x ⊆ supp x := by
    intro s he
    exact mem_supp.mpr (mem_filter.mp he).2.1.ne'
  have le : (mixed x).card ≤ Fintype.card (Act color x i) := by
    apply pivot hx hmin sub (linear color v x i)
    intro z hz c
    obtain ⟨a,b,d⟩ := kernel i z hz
    change Fits color q v u (fun e => x e + c * lift (mixed x) z e)
    refine ⟨fun k => ?_,fun j k => ?_,fun j => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, a, mul_zero, add_zero, h.1]
    · rw [sum_add_distrib, ← mul_sum, b, mul_zero, add_zero, h.2.1]
    · simp only [mul_add, mul_left_comm _ c]
      rw [sum_add_distrib, ← mul_sum, d, mul_zero, add_zero, h.2.2]
  have eq : Fintype.card (Act color x i) =
      ((mixed x).image Prod.snd).card + (((exceptRow x i).image (slot color)).card + (t-1)) := by
    simp only [Act,Fintype.card_sum,Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rw [eq] at le
  obtain ⟨p,s⟩ := degree i hx h
  omega

lemma shrink (hx : 0 ≤ x) (h : Fits color q v u x) :
    ∃ y : Shares t n, 0 ≤ y ∧ Fits color q v u y ∧ supp y ⊆ supp x ∧
       ∀ i, (hot y i).card ≤ 2*(t-1) := by
  classical
  let P (r : ℕ) := ∃ z : Shares t n, Fits color q v u z ∧ 0 ≤ z ∧ supp z ⊆ supp x ∧ (supp z).card = r
  have hp : ∃ r, P r := ⟨_,x,h,hx,Subset.rfl,rfl⟩
  obtain ⟨y,hy,py,sub,sz⟩ := Nat.find_spec hp
  refine ⟨y,py,hy,sub,fun i => slim i py hy ?_⟩
  intro z hz pz sz'
  rw [sz]
  exact Nat.find_min' hp ⟨z,hz,pz,sz'.trans sub,rfl⟩

end
end NecklacePivot

open NecklacePivot Finset in
theorem necklace_fair_rounding_discrepancy {n k t : ℕ} (color : Fin n → Fin k)
    (v : Fin n → ℝ) (q : Fin k → ℕ) (M u : ℝ) (hM : 0 ≤ M)
    (hv : ∀ b, 0 ≤ v b ∧ v b ≤ M)
    (x : Fin t → Fin n → ℝ) (hx : ∀ i b, 0 ≤ x i b)
    (hcol : ∀ b, ∑ i, x i b = 1)
    (hq : ∀ i c, ∑ b ∈ univ.filter (fun b => color b = c), x i b = q c)
    (hval : ∀ i, ∑ b, v b * x i b = u) :
    ∃ σ : Fin n → Fin t, (∀ b, 0 < x (σ b) b) ∧
      (∀ i c, ((bundle_of σ i).filter (fun b => color b = c)).card = q c) ∧
      ∀ i j, |(∑ b ∈ bundle_of σ i, v b) - (∑ b ∈ bundle_of σ j, v b)| ≤
        (2 * ((t - 1 : ℕ) : ℝ)) * M := by
  let X : Shares t n := fun e => x e.1 e.2
  have pos : 0 ≤ X := fun e => hx _ _
  have eq : Fits color q v u X := ⟨hcol,hq,hval⟩
  obtain ⟨y,py,ey,sy,fy⟩ := shrink pos eq
  let Y (i : Fin t) (b : Fin n) := y (i,b)
  obtain ⟨σ,hs,hc⟩ := necklace_quota_rounding q color Y (fun i b => py (i,b)) ey.1 ey.2.1
  refine ⟨σ, ?_,hc,?_⟩
  · intro b
    have nz := mem_supp.mp (sy (mem_supp.mpr (show y (σ b,b) ≠ 0 from (hs b).ne')))
    exact lt_of_le_of_ne (hx _ _) (Ne.symm nz)
  · exact NeckBound.discrepancy color q v Y σ hM hv (fun i b => py (i,b)) ey.1 ey.2.1
      (fun i j => (ey.2.2 i).trans (ey.2.2 j).symm) fy hc hs
