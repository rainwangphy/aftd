import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# monotone_goods_four_connected_subsidy_gap

Topic: fair_division   Node: 1abe58fa80d1

Provenance: original. Related work: OP-4525, IN-2862. Limitation of the prescribed-order strengthening of the question in arXiv:2612.40813, Section 6. Experiments 80660, 80675 and 80677.

There are four real valuations on subsets of seven linearly ordered goods, each monotone under inclusion, zero on the empty set, with all single insertion gains at most one, with the following three properties. For every complete assignment σ to the four agents and nonnegative payments p eliminating all envy, if σ has interval fibers then some p(i) is at least 5/4. There is such an envy-free assignment with interval fibers and all payments at most 5/4. There is also a complete envy-free assignment with all payments between zero and 3/4 when contiguity is unrestricted. Interval fibers means that for all goods x ≤ y ≤ z, σ(x) = σ(z) implies σ(x) = σ(y). Empty bundles are allowed and the agents may occur in any order. Envy is evaluated by comparing own bundle value plus own payment with every other bundle value plus its payment.
-/

set_option maxHeartbeats 1800000
namespace SubsidySeven
open Finset
def single : Fin 4 → Fin 7 → ℕ :=
  ![![0,0,0,0,0,1,1], ![1,1,0,0,0,1,0], ![0,0,0,0,0,1,1], ![1,1,0,0,0,1,0]]
def adj : Fin 4 → Fin 7 → ℕ :=
  ![![4,2,4,2,4,5,4], ![5,4,3,3,3,4,4], ![3,3,4,3,3,5,4], ![5,3,3,4,3,4,4]]
def large : Fin 4 → ℕ := ![6,7,7,7]
def pair (i : Fin 4) (x y : Fin 7) : ℕ :=
  if x.val+1 = y.val then adj i x else if y.val+1 = x.val then adj i y else 4
def price (i : Fin 4) (S : Finset (Fin 7)) : ℕ :=
  if S.card ≤ 1 then ∑ x ∈ S, single i x
  else if S.card = 2 then ∑ x ∈ S, ∑ y ∈ S, if x < y then pair i x y else 0
  else large i
noncomputable def value (i : Fin 4) (S : Finset (Fin 7)) : ℝ := (price i S : ℝ) / 4

lemma pOne (i : Fin 4) (x : Fin 7) : price i {x} = single i x := by simp [price]

lemma pTwo (i : Fin 4) (x y : Fin 7) (hne : x ≠ y) : price i {x,y} = pair i x y := by
  have symm : ∀ j x y, pair j x y = pair j y x := by decide
  rcases lt_or_gt_of_ne hne with h|h
  · simp [price,hne,h,not_lt_of_ge h.le]
  · simp [price,hne,h,not_lt_of_ge h.le,symm i y x]

lemma pBig (i : Fin 4) (S : Finset (Fin 7)) (h : 3 ≤ S.card) :
    price i S = large i := by
  simp [price,show ¬ S.card ≤ 1 by omega,show S.card ≠ 2 by omega]

lemma step (i : Fin 4) (S : Finset (Fin 7)) (e : Fin 7) :
    price i S ≤ price i (insert e S) ∧ price i (insert e S) ≤ price i S + 4 := by
  by_cases he : e ∈ S
  · simp [insert_eq_of_mem he]
  have hcard := card_insert_of_notMem he
  by_cases h0 : S.card = 0
  · obtain rfl := card_eq_zero.mp h0
    have small : ∀ j x, single j x ≤ 1 := by decide
    rw [show insert e (∅ : Finset (Fin 7)) = {e} by simp, pOne, show price i ∅ = 0 by simp [price]]
    exact ⟨Nat.zero_le _, (small i e).trans (by decide)⟩
  by_cases h1 : S.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    rw [pOne, pTwo i e x (by simpa using he)]
    exact (show ∀ j x y, single j y ≤ pair j x y ∧ pair j x y ≤ single j y + 4 by decide) i e x
  rw [pBig i _ (by omega : 3 ≤ (insert e S).card)]
  by_cases h2 : S.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    rw [pTwo i x y hxy]
    exact (show ∀ j x y, pair j x y ≤ large j ∧ large j ≤ pair j x y + 4 by decide) i x y
  rw [pBig i S (by omega)]
  omega

lemma ok (i : Fin 4) : is_monotone_valuation (value i) ∧ value i ∅ = 0 ∧
    ∀ S e, value i (insert e S) - value i S ≤ 1 := by
  have zero : value i ∅ = 0 := by simp [value,price]
  refine ⟨⟨zero.ge,?_⟩,zero,?_⟩
  · intro S T h
    have aux (R : Finset (Fin 7)) : price i S ≤ price i (S ∪ R) := by
      induction R using Finset.induction_on with
      | empty => simp
      | @insert x t _ ih =>
        rw [Finset.union_insert]
        exact ih.trans (step _ _ _).1
    have hx := aux T
    rw [union_eq_right.mpr h] at hx
    unfold value
    gcongr
  · intro S e
    have h : (price i (insert e S) : ℝ) ≤ (price i S : ℝ) + 4 := by exact_mod_cast (step i S e).2
    unfold value
    linarith

def shape : Fin 4 → Fin 7 → Fin 4 :=
  ![![0,1,1,2,2,3,3], ![0,0,1,2,2,3,3], ![0,0,1,1,2,3,3], ![0,0,1,1,2,2,3]]
def ev : Fin 4 → Fin 7 := ![0,2,4,6]

lemma classify (σ : Fin 7 → Fin 4)
    (h : ∀ x y : Fin 7, x.val + 1 < y.val → σ x ≠ σ y) :
    ∃ (π : Equiv.Perm (Fin 4)) (k : Fin 4), ∀ e, σ e = π (shape k e) := by
  have hi : Function.Injective (fun i => σ (ev i)) := by
    intro i j he
    have sep : ∀ a b, a ≠ b → (ev a).val+1 < (ev b).val ∨
        (ev b).val+1 < (ev a).val := by decide
    by_contra ne
    rcases sep i j ne with u|u
    · exact h _ _ u he
    · exact h _ _ u he.symm
  let π := Equiv.ofBijective (fun i => σ (ev i)) (Finite.injective_iff_bijective.mp hi)
  let f := fun e => π.symm (σ e)
  have same (i : Fin 4) : f (ev i) = i := π.symm_apply_apply _
  have sep (x y : Fin 7) (hh : x.val + 1 < y.val) : f x ≠ f y :=
    fun hx => h x y hh (π.symm.injective hx)
  have ex : ∀ a b c : Fin 4, a ≠ 2 → a ≠ 3 → b ≠ 0 → b ≠ 3 → c ≠ 0 → c ≠ 1 →
      a ≠ b → b ≠ c → ∃ k, a = shape k 1 ∧ b = shape k 3 ∧ c = shape k 5 := by decide
  have e0 : f 0 = 0 := same 0
  have e2 : f 2 = 1 := same 1
  have e4 : f 4 = 2 := same 2
  have e6 : f 6 = 3 := same 3
  obtain ⟨k,h1,h3,h5⟩ := ex (f 1) (f 3) (f 5)
    (e4 ▸ sep 1 4 (by decide)) (e6 ▸ sep 1 6 (by decide))
    (e0 ▸ (sep 0 3 (by decide)).symm) (e6 ▸ sep 3 6 (by decide))
    (e0 ▸ (sep 0 5 (by decide)).symm) (e2 ▸ (sep 2 5 (by decide)).symm)
    (sep 1 3 (by decide)) (sep 3 5 (by decide))
  refine ⟨π,k,fun e => ?_⟩
  apply π.symm.injective
  rw [π.symm_apply_apply]
  change f e = shape k e
  have fixed : ∀ i j, shape i (ev j) = j := by decide
  fin_cases e
  · exact e0.trans (fixed k 0).symm
  · exact h1
  · exact e2.trans (fixed k 1).symm
  · exact h3
  · exact e4.trans (fixed k 2).symm
  · exact h5
  · exact e6.trans (fixed k 3).symm

lemma shortBundle (σ : Fin 7 → Fin 4) : ∃ i, (bundle_of σ i).card ≤ 1 := by
  have h : ∑ i, (bundle_of σ i).card = 7 := by
    unfold bundle_of
    rw [← card_eq_sum_card_fiberwise (f := σ) (fun _ _ => mem_univ _)]
    simp
  rw [Fin.sum_univ_four] at h
  by_contra! h'
  have := h' 0
  have := h' 1
  have := h' 2
  have := h' 3
  omega

lemma shortValue (i : Fin 4) (S : Finset (Fin 7)) (hs : S.card ≤ 1) : price i S ≤ 1 := by
  by_cases h : S.card = 0
  · simp [card_eq_zero.mp h,price]
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  rw [pOne]
  exact (show ∀ j x, single j x ≤ 1 by decide) _ _

lemma need (σ : Fin 7 → Fin 4) (p : Fin 4 → ℝ) (hef : is_envy_free_with_subsidy value σ p)
    (small : ∀ i, p i < 5/4) (hc : ∀ x y z : Fin 7, x ≤ y → y ≤ z → σ x = σ z → σ x = σ y) :
    ∀ x y : Fin 7, x.val + 1 < y.val → σ x ≠ σ y := by
  intro x y h equal
  let z : Fin 7 := ⟨x.val+1,by omega⟩
  have xz : x < z := by change x.val < x.val+1; omega
  have zy : z < y := h
  have size : 3 ≤ (bundle_of σ (σ x)).card := by
    have incl : ({x,z,y} : Finset (Fin 7)) ⊆ bundle_of σ (σ x) := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases ha with rfl|rfl|rfl
      · rfl
      · exact (hc _ _ _ xz.le zy.le equal).symm
      · exact equal.symm
    simpa [xz.ne,zy.ne,(xz.trans zy).ne] using card_le_card incl
  obtain ⟨i,hi⟩ := shortBundle σ
  have big : (6:ℝ) ≤ price i (bundle_of σ (σ x)) := by
    rw [pBig i _ size]
    exact_mod_cast (show ∀ j, 6 ≤ large j by decide) i
  have little : (price i (bundle_of σ i) : ℝ) ≤ 1 := by exact_mod_cast shortValue i _ hi
  have H := hef.2 i (σ x)
  unfold value at H
  linarith only [H, little, big, hef.1 (σ x), small i]

def u : Fin 4 → Fin 4 → ℕ := ![![0,1,0,1], ![0,0,0,0], ![0,0,0,0], ![1,0,1,0]]
def q : Fin 4 → Fin 4 → ℕ := ![![0,3,3,5], ![5,0,4,5], ![5,4,0,5], ![5,3,3,0]]
def dup : Fin 4 → Fin 4 → Fin 4 := ![![3,1,3,2], ![3,0,3,2], ![1,0,3,0], ![2,0,1,0]]
def target : Fin 4 → Fin 4 := ![3,3,0,0]
def w (k i j : Fin 4) := price i (bundle_of (shape k) j)

lemma dualBound : ∀ k i j, w k i j ≤ u k i + q k j := by decide
lemma dupGain : ∀ k, (∑ i, u k i) + (∑ j, q k j) + 5 ≤ ∑ i, w k i (dup k i) := by
  simp only [Fin.sum_univ_four]
  decide

lemma pay (k : Fin 4) (r : Fin 4 → ℝ) : (∑ i, r (dup k i)) + r k = (∑ i, r i) + r (target k) := by
  fin_cases k <;> simp [Fin.sum_univ_four,dup,target] <;> ring

lemma lower (σ : Fin 7 → Fin 4) (p : Fin 4 → ℝ) (hef : is_envy_free_with_subsidy value σ p)
    (hc : ∀ x y z : Fin 7, x ≤ y → y ≤ z → σ x = σ z → σ x = σ y) : ∃ i, 5/4 ≤ p i := by
  by_contra! small
  obtain ⟨π,k,h⟩ := classify σ (need σ p hef small hc)
  have eq (i j : Fin 4) : value i (bundle_of σ (π j)) = (w k i j : ℝ) / 4 := by
    have e : bundle_of σ (π j) = bundle_of (shape k) j := by
      ext x
      simp [bundle_of,h]
    rw [e]
    rfl
  have le : (∑ i, value i (bundle_of σ i)) ≤
      (∑ i, (u k i : ℝ)/4) + ∑ j, (q k j : ℝ)/4 := by
    rw [← Equiv.sum_comp π.symm (fun j => (q k j : ℝ)/4), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have bound : (w k i (π.symm i) : ℝ) ≤ (u k i : ℝ) + q k (π.symm i) := by
      exact_mod_cast dualBound k i (π.symm i)
    have E := eq i (π.symm i)
    rw [π.apply_symm_apply] at E
    linarith only [bound,E]
  have gain : (∑ i, (u k i : ℝ)) + (∑ j, (q k j : ℝ)) + 5 ≤ ∑ i, (w k i (dup k i) : ℝ) := by
    exact_mod_cast dupGain k
  have en := Finset.sum_le_sum (s := Finset.univ) fun i _ => hef.2 i (π (dup k i))
  simp only [eq, Finset.sum_add_distrib] at en
  have ep := pay k (fun j => p (π j))
  rw [Equiv.sum_comp π p] at ep
  simp only [← Finset.sum_div] at le en
  linarith only [gain, le, en, ep, hef.1 (π (target k)), small (π k)]

def line : Fin 7 → Fin 4 := ![0,1,1,3,3,2,2]
def linePay : Fin 4 → ℕ := ![5,2,0,2]
def free : Fin 7 → Fin 4 := ![0,1,0,1,2,3,2]
def freePay : Fin 4 → ℕ := ![0,0,0,3]

lemma feasible (σ : Fin 7 → Fin 4) (p : Fin 4 → ℕ) (b : ℕ)
    (h : ∀ i j, price i (bundle_of σ j) + p j ≤ price i (bundle_of σ i) + p i)
    (hp : ∀ i, p i ≤ b) :
    is_envy_free_with_subsidy value σ (fun i => (p i : ℝ) / 4) ∧
      ∀ i, (p i : ℝ)/4 ≤ (b : ℝ)/4 := by
  refine ⟨⟨fun i => by positivity, ?_⟩, ?_⟩
  · intro i j
    unfold value
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h i j) (by norm_num)
  · intro i
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp i) (by norm_num)

end SubsidySeven

theorem monotone_goods_four_connected_subsidy_gap :
    ∃ v : Fin 4 → Finset (Fin 7) → ℝ,
      (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
        ∀ (S : Finset (Fin 7)) (e : Fin 7), v i (insert e S) - v i S ≤ 1) ∧
      (∀ (σ : Fin 7 → Fin 4) (p : Fin 4 → ℝ), is_envy_free_with_subsidy v σ p →
        (∀ x y z : Fin 7, x ≤ y → y ≤ z → σ x = σ z → σ x = σ y) →
        ∃ i, 5/4 ≤ p i) ∧
      (∃ (σ : Fin 7 → Fin 4) (p : Fin 4 → ℝ), is_envy_free_with_subsidy v σ p ∧
        (∀ x y z : Fin 7, x ≤ y → y ≤ z → σ x = σ z → σ x = σ y) ∧
        ∀ i, p i ≤ 5/4) ∧
      ∃ (σ : Fin 7 → Fin 4) (p : Fin 4 → ℝ), is_envy_free_with_subsidy v σ p ∧
        ∀ i, p i ≤ 3/4 := by
  refine ⟨SubsidySeven.value, SubsidySeven.ok, SubsidySeven.lower, ?_, ?_⟩
  · have ex := SubsidySeven.feasible SubsidySeven.line SubsidySeven.linePay 5 (by decide) (by decide)
    exact ⟨_,_,ex.1,by decide,by simpa using ex.2⟩
  · have ex := SubsidySeven.feasible SubsidySeven.free SubsidySeven.freePay 3 (by decide) (by decide)
    exact ⟨_,_,ex.1,by simpa using ex.2⟩
