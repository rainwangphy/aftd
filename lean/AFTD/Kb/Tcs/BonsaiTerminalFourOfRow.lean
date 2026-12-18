import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookRowCongruence
import AFTD.Kb.Tcs.BonsaiFringePacking
import AFTD.Kb.Tcs.BonsaiFringeLeafTotal
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# bonsai_terminal_four_of_row

Topic: combinatorics   Node: 3f0b1dd5e832

Provenance: helper lemma. OP-3598, reduction of the terminal-path test at deficit six, experiments 65781 and 65814.

For two rooted ancestor orders on n ≥ 12 vertices, let p count subtrees of order four having exactly one leaf. Suppose the difference of total leaf counts in order-four subtrees equals twice the difference of their numbers. Assume hook n−6 agrees and the raw hook polynomials there agree at exponents zero, one and two. If the first p minus the second p equals the second coefficient of exponent three minus the first at that exponent, then p agrees.
-/

namespace BonsaiPathCong
open Finset
variable {n k m : ℕ} {A B : Fin n → Fin n → Prop}

private noncomputable abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private noncomputable abbrev heads (A : Fin n → Fin n → Prop) (j : ℕ) :=
  univ.filter (fun x => (D A x).card = j)
private noncomputable abbrev leaves (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  S.filter (fun x => (D A x).card = 1)

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem leaf (hA : is_bonsai_ancestor_order A) (z : Fin n) :
    0 < (leaves A (D A z)).card := by
  obtain ⟨x,hxz,hx⟩ := exists_min_image (D A z) (fun y => (D A y).card) ⟨z,self hA z⟩
  have hsing : D A x = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      apply bonsai_descendants_injective hA
      exact eq_of_subset_of_card_le
        (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hy))
        (hx y (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hxz) hy))
    · rintro rfl; exact self hA _
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxz,by rw [hsing,card_singleton]⟩⟩

private noncomputable def paths (A : Fin n → Fin n → Prop) :=
  (univ.filter (fun x => (D A x).card = 4 ∧
    (leaves A (D A x)).card = 1)).card

private theorem bounds (hA : is_bonsai_ancestor_order A) :
    2*bonsai_fringe_count A 4 ≤ bonsai_fringe_leaf_total A 4 + paths A ∧
    bonsai_fringe_leaf_total A 4 + 2*paths A ≤ 3*bonsai_fringe_count A 4 := by
  let U := heads A 4
  let c (x : Fin n) := (leaves A (D A x)).card
  let w (x : Fin n) : ℕ := if c x = 1 then 1 else 0
  have pc : paths A = ∑ x ∈ U, w x := by
    unfold w U heads
    rw [← sum_filter,filter_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  have h (x : Fin n) (hx : x ∈ U) : 2 ≤ c x + w x ∧ c x + 2*w x ≤ 3 := by
    have cx : (D A x).card = 4 := (mem_filter.mp hx).2
    have xn : x ∉ leaves A (D A x) := by simp [leaves,cx]
    have b := card_le_card (insert_subset (self hA x)
      (filter_subset (fun z => (D A z).card = 1) (D A x)))
    change (insert x (leaves A (D A x))).card ≤ (D A x).card at b
    rw [card_insert_of_notMem xn,cx] at b
    have lo := leaf hA x
    unfold w c
    split_ifs <;> omega
  have lo := sum_le_sum (s:=U) (f:=fun _ => 2) (g:=fun x => c x + w x)
    (fun x hx => (h x hx).1)
  have hi := sum_le_sum (s:=U) (g:=fun _ => 3) (f:=fun x => c x + 2*w x)
    (fun x hx => (h x hx).2)
  rw [pc]
  change 2*U.card ≤ (∑ x ∈ U, c x) + (∑ x ∈ U, w x) ∧
    (∑ x ∈ U, c x) + 2*(∑ x ∈ U, w x) ≤ 3*U.card
  rw [sum_const,smul_eq_mul,sum_add_distrib] at lo
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hi
  omega
end BonsaiPathCong

theorem bonsai_terminal_four_of_row {n : ℕ} (hn : 12 ≤ n)
    {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hl : (bonsai_fringe_leaf_total A 4:ℤ) - bonsai_fringe_leaf_total B 4 =
      2 * ((bonsai_fringe_count A 4:ℤ) - bonsai_fringe_count B 4))
    (he : bonsai_hook_moment A (n-6) = bonsai_hook_moment B (n-6))
    (hs : ∀ i : ℕ, i < 3 →
      (bonsai_hook_row A (n-6)).coeff i = (bonsai_hook_row B (n-6)).coeff i) :
    let p := fun R : Fin n → Fin n → Prop =>
      (Finset.univ.filter (fun x => (bonsai_descendants R x).card = 4 ∧
        ((bonsai_descendants R x).filter (fun y => (bonsai_descendants R y).card = 1)).card = 1)).card
    (p A:ℤ) - p B = (bonsai_hook_row B (n-6)).coeff 3 -
      (bonsai_hook_row A (n-6)).coeff 3 → p A = p B := by
  intro p h
  have lim : ∀ i : ℕ, 0 < i → i ≤ n-(n-6)-3 → i ∣ 6 := by
    intro i lo hi
    have hu : i ≤ 3 := by omega
    interval_cases i <;> decide
  have d := bonsai_hook_row_congruence hA hB (j:=3) (m:=n-6)
    (by omega) (by omega) (by omega) lim he hs
  have t : ((n-3:ℕ):ℤ) ∣ (6:ℤ) * ((p A:ℤ) - p B) := by
    rw [h,← neg_sub,mul_neg]
    exact dvd_neg.mpr d
  have a := BonsaiPathCong.bounds hA
  have b := BonsaiPathCong.bounds hB
  change 2*bonsai_fringe_count A 4 ≤ bonsai_fringe_leaf_total A 4 + p A ∧
    bonsai_fringe_leaf_total A 4 + 2*p A ≤ 3*bonsai_fringe_count A 4 at a
  change 2*bonsai_fringe_count B 4 ≤ bonsai_fringe_leaf_total B 4 + p B ∧
    bonsai_fringe_leaf_total B 4 + 2*p B ≤ 3*bonsai_fringe_count B 4 at b
  have pa := bonsai_fringe_packing hA (k:=4) (by omega)
  have pb := bonsai_fringe_packing hB (k:=4) (by omega)
  rcases lt_trichotomy (p A) (p B) with e|e|e
  · have := Int.le_of_dvd (by omega) (dvd_neg.mpr t)
    omega
  · exact e
  · have := Int.le_of_dvd (by omega) t
    omega
