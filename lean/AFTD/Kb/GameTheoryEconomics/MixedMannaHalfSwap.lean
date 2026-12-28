import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand

/-!
# mixed_manna_half_swap

Topic: fair_division   Node: 72a6e9b264e3

Provenance: helper lemma. OP-13, arXiv:1807.10684. IN-3215. Half-swap loss test in 86483, 86492, 86503, 86505 and 86510.

For three real additive rows, start with an assignment A giving each item to a highest bidder. Suppose 0 has an EF1 failure toward 1, meaning strict envy surviving every single deletion. There is a Pareto-efficient assignment B giving agent 2 at least its starting utility and giving agents 0 and 1 strictly more than their respective values of agent 0's original bundle. The sum of the latter two own utilities is at least half the sum of the values of the original two bundles in both leaf rows. At any assignment C with agent 2's original set of items and each leaf at least at its own level in B, neither leaf fails EF1 toward the other.
-/

set_option maxHeartbeats 1800000
namespace MannaHalves
open Finset MixedManna MannaSplit
variable {m : ℕ}
abbrev Profile (m : ℕ) := Fin 3 → Fin m → ℝ
def keep (A B : Assignment m) := ∀ t, B t = 2 ↔ A t = 2
noncomputable def small (v : Profile m) (B : Assignment m) (i : Fin 3) :=
  min (value v B i 0) (value v B i 1)
def secure (v : Profile m) (A : Assignment m) (i : Fin 3) (r : ℝ) :=
  ∀ D, keep A D → small v D i ≤ r

theorem flip (v : Profile m) (A : Assignment m) :
    ∃ B, keep A B ∧ ∀ i, value v B i 0 = value v A i 1 ∧ value v B i 1 = value v A i 0 := by
  let B := Equiv.swap (0 : Fin 3) 1 ∘ A
  have eq (i) : allocation_bundle B (Equiv.swap (0 : Fin 3) 1 i) =
      allocation_bundle A i := by ext x; simp [B,allocation_bundle]
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  rw [Equiv.swap_apply_left] at e0
  rw [Equiv.swap_apply_right] at e1
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e2
  refine ⟨B,fun t => ?_, fun i => ?_⟩
  · have h : t ∈ allocation_bundle B 2 ↔ t ∈ allocation_bundle A 2 := by rw [e2]
    simpa [allocation_bundle] using h
  simp only [value,e0,e1,and_self]

theorem divide (v : Profile m) (A : Assignment m) :
    ∃ B, keep A B ∧ secure v A 0 (value v B 0 0) ∧ secure v A 1 (value v B 1 1) ∧
      value v A 0 0 + value v A 0 1 + value v A 1 0 + value v A 1 1 ≤
        2 * (value v B 0 0 + value v B 1 1) := by
  classical
  let S := univ.filter (keep A)
  have ne : S.Nonempty := ⟨A,mem_filter.mpr ⟨mem_univ _,fun t => Iff.rfl⟩⟩
  obtain ⟨L,l,ml⟩ := exists_max_image S (fun D => small v D 0) ne
  obtain ⟨R,r,mr⟩ := exists_max_image S (fun D => small v D 1) ne
  have hl : keep A L := (mem_filter.mp l).2
  have hr : keep A R := (mem_filter.mp r).2
  have m0 : secure v A 0 (small v L 0) := fun D h => ml D (mem_filter.mpr ⟨mem_univ _,h⟩)
  have m1 : secure v A 1 (small v R 1) := fun D h => mr D (mem_filter.mpr ⟨mem_univ _,h⟩)
  have best (B : Assignment m) (h : keep A B)
      (p : small v L 0 ≤ value v B 0 0) (q : small v R 1 ≤ value v B 1 1) :
      keep A B ∧ secure v A 0 (value v B 0 0) ∧ secure v A 1 (value v B 1 1) :=
    ⟨h,fun D k => (m0 D k).trans p,fun D k => (m1 D k).trans q⟩
  have a := MannaThreshold.totals v A L 0 1 (by decide) (by decide) (by decide) hl
  have b := MannaThreshold.totals v A L 1 0 (by decide) (by decide) (by decide) hl
  have c := MannaThreshold.totals v A R 0 1 (by decide) (by decide) (by decide) hr
  have d := MannaThreshold.totals v A R 1 0 (by decide) (by decide) (by decide) hr
  have pl : small v L 0 ≤ value v L 0 0 := min_le_left _ _
  have ql : small v L 0 ≤ value v L 0 1 := min_le_right _ _
  have pr : small v R 1 ≤ value v R 1 0 := min_le_left _ _
  have qr : small v R 1 ≤ value v R 1 1 := min_le_right _ _
  have complete (B : Assignment m) (h : keep A B)
      (p : small v L 0 ≤ value v B 0 0) (q : small v R 1 ≤ value v B 1 1)
      (k : value v A 0 0 + value v A 0 1 + value v A 1 0 + value v A 1 1 ≤
        2 * (value v B 0 0 + value v B 1 1)) :=
    And.intro h (And.intro (best B h p q).2.1 (And.intro (best B h p q).2.2 k))
  by_cases e : value v A 0 0 + value v A 0 1 - 2*small v L 0 ≤
      value v A 1 0 + value v A 1 1 - 2*small v R 1
  · have low := m1 L hl
    by_cases h : value v L 1 0 ≤ value v L 1 1
    · rw [small,min_eq_left h] at low
      refine ⟨L,complete L hl pl ?_ ?_⟩ <;> linarith
    rw [small,min_eq_right (le_of_not_ge h)] at low
    obtain ⟨B,k,g⟩ := flip v L
    refine ⟨B,complete B (fun t => (k t).trans (hl t)) ?_ ?_ ?_⟩ <;>
      simp only [(g 0).1,(g 1).2] <;> linarith
  have low := m0 R hr
  by_cases h : value v R 0 1 ≤ value v R 0 0
  · rw [small,min_eq_right h] at low
    refine ⟨R,complete R hr ?_ qr ?_⟩ <;> linarith
  rw [small,min_eq_left (le_of_not_ge h)] at low
  obtain ⟨B,k,g⟩ := flip v R
  refine ⟨B,complete B (fun t => (k t).trans (hr t)) ?_ ?_ ?_⟩ <;>
    simp only [(g 0).1,(g 1).2] <;> linarith

theorem raise (v : Profile m) (A B : Assignment m) (same : keep A B)
    (i j : Fin 3) (ij : i ≠ j) (hi : i ≠ 2) (hj : j ≠ 2) (f : fails v B i j) :
    ∃ D, keep A D ∧ value v B i i < small v D i := by
  have move : ∃ t, (B t = i ∧ v i t < 0) ∨ (B t = j ∧ 0 < v i t) := by
    by_contra no
    have rel : 0 ≤ value v B i i := sum_nonneg fun t ht => le_of_not_gt fun e =>
      no ⟨t,Or.inl ⟨(mem_filter.mp ht).2,e⟩⟩
    have rel' : value v B i j ≤ 0 := sum_nonpos fun t ht => le_of_not_gt fun e =>
      no ⟨t,Or.inr ⟨(mem_filter.mp ht).2,e⟩⟩
    exact f.1.not_ge (rel'.trans rel)
  obtain ⟨t,ht⟩ := move
  let k := if B t = i then j else i
  let D := Function.update B t k
  have nt : B t ≠ 2 := by rcases ht with h|h; exact h.1.trans_ne hi; exact h.1.trans_ne hj
  have nk : k ≠ 2 := by unfold k; split <;> assumption
  have dt (x) : D x = 2 ↔ A x = 2 := by
    rw [← same x]
    by_cases e : x = t
    · subst x; simp [D,nk,nt]
    simp [D,e]
  have h := MannaPayer.eraseFail _ _ _ _ f t
  have p : value v B i i < value v D i i ∧ value v B i i < value v D i j := by
    unfold D
    rw [change_owner,change_owner,mute_value,mute_value]
    rcases ht with ⟨e,neg⟩|⟨e,pos⟩ <;>
      simp only [k,e,ite_true,if_neg ij,if_neg ij.symm] at h ⊢ <;>
      constructor <;> linarith
  refine ⟨D,dt,lt_min ?_ ?_⟩
  · have : i = 0 ∨ j = 0 := by omega
    rcases this with rfl|rfl
    · exact p.1
    exact p.2
  have : i = 1 ∨ j = 1 := by omega
  rcases this with rfl|rfl
  · exact p.1
  exact p.2

theorem reverseAt (v : Fin 3 → Fin m → ℝ) (A : Assignment m)
    (top : ∀ t i, v i t ≤ v (A t) t) (bad : fails v A 0 1) :
    ∃ D, keep A D ∧ value v D 1 1 = value v A 1 0 ∧ fails v D 1 0 := by
  let D := Equiv.swap (0 : Fin 3) 1 ∘ A
  have flip (i) : allocation_bundle D (Equiv.swap (0 : Fin 3) 1 i) =
      allocation_bundle A i := by ext x; simp [D,allocation_bundle]
  have e0 := flip 0
  have e1 := flip 1
  have e2 := flip 2
  rw [Equiv.swap_apply_left] at e0
  rw [Equiv.swap_apply_right] at e1
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e2
  have x {S : Finset (Fin m)} (h : S ⊆ allocation_bundle A 0) :
      ∑ t ∈ S, v 1 t ≤ ∑ t ∈ S, v 0 t :=
    sum_le_sum fun t ht => by
      simpa only [(mem_filter.mp (h ht)).2] using top t 1
  have y {S : Finset (Fin m)} (h : S ⊆ allocation_bundle A 1) :
      ∑ t ∈ S, v 0 t ≤ ∑ t ∈ S, v 1 t :=
    sum_le_sum fun t ht => by
      simpa only [(mem_filter.mp (h ht)).2] using top t 0
  have k : keep A D := by
    intro t
    have h : t ∈ allocation_bundle D 2 ↔ t ∈ allocation_bundle A 2 := by rw [e2]
    simpa [allocation_bundle] using h
  refine ⟨D,k,by simp only [value,e0],?_⟩
  simp only [fails,value,e0,e1]
  exact ⟨lt_of_le_of_lt (x (Subset.refl _)) (bad.1.trans_le (y (Subset.refl _))),
    fun t ht => lt_of_le_of_lt (x (erase_subset _ _))
      ((bad.2 t ht).trans_le (y (erase_subset _ _)))⟩

end MannaHalves

open MannaHalves MixedManna MannaSplit

theorem mixed_manna_half_swap (m : ℕ) (v : Fin 3 → Fin m → ℝ) (A : Fin m → Fin 3)
    (top : ∀ t i, v i t ≤ v (A t) t) (bad : MannaSplit.fails v A 0 1) :
    ∃ B, MixedManna.efficient v B ∧
      MixedManna.value v A 0 0 < MixedManna.value v B 0 0 ∧
      MixedManna.value v A 1 0 < MixedManna.value v B 1 1 ∧
      MixedManna.value v A 2 2 ≤ MixedManna.value v B 2 2 ∧
      MixedManna.value v A 0 0 + MixedManna.value v A 0 1 +
        MixedManna.value v A 1 0 + MixedManna.value v A 1 1 ≤
        2 * (MixedManna.value v B 0 0 + MixedManna.value v B 1 1) ∧
      ∀ C, (∀ t, C t = 2 ↔ A t = 2) →
        MixedManna.value v B 0 0 ≤ MixedManna.value v C 0 0 →
        MixedManna.value v B 1 1 ≤ MixedManna.value v C 1 1 →
        ¬ MannaSplit.fails v C 0 1 ∧ ¬ MannaSplit.fails v C 1 0 := by
  obtain ⟨D,hd,m0,m1,sum⟩ := MannaHalves.divide v A
  obtain ⟨B,po,h⟩ := improve v D
  have a := h 0
  have b := h 1
  have c := h 2
  have keep2 : allocation_bundle D 2 = allocation_bundle A 2 := by
    ext t
    simp [allocation_bundle,hd t]
  have eq2 : value v D 2 2 = value v A 2 2 := by rw [value,value,keep2]
  obtain ⟨L,l,p⟩ := MannaHalves.raise v A A (fun _ => Iff.rfl) 0 1 (by decide) (by decide) (by decide) bad
  obtain ⟨R,r,g,f⟩ := MannaHalves.reverseAt v A top bad
  obtain ⟨J,j,q⟩ := MannaHalves.raise v A R r 1 0 (by decide) (by decide) (by decide) f
  rw [g] at q
  refine ⟨B,po,p.trans_le ((m0 L l).trans a),q.trans_le ((m1 J j).trans b),
    eq2.ge.trans c,by linarith,?_⟩
  intro C k c0 c1
  constructor
  · intro fail
    obtain ⟨Z,z,hz⟩ := MannaHalves.raise v A C k 0 1 (by decide) (by decide) (by decide) fail
    exact hz.not_ge (((m0 Z z).trans a).trans c0)
  intro fail
  obtain ⟨Z,z,hz⟩ := MannaHalves.raise v A C k 1 0 (by decide) (by decide) (by decide) fail
  exact hz.not_ge (((m1 Z z).trans b).trans c1)
