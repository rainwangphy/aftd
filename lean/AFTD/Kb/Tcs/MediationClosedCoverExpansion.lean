import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mediation_closed_cover_expansion

Topic: combinatorics   Node: ecd80403bcab

Provenance: helper lemma. For OP-4050, extending the deletion argument in Section 4 of arXiv:2612.28217.

In a cover of all pairs on n+1 points by n+1 blocks of size at most k+1 with k² < n, let U be any subset of a block. At least k|U|/2 of the other blocks meet U.
-/

namespace MedCover
open Finset
variable {n k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

def occ (B : α → Finset α) (x : α) : Finset α := univ.filter fun w => x ∈ B w

theorem count (B : α → Finset α) (U W : Finset α) (f : α → ℕ) :
    ∑ x ∈ U, ∑ w ∈ W ∩ occ B x, f w =
      ∑ w ∈ W, (B w ∩ U).card * f w := by
  have e (x) : W ∩ occ B x = W.filter (fun w => x ∈ B w) := by ext; simp [occ]
  simp_rw [e, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter,sum_const,smul_eq_mul]
  congr 2
  ext; simp [and_comm]

theorem regular (B : α → Finset α) (hn : Fintype.card α = n+1)
    (hb : ∀ w, (B w).card ≤ k+1) (hc : ∀ x y, ∃ w, x ∈ B w ∧ y ∈ B w)
    (h : k*k < n) (x : α) : (occ B x).card = k+1 := by
  have lower (a : α) : k+1 ≤ (occ B a).card := by
    have sub : univ.erase a ⊆ (occ B a).biUnion (fun w => (B w).erase a) := by
      intro y hy
      obtain ⟨w,ha,hw⟩ := hc a y
      exact mem_biUnion.mpr ⟨w,by simp [occ,ha],mem_erase.mpr ⟨(mem_erase.mp hy).1,hw⟩⟩
    have b := (card_le_card sub).trans card_biUnion_le
    have b' : ∑ w ∈ occ B a, ((B w).erase a).card ≤ ∑ _w ∈ occ B a, k := by
      apply sum_le_sum
      intro w hw
      rw [card_erase_of_mem (mem_filter.mp hw).2]
      have := hb w
      omega
    have d := b.trans b'
    rw [card_erase_of_mem (mem_univ _),card_univ,hn,sum_const,smul_eq_mul] at d
    by_contra! bad
    have := Nat.mul_le_mul_right k (show (occ B a).card ≤ k by omega)
    omega
  have e := count B univ univ (fun _ => 1)
  simp only [univ_inter,inter_univ,sum_const,smul_eq_mul,mul_one] at e
  have up : ∑ a, (occ B a).card ≤ ∑ _a : α, (k+1) := by
    rw [e]
    exact sum_le_sum fun w _ => hb w
  by_contra ne
  have lt : ∑ _a : α, (k+1) < ∑ a, (occ B a).card := by
    exact sum_lt_sum (fun a _ => lower a) ⟨x,mem_univ _,lt_of_le_of_ne (lower x) (Ne.symm ne)⟩
  exact lt.not_ge up

end MedCover

namespace MedCover
open Finset
variable {n k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem load (B : α → Finset α) (hn : Fintype.card α = n+1)
    (hb : ∀ w, (B w).card ≤ k+1) (hc : ∀ x y, ∃ w, x ∈ B w ∧ y ∈ B w)
    (h : k*k < n) (p : α) (U : Finset α) (hU : U ⊆ B p)
    (x : α) (hx : x ∈ U) :
    ∑ w ∈ (occ B x).erase p, (B w ∩ U).card ≤ 2*k := by
  let A := (occ B x).erase p
  have hA : A.card = k := by
    have hp : p ∈ occ B x := mem_filter.mpr ⟨mem_univ _,hU hx⟩
    simp [A,card_erase_of_mem hp,regular B hn hb hc h x]
  have cov : (B p)ᶜ ⊆ A.biUnion (fun w => B w \ U) := by
    intro y hy
    obtain ⟨w,hw,hy'⟩ := hc x y
    have ne : w ≠ p := by rintro rfl; exact (mem_compl.mp hy) hy'
    exact mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨ne,by simp [occ,hw]⟩,
      mem_sdiff.mpr ⟨hy',fun z => (mem_compl.mp hy) (hU z)⟩⟩
  have low := (card_le_card cov).trans card_biUnion_le
  rw [card_compl,hn] at low
  have high : (∑ w ∈ A, (B w \ U).card) + (∑ w ∈ A, (B w ∩ U).card) ≤
      ∑ _w ∈ A, (k+1) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w hw
    rw [card_sdiff_add_card_inter]
    exact hb w
  rw [sum_const,smul_eq_mul,hA,Nat.mul_add,mul_one] at high
  have := hb p
  change ∑ w ∈ A, (B w ∩ U).card ≤ 2*k
  omega

end MedCover

open MedCover Finset in
theorem mediation_closed_cover_expansion {α : Type} [Fintype α] [DecidableEq α] {n k : ℕ} (B : α → Finset α) (hn : Fintype.card α = n+1)
    (hb : ∀ w, (B w).card ≤ k+1) (hc : ∀ x y, ∃ w, x ∈ B w ∧ y ∈ B w)
    (h : k*k < n) (p : α) (U : Finset α) (hU : U ⊆ B p) :
    U.card * k ≤ 2 * (U.biUnion (fun x => (univ.filter (fun w => x ∈ B w)).erase p)).card := by
  let W := U.biUnion (fun x => (occ B x).erase p)
  let t := fun w => (B w ∩ U).card
  have key (x) (hx : x ∈ U) : W ∩ occ B x = (occ B x).erase p := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw,hw'⟩ := mem_inter.mp hw
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,hw'⟩
    · intro hw
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hw⟩,(mem_erase.mp hw).2⟩
  have first : ∑ w ∈ W, t w = U.card*k := by
    have eq := count B U W (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at eq
    rw [show ∑ w ∈ W, t w = _ from eq.symm]
    rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    have hp : p ∈ occ B x := mem_filter.mpr ⟨mem_univ _,hU hx⟩
    rw [key x hx,card_erase_of_mem hp,regular B hn hb hc h x]
    omega
  have second : ∑ w ∈ W, t w*t w ≤ U.card*(2*k) := by
    rw [← count B U W t,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [key x hx]
    exact load B hn hb hc h p U hU x hx
  have aux : ∑ w ∈ W, 4 * t w ≤ ∑ w ∈ W, (t w*t w + 4) := by
    apply sum_le_sum
    intro w _
    nlinarith [sq_nonneg ((t w : ℤ) - 2)]
  rw [← mul_sum,first,sum_add_distrib,sum_const,smul_eq_mul] at aux
  change U.card * k ≤ 2 * W.card
  nlinarith
