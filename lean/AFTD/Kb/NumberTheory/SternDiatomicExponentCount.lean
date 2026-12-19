import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicExponentPencil

/-!
# stern_diatomic_exponent_count

Topic: elementary_number_theory   Node: 672edc589ebd

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

Given natural b,n with n at least two and 2n ≤ 2^b+2, any finite set of natural r for which the order n diatomic Hankel determinant at shift 2^(b+r) is zero has at most n elements for odd orders and n/2 for even orders.
-/

theorem stern_diatomic_exponent_count (b n : ℕ) (hn : 2 ≤ n) (hb : 2*n ≤ 2^b+2)
    (S : Finset ℕ) (hS : ∀ r ∈ S, (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(b+r)) n).det = 0) :
    S.card ≤ (if n%2=0 then n/2 else n) := by
  obtain ⟨p, hp_monic, hp_deg, hp_eval⟩ := stern_diatomic_exponent_pencil b n hn hb
  have hp_ne_zero : p ≠ 0 := hp_monic.ne_zero
  have h_sub : (S.image (fun (r : ℕ) => (r : ℂ))) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨r, hrS, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne_zero]
    change p.eval (r : ℂ) = 0
    rw [← hp_eval]
    exact hS r hrS
  have h_card1 : S.card = (S.image (fun (r : ℕ) => (r : ℂ))).card := by
    rw [Finset.card_image_of_injective S Nat.cast_injective]
  rw [h_card1]
  have h_card2 := Finset.card_le_card h_sub
  have h_card3 := Multiset.toFinset_card_le p.roots
  have h_card4 := Polynomial.card_roots' p
  rw [hp_deg] at h_card4
  exact h_card2.trans (h_card3.trans h_card4)
