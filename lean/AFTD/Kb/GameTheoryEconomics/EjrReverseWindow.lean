import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrReverseWindowInvariant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_reverse_window

Topic: social_choice   Node: 2f369e560a66

Provenance: helper lemma. OP-22, IN-3737. Full-information pair case of arXiv:2007.01795, Section 7.1 Question 2. Compare the unfiltered reverse rule in Proposition 2 of https://www.cse.unsw.edu.au/~haziz/invseqpav.pdf and arXiv:2609.35331. Experiments 97796, 97809 and 97816. See state/campaigns/ejr_committee_monotone_chain_exists/backward.md.

Let q be a positive integer and r=40q. In each of r rows a group H of 10q voters approves 2q candidates together with one leaf voter, and one further link together with a common center of two voters. The center has another 4q candidates each shared with its own six voters. These are all approvals. The electorate N is r(10q+1)+24q+2 and there are m=r(2q+1)+4q candidates. Use counts p per row from 0 to 2q for the leaf candidates, b per row from 0 to 1 for the links and d from 0 to 4q for the other center candidates. The center has h=d+sum b hits. Size s sums all counts and inclusion compares them coordinatewise. Removing a present candidate loses 10q/(p+b)+1/p in its row for a leaf candidate, 10q/(p+b)+2/h for a link and 6+2/h for an extra center candidate, exactly its harmonic score loss. A reverse run F has the full committee at m, a valid count vector of size k at every k from zero through m and passes to the next smaller size by deleting a minimum loss candidate, with arbitrary ties. JR and EJR use the original electorate and approvals. A group of weight w gets level ℓ at size s if sw≥ℓN and at least ℓ candidates are approved by all its voters. One type in it must have at least ℓ hits. Check all singleton types and all approving pairs for EJR, only level one for JR. In every reverse run every size from r through m satisfies EJR. No subcommittee of size r−1 of its size rq committee satisfies JR.
-/

open Finset EJRBackward
namespace EJRBackward
variable {q : ℕ} {x : State q}

def jr (x : State q) :=
  (∀ i, x.p i + x.b i ≥ 1 ∨ hub x ≥ 1 ∨ count x * (10*q+2) < voters q) ∧
  (∀ i, x.p i + x.b i ≥ 1 ∨ count x * (10*q+1) < voters q) ∧
  (hub x ≥ 1 ∨ count x * 8 < voters q)

def fair (x : State q) :=
  jr x ∧
  (∀ i, 2*q ≤ x.p i+x.b i ∨ count x * (10*q+1) < (x.p i+x.b i+1) * voters q) ∧
  (∀ i, 2*q+1 ≤ x.p i+x.b i ∨ count x * (10*q) < (x.p i+x.b i+1) * voters q) ∧
  (∀ i, 2*q ≤ x.p i ∨ count x < (x.p i + 1) * voters q) ∧
  (hub x = rows q + 4*q ∨ count x * 2 < (hub x + 1) * voters q) ∧
  (x.d = 4*q ∨ count x * 6 < voters q)

theorem ofSafe (hq : 0 < q) (cx : capacity x) (hx : safe x)
    (hc : count x ≤ seats q) : fair x := by
  obtain ⟨_,_,hp,hf,hd,he⟩ := hx
  have hn : seats q * 2 < voters q := by
    unfold seats voters rows
    nlinarith
  have h (i) : count x * (10*q+1) < (x.p i+x.b i+1) * voters q :=
    lt_of_lt_of_le (hf i) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨⟨fun i => Or.inl (by have := hp i; omega), fun i => Or.inl (by have := hp i; omega),
    ?_⟩, fun i => Or.inr (h i), fun i => Or.inr ?_, fun i => Or.inr ?_, Or.inr ?_, ?_⟩
  · by_cases u : 1 ≤ hub x
    · exact Or.inl u
    have := Nat.le_add_right x.d (∑ j, x.b j)
    exact Or.inr (he (by unfold hub at u; omega))
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (h i)
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) (hf i)
  · exact lt_of_lt_of_le (by omega : count x * 2 < voters q)
      (Nat.le_mul_of_pos_left _ (by omega))
  · rcases (cx.1).eq_or_lt with e|u
    · exact Or.inl e
    exact Or.inr (hd u)

theorem abandoned (hq : 0 < q) (hx : safe x) (hc : count x = rows q * q) :
    hub x = 0 := by
  by_cases h : 0 < hub x
  · have hd : 0 < x.d := by
      by_cases hh : hub x = x.d
      · omega
      have := (hx.1 hh).2
      omega
    have le : rows q * q ≤ ∑ i, x.p i := by
      simpa using (sum_le_sum (s := univ) (f := fun _ => q) (g := x.p) (fun i _ => hx.2.1 hd i))
    unfold count at hc
    omega
  omega

theorem noCore (hq : 0 < q) (hx : hub x = 0) (y : State q)
    (hy : below y x) (hc : count y = rows q - 1) : ¬ jr y := by
  intro hr
  have hn := down hy
  have h0 : hub y = 0 := by omega
  have hz : hub y = y.d := by unfold hub at h0 ⊢; omega
  have claim : voters q ≤ count y * (10*q+2) := by
    have he : count y + 1 = rows q := by unfold rows at hc ⊢; omega
    unfold voters
    rw [← he]
    unfold rows at he
    nlinarith
  have hp (i) : 1 ≤ y.p i := by
    have hi := (hr.1 i)
    rw [absent y hz i] at hi
    omega
  have le : rows q ≤ ∑ i, y.p i := by
    simpa using (sum_le_sum (s := univ) (f := fun _ => 1) (g := y.p) (fun i _ => hp i))
  unfold count rows at hc
  unfold rows at le
  omega

end EJRBackward

theorem ejr_reverse_window {q : ℕ} (hq : 0 < q)
    (F : ℕ → EJRBackward.State q) (hF : EJRBackward.run F) :
    (∀ k, rows q ≤ k → k ≤ seats q → fair (F k)) ∧
    ∀ y : EJRBackward.State q, below y (F (rows q * q)) →
      count y = rows q - 1 → ¬ jr y := by
  have hlo : rows q ≤ rows q * q := Nat.le_mul_of_pos_right _ hq
  have hhi : rows q * q ≤ seats q := by unfold seats rows; nlinarith
  constructor
  · intro k hk hm
    obtain ⟨cx,hc⟩ := hF.2.1 k hm
    exact ofSafe hq cx (ejr_reverse_window_invariant hq F hF k hk hm) (hc.le.trans hm)
  · have h := ejr_reverse_window_invariant hq F hF _ hlo hhi
    exact noCore hq (abandoned hq h (hF.2.1 _ hhi).2)
