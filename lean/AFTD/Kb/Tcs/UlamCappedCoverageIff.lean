import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutLocalRate
import AFTD.Kb.Tcs.UlamLayoutDoubleSlack
import AFTD.Kb.Tcs.UlamLayoutRateLower
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_capped_coverage_iff

Topic: combinatorics   Node: aa0f3e1d8843

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For every fixed natural t≥39, the qualitative condition UCappedCoverage t is equivalent to the existence of a natural C with ULayoutRate t C. The qualitative condition asks, for any prescribed positive reciprocal error, to find a set of t marks whose two-filling count is within that fraction of n!/t! whenever the size of a t-sharing family is sufficiently close to or above n!/t!, uniformly over all n.
-/

set_option maxHeartbeats 800000
open UBound UGapNeighbors UGapSpin Finset

def UCappedCoverage (t : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ K : ℕ, 0 < K ∧
    ∀ n d : ℕ, n = d+t → ∀ F : Fam n, Anti F d →
      K*n.descFactorial d < (K+1)*F.card →
      ∃ S : Pool n, S.card = t ∧
        M * (n.descFactorial d - UGapSlack.mass S F) < n.descFactorial d

theorem ulam_capped_coverage_iff (t : ℕ) (ht : 39 ≤ t) :
    UCappedCoverage t ↔ ∃ C : ℕ, ULayoutRate t C := by
  classical
  constructor
  · intro near
    obtain ⟨M,mp,localRate⟩ := ulam_layout_local_rate t ht
    obtain ⟨L,lp,slack⟩ := ulam_layout_double_slack t ht
    obtain ⟨K,kp,ok⟩ := near (M*L) (by positivity)
    refine ⟨K,?_⟩
    intro n d dn F ha
    by_cases big : K*n.descFactorial d < (K+1)*F.card
    · obtain ⟨S,st,h⟩ := ok n d dn F ha big
      have nd : n-t = d := by omega
      have cost := slack n S st F (by rwa [nd])
      rw [nd] at cost
      change L * UGapSlack.mass S F + _ ≤ _ at cost
      have pay : (UGapNeighbors.holes S F).card ≤ L * (n.descFactorial d - UGapSlack.mass S F) := by
        rw [Nat.mul_sub]
        omega
      rw [mul_assoc] at h
      have small := (localRate n S st F (by rwa [nd])
        (by rw [nd]; exact (Nat.mul_le_mul_left M pay).trans_lt h)).1
      rw [nd] at small
      obtain ⟨G,gf,eq,inj⟩ := UGapNeighbors.select S F
      rw [st,nd] at eq
      refine ⟨S,G,st,gf,inj,?_⟩
      have gain := Nat.mul_le_mul_left (K-1) (show F.card ≤ n.descFactorial d by omega)
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at gain
      have lo := Nat.mul_le_mul_right F.card (show 1 ≤ K from kp)
      have hi := Nat.mul_le_mul_right (n.descFactorial d) (show 1 ≤ K from kp)
      rw [one_mul] at lo hi
      rw [add_mul,one_mul]
      omega
    obtain ⟨S,_,st⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
      rw [card_univ,Fintype.card_fin]; omega)
    exact ⟨S,∅,st,empty_subset _,by simp,by simpa using le_of_not_gt big⟩
  rintro ⟨C,rate⟩ M mp
  refine ⟨M*(C+1),by positivity,?_⟩
  intro n d dn F ha big
  obtain ⟨S,G,st,gf,inj,pay⟩ := rate n d dn F ha
  choose g hg eq using rep_full S
  have inj' : Set.InjOn g ↑G := by
    intro a af b bf e
    have x := eq a
    rw [e] at x
    exact inj a af b bf (x.trans (eq b).symm)
  have sub : G.image g ⊆ reps S \ UGapNeighbors.holes S F := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    refine mem_sdiff.mpr ⟨hg p,fun h => ?_⟩
    have mem : p ∈ UGapSpin.line S F (g p) := mem_line.mpr ⟨gf hp,(eq p).symm⟩
    rw [show UGapSpin.line S F (g p) = ∅ from (UGapNeighbors.missing.mp h).2] at mem
    exact notMem_empty _ mem
  have lim := card_le_card sub
  have below : UGapNeighbors.holes S F ⊆ reps S := fun _ hx => (UGapNeighbors.missing.mp hx).1
  have count := card_le_card below
  have nd : n-t = d := by omega
  rw [card_image_of_injOn inj',card_sdiff_of_subset below,size_reps,st,nd] at lim
  rw [size_reps,st,nd] at count
  have loss : (C+1)*F.card + (UGapNeighbors.holes S F).card ≤ (C+1)*n.descFactorial d := by
    rw [add_mul C 1 (n.descFactorial d),one_mul]
    omega
  have le : F.card ≤ n.descFactorial d :=
    Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) loss) (by omega)
  have cost := Nat.mul_le_mul_left M loss
  rw [mul_add,← mul_assoc,← mul_assoc M (C+1) (n.descFactorial d)] at cost
  rw [add_mul,one_mul] at big
  have tot := UGapSlack.total S F
  rw [size_reps,st,nd] at tot
  have lim' : n.descFactorial d - UGapSlack.mass S F ≤ (UGapNeighbors.holes S F).card := by omega
  refine ⟨S,st,(Nat.mul_le_mul_left M lim').trans_lt ?_⟩
  omega
