import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeFiniteReduction
import AFTD.Kb.Tcs.UlamThreeLocalRigidity
import AFTD.Kb.Tcs.UlamThreeProjectionCap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamThreeRegularReduction
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamThreeMissingTraces
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamThreeRigidityReduction

/-!
# ulam_three_finite_test

Topic: combinatorics   Node: 5c23cbf5ad07

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_anticode_conjecture, arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Combines the covering reduction in state/campaigns/ulam_anticode_conjecture/bounded.md with the separate rigidity theorem of IN-3880.

There is a fixed k₀ such that at every integer k>k₀ the following suffices to force every family of at least n!/6 permutations with pairwise common ordered triples to be a full triple cylinder for every n≥3. At some single size m≥3 assume both USlim.Holds m k, covering all such triple-sharing families for n≥m regardless of size by lifts of m-letter triple-sharing families up to n!/k exceptions, and USlim.Check m k, covering each triple-sharing family of size at least m!/6−m!/k on m letters by one triple order up to m!/k exceptions.
-/

namespace USlim

open UBound Finset

lemma rigid_of_local : ∃ M : ℕ, ∀ k : ℕ, 12*M < k → USlim.Rigid k := by
  classical
  obtain ⟨M,_,rule⟩ := ulam_three_local_rigidity
  refine ⟨M,?_⟩
  intro k hk n hn F anti big near
  obtain ⟨V,b,G,v3,gf,same,fee⟩ := near
  let slots := V.image (pos b)
  have size : slots.card = 3 :=
    (card_image_of_injective V (show Function.Injective (pos b) from
      fun _ _ h => pos_inj b h)).trans v3
  let o : Fin 3 ≃o ↥slots := slots.orderIsoOfFin size
  have represented (j : Fin 3) : ∃ x ∈ V, pos b x = (o j).val :=
    mem_image.mp (o j).property
  choose e inside slot using represented
  have inc : StrictMono (fun j => pos b (e j)) := by
    intro i j hij
    change pos b (e i) < pos b (e j)
    rw [slot,slot]
    exact o.strictMono hij
  have inj : Function.Injective e := fun _ _ h => inc.injective (congrArg (pos b) h)
  have ab : e 0 ≠ e 1 := inj.ne (by decide)
  have ac : e 0 ≠ e 2 := inj.ne (by decide)
  have bc : e 1 ≠ e 2 := inj.ne (by decide)
  let C := UAlts.tri (e 0) (e 1) (e 2)
  have ordered (w : Word n) (hw : Same w b V) : w ∈ C := by
    exact mem_filter.mpr ⟨mem_univ _,
      (hw _ (inside 0) _ (inside 1)).mpr (inc (show (0 : Fin 3) < 1 by decide)),
      (hw _ (inside 1) _ (inside 2)).mpr (inc (show (1 : Fin 3) < 2 by decide))⟩
  have gc : G ⊆ C := fun w hw => ordered w (same w hw)
  have cs : C.card = n.descFactorial (n-3) := UAlts.tri_size _ _ _ ab ac bc hn
  have holes : (C \ F).card ≤ F.card - G.card := by
    have sub : C \ F ⊆ C \ G := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (gf h)⟩
    have h := card_le_card sub
    rw [card_sdiff_of_subset gc] at h
    exact h.trans (Nat.sub_le_sub_right (cs.le.trans big) _)
  have six : 6 * C.card = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n 3)
    rw [show n-(n-3) = 3 by omega, show Nat.factorial 3 = 6 by decide] at h
    rwa [cs]
  have small : M * (C \ F).card < C.card := by
    rcases Nat.eq_zero_or_pos (C \ F).card with z | p
    · rw [z, mul_zero, cs]
      exact Nat.descFactorial_pos.mpr (Nat.sub_le n 3)
    have hi := Nat.mul_lt_mul_of_pos_right hk p
    have lo := (Nat.mul_le_mul_left k holes).trans fee
    linarith only [hi, lo, six]
  have eq : F = C := rule n hn F big (ulam_three_projection_cap hn F anti)
    (e 0) (e 1) (e 2) ab ac bc small
  let Q : Pool n := univ \ V
  have qs : Q.card = n-3 := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, v3]
  refine ⟨Q,b,qs,eq.trans (Eq.symm ?_)⟩
  apply eq_of_subset_of_card_le
  · intro w hw
    exact ordered w (by simpa [Q] using mem_cylinder.mp hw)
  · exact le_of_eq (by rw [cs, card_cylinder, qs])


end USlim

theorem ulam_three_finite_test :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, 3 ≤ m →
      USlim.Holds m k → USlim.Check m k →
      ∀ n : ℕ, 3 ≤ n → ∀ F : UBound.Fam n, UBound.Anti F (n-3) →
        n.descFactorial (n-3) ≤ F.card →
        ∃ (Q : UBound.Pool n) (v : UBound.Word n), Q.card = n-3 ∧ F = UBound.cylinder v Q := by
  obtain ⟨M, rigid⟩ := USlim.rigid_of_local
  exact ⟨12*M, fun k hk m hm c t => ulam_three_finite_reduction hm c t (rigid k hk)⟩
