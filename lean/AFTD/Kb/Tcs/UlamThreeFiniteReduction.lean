import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeRegularReduction
import AFTD.Kb.Tcs.UlamTwoOrderReduction
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_three_finite_reduction

Topic: combinatorics   Node: 642b78a070e9

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_anticode_conjecture, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_anticode_conjecture/bounded.md and regular.md. The finite test requires a stability margin. USlim.Rigid is an explicit hypothesis. For positive k the interpretation uses factorial fractions.

Let m be at least three. Assume USlim.Holds m k, meaning every triple-sharing family on n≥m labels loses at most n!/k members on requiring all pairs to share an ordered triple among the same m labels, in the cleared integer form. Assume the finite test USlim.Check m k, meaning every triple-sharing family on m labels of size at least m!/6−m!/k is covered by a single triple order up to m!/k exceptions. Assume USlim.Rigid k, meaning any such family on n≥3 labels at or above n!/6 with at most 2n!/k exceptions to one triple order is a cylinder. Then for every n≥3 every triple-sharing family on n labels of size at least n!/6 is a full cylinder on three labels. All k inequalities are multiplied through without division.
-/

set_option maxHeartbeats 1600000
namespace USlim
open UBound Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

private lemma carry_fact {a b : ℕ} (ab : a ≤ b) :
    a.factorial * b.descFactorial (b-a) = b.factorial := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le b a)
  rwa [show b-(b-a) = a by omega] at h

lemma carry {m k : ℕ} (hm : 3 ≤ m) (cover : Holds m k) (test : Check m k)
    (mn : m ≤ n) (F : Fam n) (anti : Anti F (n-3))
    (big : n.descFactorial (n-3) ≤ F.card) : Close F k 2 := by
  obtain ⟨S,G,sm,gf,ga,small⟩ := cover n mn F anti
  obtain ⟨u,e,_,rel,metric,cap,onto⟩ := ULocal.project S sm
  let A := G.image u
  let M := n.descFactorial (n-m)
  have posM : 0 < M := Nat.descFactorial_pos.mpr (Nat.sub_le n m)
  have total : M*m.factorial = n.factorial :=
    (Nat.mul_comm M m.factorial).trans (carry_fact mn)
  have mult : n.descFactorial (n-3) = M*m.descFactorial (m-3) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 3)
    rw [carry_fact (hm.trans mn), Nat.mul_left_comm, carry_fact hm, total]
  have ant : Anti A (m-3) := by
    intro a ha b hb
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
    have h := metric f g
    rw [dist_univ] at h
    have d := ga f hf g hg
    omega
  have bound : k*m.descFactorial (m-3) ≤ k*A.card + m.factorial := by
    have count : G.card ≤ M*A.card := cap G G (Subset.refl _)
    apply Nat.le_of_mul_le_mul_left _ posM
    calc
      M*(k*m.descFactorial (m-3)) = k*n.descFactorial (n-3) := by
        rw [mult, Nat.mul_left_comm]
      _ ≤ k*F.card := Nat.mul_le_mul_left k big
      _ = k*G.card + k*(F.card-G.card) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (card_le_card gf)]
      _ ≤ k*(M*A.card) + n.factorial :=
        Nat.add_le_add (Nat.mul_le_mul_left k count) small
      _ = M*(k*A.card + m.factorial) := by rw [← total]; ring
  obtain ⟨V,v,T,v3,ta,ord,loss⟩ := test A ant bound
  obtain ⟨b,hb⟩ := onto v
  let H := G.filter fun g => u g ∈ T
  have hg : H ⊆ G := filter_subset _ _
  refine ⟨V.image e,b,H,?_,hg.trans gf,?_,?_⟩
  · rw [card_image_of_injective _ e.injective, v3]
  · intro g h
    apply (rel g b V).mp
    rw [hb]
    exact ord _ (mem_filter.mp h).2
  · have sub : (G \ H).image u ⊆ A \ T := by
      intro y hy
      obtain ⟨g,hg',rfl⟩ := mem_image.mp hy
      obtain ⟨gin,gout⟩ := mem_sdiff.mp hg'
      exact mem_sdiff.mpr ⟨mem_image_of_mem u gin,
        fun h => gout (mem_filter.mpr ⟨gin,h⟩)⟩
    have count : (G \ H).card ≤ M*(A \ T).card :=
      (cap (G \ H) (G \ H) (Subset.refl _)).trans
        (Nat.mul_le_mul_left M (card_le_card sub))
    rw [card_sdiff_of_subset hg, card_sdiff_of_subset ta] at count
    rw [one_mul] at loss
    have tail : k*(G.card-H.card) ≤ n.factorial := by
      calc
        _ ≤ k*(M*(A.card-T.card)) := Nat.mul_le_mul_left k count
        _ = M*(k*(A.card-T.card)) := Nat.mul_left_comm _ _ _
        _ ≤ M*m.factorial := Nat.mul_le_mul_left M loss
        _ = n.factorial := total
    have cut : F.card-H.card = (F.card-G.card) + (G.card-H.card) := by
      have h₁ := card_le_card hg
      have h₂ := card_le_card gf
      omega
    rw [cut, Nat.mul_add, two_mul]
    exact Nat.add_le_add small tail
end
end USlim
open USlim UBound Finset
open scoped Classical

theorem ulam_three_finite_reduction {m k : ℕ} (hm : 3 ≤ m) (cover : Holds m k)
    (test : Check m k) (rig : Rigid k) :
    ∀ n : ℕ, 3 ≤ n → ∀ F : Fam n, Anti F (n-3) →
      n.descFactorial (n-3) ≤ F.card →
      ∃ (Q : Pool n) (v : Word n), Q.card = n-3 ∧ F = cylinder v Q := by
  refine ulam_two_order_reduction (t := 3) le_rfl ?_
  intro j
  let N := max m j
  have mn : m ≤ N := le_max_left _ _
  have hn : 3 ≤ N := hm.trans mn
  refine ⟨N, le_max_right _ _, ?_⟩
  intro F anti big
  obtain ⟨Q, v, hQ, hF⟩ := rig N hn F anti big (carry hm cover test mn F anti big)
  refine ⟨univ \ Q, v, v, F, ?_, Subset.refl _, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hQ]
    omega
  · intro f hf
    rw [hF] at hf
    exact Or.inl (mem_cylinder.mp hf)
  · simp
