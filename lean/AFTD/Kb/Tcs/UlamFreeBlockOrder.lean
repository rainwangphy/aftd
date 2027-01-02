import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_free_block_order

Topic: combinatorics   Node: 623c1a602f0f

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

If G is closed under changing a word while keeping its relative order outside S, the number of its members with any prescribed order on S times |S|! equals the size of G.
-/

set_option maxHeartbeats 1300000
open scoped Classical
open Finset UBound

namespace UBloom

private lemma block_le {n : ℕ} (G : Fam n) (S : Pool n) (w : Word n)
    (free : ∀ a ∈ G, ∀ b : Word n, Same b a (univ \ S) → b ∈ G) :
    S.card.factorial * (G.filter (fun a => Same a w S)).card ≤ G.card := by
  let H := G.filter (fun a => Same a w S)
  let enc : Equiv.Perm ↥S × ↥H → Word n :=
    fun u => (u.2.val.symm * Equiv.Perm.ofSubtype u.1).symm
  have fixed (u : Equiv.Perm ↥S × ↥H) (i : Fin n) (hi : i ∈ univ \ S) :
      pos (enc u) i = pos u.2.val i := by
    change pos u.2.val (Equiv.Perm.ofSubtype u.1 i) = pos u.2.val i
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem u.1 (mem_sdiff.mp hi).2]
  have into (u : Equiv.Perm ↥S × ↥H) : enc u ∈ G := by
    apply free u.2.val (mem_filter.mp u.2.property).1
    intro i hi j hj
    rw [fixed u i hi, fixed u j hj]
  have inj : Function.Injective enc := by
    rintro ⟨e,p⟩ ⟨f,q⟩ eq
    have pq : p = q := by
      apply Subtype.ext
      apply UBound.fill p.val q.val (univ \ S)
      · rw [show (univ \ (univ \ S) : Pool n) = S by ext; simp]
        exact (mem_filter.mp p.property).2.trans (mem_filter.mp q.property).2.symm
      intro i hi
      exact (fixed (e,p) i hi).symm.trans
        ((congrArg (fun a => pos a i) eq).trans (fixed (f,q) i hi))
    subst q
    have prod : p.val.symm * Equiv.Perm.ofSubtype e = p.val.symm * Equiv.Perm.ofSubtype f :=
      congrArg Equiv.symm eq
    have ef : e = f := Equiv.Perm.ofSubtype_injective (mul_left_cancel prod)
    subst f
    rfl
  have sub : univ.image enc ⊆ G := image_subset_iff.mpr fun u _ => into u
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ] at bound
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_coe, H] using bound

end UBloom

theorem ulam_free_block_order {n : ℕ} (G : Fam n) (S : Pool n) (w : Word n)
    (free : ∀ a ∈ G, ∀ b : Word n, Same b a (univ \ S) → b ∈ G) :
    S.card.factorial * (G.filter (fun a => Same a w S)).card = G.card := by
  have inside := UBloom.block_le G S w free
  have outside := UBloom.block_le (univ \ G) S w (by
    intro a ha b same
    exact mem_sdiff.mpr ⟨mem_univ _, fun hb =>
      (mem_sdiff.mp ha).2 (free b hb a same.symm)⟩)
  -- The two bounds for complementary families exhaust the same total.
  have total : S.card.factorial * (G.filter (fun a => Same a w S)).card +
      S.card.factorial * ((univ \ G).filter (fun a => Same a w S)).card = n.factorial := by
    have dis : Disjoint (G.filter fun a => Same a w S)
        ((univ \ G).filter fun a => Same a w S) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff
    have all : univ.filter (fun a => Same a w S) = cylinder w (univ \ S) := by
      ext a
      rw [mem_filter, mem_cylinder, show (univ \ (univ \ S) : Pool n) = S by ext; simp]
      simp
    rw [← mul_add, ← card_union_of_disjoint dis, ← filter_union,
      show G ∪ (univ \ G) = univ by ext; simp, all, card_cylinder,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have sn : S.card ≤ n := by simpa using card_le_univ S
    have fact := Nat.factorial_mul_descFactorial (Nat.sub_le n S.card)
    rwa [show n - (n - S.card) = S.card by omega] at fact
  have sum := card_sdiff_add_card_eq_card (subset_univ G)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at sum
  omega
