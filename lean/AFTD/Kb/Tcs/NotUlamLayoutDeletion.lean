import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_layout_deletion

Topic: combinatorics   Node: d77643747232

Provenance: helper lemma. IN-3974, OP-4544. Experiments 102158, 102160, 102163. Obstruction to an inductive step for ulam_layout_thirds and ulam_three_stability. Compare the unweighted projection question ulam_no_drop_projection_gain and the first conjecture of arXiv:2403.02276. See state/campaigns/ulam_three_anticode/layout-deletion.md.

The following universal weighted deletion principle is false. For every n at least four and every family F of permutations of n labels whose members pairwise share a triple in the same order, one can choose a label x and nested subfamilies H of G of F as follows. Any two members of G agree in order on a triple avoiding x. Members of H have distinct orders after deletion of x. The size of G plus 2n times the size of H is at least three times the size of F.
-/

namespace UDropBall
open Finset UBound

private def idx : Fin 17 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4],
    ![0,1,2,4,3],
    ![0,1,3,2,4],
    ![0,1,4,2,3],
    ![0,1,3,4,2],
    ![0,2,1,3,4],
    ![0,3,1,2,4],
    ![0,4,1,2,3],
    ![0,2,3,1,4],
    ![0,2,3,4,1],
    ![1,0,2,3,4],
    ![2,0,1,3,4],
    ![3,0,1,2,4],
    ![4,0,1,2,3],
    ![1,2,0,3,4],
    ![1,2,3,0,4],
    ![1,2,3,4,0]]

private lemma bij (i : Fin 17) : Function.Bijective (idx i) := by
  have t : ∀ i, ∀ a b, idx i a = idx i b → a = b := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun a b => t i a b

private noncomputable def row (i : Fin 17) : Word 5 := (Equiv.ofBijective (idx i) (bij i)).symm

private lemma distinct : Function.Injective row := by
  have c : ∀ i j, (∀ a, idx i a = idx j a) → i = j := by decide +kernel
  intro i j e
  exact c i j fun a => congrArg (fun p : Word 5 => p.symm a) e

private def traceCode : Fin 5 → Fin 17 → Fin 4 :=
  ![![0,2,3,2,3,1,2,3,1,1,0,0,0,0,1,1,1],
    ![0,2,1,3,1,0,0,0,1,1,0,2,1,3,2,3,3],
    ![0,1,0,0,1,0,2,3,2,2,1,1,2,3,0,3,3],
    ![0,0,0,1,1,2,2,1,0,2,3,1,1,2,3,0,3],
    ![0,0,1,1,0,2,1,1,2,0,3,2,1,1,3,3,0]]

private def liftCode : Fin 5 → Fin 17 → Fin 10 :=
  ![![0,7,9,7,9,5,7,9,5,5,1,2,3,4,6,6,6],
    ![0,7,5,9,5,1,2,3,6,6,4,7,5,9,8,9,9],
    ![0,5,1,2,6,3,7,9,8,7,5,6,7,9,4,9,9],
    ![0,1,2,5,6,7,8,5,3,7,9,5,6,7,9,4,9],
    ![0,1,5,6,2,7,5,6,7,3,9,7,5,6,9,9,4]]

private def test (i j : Fin 17) (x y : Fin 5) : Prop :=
  ∀ a b : Fin 5, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
    (idx i a < idx i b ↔ idx j a < idx j b)

private instance (i j : Fin 17) (x y : Fin 5) : Decidable (test i j x y) := by
  unfold test
  infer_instance

private lemma check (x : Fin 5) :
    ∀ i j, traceCode x i = traceCode x j →
      (∃ y, x ≠ y ∧ test i j x y) →
        test i j x x ∧ (liftCode x i = liftCode x j → i = j) := by
  fin_cases x <;> decide +kernel

private lemma subcode : ∀ x i j, liftCode x i = liftCode x j →
    traceCode x i = traceCode x j := by decide +kernel
private lemma from_test {i j x y} (v : test i j x y) :
    Same (row i) (row j) (univ \ {x,y}) := by
  intro a ha b hb
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha hb
  exact v a b ha.2.1 ha.2.2 hb.2.1 hb.2.2

private lemma anti : Anti (univ.image row) 2 := by
  have t : ∀ i j, ∃ x y, x ≠ y ∧ test i j x y := by decide +kernel
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨x,y,hxy,v⟩ := t i j
  have sz : 5-2 = (univ \ ({x,y} : Pool 5)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]
  rw [sz]
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,from_test v⟩)

private lemma lift_test {i j : Fin 17} {x : Fin 5} {S : Pool 5}
    (hs : S.card = 3) (hx : x ∉ S) (agree : Same (row i) (row j) S) :
    ∃ y, x ≠ y ∧ test i j x y := by
  have card : (univ \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hs]
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp card
  have h : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  rw [e, mem_insert, mem_singleton] at h
  obtain ⟨y,xy,ey⟩ : ∃ y, x ≠ y ∧ univ \ S = {x,y} := by
    rcases h with rfl|rfl
    · exact ⟨b,ab,e⟩
    · exact ⟨a,ab.symm,e.trans (Finset.pair_comm _ _)⟩
  have mem (z : Fin 5) (u : z ≠ x) (w : z ≠ y) : z ∈ S := by
    by_contra h
    have k := mem_sdiff.mpr ⟨mem_univ z,h⟩
    rw [ey] at k
    simp [u,w] at k
  refine ⟨y,xy,?_⟩
  intro a b ax ay bx by'
  have t := agree a (mem a ax ay) b (mem b bx by')
  exact t

end UDropBall

open UDropBall UBound Finset

theorem not_ulam_layout_deletion :
    ¬ (∀ n : ℕ, 4 ≤ n → ∀ F : Fam n, Anti F (n-3) →
      ∃ (x : Fin n) (G H : Fam n), G ⊆ F ∧ H ⊆ G ∧
        (∀ a ∈ G, ∀ b ∈ G, ∃ S : Pool n, S.card = 3 ∧ x ∉ S ∧ Same a b S) ∧
        (∀ a ∈ H, ∀ b ∈ H, Same a b (univ \ {x}) → a = b) ∧
        3 * F.card ≤ 2 * n * H.card + G.card) := by
  intro h
  obtain ⟨x,G,H,sub,sub',ok,one,large⟩ := h 5 (by decide) _ UDropBall.anti
  have rep (v : ↥G) : ∃ i, row i = v.val := by
    obtain ⟨i,_,e⟩ := mem_image.mp (sub v.property)
    exact ⟨i,e⟩
  choose ix eq using rep
  have cert (v w : ↥G) (same : traceCode x (ix v) = traceCode x (ix w)) :
      test (ix v) (ix w) x x ∧ (liftCode x (ix v) = liftCode x (ix w) → ix v = ix w) := by
    obtain ⟨S,hs,hx,agr⟩ := ok _ v.property _ w.property
    rw [← eq v, ← eq w] at agr
    exact UDropBall.check x _ _ same (lift_test hs hx agr)
  have gc : G.card ≤ 10 := by
    have inj : Function.Injective (fun v : ↥G => liftCode x (ix v)) := by
      intro v w hh
      have e := (cert v w (subcode x (ix v) (ix w) hh)).2 hh
      exact Subtype.ext ((eq v).symm.trans ((congrArg row e).trans (eq w)))
    simpa using Fintype.card_le_of_injective _ inj
  have hc : H.card ≤ 4 := by
    let up : ↥H → ↥G := fun v => ⟨v.val,sub' v.property⟩
    have inj : Function.Injective (fun v : ↥H => traceCode x (ix (up v))) := by
      intro v w hh
      have t := from_test (cert (up v) (up w) hh).1
      rw [eq,eq] at t
      simp only [insert_eq_of_mem (mem_singleton_self _)] at t
      exact Subtype.ext (one v.val v.property w.val w.property t)
    simpa using Fintype.card_le_of_injective _ inj
  rw [card_image_of_injective _ UDropBall.distinct, card_univ, Fintype.card_fin] at large
  omega
