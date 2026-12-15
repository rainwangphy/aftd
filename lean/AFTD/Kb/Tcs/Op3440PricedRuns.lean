import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440RunPriceDuality
import AFTD.Kb.Tcs.Op3440StitchRuns

/-!
# op3440_priced_runs

Topic: graphs   Node: 90b880e04ef5

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of disjoint runs and tests of the gate length conditions.

In a finite simple graph take n+1 distinct anchors x in order and sets F(i), B(j) with indices from 0 through n−1. Every F(i) union B(j) avoids the anchors, and any two such unions are disjoint whenever both indices differ. Suppose that for each j there is a simple path of length r(j) from x(j) to x(j+1) with all internal vertices in F(j) union B(j). The sum of the r bounds the lengths of all simple paths between the first and last anchors. There are integer prices p such that for all i,j every simple path Q from x(j) to x(j+1) with internal vertices in F(i) union B(j) satisfies length(Q)+p(i) ≤ r(j)+p(j).
-/

set_option maxHeartbeats 3000000

open Finset in
theorem op3440_priced_runs {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (x : Fin (n+1) → V) (hx : Function.Injective x)
    (F B : Fin n → Set V)
    (hf : ∀ i j k, x k ∉ F i ∪ B j)
    (hd : ∀ i j a b, i ≠ a → j ≠ b → Disjoint (F i ∪ B j) (F a ∪ B b))
    (r : Fin n → ℕ)
    (home : ∀ j : Fin n, ∃ R : G.Walk (x j.castSucc) (x j.succ), R.IsPath ∧ R.length = r j ∧
      ∀ z ∈ R.support, z = x j.castSucc ∨ z = x j.succ ∨ z ∈ F j ∪ B j)
    (hmax : ∀ Q : G.Walk (x 0) (x (Fin.last n)), Q.IsPath → Q.length ≤ ∑ j, r j) :
    ∃ p : Fin n → ℤ, ∀ i j : Fin n, ∀ Q : G.Walk (x j.castSucc) (x j.succ), Q.IsPath →
      (∀ z ∈ Q.support, z = x j.castSucc ∨ z = x j.succ ∨ z ∈ F i ∪ B j) →
      (Q.length : ℤ) + p i ≤ (r j : ℤ) + p j := by
  classical
  let A (j i : Fin n) (l : ℕ) : Prop :=
    ∃ Q : G.Walk (x j.castSucc) (x j.succ), Q.IsPath ∧ Q.length = l ∧
      ∀ z ∈ Q.support, z = x j.castSucc ∨ z = x j.succ ∨ z ∈ F i ∪ B j
  let E (j i : Fin n) := ∃ l, A j i l
  have pack (σ : Equiv.Perm (Fin n)) (s : Fin n → ℕ) (hs : ∀ j, A j (σ j) (s j)) :
      ∑ j, s j ≤ ∑ j, r j := by
    unfold A at hs
    choose Q hQ hlen hsub using hs
    obtain ⟨P,hP,he,_⟩ := op3440_stitch_runs x hx (fun j => F (σ j) ∪ B j)
      (fun j k => hf _ _ _) (fun i j hij => hd _ _ _ _ (σ.injective.ne hij) hij) Q hQ hsub
    rw [show s = (fun j => (Q j).length) by funext j; exact (hlen j).symm,← he]
    exact hmax P hP
  let S (j i : Fin n) := {l : ℕ | A j i l}
  have bound (j i : Fin n) : BddAbove (S j i) := by
    refine ⟨Fintype.card V,?_⟩
    rintro l ⟨Q,hQ,rfl,_⟩
    have h := hQ.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at h
    omega
  let L := fun j i => sSup (S j i)
  have attain (j i : Fin n) (h : E j i) : A j i (L j i) :=
    Nat.sSup_mem (show (S j i).Nonempty from h) (bound _ _)
  have le (j i : Fin n) (l : ℕ) (h : A j i l) : l ≤ L j i :=
    le_csSup (bound _ _) h
  have diag (j : Fin n) : E j j := ⟨r j,home j⟩
  have eq (j : Fin n) : L j j = r j := by
    have hl := pack 1 (fun k => L k k) (fun k => attain k k (diag k))
    have hr (k : Fin n) (_ : k ∈ univ) : r k ≤ L k k := le k k _ (home k)
    exact ((sum_eq_sum_iff_of_le hr).mp (le_antisymm (sum_le_sum hr) hl) j (mem_univ _)).symm
  let w := fun j i => (L j i : ℤ) - r j
  have perm (σ : Equiv.Perm (Fin n)) (hσ : ∀ j, E j (σ j)) : (∑ j, w j (σ j)) ≤ 0 := by
    unfold w
    rw [sum_sub_distrib,sub_nonpos]
    exact_mod_cast pack σ (fun j => L j (σ j)) (fun j => attain _ _ (hσ j))
  obtain ⟨p,hp⟩ := op3440_run_price_duality E w diag (by intro j; simp [w,eq]) perm
  refine ⟨p,?_⟩
  intro i j Q hQ hsub
  have ha : A j i Q.length := ⟨Q,hQ,rfl,hsub⟩
  have hl := le j i _ ha
  have hh := hp j i ⟨_,ha⟩
  unfold w at hh
  omega
