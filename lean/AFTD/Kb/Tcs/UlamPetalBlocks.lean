import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_petal_blocks

Topic: combinatorics   Node: 66be769b9004

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

For b≥2 let A be a collection of at least mb label sets of size at least three. Assume their parts outside C each have at least two elements and are pairwise disjoint. There are m disjoint blocks of b labels each, with a chosen pair of distinct labels x,y inside each block and an anchor r outside all blocks for each pair, such that each triple x,y,r lies in one of the sets of A.
-/

set_option maxHeartbeats 1300000
open Finset UBound

theorem ulam_petal_blocks {n b m : ℕ} (hb : 2 ≤ b) (A : Finset (Pool n)) (C : Pool n)
    (many : m*b ≤ A.card) (pet : ∀ Q ∈ A, 3 ≤ Q.card ∧ 2 ≤ (Q \ C).card)
    (pair : ∀ Q ∈ A, ∀ T ∈ A, Q ≠ T → Q ∩ T ⊆ C) :
    ∃ (S : Fin m → Pool n) (x y r : Fin m → Fin n) (Q : Fin m → Pool n),
      (∀ i, (S i).card = b ∧ Q i ∈ A ∧ x i ∈ S i ∧ y i ∈ S i ∧ x i ≠ y i ∧
        x i ∈ Q i ∧ y i ∈ Q i ∧ r i ∈ Q i ∧ r i ∉ S i) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (∀ i j, r i ∉ S j) := by
  classical
  let o : Fin b := ⟨0, by omega⟩
  obtain ⟨Q,hQ⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m × Fin b) (s := A)
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using many)
  have good (p : Fin m × Fin b) : Q p ∈ A := hQ ⟨p,rfl⟩
  have unique {p q : Fin m × Fin b} {z : Fin n}
      (hz : z ∈ Q p \ C) (hq : z ∈ Q q) : p = q := by
    by_contra ne
    exact (mem_sdiff.mp hz).2 (pair _ (good p) _ (good q) (Q.injective.ne ne)
      (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hq⟩))
  have pick (p : Fin m × Fin b) : ∃ x y r : Fin n,
      x ∈ Q p \ C ∧ y ∈ Q p \ C ∧ x ≠ y ∧ r ∈ Q p ∧ r ∉ ({x,y} : Pool n) := by
    obtain ⟨big,two⟩ := pet _ (good p)
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp two
    have size : ({x,y} : Pool n).card = 2 := by simp [ne]
    have nonempty : 0 < (Q p \ {x,y}).card := by
      have le := le_card_sdiff ({x,y} : Pool n) (Q p)
      omega
    obtain ⟨r,hr⟩ := card_pos.mp nonempty
    exact ⟨x,y,r,hx,hy,ne,mem_sdiff.mp hr⟩
  choose x y r data using pick
  let P (p : Fin m × Fin b) := ({x p,y p} : Pool n)
  have inside (p : Fin m × Fin b) : P p ⊆ Q p \ C := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ (data p).1
    · exact (mem_singleton.mp h).symm ▸ (data p).2.1
  let T (i : Fin m) := (univ : Finset (Fin b)).biUnion fun j => P (i,j)
  have inc (i : Fin m) (j : Fin b) : P (i,j) ⊆ T i :=
    fun _ hz => mem_biUnion.mpr ⟨j,mem_univ _,hz⟩
  have large (i : Fin m) : b ≤ (T i).card := by
    have inj : Function.Injective (fun j : Fin b => x (i,j)) := by
      intro j k h
      have hk : x (i,j) ∈ Q (i,k) := by
        rw [show x (i,j) = x (i,k) from h]
        exact (mem_sdiff.mp (data (i,k)).1).1
      exact congrArg Prod.snd (unique (data (i,j)).1 hk)
    have sub : univ.image (fun j : Fin b => x (i,j)) ⊆ T i :=
      image_subset_iff.mpr fun j _ => inc i j (mem_insert_self _ _)
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub
  have pickS (i : Fin m) : ∃ D, P (i,o) ⊆ D ∧ D ⊆ T i ∧ D.card = b :=
    exists_subsuperset_card_eq (inc i o) (by simpa [P,(data (i,o)).2.2.1] using hb) (large i)
  choose S keep sub size using pickS
  have avoid (i j : Fin m) : r (i,o) ∉ S j := by
    intro h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp (sub j h)
    have e := unique (inside (j,k) hk) (data (i,o)).2.2.2.1
    change r (i,o) ∈ P (j,k) at hk
    rw [e] at hk
    exact (data (i,o)).2.2.2.2 hk
  refine ⟨S,fun i => x (i,o),fun i => y (i,o),fun i => r (i,o),fun i => Q (i,o),
    ?_,?_,avoid⟩
  · intro i
    obtain ⟨hx,hy,ne,hr,_⟩ := data (i,o)
    exact ⟨size i,good _,keep i (mem_insert_self _ _),
      keep i (mem_insert_of_mem (mem_singleton_self _)),ne,(mem_sdiff.mp hx).1,
      (mem_sdiff.mp hy).1,hr,avoid i i⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp (sub i hi)
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (sub j hj)
    have e := unique (inside (i,k) hk) (mem_sdiff.mp (inside (j,l) hl)).1
    exact ne (congrArg Prod.fst e)
