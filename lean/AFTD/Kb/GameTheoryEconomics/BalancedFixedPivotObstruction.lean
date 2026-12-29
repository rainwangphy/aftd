import AFTD.Prelude

/-!
# balanced_fixed_pivot_obstruction

Topic: fair_division   Node: fa4b37888130

Provenance: helper lemma. IN-3290, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. See the campaign note pivot.md for the common two-level spare test associated to balanced_triple_core_single_bad. Experiments 90634 and 90655. Obstruction to first fixing spares outside a maximum matching.

Let 0 < s < k < n, m=nk+s and let M be nk−1 marked points among m. Fix any s-element subset Z of M. There are n−1 disjoint k-sets inside M minus Z. Every such packing leaves fewer than k−1 points of M minus Z uncovered. For every packing of n disjoint k-sets anywhere on the ground set, some member is not contained in M, and some member has the property that for every z in Z every subset of that member extended by z is contained in M. Conversely there is an s-set D such that every k-set disjoint from D, extended by any d in D, contains a k-subset not contained in M.
-/

open Finset

namespace Fixed3290
variable {m n k : ℕ}
def packing (k : ℕ) (C : Fin n → Finset (Fin m)) : Prop :=
  (∀ i, (C i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (C i) (C j)

lemma pack (n k : ℕ) (S : Finset (Fin m)) (hs : n*k ≤ S.card) :
    ∃ C : Fin n → Finset (Fin m), packing k C ∧ ∀ i, C i ⊆ S := by
  have sz : Fintype.card (Fin n × Fin k) ≤ Fintype.card ↥S := by simpa using hs
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
  let g : Fin n → Fin k → Fin m := fun i j => (f (i,j)).1
  have inj {i j : Fin n} {u v : Fin k} (h : g i u = g j v) : i = j ∧ u = v :=
    Prod.mk.inj (f.injective (Subtype.ext h))
  refine ⟨fun i => univ.image (g i),⟨?_,?_⟩,?_⟩
  · intro i
    have h : Function.Injective (g i) := fun _ _ e => (inj e).2
    simp [card_image_of_injective _ h]
  · intro i j ne
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,e⟩ := mem_image.mp hz
    exact ne (inj e.symm).1
  intro i y hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  exact (f (i,u)).2

lemma total {C : Fin n → Finset (Fin m)} (h : packing k C) :
    (univ.biUnion C).card = n*k := by
  rw [card_biUnion (fun i _ j _ ne => h.2 i j ne)]
  simp [h.1]

end Fixed3290
open Fixed3290

theorem balanced_fixed_pivot_obstruction {m n k s : ℕ}
    (pos : 0 < s) (lt : s < k) (small : k < n) (size : m = n*k+s)
    (M Z : Finset (Fin m)) (marks : M.card = n*k-1) (num : Z.card = s) (sub : Z ⊆ M) :
    (∃ C : Fin (n-1) → Finset (Fin m), packing k C ∧ ∀ i, C i ⊆ M \ Z) ∧
    (∀ C : Fin (n-1) → Finset (Fin m), packing k C → (∀ i, C i ⊆ M \ Z) →
      ((M \ Z) \ univ.biUnion C).card < k-1) ∧
    (∀ C : Fin n → Finset (Fin m), packing k C →
      (∃ i, ¬ C i ⊆ M) ∧ ∃ j, ∀ z ∈ Z, ∀ Y ⊆ insert z (C j), Y ⊆ M) ∧
    (∃ D : Finset (Fin m), D.card = s ∧ ∀ C : Finset (Fin m), C.card = k →
      Disjoint C D → ∀ d ∈ D, ∃ Y ⊆ insert d C, Y.card = k ∧ ¬ Y ⊆ M) := by
  have product : 0 < n*k := Nat.mul_pos (by omega) (by omega)
  have comp : (Mᶜ).card = s+1 := by
    rw [card_compl,Fintype.card_fin]
    omega
  have rest : (M \ Z).card = n*k-1-s := by rw [card_sdiff_of_subset sub,marks,num]
  refine ⟨pack (n-1) k _ ?_,?_,?_,?_⟩
  · rw [Nat.sub_mul,one_mul,rest]
    omega
  · intro C pc inside
    have all : univ.biUnion C ⊆ M \ Z := biUnion_subset.mpr (fun i _ => inside i)
    rw [card_sdiff_of_subset all,total pc,rest,Nat.sub_mul,one_mul]
    omega
  · intro C pc
    constructor
    · by_contra! no
      have bound := card_le_card (show univ.biUnion C ⊆ M from
        biUnion_subset.mpr (fun i _ => no i))
      rw [total pc,marks] at bound
      omega
    have high : ∃ j, C j ⊆ M := by
      by_contra! no
      have out (i) : ∃ y, y ∈ C i ∧ y ∉ M := not_subset.mp (no i)
      choose f hf using out
      have inj : Function.Injective f := by
        intro i j e
        by_contra ne
        exact disjoint_left.mp (pc.2 i j ne) (hf i).1 (e.symm ▸ (hf j).1)
      have contained : univ.image f ⊆ Mᶜ := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact mem_compl.mpr (hf i).2
      have bound := card_le_card contained
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,comp] at bound
      omega
    obtain ⟨j,h⟩ := high
    exact ⟨j,fun z hz _ hy => hy.trans (insert_subset (sub hz) h)⟩
  obtain ⟨D,ds,cd⟩ := exists_subset_card_eq (show s ≤ (Mᶜ).card by omega)
  refine ⟨D,cd,?_⟩
  intro C c dis d hd
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have off : d ∉ C := fun h => disjoint_left.mp dis h hd
  refine ⟨insert d (C.erase x),insert_subset_insert d (erase_subset _ _),?_,?_⟩
  · rw [card_insert_of_notMem (fun h => off (mem_of_mem_erase h)),card_erase_of_mem hx,c]
    omega
  exact fun h => mem_compl.mp (ds hd) (h (mem_insert_self _ _))
