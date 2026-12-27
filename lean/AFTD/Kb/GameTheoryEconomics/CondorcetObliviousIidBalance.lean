import AFTD.Prelude

/-!
# condorcet_oblivious_iid_balance

Topic: social_choice   Node: e9424af6e383

Provenance: helper lemma. OP-4157, IN-2930. Step in condorcet_oblivious_independent, the independent-input part of the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md.

Let n and r be natural numbers with 1 ≤ r ≤ 4. A function g from finite subsets of Fin n to Fin n assigns equally many k-subsets to every rank for each k from 1 to 4. Then for every a in Fin n, n times the number of functions x from Fin r to Fin n with g of the image of x equal to a is n to the power r.
-/

open Finset

theorem condorcet_oblivious_iid_balance (n r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (g : Finset (Fin n) → Fin n)
    (hb : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ a b : Fin n,
      #(((univ : Finset (Fin n)).powersetCard k).filter (fun W => g W = a)) =
      #(((univ : Finset (Fin n)).powersetCard k).filter (fun W => g W = b))) (a : Fin n) :
    n * #((univ : Finset (Fin r → Fin n)).filter (fun x => g (univ.image x) = a)) = n ^ r := by
  classical
  let supp (x : Fin r → Fin n) := univ.image x
  let V (W : Finset (Fin n)) := (univ : Finset (Fin r → Fin n)).filter (fun x => supp x = W)
  have same (A B : Finset (Fin n)) (h : #A = #B) : #(V A) = #(V B) := by
    let e : {i // i ∈ A} ≃ {i // i ∈ B} := Fintype.equivOfCardEq (by simpa using h)
    let p := e.extendSubtype
    have hp : A.image p = B := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact e.extendSubtype_mem y hy
      · rw [card_image_of_injective _ p.injective, h]
    apply card_equiv (Equiv.arrowCongr (Equiv.refl (Fin r)) p)
    intro x
    simp only [V, mem_filter, mem_univ, true_and]
    change supp x = A ↔ univ.image (p ∘ x) = B
    rw [← image_image, ← hp]
    exact (image_inj p.injective).symm
  let U (k : ℕ) (b : Fin n) :=
    ((univ : Finset (Fin n)).powersetCard k).filter (fun W => g W = b)
  let F (b : Fin n) := (univ : Finset (Fin r → Fin n)).filter (fun x => g (supp x) = b)
  let K := Icc 1 4
  let sz (x : Fin r → Fin n) := #(supp x)
  have eq (b : Fin n) : #(F b) = ∑ k ∈ K, ∑ W ∈ U k b, #(V W) := by
    have hs : Set.MapsTo sz ↑(F b) ↑K := by
      intro x _
      apply mem_Icc.mpr
      constructor
      · exact card_pos.mpr ⟨x ⟨0,hr⟩, mem_image_of_mem x (mem_univ _)⟩
      · exact le_trans card_image_le (by simpa using hr')
    rw [card_eq_sum_card_fiberwise hs]
    refine sum_congr rfl fun k _ => ?_
    have hsu : Set.MapsTo supp ↑((F b).filter (fun x => sz x = k)) ↑(U k b) := by
      intro x hx
      obtain ⟨hx', he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, he⟩, (mem_filter.mp hx').2⟩
    rw [card_eq_sum_card_fiberwise hsu]
    refine sum_congr rfl fun W hw => ?_
    obtain ⟨hw', hgw⟩ := mem_filter.mp hw
    have hW := (mem_powersetCard.mp hw').2
    congr 1
    ext x
    simp only [F, sz, V, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact ⟨hgw,hW⟩,h⟩⟩
  have hconst (b : Fin n) : #(F b) = #(F a) := by
    rw [eq b, eq a]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk4⟩ := mem_Icc.mp hk
    have hcard : #(U k b) = #(U k a) := hb k hk1 hk4 b a
    by_cases he : (U k a).Nonempty
    · obtain ⟨W,hw⟩ := he
      have hwk := (mem_powersetCard.mp (mem_filter.mp hw).1).2
      have hv (d : Fin n) : ∑ X ∈ U k d, #(V X) = #(U k d) * #(V W) := by
        apply sum_const_nat
        exact fun X hx => same X W ((mem_powersetCard.mp (mem_filter.mp hx).1).2.trans hwk.symm)
      rw [hv b, hv a, hcard]
    · have h1 := not_nonempty_iff_eq_empty.mp he
      have h2 : U k b = ∅ := card_eq_zero.mp (hcard.trans (by rw [h1, card_empty]))
      simp [h1,h2]
  have hs : Set.MapsTo (fun x => g (supp x)) ↑(univ : Finset (Fin r → Fin n))
      ↑(univ : Finset (Fin n)) := fun _ _ => mem_univ _
  have he : #(univ : Finset (Fin r → Fin n)) = ∑ b, #(F b) :=
    card_eq_sum_card_fiberwise hs
  rw [sum_const_nat (m := #(F a)) (fun b _ => hconst b)] at he
  simpa [F, supp] using he.symm
