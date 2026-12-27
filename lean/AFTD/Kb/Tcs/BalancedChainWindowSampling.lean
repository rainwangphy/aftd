import AFTD.Prelude
import AFTD.Kb.Tcs.SunflowerBound

/-!
# balanced_chain_window_sampling

Topic: combinatorics   Node: 6d1325332d0a

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For sufficiently many indexed sets of at most K elements in a finite ground set, the number of eight-colorings in which every subcollection has at least as many nonzero labels in its union as its number of indices, multiplied by any prescribed H, is at most the number of all colorings.
-/

namespace BalancedWindow
open Finset

private theorem petals (K m : ℕ) (hm : 2 ≤ m)
    {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (W : ι → Finset α)
    (hN : (K + 1).factorial * (m - 1) ^ (K + 1) < I.card)
    (hW : ∀ i ∈ I, (W i).card ≤ K) :
    ∃ P ⊆ I, P.card = m ∧ ∃ C : Finset α, C.card ≤ K + 1 ∧
      ∀ i ∈ P, ∀ j ∈ P, i ≠ j → W i ∩ W j ⊆ C := by
  let a : α → α ⊕ (ι × ℕ) := Sum.inl
  let b (i : ι) : ℕ → α ⊕ (ι × ℕ) := fun k => Sum.inr (i,k)
  let V (i : ι) := (W i).image a ∪ (range (K + 1 - (W i).card)).image (b i)
  have ha : Function.Injective a := by
    intro x y h
    simpa [a] using h
  have hV : ∀ i ∈ I, (V i).card = K + 1 := by
    intro i hi
    have hb : Function.Injective (b i) := by
      intro x y h
      simpa [b] using h
    have hd : Disjoint ((W i).image a) ((range (K + 1 - (W i).card)).image (b i)) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨u, -, rfl⟩ := mem_image.mp hx
      obtain ⟨v, -, hv⟩ := mem_image.mp hy
      simp [a,b] at hv
    dsimp only [V]
    rw [card_union_of_disjoint hd, card_image_of_injective _ ha,
      card_image_of_injective _ hb, card_range]
    have := hW i hi
    omega
  have hiV : Set.InjOn V (I : Set ι) := by
    intro i hi j _ e
    have h0 : b i 0 ∈ V i := by
      refine mem_union.mpr (.inr (mem_image.mpr ⟨0, mem_range.mpr ?_, rfl⟩))
      have := hW i hi
      omega
    rw [e] at h0
    rcases mem_union.mp h0 with h | h
    · obtain ⟨x, -, hx⟩ := mem_image.mp h
      simp [a,b] at hx
    · obtain ⟨x, -, hx⟩ := mem_image.mp h
      simp [b] at hx
      exact hx.1.symm
  have hu : ∀ A ∈ I.image V, A.card = K + 1 := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact hV i hi
  obtain ⟨G, hG, hGm, U, hU⟩ := sunflower_bound hm (I.image V) hu (by
    rwa [card_image_of_injOn hiV])
  let P := I.filter (fun i => V i ∈ G)
  have hPI : P ⊆ I := filter_subset _ _
  have hPG : P.image V = G := by
    ext A
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hG h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  have hPm : P.card = m := by
    have hpinj : Set.InjOn V (P : Set ι) :=
      fun _ hi _ hj e => hiV (hPI hi) (hPI hj) e
    rw [← card_image_of_injOn hpinj, hPG, hGm]
  let C := (I.biUnion W).filter (fun x => a x ∈ U)
  refine ⟨P,hPI,hPm,C,?_,?_⟩
  · obtain ⟨A,hA⟩ := card_pos.mp (show 0 < G.card by omega)
    have hc : C.image a ⊆ U := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    rw [← card_image_of_injective _ ha]
    exact (card_le_card hc).trans ((card_le_card (hU.1 A hA)).trans (hu A (hG hA)).le)
  · intro i hi j hj ne x hx
    obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hPI hi,hxi⟩,?_⟩
    have neq : V i ≠ V j := fun e => ne (hiV (hPI hi) (hPI hj) e)
    rw [← hU.2 _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 neq]
    exact mem_inter.mpr ⟨mem_union.mpr (.inl (mem_image_of_mem _ hxi)),
      mem_union.mpr (.inl (mem_image_of_mem _ hxj))⟩

private theorem count (K : ℕ) {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (P : Finset ι) (D : ι → Finset α) (F : Finset (α → Fin 8))
    (hd : ∀ i ∈ P, (D i).card ≤ K)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (D i) (D j))
    (hz : ∀ f ∈ F, (P.filter (fun j => ∀ x ∈ D j, f x = 0)).card ≤ K + 1) :
    P.card * F.card ≤ (8 ^ K * (K + 2)) * Fintype.card (α → Fin 8) := by
  classical
  let X := P ×ˢ F
  let Z (f : α → Fin 8) := P.filter (fun j => ∀ x ∈ D j, f x = 0)
  let clear (p : ι × (α → Fin 8)) (x : α) : Fin 8 := if x ∈ D p.1 then 0 else p.2 x
  have hclear : ∀ g ∈ X.image clear, (Z g).card ≤ K + 2 := by
    intro g hg
    obtain ⟨⟨i,f⟩,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨hi,hf⟩ := mem_product.mp hp
    have sub : Z (clear (i,f)) ⊆ insert i (Z f) := by
      intro j hj
      obtain ⟨hj,hj0⟩ := mem_filter.mp hj
      by_cases e : j = i
      · exact mem_insert.mpr (.inl e)
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨hj,?_⟩))
      intro x hx
      have hn : x ∉ D i := disjoint_left.mp (hsep j hj i hi e) hx
      simpa [clear,hn] using hj0 x hx
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (hz f hf)))
  have hfib : ∀ g ∈ X.image clear,
      (X.filter (fun p => clear p = g)).card ≤ 8 ^ K * (K + 2) := by
    intro g hg
    let Y := X.filter (fun p => clear p = g)
    have hmap : ∀ p ∈ Y, p.1 ∈ Z g := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨(mem_product.mp hp).1, ?_⟩
      intro x hx
      rw [← he]
      simp [clear,hx]
    refine (card_le_mul_card_image_of_maps_to (f := Prod.fst) hmap (8 ^ K) ?_).trans
      (Nat.mul_le_mul_left _ (hclear g hg))
    intro i hi
    let R (p : ι × (α → Fin 8)) (x : ↥(D i)) := p.2 x
    have inj : Set.InjOn R ((Y.filter (fun p => p.1 = i)) : Set (ι × (α → Fin 8))) := by
      rintro ⟨j,f⟩ hp ⟨k,l⟩ hq er
      obtain ⟨hp,hj⟩ := mem_filter.mp hp
      obtain ⟨hq,hk⟩ := mem_filter.mp hq
      change j = i at hj
      change k = i at hk
      subst j
      subst k
      have e : clear (i,f) = clear (i,l) :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      have ef : f = l := by
        funext x
        by_cases hx : x ∈ D i
        · exact congrFun er ⟨x,hx⟩
        · simpa [clear,hx] using congrFun e x
      exact congrArg (fun z => (i,z)) ef
    refine (card_le_card_of_injOn (t := univ) R (fun _ _ => mem_univ _) inj).trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide : 0 < 8) (hd i (mem_filter.mp hi).1)
  have h := (card_le_mul_card_image X (8 ^ K * (K + 2)) hfib).trans
    (Nat.mul_le_mul_left _ (card_le_univ (X.image clear)))
  rwa [show X.card = P.card * F.card from card_product _ _] at h

end BalancedWindow

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_window_sampling (K H : ℕ) :
    ∃ N : ℕ, ∀ {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (W : ι → Finset α), N ≤ I.card → (∀ i ∈ I, (W i).card ≤ K) →
    H * (univ.filter (fun f : α → Fin 8 => ∀ J ⊆ I,
      J.card ≤ ((J.biUnion W).filter (fun x => f x ≠ 0)).card)).card ≤
      Fintype.card (α → Fin 8) := by
  let b := 8 ^ K * (K + 2)
  have hb : 0 < b := by unfold b; positivity
  let m := b * H + 2
  refine ⟨(K + 1).factorial * (m - 1) ^ (K + 1) + 1, ?_⟩
  intro α ι _ _ _ I W hN hW
  obtain ⟨P,hP,hPm,C,hC,hs⟩ := BalancedWindow.petals K m (by omega) I W hN hW
  let D (i : ι) := W i \ C
  let F := univ.filter (fun f : α → Fin 8 => ∀ J ⊆ I,
    J.card ≤ ((J.biUnion W).filter (fun x => f x ≠ 0)).card)
  have hd : ∀ i ∈ P, (D i).card ≤ K :=
    fun i hi => (card_le_card sdiff_subset).trans (hW i (hP hi))
  have hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (D i) (D j) := by
    intro i hi j hj ne
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (hs i hi j hj ne (mem_inter.mpr
      ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩))
  have hz : ∀ f ∈ F, (P.filter (fun j => ∀ x ∈ D j, f x = 0)).card ≤ K + 1 := by
    intro f hf
    let J := P.filter (fun j => ∀ x ∈ D j, f x = 0)
    have sub : J ⊆ I := (filter_subset _ _).trans hP
    refine ((mem_filter.mp hf).2 J sub).trans ((card_le_card ?_).trans hC)
    intro x hx
    obtain ⟨hxu,hx0⟩ := mem_filter.mp hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hxu
    by_contra hn
    exact hx0 ((mem_filter.mp hj).2 x (mem_sdiff.mpr ⟨hxj,hn⟩))
  have h := BalancedWindow.count K P D F hd hsep hz
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right F.card (show b * H ≤ P.card by rw [hPm]; unfold m; omega)).trans h
