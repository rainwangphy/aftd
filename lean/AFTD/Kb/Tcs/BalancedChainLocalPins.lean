import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainLightStarts
import AFTD.Kb.Tcs.BalancedChainBulkHits

/-!
# balanced_chain_local_pins

Topic: combinatorics   Node: 3f956078095f

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Let |F| ≤ Ch on 2(p+t) sites with h ≤ t and p ≤ 3t, and |W| ≤ t/4. At the indicated scale L some t pins containing W hit every difference of size at least L outside W between two members of F within distance 4L of X, for at least half the X in any subfamily of size at least h having at most 4L+1 members in each ball of radius 4L.
-/

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_local_pins {p t L h C : ℕ}
    (lp : 0 < L) (tp : p ≤ 3*t) (ht : h ≤ t)
    (ex : 4*(C*(2*(C*(4*L+1)))^2)*15^L ≤ 16^L)
    (F : Finset (Finset (Fin (2*(p+t))))) (size : F.card ≤ C*h)
    (W : Finset (Fin (2*(p+t)))) (w : 4*W.card ≤ t) :
    ∃ P : Finset (Fin (2*(p+t))), W ⊆ P ∧ P.card = t ∧
      ∀ G ⊆ F, h ≤ G.card →
      (∀ B : Finset (Fin (2*(p+t))),
        (G.filter (fun X => (X \ B).card ≤ 4*L ∧ (B \ X).card ≤ 4*L)).card ≤ 4*L+1) →
      ∃ G' ⊆ G, G.card ≤ G'.card * 2 ∧ ∀ X ∈ G', ∀ S ∈ F, ∀ T ∈ F,
        (X \ S).card ≤ 4*L → (S \ X).card ≤ 4*L →
        (X \ T).card ≤ 4*L → (T \ X).card ≤ 4*L →
        L ≤ ((T \ S) \ W).card → ∃ x ∈ (T \ S) \ W, x ∈ P := by
  classical
  let K := C*(4*L+1)
  let N := fun X : Finset (Fin (2*(p+t))) =>
    F.filter (fun B => (X \ B).card ≤ 4*L ∧ (B \ X).card ≤ 4*L)
  let I := F.filter (fun X => (N X).card ≤ 2*K)
  let U := fun X => ((N X) ×ˢ (N X)).image (fun z => (z.2 \ z.1) \ W)
  let E := (I.biUnion U).filter (fun D => L ≤ D.card)
  have ue (X) (hx : X ∈ I) : (U X).card ≤ (2*K)^2 := by
    have c := (mem_filter.mp hx).2
    apply card_image_le.trans
    rw [card_product,pow_two]
    exact Nat.mul_le_mul c c
  have cap : E.card ≤ (C*t)*(2*K)^2 := by
    calc
      _ ≤ (I.biUnion U).card := card_filter_le _ _
      _ ≤ ∑ X ∈ I, (U X).card := card_biUnion_le
      _ ≤ ∑ _X ∈ I, (2*K)^2 := sum_le_sum ue
      _ = I.card*(2*K)^2 := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (size.trans
        (Nat.mul_le_mul_left _ ht)))
  have area : 4*E.card*15^L ≤ t*16^L := by
    calc
      _ ≤ 4*((C*t)*(2*K)^2)*15^L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
      _ = t*(4*(C*(2*K)^2)*15^L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ex
  obtain ⟨P,wp,cp,hit⟩ :=
    balanced_chain_bulk_hits W E tp lp w (fun _ he => (mem_filter.mp he).2) area
  refine ⟨P,wp,cp,?_⟩
  intro G gf hg capG
  have few : F.card * (4*L+1) ≤ G.card * K := by
    unfold K
    rw [← mul_assoc G.card, mul_comm G.card]
    exact Nat.mul_le_mul_right _ (size.trans (Nat.mul_le_mul_left _ hg))
  refine ⟨G.filter (fun X => (N X).card ≤ 2*K), filter_subset _ _,
    balanced_chain_light_starts F G (4*L) K capG few,?_⟩
  intro X hx S hs T hT a b c d sz
  obtain ⟨x,nx⟩ := mem_filter.mp hx
  have hns : S ∈ N X := mem_filter.mpr ⟨hs,a,b⟩
  have it : T ∈ N X := mem_filter.mpr ⟨hT,c,d⟩
  apply hit
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨gf x,nx⟩,
    mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hns,it⟩,rfl⟩⟩,sz⟩
