import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFavoriteRepresentatives
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_favorite_release

Topic: fair_division   Node: b3423c09939f

Provenance: helper lemma. OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

Extend the plan for the representatives to a disjoint group B with two further regular goods per member and with the same marker. When the released group is empty every favorite of B must occur in the reserved stock. Under the stated size inequalities and distinctness hypotheses the plan holds on the union.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxFavorite

theorem efx_favorite_release {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → Fin m)
    (B C D : Finset (Fin n)) (R : Bag m) (b : ℕ)
    (hu : ∀ i g, 0 ≤ u i g) (best : ∀ i x, u i x ≤ u i (f i)) (pair : Small u f)
    (off : Disjoint B (D ∪ C)) (sep : Disjoint D C) (inj : Set.InjOn f ↑D)
    (cross : ∀ i ∈ D, ∀ j ∈ C, Safe u f j (f i)) (keep : ∀ i ∈ D, f i ∉ R)
    (reg : ∀ i, ∀ x ∈ R, Safe u f i x) (cover : C.card = 0 → ∀ i ∈ B, f i ∈ D.image f)
    (bs : b ≤ 1) (lo : 2*B.card+2*C.card ≤ R.card)
    (hi : R.card ≤ 2*B.card+D.card+3*C.card+b)
    (up : b = 1 → R.card = 2*B.card+D.card+3*C.card+1) :
    Plan u f (B ∪ (D ∪ C)) (D.image f ∪ R) R b C.card := by
  classical
  induction B using Finset.induction_on generalizing C D R with
  | empty =>
    simp only [card_empty,mul_zero,zero_add,empty_union] at lo hi up ⊢
    exact efx_favorite_representatives u f C D R R b hu best pair sep inj cross keep reg bs lo hi up
      (fun _ => rfl)
  | @insert i B ib ih =>
    rw [card_insert_of_notMem ib] at lo hi up
    have out : i ∉ B ∪ (D ∪ C) := fun h =>
      (mem_union.mp h).elim ib (disjoint_left.mp off (mem_insert_self i B))
    have rem : Disjoint B (D ∪ C) := off.mono_left (subset_insert _ _)
    obtain ⟨A,ar,az⟩ := exists_subset_card_eq (s:=R) (n:=2) (by omega)
    obtain ⟨P,pm,top⟩ := (powersetCard 2 R).exists_max_image (EfxTwin.V (u i))
      ⟨A,mem_powersetCard.mpr ⟨ar,az⟩⟩
    obtain ⟨pr,pz⟩ := mem_powersetCard.mp pm
    have maxP (Q : Bag m) (qr : Q ⊆ R) (qz : Q.card = 2) :
        EfxTwin.V (u i) Q ≤ EfxTwin.V (u i) P := top _ (mem_powersetCard.mpr ⟨qr,qz⟩)
    rw [insert_union]
    by_cases stop : f i ∈ D.image f ∧ EfxTwin.V (u i) P < u i (f i)
    · obtain ⟨⟨j,jd,eq⟩,large⟩ := And.intro (mem_image.mp stop.1) stop.2
      have absent := disjoint_left.mp sep jd
      have union : D.erase j ∪ insert j C = D ∪ C := by
        ext k
        simp only [mem_union,mem_erase,mem_insert]
        grind
      have no : f i ∉ (D.erase j).image f := by
        intro h
        obtain ⟨k,km,ke⟩ := mem_image.mp h
        obtain ⟨diff,kd⟩ := mem_erase.mp km
        exact diff (inj kd jd (ke.trans eq.symm))
      have ds : Disjoint (D.erase j) (insert j C) := by
        refine disjoint_left.mpr ?_
        intro k km kc
        exact (mem_insert.mp kc).elim (mem_erase.mp km).1
          (disjoint_left.mp sep (mem_erase.mp km).2)
      have cz := card_insert_of_notMem absent
      have dz := card_erase_add_one jd
      have diff (k) (t : k ∈ D.erase j) (a) (w : a ∈ insert j C) : Safe u f a (f k) := by
        obtain ⟨ne,kd⟩ := mem_erase.mp t
        rcases mem_insert.mp w with rfl|h
        · exact .inl (fun e => ne (inj kd jd e))
        exact cross k kd _ h
      have held : f i ∉ R := by rw [← eq];exact keep j jd
      have next := ih (insert j C) (D.erase j) R (by rwa [union]) ds
        (fun _ t _ v => inj (mem_of_mem_erase t) (mem_of_mem_erase v)) diff
        (fun _ t => keep _ (mem_of_mem_erase t)) reg
        (fun _ => by omega) (by omega) (by omega) (fun be => by have := up be;omega)
      rw [union] at next
      have split : D.image f ∪ R = {f i} ∪ ((D.erase j).image f ∪ R) := by
        calc
          _ = (insert j (D.erase j)).image f ∪ R := by rw [insert_erase jd]
          _ = _ := by rw [image_insert,eq];simp
      rw [split]
      have earn (x) : u i x ≤ EfxTwin.V (u i) {f i} := by
        simpa [EfxTwin.V,additive_valuation] using best i x
      refine extend hu out subset_union_right Subset.rfl
        (disjoint_singleton_left.mpr fun h => (mem_union.mp h).elim no held)
        (by simp) (by simp) (fun x _ => earn x) (fun x _ => earn x) ?_ (fun _ _ => by omega) next
      intro Q qr qz
      simpa [EfxTwin.V,additive_valuation] using (maxP Q qr qz).trans large.le
    have dim : (R \ P).card = R.card-2 := by rw [card_sdiff_of_subset pr,pz]
    have next := ih C D (R \ P) rem sep inj cross
      (fun j jd h => keep j jd (mem_sdiff.mp h).1)
      (fun j x h => reg j x (mem_sdiff.mp h).1)
      (fun e j h => cover e j (mem_insert_of_mem h)) (by omega) (by omega)
      (fun be => by have := up be; omega)
    have split : D.image f ∪ R = P ∪ (D.image f ∪ (R \ P)) := by
      ext x
      simp only [mem_union,mem_sdiff]
      grind
    have apart : Disjoint P (D.image f ∪ (R \ P)) := by
      refine disjoint_union_right.mpr ⟨disjoint_right.mpr ?_,
        disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2⟩
      intro x hx
      obtain ⟨j,jd,rfl⟩ := mem_image.mp hx
      exact fun h => keep _ jd (pr h)
    have own (x) (ne : Safe u f i x) := paySafe pair i x ne _ pz
    have paid (h : f i ∈ D.image f) : u i (f i) ≤ EfxTwin.V (u i) P :=
      le_of_not_gt fun gt => stop ⟨h,gt⟩
    rw [split]
    refine extend hu out subset_union_right sdiff_subset apart pz.le
      (fun _ j _ x h => reg j x (pr h)) own ?_ (fun Q h => maxP Q (h.trans sdiff_subset)) ?_ next
    · intro x hx
      rcases mem_union.mp hx with hd|hr
      · by_cases e : x = f i
        · subst x
          exact paid hd
        exact own x (.inl e)
      exact own x (reg _ _ (mem_sdiff.mp hr).1)
    intro _ ce
    exact ⟨ce,pz,fun x => (best i x).trans (paid (cover ce _ (mem_insert_self _ _)))⟩
