import AFTD.Prelude

/-!
# balanced_mixed_complement_obstruction

Topic: fair_division   Node: 3c619c2a8fd6

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See the campaign note proposals.md and experiment 89771. Tests an alternative recursive route to finding the core score threshold in balanced_full_spare_obstruction. Experiments 89988 and 89989.

For k ≥ 3 mark k of 2(k+1) points. A k-set is high if all or none of its points are marked. Call a (k+1)-set mixed if it has both a high k-subset and a non-high k-subset. Some mixed set has a complement with every k-subset high, and another mixed set has a complement with every k-subset non-high, yet no mixed set has a mixed complement.
-/

open Finset
namespace Mix3290
variable {m k : ℕ} {M S : Finset (Fin m)}

def high (M S : Finset (Fin m)) := S ⊆ M ∨ Disjoint S M

def mixed (k : ℕ) (M S : Finset (Fin m)) :=
  (∃ Y ⊆ S, Y.card = k ∧ high M Y) ∧ (∃ Z ⊆ S, Z.card = k ∧ ¬high M Z)

lemma allLow (sz : S.card = k+1) (lb : 2 ≤ (S ∩ M).card) (ub : (S ∩ M).card < k) :
    ∀ Y ⊆ S, Y.card = k → ¬high M Y := by
  intro Y sub s h
  rcases h with yes | no
  · have := card_le_card (subset_inter sub yes)
    omega
  have le := card_le_card (union_subset sub (inter_subset_left : S ∩ M ⊆ S))
  rw [card_union_of_disjoint (no.mono_right inter_subset_right)] at le
  omega

lemma allHigh (h : (S ∩ M).card = 0) : ∀ Y ⊆ S, high M Y :=
  fun _ sub => .inr ((disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)).mono_left sub)

lemma boundary (hk : 3 ≤ k) (sz : S.card = k+1) (count : (S ∩ M).card = 1) :
    mixed k M S := by
  have diff : (S \ M).card = k := by rw [card_sdiff,inter_comm]; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S ∩ M).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S \ M).card by omega)
  obtain ⟨xs,xm⟩ := mem_inter.mp hx
  obtain ⟨ys,ym⟩ := mem_sdiff.mp hy
  have xy : x ≠ y := fun eq => ym (eq ▸ xm)
  have u : ({x,y} : Finset (Fin m)) ⊆ S := insert_subset xs (singleton_subset_iff.mpr ys)
  have b : ({x,y} : Finset (Fin m)).card ≤ k := by simp [xy]; omega
  obtain ⟨Y,sub,ys',len⟩ := exists_subsuperset_card_eq u b (by omega)
  refine ⟨⟨S \ M,sdiff_subset,diff,.inr (disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2)⟩,
    Y,ys',len,?_⟩
  rintro (yes|no)
  · exact ym (yes (sub (by simp)))
  exact disjoint_left.mp no (sub (by simp)) xm

lemma flipped (M S : Finset (Fin m)) : high Mᶜ S ↔ high M S := by
  unfold high
  have a : S ⊆ Mᶜ ↔ Disjoint S M := by
    simp only [Finset.subset_iff,mem_compl,disjoint_left]
  have b : Disjoint S Mᶜ ↔ S ⊆ M := by
    simp only [Finset.subset_iff,mem_compl,disjoint_left,not_not]
  rw [a,b,or_comm]
end Mix3290

open Mix3290

theorem balanced_mixed_complement_obstruction {m k : ℕ} (hk : 3 ≤ k) (hm : m = 2*(k+1))
    (M : Finset (Fin m)) (marks : M.card = k) :
    (∃ S : Finset (Fin m), S.card = k+1 ∧ mixed k M S ∧
      ∀ Y ⊆ Sᶜ, Y.card = k → high M Y) ∧
    (∃ T : Finset (Fin m), T.card = k+1 ∧ mixed k M T ∧
      ∀ Y ⊆ Tᶜ, Y.card = k → ¬high M Y) ∧
    ∀ U : Finset (Fin m), U.card = k+1 → mixed k M U → ¬mixed k M Uᶜ := by
  classical
  have complement (U : Finset (Fin m)) (u : U.card = k+1) : Uᶜ.card = k+1 := by
    rw [card_compl,Fintype.card_fin]; omega
  have sum (U : Finset (Fin m)) : (U ∩ M).card + (Uᶜ ∩ M).card = k := by
    have eq : Uᶜ ∩ M = M \ U := by ext; simp [and_comm]
    rw [eq,card_sdiff,marks]
    have := card_le_card (inter_subset_right : U ∩ M ⊆ M)
    omega
  have many : k+1 ≤ Mᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨D,dm,sz⟩ := exists_subset_card_eq many
  have off : (D ∩ M).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp
    (disjoint_left.mpr fun _ hx => mem_compl.mp (dm hx)))
  refine ⟨⟨Dᶜ,complement D sz,?_,?_⟩,?_,?_⟩
  · have cnt : (Dᶜ ∩ Mᶜ).card = 1 := by
      rw [← compl_union,card_compl,card_union,Fintype.card_fin]
      omega
    have h := Mix3290.boundary hk (complement D sz) cnt
    simpa only [mixed,flipped] using h
  · rw [compl_compl]
    exact fun _ s _ => Mix3290.allHigh off _ s
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < M.card by omega)
    obtain ⟨R,rd,r⟩ := exists_subset_card_eq (show k ≤ D.card by omega)
    have xr : x ∉ R := fun h => mem_compl.mp (dm (rd h)) hx
    have eq : insert x R ∩ M = {x} := by
      ext y
      simp only [mem_inter,mem_insert,mem_singleton]
      exact ⟨fun p => p.1.resolve_right (fun t => mem_compl.mp (dm (rd t)) p.2),
        fun e => ⟨.inl e,e.symm ▸ hx⟩⟩
    have sz' : (insert x R).card = k+1 := by rw [card_insert_of_notMem xr,r]
    have cnt : (insert x R ∩ M).card = 1 := by rw [eq,card_singleton]
    have := sum (insert x R)
    exact ⟨_,sz',Mix3290.boundary hk sz' cnt,
      Mix3290.allLow (M := M) (complement _ sz') (by omega) (by omega)⟩
  intro U sz' a b
  have lim (T : Finset (Fin m)) (st : T.card = k+1) (mix : mixed k M T) :
      (T ∩ M).card = 1 ∨ k ≤ (T ∩ M).card := by
    obtain ⟨⟨Y,ys,sy,hy⟩,Z,zs,_,hz⟩ := mix
    by_contra! h
    have pos : (T ∩ M).card ≠ 0 := fun e => hz (Mix3290.allHigh e _ zs)
    exact Mix3290.allLow st (by omega) h.2 _ ys sy hy
  have := sum U
  have a' := lim _ sz' a
  have b' := lim _ (complement _ sz') b
  omega
