import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOfferLargeRotation
import AFTD.Kb.GameTheoryEconomics.EfxOfferSubsetRotation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_reserved_pile_iff

Topic: fair_division   Node: 013be515fc6f

Provenance: helper lemma. OP-7, IN-4034. Exact scope of efx_offer_large_rotation, following efx_offer_subset_rotation. Compare the test in efx_first_offer_hall. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103422, 103427, 103429 and 103436 with efx_reserved_pile.

Fix nonnegative additive real values and k unassigned goods. Existence of an EFX allocation allowing the large-bundle rotation with k spares is equivalent to the following static condition. Form disjoint bundles with k+1 spare goods and a marked seat containing at least k+1 goods. Everyone covers every deletion of each unmarked seat, including their own. Everyone also covers every subset of the union of the marked seat with the spare goods having the size of the marked seat. In particular the marked agent receives a best subset of that size. The rotation condition requires a nonempty group of seats of size at least k+2 pointing within the group to a maximum deletion in each respective row, and each other agent covering every subset of each such seat together with all spares of size one smaller than that seat. Neither condition takes charity as an input.
-/

set_option maxHeartbeats 1400000
namespace EfxPile
open Finset EfxTwin
variable {n m : ℕ}

def Rotatable (u : Fin n → Fin m → ℝ) (k : ℕ) : Prop :=
  ∃ (X : Fin n → Bag m) (U : Bag m) (C : Finset (Fin n)) (f : Fin n → Fin n),
    U.card = k ∧ is_partial_allocation X ∧
    (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) ∧
    (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
    C.Nonempty ∧ (∀ i ∈ C, f i ∈ C) ∧
    (∀ i ∈ C, ∃ g ∈ X (f i), ∀ j, Pass (u i) ((X (f i)).erase g) (X j)) ∧
    (∀ h ∈ C, ∀ i, i ≠ h → ∀ T : Bag m, T ⊆ X h ∪ U →
      T.card + 1 = (X h).card → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i)) ∧
    ∀ h ∈ C, k + 2 ≤ (X h).card

def Reserved (u : Fin n → Fin m → ℝ) (k : ℕ) : Prop :=
  ∃ (Y : Fin n → Bag m) (L : Bag m) (w : Fin n),
    L.card = k+1 ∧ k+1 ≤ (Y w).card ∧ is_partial_allocation Y ∧
    (∀ i, Disjoint L (Y i)) ∧ (∀ g, g ∈ L ∨ ∃ i, g ∈ Y i) ∧
    (∀ i j, j ≠ w → Pass (u i) (Y i) (Y j)) ∧
    ∀ i, ∀ T : Bag m, T ⊆ Y w ∪ L → T.card = (Y w).card →
      EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (Y i)
end EfxPile

open Finset EfxTwin EfxPile EfxOfferRotation

theorem efx_reserved_pile_iff {n m : ℕ} (u : Fin n → Fin m → ℝ) (k : ℕ)
    (hu : ∀ i g, 0 ≤ u i g) :
    Rotatable u k ↔ Reserved u k := by
  classical
  constructor
  · rintro ⟨X,U,C,f,uk,dis,fair,free,cover,ne,closed,best,price,large⟩
    obtain ⟨p,w,Y,pc,⟨sub,size⟩,rest,safe⟩ :=
      rotate (U:=U) hu fair ne closed best (fun h hc i ih T ht => price h hc i ih T ht.1 ht.2)
    let L := (X (p w) ∪ U) \ Y w
    have count : L.card = k + 1 := by
      unfold L
      rw [card_sdiff_of_subset sub,card_union_of_disjoint (free _).symm]
      omega
    have sep (i) (iw : i ≠ w) : Disjoint (X (p w) ∪ U) (Y i) := by
      rw [rest i iw]
      exact disjoint_union_left.mpr ⟨dis _ _ (p.injective.ne iw.symm),free _⟩
    have big := large _ pc
    refine ⟨Y,L,w,count,by omega,?_,?_,?_,?_,?_⟩
    · intro i j ij
      by_cases iw : i = w
      · subst i
        exact (sep j ij.symm).mono_left sub
      by_cases jw : j = w
      · subst j
        exact ((sep i ij).mono_left sub).symm
      rw [rest i iw,rest j jw]
      exact dis _ _ (p.injective.ne ij)
    · intro i
      by_cases iw : i = w
      · subst i
        exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
      exact (sep i iw).mono_left sdiff_subset
    · intro g
      by_cases gm : g ∈ X (p w) ∪ U
      · by_cases gy : g ∈ Y w
        · exact .inr ⟨w,gy⟩
        exact .inl (mem_sdiff.mpr ⟨gm,gy⟩)
      obtain ⟨j,gj⟩ := (cover g).resolve_left (fun gu => gm (mem_union_right _ gu))
      obtain ⟨i,rfl⟩ := p.surjective j
      have iw : i ≠ w := fun e => gm (mem_union_left _ (e ▸ gj))
      exact .inr ⟨i,by rw [rest i iw];exact gj⟩
    · intro i j jw
      rw [rest j jw]
      exact (safe i).1 _
    · intro i T st sz
      exact (safe i).2 T ⟨st.trans (union_subset sub sdiff_subset),by omega⟩
  rintro ⟨Y,L,w,count,big,dis,free,cover,test,cap⟩
  obtain ⟨g,gl⟩ := card_pos.mp (show 0 < L.card by omega)
  let X (i) := if i = w then insert g (Y w) else Y i
  have xw : X w = insert g (Y w) := if_pos rfl
  have other (i) (iw : i ≠ w) : X i = Y i := if_neg iw
  have ng (i) : g ∉ Y i := disjoint_left.mp (free i) gl
  have sub (i) : Y i ⊆ X i := by
    by_cases e : i = w
    · subst i
      rw [xw]
      exact subset_insert _ _
    rw [other i e]
  have mono (i) : EfxTwin.V (u i) (Y i) ≤ EfxTwin.V (u i) (X i) :=
    sum_le_sum_of_subset_of_nonneg (sub i) (fun x _ _ => hu _ _)
  have side (j) (jw : j ≠ w) : Disjoint (X w) (X j) := by
    rw [xw,other j jw]
    exact disjoint_insert_left.mpr ⟨ng j,dis _ _ jw.symm⟩
  have sz : (X w).card = (Y w).card + 1 := by rw [xw,card_insert_of_notMem (ng _)]
  have inc : X w ⊆ Y w ∪ L := by rw [xw];exact insert_subset (mem_union_right _ gl) subset_union_left
  have pass (i j) : Pass (u i) (Y i) (X j) := by
    by_cases e : j = w
    · subst j
      intro x hx
      exact cap i _ ((erase_subset _ _).trans inc) (by have := card_erase_add_one hx;omega)
    rw [other j e]
    exact test i j e
  refine ⟨X,L.erase g,{w},fun _ => w,by have := card_erase_add_one gl;omega,?_,
    fun i j _ x hx => (pass i j x hx).trans (mono i),?_,?_,singleton_nonempty w,
    fun _ _ => mem_singleton_self _,?_,?_,?_⟩
  · intro i j ij
    by_cases iw : i = w
    · subst i; exact side j ij.symm
    by_cases jw : j = w
    · subst j; exact (side i ij).symm
    rw [other i iw,other j jw]
    exact dis _ _ ij
  · intro i
    by_cases iw : i = w
    · subst i
      rw [xw]
      exact disjoint_insert_right.mpr ⟨notMem_erase _ _,(free _).mono_left (erase_subset _ _)⟩
    rw [other i iw]
    exact (free i).mono_left (erase_subset _ _)
  · intro x
    by_cases e : x = g
    · exact .inr ⟨w,by rw [e,xw];exact mem_insert_self _ _⟩
    rcases cover x with a|⟨i,b⟩
    · exact .inl (mem_erase.mpr ⟨e,a⟩)
    exact .inr ⟨i,sub i b⟩
  · intro i iw
    obtain rfl := mem_singleton.mp iw
    exact ⟨g,by rw [xw];exact mem_insert_self _ _,by rw [xw,erase_insert (ng _)];exact pass _⟩
  · intro h hw i _ T st ct
    rw [mem_singleton.mp hw] at st ct
    exact (cap i T (st.trans (union_subset inc ((erase_subset _ _).trans subset_union_right)))
      (by omega)).trans (mono i)
  · intro h hw
    rw [mem_singleton.mp hw]
    omega
