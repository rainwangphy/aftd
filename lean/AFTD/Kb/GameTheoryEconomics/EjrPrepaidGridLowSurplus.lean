import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBalancedGridSurplus
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_grid_low_surplus

Topic: social_choice   Node: 45eb91ba8cc3

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

At t=4 with 80 voters, quota 16 and every claim tight with 15 fresh and five seed voters, a nonempty family exists for which no scheme has surplus of four voters, even at unrestricted price scale.
-/

open Finset EJRPrepaid EJRThree

theorem ejr_prepaid_grid_low_surplus :
    ∃ (S D : Finset (Fin 80)) (F : Finset (Finset (Fin 80))),
      D ⊆ S ∧ F.Nonempty ∧
      (∀ G ∈ F, G ⊆ S ∧ G.card = 20 ∧ (G \ D).card = 15) ∧
      (∀ (P : Finset (Finset (Fin 80))) (K : ℕ) (M : Blocks 80) (c r : Fin 80 → ℕ),
        scheme S D F P 5 4 K M c r →
        (∑ i ∈ S, r i)*5 < K*(M.length*80+(D.card+S.card+4)*5)) := by
  classical
  let X : Finset (Finset (Fin 80)) := {Ico 0 15,Ico 15 30,Ico 30 45}
  let Y : Finset (Finset (Fin 80)) := {Ico 45 50,Ico 50 55,Ico 55 60,Ico 60 65}
  let D := Y.biUnion id
  let S := X.biUnion id ∪ D
  let F := (X ×ˢ Y).image (fun p => p.1 ∪ p.2)
  have nx : X.card = 4-1 := by decide +kernel
  have ny : Y.card = 4 := by decide +kernel
  have px : ∀ B ∈ X, ∀ C ∈ X, B ≠ C → Disjoint B C := by
    simp only [X,mem_insert,mem_singleton,Finset.disjoint_left,mem_Ico]
    intros B b C c ne i
    rcases b with rfl|rfl|rfl <;> rcases c with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | norm_num <;> omega
  have py : ∀ B ∈ Y, ∀ C ∈ Y, B ≠ C → Disjoint B C := by
    simp only [Y,mem_insert,mem_singleton,Finset.disjoint_left,mem_Ico]
    intros B b C c ne i
    rcases b with rfl|rfl|rfl|rfl <;> rcases c with rfl|rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | norm_num <;> omega
  have apart : Disjoint (X.biUnion id) D := by
    apply Finset.disjoint_left.mpr
    intro i
    simp only [D,X,Y,biUnion_insert,biUnion_singleton,id_eq,mem_union,mem_Ico]
    norm_num <;> omega
  have rows : X.biUnion id = S \ D := by
    ext i
    simp only [S,mem_union,mem_sdiff]
    exact ⟨fun h => ⟨Or.inl h,disjoint_left.mp apart h⟩,
      fun h => h.1.resolve_right h.2⟩
  have rx : ∀ B ∈ X, B.card = 15 := by
    simp only [X,mem_insert,mem_singleton]
    rintro B (rfl|rfl|rfl) <;> decide +kernel
  have cy : ∀ C ∈ Y, C.card = 5 := by
    simp only [Y,mem_insert,mem_singleton]
    rintro C (rfl|rfl|rfl|rfl) <;> decide +kernel
  have size : S.card = 4*16+1 := by
    have a : (X.biUnion id).card = ∑ B ∈ X, B.card :=
      card_biUnion (show Set.PairwiseDisjoint (↑X : Set (Finset (Fin 80))) id from
        fun B b C e ne => px B b C e ne)
    have e : D.card = ∑ C ∈ Y, C.card :=
      card_biUnion (show Set.PairwiseDisjoint (↑Y : Set (Finset (Fin 80))) id from
        fun B b C f ne => py B b C f ne)
    change (X.biUnion id ∪ D).card = _
    rw [card_union_of_disjoint apart,a,e,sum_congr rfl rx,sum_congr rfl cy,
      sum_const,sum_const,nx,ny]
    decide
  have splitF : ∀ G ∈ F, ∃ B ∈ X, ∃ C ∈ Y, G = B ∪ C := by
    intro G g
    obtain ⟨⟨B,C⟩,h,rfl⟩ := mem_image.mp g
    exact ⟨B,(mem_product.mp h).1,C,(mem_product.mp h).2,rfl⟩
  have prod : ∀ B ∈ X, ∀ C ∈ Y, B ∪ C ∈ F :=
    fun B b C e => mem_image.mpr ⟨(B,C),mem_product.mpr ⟨b,e⟩,rfl⟩
  refine ⟨S,D,F,subset_union_right,?_,?_,?_⟩
  · obtain ⟨B,b⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨C,e⟩ := card_pos.mp (show 0 < Y.card by omega)
    exact ⟨_,prod B b C e⟩
  · intro G g
    obtain ⟨B,b,C,e,rfl⟩ := splitF G g
    have sb : B ⊆ X.biUnion id := fun _ h => mem_biUnion.mpr ⟨B,b,h⟩
    have sc : C ⊆ D := fun _ h => mem_biUnion.mpr ⟨C,e,h⟩
    have eq : (B ∪ C) \ D = B := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun u => h.2 (sc u)),
        fun h => ⟨Or.inl h, disjoint_left.mp apart (sb h)⟩⟩
    rw [eq,card_union_of_disjoint (apart.mono sb sc),rx B b,cy C e]
    exact ⟨union_subset_union sb sc,rfl,rfl⟩
  intro P K M c r test
  have bound := ejr_balanced_grid_surplus (q:=16) (e:=1) (Y:=Y)
    (show D ⊆ S from subset_union_right) rows rfl px py
    (fun B b => by rw [rx B b]; decide) splitF prod rfl le_rfl nx ny size test
  apply lt_of_le_of_lt bound
  apply Nat.mul_lt_mul_of_pos_left _ test.1
  omega
