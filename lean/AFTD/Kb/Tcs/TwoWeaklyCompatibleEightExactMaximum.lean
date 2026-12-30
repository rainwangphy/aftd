import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSevenTriples
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesPeripheralCard
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitSystemAttainment
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral

/-!
# two_weakly_compatible_eight_exact_maximum

Topic: combinatorics   Node: b2015f9f1f65

Provenance: original. Related work: OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiment 60798 gave earlier computational evidence. This is the initial unrestricted case of OP-3554, using the same insertion-edge count and triangle loss theorem as the ten-label projection threshold. The lower bound was already in two_weakly_compatible_split_system_attainment.

Among all 2-weakly compatible families of subsets of Fin 8 omitting label 0, the largest size is 60, counting the empty split.
-/

namespace SplitBridge
open Finset SplitPuncture

lemma seven_sides
    (seven : ∀ F : Finset (Finset (Fin 7)), (∀ A ∈ F, A.card = 3) →
      split_sides_two_weakly_compatible F → F.card ≤ 13)
    (T : Finset (Finset (Fin 7))) (sym : ∀ A ∈ T, Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T) : T.card ≤ 84 := by
  let L := fun k : ℕ => T.filter fun A => A.card = k
  have bound (k : ℕ) : (L k).card ≤ Nat.choose 7 k := by
    have sub : L k ⊆ (univ : Finset (Fin 7)).powersetCard k := by
      intro A hA
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hA).2⟩
    simpa only [card_powersetCard,card_univ,Fintype.card_fin] using card_le_card sub
  have b₀ : (L 0).card ≤ 1 := (bound 0).trans (by decide)
  have b₁ : (L 1).card ≤ 7 := (bound 1).trans (by decide)
  have b₂ : (L 2).card ≤ 21 := (bound 2).trans (by decide)
  have b₃ : (L 3).card ≤ 13 := by
    apply seven (L 3) (fun _ h => (mem_filter.mp h).2)
    rintro ⟨p,q,A,pq,pa,qa,sz,w⟩
    apply ok
    refine ⟨p,q,A,pq,pa,qa,sz,?_⟩
    intro a ha
    obtain ⟨B,hB,h₁,h₂⟩ := w a ha
    exact ⟨B,(mem_filter.mp hB).1,h₁,h₂⟩
  let D := T.filter fun A => A.card ≤ 3
  have cover : D ⊆ ((L 0 ∪ L 1) ∪ L 2) ∪ L 3 := by
    intro A hA
    obtain ⟨hA,h⟩ := mem_filter.mp hA
    simp only [mem_union,L,mem_filter,hA,true_and]
    omega
  have size : D.card ≤ 42 := by
    have a := card_le_card cover
    have b := card_union_le (L 0) (L 1)
    have c := card_union_le (L 0 ∪ L 1) (L 2)
    have d := card_union_le ((L 0 ∪ L 1) ∪ L 2) (L 3)
    omega
  let f := fun A : Finset (Fin 7) => Aᶜ
  have whole : T ⊆ D ∪ D.image f := by
    intro A hA
    rw [mem_union]
    by_cases h : A.card ≤ 3
    · exact Or.inl (mem_filter.mpr ⟨hA,h⟩)
    have e := card_compl_add_card A
    rw [Fintype.card_fin] at e
    exact Or.inr (mem_image.mpr ⟨Aᶜ,mem_filter.mpr ⟨sym A hA,by omega⟩,compl_compl A⟩)
  have small := (card_le_card whole).trans (card_union_le _ _)
  have cc : (D.image f).card ≤ D.card := card_image_le
  omega

lemma project
    (seven : ∀ F : Finset (Finset (Fin 7)), (∀ A ∈ F, A.card = 3) →
      split_sides_two_weakly_compatible F → F.card ≤ 13)
    (T : Finset (Finset (Fin 8))) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T) (x : Fin 8) :
    (SplitPuncture.del T x).card ≤ 84 := by
  let g : Fin 7 ↪ Fin 8 := ⟨x.succAbove,Fin.succAbove_right_injective⟩
  let f := fun B : Finset (Fin 8) => univ.filter fun i : Fin 7 => g i ∈ B
  have mf (B : Finset (Fin 8)) (i : Fin 7) : i ∈ f B ↔ g i ∈ B := by simp [f]
  have closed : ∀ A ∈ T.image f, Aᶜ ∈ T.image f := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    refine mem_image.mpr ⟨Bᶜ,(sym B).mp hB,?_⟩
    ext i
    simp only [mf,mem_compl]
  have good : split_sides_two_weakly_compatible (T.image f) := by
    rintro ⟨p,q,A,pq,pa,qa,sz,w⟩
    apply ok
    refine ⟨g p,g q,A.map g,g.injective.ne pq,by simpa using pa,
      by simpa using qa,by simpa using sz,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨D,hD,e,t⟩ := w i hi
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hD
    refine ⟨B,hB,by simpa only [mf] using e,?_⟩
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    simpa only [mf,g.injective.eq_iff] using t j hj
  let back := fun B : Finset (Fin 7) => B.map g
  have sub : del T x ⊆ (T.image f).image back := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    refine mem_image.mpr ⟨f B,mem_image_of_mem _ hB,?_⟩
    ext i
    change i ∈ (f B).map g ↔ i ∈ B.erase x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨Fin.succAbove_ne x j,(mf B j).mp hj⟩
    · intro h
      obtain ⟨ix,ib⟩ := mem_erase.mp h
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq ix
      change g j = i at hj
      exact mem_map.mpr ⟨j,(mf B j).mpr (by rwa [hj]),hj⟩
  exact (card_le_card sub).trans (card_image_le.trans (seven_sides seven _ closed good))

end SplitBridge

namespace SplitEightTotal
open Finset SplitPuncture

variable {S : Finset (Finset (Fin 8))} {U V : Finset (Fin 8)} {k l : ℕ}

def rank (S : Finset (Finset (Fin 8))) (k : ℕ) :=
  S.filter fun U => U.card = k

def upper (S : Finset (Finset (Fin 8))) (U : Finset (Fin 8)) :=
  S.filter fun V => U ⊆ V ∧ V.card = U.card + 1

def e (S : Finset (Finset (Fin 8))) (k : ℕ) :=
  ∑ U ∈ rank S k, (upper S U).card

lemma mem_rank : U ∈ rank S k ↔ U ∈ S ∧ U.card = k := mem_filter

lemma mem_upper : V ∈ upper S U ↔ V ∈ S ∧ U ⊆ V ∧ V.card = U.card + 1 := mem_filter

lemma insertions (S : Finset (Finset (Fin 8))) (U : Finset (Fin 8)) :
    (univ.filter (fun x : Fin 8 => x ∉ U ∧ insert x U ∈ S)).card = (upper S U).card := by
  apply card_bij (fun x _ => insert x U)
  · intro x hx
    obtain ⟨nx,m⟩ := (mem_filter.mp hx).2
    exact mem_upper.mpr ⟨m,subset_insert _ _,card_insert_of_notMem nx⟩
  · intro x hx y _ eq
    have m : x ∈ insert y U := eq ▸ mem_insert_self x U
    exact (mem_insert.mp m).resolve_right (mem_filter.mp hx).2.1
  · intro V hV
    obtain ⟨m,sub,sz⟩ := mem_upper.mp hV
    obtain ⟨x,nx,eq⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,sz.symm⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,nx,eq.symm ▸ m⟩,eq⟩

lemma interchange {α β : Type} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ A, (B.filter fun b => R a b).card) =
    ∑ b ∈ B, (A.filter fun a => R a b).card := by
  simp only [card_eq_sum_ones,sum_filter]
  exact sum_comm

lemma upper_as_rank (S : Finset (Finset (Fin 8))) (h : U.card = k) :
    upper S U = (rank S (k+1)).filter fun V => U ⊆ V := by
  ext V
  simp only [mem_upper,mem_filter,mem_rank,h]
  exact ⟨fun m => ⟨⟨m.1,m.2.2⟩,m.2.1⟩,fun m => ⟨m.1.1,m.2,m.1.2⟩⟩

/-- Count the same edges at their upper ends. -/
lemma reverse (S : Finset (Finset (Fin 8))) (k : ℕ) :
    e S k = ∑ V ∈ rank S (k+1), ((rank S k).filter (fun U => U ⊆ V)).card := by
  unfold e
  rw [← interchange (rank S k) (rank S (k+1)) (fun U V => U ⊆ V)]
  apply sum_congr rfl
  intro U hu
  rw [upper_as_rank S (mem_rank.mp hu).2]

lemma lower_bound (S : Finset (Finset (Fin 8))) (k : ℕ) :
    e S k ≤ (k+1) * (rank S (k+1)).card := by
  rw [reverse,mul_comm]
  calc
    _ ≤ ∑ _V ∈ rank S (k+1), (k+1) := by
      apply sum_le_sum
      intro V hv
      have card := (mem_rank.mp hv).2
      have sub : ((rank S k).filter fun U => U ⊆ V) ⊆ V.powersetCard k := by
        intro U hu
        obtain ⟨m,g⟩ := mem_filter.mp hu
        exact mem_powersetCard.mpr ⟨g,(mem_rank.mp m).2⟩
      have p := card_le_card sub
      rw [card_powersetCard,card,Nat.choose_succ_self_right] at p
      exact p
    _ = _ := by simp

lemma size_le (U : Finset (Fin 8)) : U.card ≤ 8 := by
  simpa only [Fintype.card_fin] using (card_le_univ U)

lemma all_sizes (S : Finset (Finset (Fin 8))) :
    S.filter (fun U => U.card ∈ range 9) = S := by
  apply filter_true_of_mem
  intro U _
  exact mem_range.mpr (Nat.lt_succ_of_le (size_le U))

lemma nine (f : ℕ → ℕ) :
    ∑ k ∈ range 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [sum_range_succ _ 8,sum_range_succ _ 7,
    sum_range_succ _ 6,sum_range_succ _ 5,sum_range_succ _ 4,sum_range_succ _ 3,
    sum_range_succ _ 2,sum_range_succ _ 1,sum_range_succ _ 0]
  simp

lemma count_edges (S : Finset (Finset (Fin 8))) :
    ∑ x : Fin 8, (face S x).card = ∑ k ∈ range 9, e S k := by
  calc
    _ = ∑ U ∈ S, (univ.filter (fun x : Fin 8 => x ∉ U ∧ insert x U ∈ S)).card :=
      interchange univ S (fun x U => x ∉ U ∧ insert x U ∈ S)
    _ = ∑ U ∈ S, (upper S U).card := sum_congr rfl (fun U _ => insertions S U)
    _ = _ := by
      have p := sum_fiberwise_eq_sum_filter S (range 9) Finset.card (fun U => (upper S U).card)
      rw [all_sizes S] at p
      exact p.symm

lemma compl_rank (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 8) (m : U ∈ rank S k) :
    Uᶜ ∈ rank S l := by
  obtain ⟨u,c⟩ := mem_rank.mp m
  have t := card_compl_add_card U
  rw [Fintype.card_fin] at t
  exact mem_rank.mpr ⟨(hc _).mp u,by omega⟩

lemma pair_rank (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 8) :
    (rank S k).card = (rank S l).card := by
  exact card_bij' (fun U _ => Uᶜ) (fun U _ => Uᶜ)
    (fun _ m => compl_rank hc h m) (fun _ m => compl_rank hc (by omega) m)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)

/-- Complementation takes lower neighbors to upper neighbors. -/
lemma pair_edges (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 7) :
    e S k = e S l := by
  rw [reverse]
  unfold e
  refine sum_nbij' (fun U => Uᶜ) (fun U => Uᶜ)
    (fun _ m => compl_rank hc (by omega) m) (fun _ m => compl_rank hc (by omega) m)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro V hv
  have c := (mem_rank.mp (compl_rank (l := l) hc (by omega) hv)).2
  rw [upper_as_rank S c]
  refine card_bij' (fun U _ => Uᶜ) (fun U _ => Uᶜ) ?_ ?_ (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
  · intro U hu
    obtain ⟨u,s⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨compl_rank hc (by omega) u,Finset.compl_subset_compl.mpr s⟩
  · intro U hu
    obtain ⟨u,s⟩ := mem_filter.mp hu
    have v : Uᶜ ⊆ (Vᶜ)ᶜ := Finset.compl_subset_compl.mpr s
    rw [compl_compl] at v
    exact mem_filter.mpr ⟨compl_rank hc (by omega) u,v⟩

lemma top_zero (S : Finset (Finset (Fin 8))) : e S 8 = 0 := by
  have a : rank S 9 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U m
    have := (mem_rank.mp m).2
    have := size_le U
    omega
  rw [reverse,a,sum_empty]

lemma small_full (hp : ∀ U : Finset (Fin 8), U.card ≤ 2 → U ∈ S) (h : k ≤ 2) :
    (rank S k).card = Nat.choose 8 k := by
  have eq : rank S k = (univ : Finset (Fin 8)).powersetCard k := by
    ext U
    rw [mem_rank,mem_powersetCard]
    exact ⟨fun g => ⟨subset_univ _,g.2⟩,fun g => ⟨hp U (g.2.le.trans h),g.2⟩⟩
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

/-- Each insertion edge contributes to the loss of its inserted label.
Pairing complementary ranks leaves the triples and four-sets to account
for the remaining losses. -/
lemma impossible (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S)
    (loss : ∀ x, 38 ≤ (SplitPuncture.face S x).card)
    (hp : ∀ U : Finset (Fin 8), U.card ≤ 2 → U ∈ S) (sz : S.card = 122)
    (e1 : e S 3 ≤ 3*(rank S 3).card) (e2 : e S 3 ≤ 2*(rank S 4).card) : False := by
  have r₀ : (rank S 0).card = 1 := (small_full hp (by decide : 0 ≤ 2)).trans (by decide)
  have r₁ : (rank S 1).card = 8 := (small_full hp (by decide : 1 ≤ 2)).trans (by decide)
  have r₂ : (rank S 2).card = 28 := (small_full hp (by decide : 2 ≤ 2)).trans (by decide)
  have sizes : 2*(rank S 3).card + (rank S 4).card = 48 := by
    have h : ∑ k ∈ range 9, (rank S k).card = S.card := by
      have q := sum_card_fiberwise_eq_card_filter S (range 9) Finset.card
      rw [all_sizes S] at q
      exact q
    rw [nine,pair_rank (k := 8) (l := 0) hc rfl,pair_rank (k := 7) (l := 1) hc rfl,
      pair_rank (k := 6) (l := 2) hc rfl,pair_rank (k := 5) (l := 3) hc rfl,
      r₀,r₁,r₂,sz] at h
    omega
  have edges : 88 ≤ 3*(rank S 3).card + e S 3 := by
    have z : 304 ≤ ∑ x : Fin 8, (face S x).card := by
      calc
        304 = ∑ _x : Fin 8, (38 : ℕ) := by simp
        _ ≤ _ := sum_le_sum (fun x _ => loss x)
    rw [count_edges,nine,top_zero,pair_edges (k := 7) (l := 0) hc rfl,
      pair_edges (k := 6) (l := 1) hc rfl,pair_edges (k := 5) (l := 2) hc rfl,
      pair_edges (k := 4) (l := 3) hc rfl] at z
    have a := lower_bound S 0
    have b := lower_bound S 1
    have c := lower_bound S 2
    norm_num at a b c
    omega
  omega

end SplitEightTotal

namespace SplitEight
open Finset SplitPuncture SplitEightTotal OP2807.Bridge

abbrev Set8 := Finset (Fin 8)
abbrev Fam := Finset Set8
variable {S : Fam} {B U X V : Set8} {p r i : Fin 8}

structure Good (S : Fam) : Prop where
  sym : ∀ B, B ∈ S ↔ Bᶜ ∈ S
  ok : split_sides_two_weakly_compatible S

lemma inherit_ok {T : Fam} (sub : T ⊆ S) (h : split_sides_two_weakly_compatible S) :
    split_sides_two_weakly_compatible T := by
  rintro ⟨x,y,Q,u,v,w,e,t⟩
  apply h
  refine ⟨x,y,Q,u,v,w,e,?_⟩
  intro j hj
  obtain ⟨A,m,a,b⟩ := t j hj
  exact ⟨A,sub m,a,b⟩

def both (S : Fam) := S ∪ S.image (fun A => Aᶜ)

lemma mem_both : B ∈ both S ↔ B ∈ S ∨ Bᶜ ∈ S := by
  rw [both,mem_union,mem_image]
  constructor
  · rintro (b|⟨A,m,rfl⟩)
    · exact Or.inl b
    · exact Or.inr (by rwa [compl_compl])
  exact Or.imp_right (fun m => ⟨_,m,compl_compl _⟩)

lemma both_good (h : split_sides_two_weakly_compatible S) : Good (both S) := by
  refine ⟨fun A => by rw [mem_both,mem_both,compl_compl,or_comm],?_⟩
  rintro ⟨x,y,Q,u,v,w,e,t⟩
  apply h
  refine ⟨x,y,Q,u,v,w,e,?_⟩
  intro j hj
  obtain ⟨A,m,a,b⟩ := t j hj
  rcases mem_both.mp m with g|g
  · exact ⟨A,g,a,b⟩
  refine ⟨Aᶜ,g,by simpa only [mem_compl,not_iff_not] using a,?_⟩
  exact fun k hk => by simpa only [mem_compl,not_iff_not] using b k hk

lemma both_size (h : ∀ A ∈ S, (0 : Fin 8) ∉ A) (sz : S.card = 61) :
    (both S).card = 122 := by
  have d : Disjoint S (S.image fun A => Aᶜ) := by
    refine disjoint_left.mpr ?_
    intro A a m
    obtain ⟨B,b,rfl⟩ := mem_image.mp m
    exact h _ a (mem_compl.mpr (h _ b))
  rw [both,card_union_of_disjoint d,card_image_of_injective _ compl_injective,sz]

def cut (S : Fam) (r : Fin 8) := S.filter fun U => r ∉ U

lemma cut_ok (g : Good S) (r : Fin 8) : split_sides_two_weakly_compatible (cut S r) :=
  inherit_ok (filter_subset _ _) g.ok

lemma cut_side (g : Good S) (r : Fin 8) (m : U ∈ S) : Side (cut S r) U := by
  by_cases b : r ∈ U
  · exact Or.inr (mem_filter.mpr ⟨(g.sym U).mp m,by simp [b]⟩)
  exact Or.inl (mem_filter.mpr ⟨m,b⟩)

lemma half_cost (g : Good S) (pr : p ≠ r) (big : 38 ≤ (face S p).card) :
    19 ≤ (face (cut S r) p).card := by
  let D := face (cut S r) p
  let f := fun A : Set8 => (insert p A)ᶜ
  have sub : face S p ⊆ D ∪ D.image f := by
    intro B hb
    obtain ⟨b,n,i⟩ := mem_face.mp hb
    by_cases e : r ∈ B
    · have q : insert p (insert p B)ᶜ = Bᶜ := by
        ext k
        by_cases t : k = p <;> simp [t,n]
      have w : (insert p B)ᶜ ∈ D := by
        apply mem_face.mpr
        rw [q]
        exact ⟨mem_filter.mpr ⟨(g.sym _).mp i,by simp [e]⟩,by simp,
          mem_filter.mpr ⟨(g.sym _).mp b,by simp [e]⟩⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,w,by dsimp [f]; rw [q,compl_compl]⟩))
    exact mem_union.mpr (Or.inl (mem_face.mpr
      ⟨mem_filter.mpr ⟨b,e⟩,n,mem_filter.mpr ⟨i,by simp [e,pr.symm]⟩⟩))
  have h := big.trans ((card_le_card sub).trans (card_union_le _ _))
  have h' : (D.image f).card ≤ D.card := card_image_le
  change 19 ≤ D.card
  omega

def child (S : Fam) (X : Set8) := X.filter (fun i => X.erase i ∈ S)

lemma mem_child : i ∈ child S X ↔ i ∈ X ∧ X.erase i ∈ S := mem_filter

set_option maxHeartbeats 900000 in
lemma limit (g : Good S) (h : 2 ≤ X.card) : (upper S X).card ≤ 3 := by
  rw [← insertions]
  by_contra! many
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp many
  obtain ⟨na,sa⟩ := (mem_filter.mp ha).2
  obtain ⟨nb,sb⟩ := (mem_filter.mp hb).2
  obtain ⟨nc,sc⟩ := (mem_filter.mp hc).2
  obtain ⟨nd,sd⟩ := (mem_filter.mp hd).2
  apply four (a := a) (b := b) (c := c) (d := d) g.ok pq
    (show Side S (insert a X) from Or.inl sa) (show Side S (insert b X) from Or.inl sb)
    (show Side S (insert c X) from Or.inl sc) (show Side S (insert d X) from Or.inl sd)
  all_goals simp [hp,hq,na,nb,nc,nd,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

set_option maxHeartbeats 1000000 in
lemma child_four (g : Good S) (cost : ∀ x, 38 ≤ (face S x).card) (n : U.card = 4) :
    (child S U).card ≤ 2 := by
  by_contra! m
  obtain ⟨a,b,c,u,v,w,ab,ac,bc⟩ := two_lt_card_iff.mp m
  obtain ⟨ha,ua⟩ := mem_child.mp u
  obtain ⟨hb,ub⟩ := mem_child.mp v
  obtain ⟨hc,uc⟩ := mem_child.mp w
  have e : ({a,b,c} : Set8).card = 3 := by simp [ab,ac,bc]
  obtain ⟨p,hp,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Set8).card < U.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at nt
  have eq : ({p,a,b,c} : Set8) = U :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,ha,hb,hc])
      (by rw [n,card_insert_of_notMem (by simp [nt]),e])
  have qa : ({p,a,b} : Set8) = U.erase c := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qb : ({p,a,c} : Set8) = U.erase b := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qc : ({p,b,c} : Set8) = U.erase a := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have k := two_weakly_compatible_triangle_loss (cut S a) p a b c a (cut_ok g a)
    nt.1 (fun _ z => (mem_filter.mp z).2) (by simp [nt,ab,ac,bc])
    (cut_side g a (qa.symm ▸ uc)) (cut_side g a (qb.symm ▸ ub)) (cut_side g a (qc.symm ▸ ua))
  have t := half_cost g nt.1 (cost p)
  omega

lemma e₁ (g : Good S) : e S 3 ≤ 3 * (rank S 3).card := by
  unfold e
  calc
    _ ≤ ∑ _U ∈ rank S 3, (3 : ℕ) := by
      apply sum_le_sum
      intro U m
      exact limit g (by rw [(mem_rank.mp m).2]; decide)
    _ = _ := by simp [mul_comm]

lemma e₂ (g : Good S) (cost : ∀ x, 38 ≤ (face S x).card) :
    e S 3 ≤ 2 * (rank S 4).card := by
  rw [SplitEightTotal.reverse]
  calc
    _ ≤ ∑ _U ∈ rank S 4, (2 : ℕ) := by
      apply sum_le_sum
      intro U m
      have n : U.card = 4 := (mem_rank.mp m).2
      have sub : (rank S 3).filter (fun A => A ⊆ U) ⊆ (child S U).image (fun i => U.erase i) := by
        intro A hA
        obtain ⟨k,z⟩ := mem_filter.mp hA
        obtain ⟨s,f⟩ := mem_rank.mp k
        obtain ⟨i,ni,u⟩ := Finset.exists_eq_insert_iff.mpr ⟨z,by omega⟩
        have hi : i ∈ U := by rw [← u]; exact mem_insert_self i A
        have d : U.erase i = A := by rw [← u,erase_insert ni]
        exact mem_image.mpr ⟨i,mem_child.mpr ⟨hi,by rwa [d]⟩,d⟩
      exact (card_le_card sub).trans (card_image_le.trans (child_four g cost n))
    _ = _ := by simp [mul_comm]

/-- Keep all peripheral splits while reducing a putative violation to 61 splits. -/
lemma restrict_bound (seven : ∀ T : Fam, (∀ A, A ∈ T ↔ Aᶜ ∈ T) →
    split_sides_two_weakly_compatible T → ∀ x, (del T x).card ≤ 84)
    (norm : ∀ A ∈ S, (0 : Fin 8) ∉ A) (ok : split_sides_two_weakly_compatible S)
    (sz : 61 ≤ S.card) : False := by
  let L := ((univ : Set8).erase 0).powerset.filter (fun A => A.card ≤ 2 ∨ 8 - 2 ≤ A.card)
  have small : L.card ≤ 61 :=
    (split_sides_peripheral_card 8 (by decide)).le.trans (by decide)
  have good : split_sides_two_weakly_compatible (S ∪ L) :=
    two_weakly_compatible_union_peripheral S L ok (fun _ m => (mem_filter.mp m).2)
  have big : 61 ≤ (S ∪ L).card := sz.trans (card_le_card subset_union_left)
  obtain ⟨T,lt,ts,n⟩ := exists_subsuperset_card_eq
    (show L ⊆ S ∪ L from subset_union_right) small big
  have tn : ∀ A ∈ T, (0 : Fin 8) ∉ A := by
    intro A ha
    rcases mem_union.mp (ts ha) with m|m
    · exact norm _ m
    · exact fun u => (mem_erase.mp (mem_powerset.mp (mem_filter.mp m).1 u)).1 rfl
  have full : ∀ A : Set8, A.card ≤ 2 → A ∈ both T := by
    intro A hA
    have put (B : Set8) (nz : 0 ∉ B) (s : B.card ≤ 2 ∨ 8 - 2 ≤ B.card) : B ∈ T :=
      lt (mem_filter.mpr ⟨mem_powerset.mpr (fun j hj =>
        mem_erase.mpr ⟨fun e => nz (e ▸ hj),mem_univ j⟩),s⟩)
    apply mem_both.mpr
    by_cases z : 0 ∈ A
    · have comp := card_compl_add_card A
      rw [Fintype.card_fin] at comp
      exact Or.inr (put _ (by simp [z]) (Or.inr (by omega)))
    · exact Or.inl (put A z (Or.inl hA))
  have g := both_good (inherit_ok ts good)
  have total := both_size tn n
  have loss (x : Fin 8) : 38 ≤ (face (both T) x).card := by
    have d := seven _ g.sym g.ok x
    have p := SplitPuncture.partition (both T) x
    omega
  exact SplitEightTotal.impossible g.sym loss full total (e₁ g) (e₂ g loss)

lemma bound (seven : ∀ T : Finset (Finset (Fin 8)), (∀ A, A ∈ T ↔ Aᶜ ∈ T) →
    split_sides_two_weakly_compatible T → ∀ x, (SplitPuncture.del T x).card ≤ 84)
    (S : Finset (Finset (Fin 8))) (norm : ∀ A ∈ S, (0 : Fin 8) ∉ A)
    (ok : split_sides_two_weakly_compatible S) : S.card ≤ 60 := by
  by_contra! big
  exact restrict_bound seven norm ok big

end SplitEight

theorem two_weakly_compatible_eight_exact_maximum :
    (∀ S : Finset (Finset (Fin 8)), (∀ A ∈ S, (0 : Fin 8) ∉ A) →
      split_sides_two_weakly_compatible S → S.card ≤ 60) ∧
    ∃ S : Finset (Finset (Fin 8)), (∀ A ∈ S, (0 : Fin 8) ∉ A) ∧
      split_sides_two_weakly_compatible S ∧ S.card = 60 := by
  exact ⟨SplitEight.bound (SplitBridge.project two_weakly_compatible_seven_triples),
    two_weakly_compatible_split_system_attainment 8 (by decide)⟩
