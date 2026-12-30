import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.SplitSidesPeripheralCard
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_nine_projection_threshold

Topic: combinatorics   Node: 83a0f7ca335c

Provenance: helper lemma. OP-3554. Uses the six-label exclusion of arXiv:2612.01710 §2, the projection method in Appendix A, and the AFTD technique note 2026-12-13-op-2807-3. Adapts the ten-label incidence method at the smaller odd rank. The lift argument is separate.

A normalized 2-weakly compatible system on nine labels with all peripheral splits and at least 81 splits has some label whose deletion leaves at least 60 splits, regardless of the surviving root used to orient the projection.
-/

namespace SplitNineCost
open Finset SplitPuncture

variable {S : Finset (Finset (Fin 9))} {U V : Finset (Fin 9)} {k l : ℕ}

def rank (S : Finset (Finset (Fin 9))) (k : ℕ) :=
  S.filter fun U => U.card = k

def upper (S : Finset (Finset (Fin 9))) (U : Finset (Fin 9)) :=
  S.filter fun V => U ⊆ V ∧ V.card = U.card + 1

def e (S : Finset (Finset (Fin 9))) (k : ℕ) :=
  ∑ U ∈ rank S k, (upper S U).card

lemma mem_rank : U ∈ rank S k ↔ U ∈ S ∧ U.card = k := mem_filter

lemma mem_upper : V ∈ upper S U ↔ V ∈ S ∧ U ⊆ V ∧ V.card = U.card + 1 := mem_filter

lemma insertions (S : Finset (Finset (Fin 9))) (U : Finset (Fin 9)) :
    (univ.filter (fun x : Fin 9 => x ∉ U ∧ insert x U ∈ S)).card = (upper S U).card := by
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

lemma upper_as_rank (S : Finset (Finset (Fin 9))) (h : U.card = k) :
    upper S U = (rank S (k+1)).filter fun V => U ⊆ V := by
  ext V
  simp only [mem_upper,mem_filter,mem_rank,h]
  exact ⟨fun m => ⟨⟨m.1,m.2.2⟩,m.2.1⟩,fun m => ⟨m.1.1,m.2,m.1.2⟩⟩

/-- Count the same edges at their upper ends. -/
lemma reverse (S : Finset (Finset (Fin 9))) (k : ℕ) :
    e S k = ∑ V ∈ rank S (k+1), ((rank S k).filter (fun U => U ⊆ V)).card := by
  unfold e
  rw [← interchange (rank S k) (rank S (k+1)) (fun U V => U ⊆ V)]
  apply sum_congr rfl
  intro U hu
  rw [upper_as_rank S (mem_rank.mp hu).2]

lemma lower_bound (S : Finset (Finset (Fin 9))) (k : ℕ) :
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

lemma size_le (U : Finset (Fin 9)) : U.card ≤ 9 := by
  simpa only [Fintype.card_fin] using (card_le_univ U)

lemma all_sizes (S : Finset (Finset (Fin 9))) :
    S.filter (fun U => U.card ∈ range 10) = S := by
  apply filter_true_of_mem
  intro U _
  exact mem_range.mpr (Nat.lt_succ_of_le (size_le U))

lemma ten (f : ℕ → ℕ) :
    ∑ k ∈ range 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [sum_range_succ _ 9,sum_range_succ _ 8,sum_range_succ _ 7,
    sum_range_succ _ 6,sum_range_succ _ 5,sum_range_succ _ 4,sum_range_succ _ 3,
    sum_range_succ _ 2,sum_range_succ _ 1,sum_range_succ _ 0]
  simp

lemma count_edges (S : Finset (Finset (Fin 9))) :
    ∑ x : Fin 9, (face S x).card = ∑ k ∈ range 10, e S k := by
  calc
    _ = ∑ U ∈ S, (univ.filter (fun x : Fin 9 => x ∉ U ∧ insert x U ∈ S)).card :=
      interchange univ S (fun x U => x ∉ U ∧ insert x U ∈ S)
    _ = ∑ U ∈ S, (upper S U).card := sum_congr rfl (fun U _ => insertions S U)
    _ = _ := by
      have p := sum_fiberwise_eq_sum_filter S (range 10) Finset.card (fun U => (upper S U).card)
      rw [all_sizes S] at p
      exact p.symm

lemma compl_rank (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 9) (m : U ∈ rank S k) :
    Uᶜ ∈ rank S l := by
  obtain ⟨u,c⟩ := mem_rank.mp m
  have t := card_compl_add_card U
  rw [Fintype.card_fin] at t
  exact mem_rank.mpr ⟨(hc _).mp u,by omega⟩

lemma pair_rank (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 9) :
    (rank S k).card = (rank S l).card := by
  exact card_bij' (fun U _ => Uᶜ) (fun U _ => Uᶜ)
    (fun _ m => compl_rank hc h m) (fun _ m => compl_rank hc (by omega) m)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)

/-- Complementation takes lower neighbors to upper neighbors. -/
lemma pair_edges (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 8) :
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

lemma top_zero (S : Finset (Finset (Fin 9))) : e S 9 = 0 := by
  have a : rank S 10 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U m
    have := (mem_rank.mp m).2
    have := size_le U
    omega
  rw [reverse,a,sum_empty]

lemma small_full (hp : ∀ U : Finset (Fin 9), U.card ≤ 2 → U ∈ S) (h : k ≤ 2) :
    (rank S k).card = Nat.choose 9 k := by
  have eq : rank S k = (univ : Finset (Fin 9)).powersetCard k := by
    ext U
    rw [mem_rank,mem_powersetCard]
    exact ⟨fun g => ⟨subset_univ _,g.2⟩,fun g => ⟨hp U (g.2.le.trans h),g.2⟩⟩
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

/-- Pair complementary ranks in the sum of deletion losses. With 81 splits,
there are 35 middle splits, all represented by triples or four-sets.
The middle edges between ranks four and five count twice per split edge. -/
lemma impossible (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S)
    (loss : ∀ x, 44 ≤ (SplitPuncture.face S x).card)
    (hp : ∀ U : Finset (Fin 9), U.card ≤ 2 → U ∈ S) (sz : S.card = 162)
    (e1 : e S 3 ≤ 3*(rank S 3).card) (e2 : e S 3 ≤ 2*(rank S 4).card)
    (e3 : e S 4 ≤ 3*(rank S 4).card) : False := by
  have r₀ : (rank S 0).card = 1 := (small_full hp (by decide : 0 ≤ 2)).trans (by decide)
  have r₁ : (rank S 1).card = 9 := (small_full hp (by decide : 1 ≤ 2)).trans (by decide)
  have r₂ : (rank S 2).card = 36 := (small_full hp (by decide : 2 ≤ 2)).trans (by decide)
  have sizes : (rank S 3).card + (rank S 4).card = 35 := by
    have h : ∑ k ∈ range 10, (rank S k).card = S.card := by
      have q := sum_card_fiberwise_eq_card_filter S (range 10) Finset.card
      rw [all_sizes S] at q
      exact q
    rw [ten,pair_rank (k := 9) (l := 0) hc rfl,pair_rank (k := 8) (l := 1) hc rfl,
      pair_rank (k := 7) (l := 2) hc rfl,pair_rank (k := 6) (l := 3) hc rfl,
      pair_rank (k := 5) (l := 4) hc rfl,r₀,r₁,r₂,sz] at h
    omega
  have edges : 234 ≤ 6*(rank S 3).card + 2*e S 3 + e S 4 := by
    have z : 396 ≤ ∑ x : Fin 9, (face S x).card := by
      calc
        396 = ∑ _x : Fin 9, (44 : ℕ) := by simp
        _ ≤ _ := sum_le_sum (fun x _ => loss x)
    rw [count_edges,ten,top_zero,pair_edges (k := 8) (l := 0) hc rfl,
      pair_edges (k := 7) (l := 1) hc rfl,pair_edges (k := 6) (l := 2) hc rfl,
      pair_edges (k := 5) (l := 3) hc rfl] at z
    have a : e S 0 ≤ 1 * (rank S 1).card := lower_bound S 0
    have b : e S 1 ≤ 2 * (rank S 2).card := lower_bound S 1
    have c : e S 2 ≤ 3 * (rank S 3).card := lower_bound S 2
    omega
  have large : 24 ≤ (rank S 4).card := by omega
  have small : (rank S 4).card ≤ 20 := by omega
  omega

end SplitNineCost

namespace SplitNineReduce
open Finset SplitPuncture SplitNineCost OP2807.Bridge

abbrev Set9 := Finset (Fin 9)
abbrev Fam := Finset Set9
variable {S : Fam} {B U X V : Set9} {p r i : Fin 9}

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

lemma both_size (h : ∀ A ∈ S, (0 : Fin 9) ∉ A) (sz : S.card = 81) :
    (both S).card = 162 := by
  have d : Disjoint S (S.image fun A => Aᶜ) := by
    refine disjoint_left.mpr ?_
    intro A a m
    obtain ⟨B,b,rfl⟩ := mem_image.mp m
    exact h _ a (mem_compl.mpr (h _ b))
  rw [both,card_union_of_disjoint d,card_image_of_injective _ compl_injective,sz]

def cut (S : Fam) (r : Fin 9) := S.filter fun U => r ∉ U

lemma cut_ok (g : Good S) (r : Fin 9) : split_sides_two_weakly_compatible (cut S r) :=
  inherit_ok (filter_subset _ _) g.ok

lemma cut_side (g : Good S) (r : Fin 9) (m : U ∈ S) : Side (cut S r) U := by
  by_cases b : r ∈ U
  · exact Or.inr (mem_filter.mpr ⟨(g.sym U).mp m,by simp [b]⟩)
  exact Or.inl (mem_filter.mpr ⟨m,b⟩)

lemma half_cost (g : Good S) (pr : p ≠ r) (big : 43 ≤ (face S p).card) :
    22 ≤ (face (cut S r) p).card := by
  let D := face (cut S r) p
  let f := fun A : Set9 => (insert p A)ᶜ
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
  change 22 ≤ D.card
  omega

/-- Every insertion has a reflected insertion with the opposite root bit. -/
lemma even_cost (g : Good S) (p : Fin 9) (big : 43 ≤ (face S p).card) :
    44 ≤ (face S p).card := by
  obtain ⟨r,hr⟩ := exists_ne p
  let D := face (cut S r) p
  let f := fun A : Set9 => (insert p A)ᶜ
  have inv (A : Set9) (m : A ∈ D) : f (f A) = A := by
    have h := (mem_face.mp m).2.1
    ext i
    by_cases t : i = p <;> simp [f,t,h]
  have fi : (D.image f).card = D.card := by
    apply card_image_of_injOn
    intro A a B b eq
    exact (inv A a).symm.trans ((congrArg f eq).trans (inv B b))
  have d : Disjoint D (D.image f) := by
    refine disjoint_left.mpr ?_
    intro B b m
    obtain ⟨A,a,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp (mem_face.mp b).1).2
      (mem_compl.mpr (fun h => (mem_insert.mp h).elim hr (mem_filter.mp (mem_face.mp a).1).2))
  have sub : D ∪ D.image f ⊆ face S p := by
    intro B hb
    rcases mem_union.mp hb with b|b
    · obtain ⟨a,n,i⟩ := mem_face.mp b
      exact mem_face.mpr ⟨(mem_filter.mp a).1,n,(mem_filter.mp i).1⟩
    obtain ⟨A,a,rfl⟩ := mem_image.mp b
    obtain ⟨c,t,i⟩ := mem_face.mp a
    have q : insert p (f A) = Aᶜ := by
      ext k
      by_cases u : k = p <;> simp [f,u,t]
    apply mem_face.mpr
    rw [q]
    exact ⟨(g.sym _).mp (mem_filter.mp i).1,by simp [f],(g.sym _).mp (mem_filter.mp c).1⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint d,fi] at h
  have sh : 22 ≤ D.card := half_cost g hr.symm big
  omega

def child (S : Fam) (X : Set9) := X.filter (fun i => X.erase i ∈ S)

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
lemma child_four (g : Good S) (cost : ∀ x, 43 ≤ (face S x).card) (n : U.card = 4) :
    (child S U).card ≤ 2 := by
  by_contra! m
  obtain ⟨a,b,c,u,v,w,ab,ac,bc⟩ := two_lt_card_iff.mp m
  obtain ⟨ha,ua⟩ := mem_child.mp u
  obtain ⟨hb,ub⟩ := mem_child.mp v
  obtain ⟨hc,uc⟩ := mem_child.mp w
  have e : ({a,b,c} : Set9).card = 3 := by simp [ab,ac,bc]
  obtain ⟨p,hp,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Set9).card < U.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at nt
  have eq : ({p,a,b,c} : Set9) = U :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,ha,hb,hc])
      (by rw [n,card_insert_of_notMem (by simp [nt]),e])
  have qa : ({p,a,b} : Set9) = U.erase c := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qb : ({p,a,c} : Set9) = U.erase b := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qc : ({p,b,c} : Set9) = U.erase a := by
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

lemma e₂ (g : Good S) (cost : ∀ x, 43 ≤ (face S x).card) :
    e S 3 ≤ 2 * (rank S 4).card := by
  rw [SplitNineCost.reverse]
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

lemma e₃ (g : Good S) : e S 4 ≤ 3 * (rank S 4).card := by
  unfold e
  calc
    _ ≤ ∑ _U ∈ rank S 4, (3 : ℕ) := by
      apply sum_le_sum
      intro U m
      exact limit g (by rw [(mem_rank.mp m).2]; decide)
    _ = _ := by simp [mul_comm]

lemma no_expensive (g : Good S) (hp : ∀ A : Set9, A.card ≤ 2 → A ∈ S)
    (sz : S.card = 162) : ¬ ∀ p, 43 ≤ (face S p).card := by
  intro h
  exact SplitNineCost.impossible g.sym (fun p => even_cost g p (h p)) hp sz
    (e₁ g) (e₂ g h) (e₃ g)

lemma exact_bound (norm : ∀ A ∈ S, (0 : Fin 9) ∉ A)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ B : Set9, B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) (sz : S.card = 81) :
    ∃ x : Fin 9, 120 ≤ (del (both S) x).card := by
  have s := both_size norm sz
  by_contra! h
  apply no_expensive (both_good ok) (fun A a => mem_both.mpr (hp A a)) s
  intro x
  have q := h x
  have t := SplitPuncture.partition (both S) x
  omega

lemma complete (norm : ∀ A ∈ S, (0 : Fin 9) ∉ A)
    (ok : split_sides_two_weakly_compatible S) (sz : 81 ≤ S.card) :
    ∃ T : Fam, (∀ A ∈ T, (0 : Fin 9) ∉ A) ∧ split_sides_two_weakly_compatible T ∧
      (∀ B : Set9, B.card ≤ 2 → B ∈ T ∨ Bᶜ ∈ T) ∧ T.card = 81 := by
  let L := ((univ : Set9).erase 0).powerset.filter (fun A => A.card ≤ 2 ∨ 9 - 2 ≤ A.card)
  have small : L.card ≤ 81 :=
    (split_sides_peripheral_card 9 (by decide)).le.trans (by decide)
  have good : split_sides_two_weakly_compatible (S ∪ L) :=
    two_weakly_compatible_union_peripheral S L ok (fun _ m => (mem_filter.mp m).2)
  have big : 81 ≤ (S ∪ L).card := sz.trans (card_le_card subset_union_left)
  obtain ⟨T,lt,ts,n⟩ := exists_subsuperset_card_eq
    (show L ⊆ S ∪ L from subset_union_right) small big
  have tn : ∀ A ∈ T, (0 : Fin 9) ∉ A := by
    intro A ha
    rcases mem_union.mp (ts ha) with m|m
    · exact norm _ m
    · exact fun u => (mem_erase.mp (mem_powerset.mp (mem_filter.mp m).1 u)).1 rfl
  have full : ∀ A : Set9, A.card ≤ 2 → A ∈ both T := by
    intro A hA
    have put (B : Set9) (nz : 0 ∉ B) (s : B.card ≤ 2 ∨ 9 - 2 ≤ B.card) : B ∈ T :=
      lt (mem_filter.mpr ⟨mem_powerset.mpr (fun j hj =>
        mem_erase.mpr ⟨fun e => nz (e ▸ hj),mem_univ j⟩),s⟩)
    apply mem_both.mpr
    by_cases z : 0 ∈ A
    · have comp := card_compl_add_card A
      rw [Fintype.card_fin] at comp
      exact Or.inr (put _ (by simp [z]) (Or.inr (by omega)))
    · exact Or.inl (put A z (Or.inl hA))
  exact ⟨T,tn,inherit_ok ts good,fun A a => mem_both.mp (full A a),n⟩

def proj (x r : Fin 9) (B : Set9) := (if r ∈ B then Bᶜ else B).erase x

lemma double_del (S : Fam) (x r : Fin 9) :
    (del (both S) x).card ≤ 2 * (S.image (proj x r)).card := by
  let T := S.image (proj x r)
  let f := fun C : Set9 => univ.erase x \ C
  have alt (A : Set9) : f (A.erase x) = (Aᶜ).erase x := by
    ext k
    by_cases kx : k = x <;> simp [f,kx]
  have sub : del (both S) x ⊆ T ∪ T.image f := by
    intro B m
    obtain ⟨A,a,rfl⟩ := mem_image.mp m
    rcases mem_both.mp a with z|z
    · have t : proj x r A ∈ T := mem_image_of_mem _ z
      by_cases b : r ∈ A
      · simp only [proj,if_pos b] at t
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,t,by rw [alt,compl_compl]⟩))
      exact mem_union.mpr (Or.inl (by simpa [proj,b] using t))
    · have t : proj x r Aᶜ ∈ T := mem_image_of_mem _ z
      by_cases b : r ∈ A
      · have j : (Aᶜ).erase x ∈ T := by simpa [proj,b] using t
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,j,by rw [alt,compl_compl]⟩))
      exact mem_union.mpr (Or.inl (by simpa [proj,b] using t))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le))

lemma norm_exact (norm : ∀ A ∈ S, (0 : Fin 9) ∉ A)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ B : Set9, B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) (sz : S.card = 81) :
    ∃ x, ∀ r, r ≠ x → 60 ≤ (S.image (proj x r)).card := by
  obtain ⟨x,hx⟩ := exact_bound norm ok hp sz
  refine ⟨x,fun r _ => ?_⟩
  have t := double_del S x r
  omega

lemma restrict_bound (norm : ∀ A ∈ S, (0 : Fin 9) ∉ A)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ B : Set9, B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) (sz : 81 ≤ S.card) :
    ∃ x, ∀ r, r ≠ x → 60 ≤ (S.image (proj x r)).card := by
  let L := S.filter fun B => B.card ≤ 2 ∨ 7 ≤ B.card
  have size : L.card ≤ 81 := by
    have bound := split_sides_peripheral_card 9 (by decide)
    refine (card_le_card ?_).trans (bound.le.trans (by decide))
    intro B m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun i hi =>
      mem_erase.mpr ⟨fun e => norm B a ((show i = (0 : Fin 9) from e) ▸ hi),mem_univ i⟩),b⟩
  obtain ⟨T,lt,ts,n⟩ := exists_subsuperset_card_eq (show L ⊆ S from filter_subset _ _) size sz
  have t : split_sides_two_weakly_compatible T := by
    rintro ⟨x,y,Q,u,v,w,e,f⟩
    apply ok
    refine ⟨x,y,Q,u,v,w,e,?_⟩
    intro i hi
    obtain ⟨A,m,a,b⟩ := f i hi
    exact ⟨A,ts m,a,b⟩
  have full (B : Set9) (c : B.card ≤ 2) : B ∈ T ∨ Bᶜ ∈ T := by
    rcases hp B c with b|b
    · exact Or.inl (lt (mem_filter.mpr ⟨b,Or.inl c⟩))
    have v := card_compl_add_card B
    rw [Fintype.card_fin] at v
    exact Or.inr (lt (mem_filter.mpr ⟨b,Or.inr (by omega)⟩))
  obtain ⟨x,hx⟩ := norm_exact (fun A a => norm A (ts a)) t full n
  exact ⟨x,fun r hr => (hx r hr).trans (card_le_card (image_mono (proj x r) ts))⟩

end SplitNineReduce

theorem two_weakly_compatible_nine_projection_threshold
    (S : Finset (Finset (Fin 9))) (norm : ∀ B ∈ S, (0 : Fin 9) ∉ B)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ B : Finset (Fin 9), B.card ≤ 2 → B ∈ S ∨ Bᶜ ∈ S) (sz : 81 ≤ S.card) :
    ∃ x : Fin 9, ∀ r : Fin 9, r ≠ x →
       60 ≤ (S.image (fun B => (if r ∈ B then Bᶜ else B).erase x)).card := by
  exact SplitNineReduce.restrict_bound norm ok hp sz
