import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionFiniteCut
import AFTD.Kb.Tcs.AntiRamseyPartitionFinitePenultimate
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromSixteen
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpSixSeven
import AFTD.Kb.Tcs.AntiRamseyPartitionShadowBound
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive

/-!
# anti_ramsey_partition_sharp_nine

Topic: combinatorics   Node: 63c23e948b1b

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r = 9. Uses a disjoint-pair count and separate shadow bounds for triples.

For r = 9 the maximum number of colours in a rainbow-partition-free colouring of the nonempty proper subsets of an r-element set is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ARSmall.Nine
open Finset Data
open scoped FinsetFamily
variable {c : ℕ}
abbrev E := Block 9
abbrev Family := Finset E

-- When two representatives of the same size are disjoint, their
-- remainder determines both representatives up to order.
def losses (d : Data 9 c) (i : ℕ) :=
  (disPairs (d.layer i) (d.layer i)).image remSet

lemma collision (d : Data 9 c) {i : ℕ} (lo : 0 < i) (hi : i ≤ 3)
    {A B : E} (ha : A ∈ d.layer i) (hb : B ∈ d.layer i) (dj : Disjoint A B) :
    let Y := (A ∪ B)ᶜ
    (d.R (d.f Y) = A ∧ d.decode Y = (A,B)) ∨
    (d.R (d.f Y) = B ∧ d.decode Y = (B,A)) := by
  obtain ⟨ca,ra⟩ := d.at_layer ha
  obtain ⟨cb,rb⟩ := d.at_layer hb
  have cu : (A ∪ B).card = i+i := by rw [card_union_of_disjoint dj,ca,cb]
  have col := (d.tri A B (card_pos.mp (by omega)) (card_pos.mp (by omega))
    dj (lt_univ (by omega))).resolve_left (d.distinct_colours ha hb dj)
  rcases col with e|e
  · have q : d.R (d.f (A ∪ B)ᶜ) = A := by rw [d.flip,e,ra]
    exact .inl ⟨q,d.decode_disjoint rb dj q⟩
  have q : d.R (d.f (A ∪ B)ᶜ) = B := by rw [d.flip,e,rb]
  have h := d.decode_disjoint ra dj.symm (show d.R (d.f (B ∪ A)ᶜ) = B by
    rw [union_comm]; exact q)
  rw [union_comm B A] at h
  exact .inr ⟨q,h⟩

lemma loss_data (d : Data 9 c) {i : ℕ} (lo : 0 < i) (hi : i ≤ 3)
    {Y : E} (hy : Y ∈ losses d i) :
    Y.card = 9-(i+i) ∧ (d.R (d.f Y)).card = i ∧ Y ∉ d.layer i := by
  obtain ⟨⟨A,B⟩,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨m,dj⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp m
  change A ∈ d.layer i at ha
  change B ∈ d.layer i at hb
  change Disjoint A B at dj
  have ca := (d.at_layer ha).1
  have cb := (d.at_layer hb).1
  change (A ∪ B)ᶜ.card = _ ∧ (d.R (d.f (A ∪ B)ᶜ)).card = _ ∧ (A ∪ B)ᶜ ∉ _
  refine ⟨by rw [card_compl,Fintype.card_fin,card_union_of_disjoint dj,ca,cb],?_⟩
  rcases collision d lo hi ha hb dj with ⟨q,_⟩|⟨q,_⟩
  · refine ⟨by rw [q,ca],fun h => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    have eq := q.symm.trans (d.at_layer h).2
    exact (mem_compl.mp (eq ▸ hx : x ∈ (A ∪ B)ᶜ)) (mem_union_left _ hx)
  refine ⟨by rw [q,cb],fun h => ?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have eq := q.symm.trans (d.at_layer h).2
  exact (mem_compl.mp (eq ▸ hx : x ∈ (A ∪ B)ᶜ)) (mem_union_right _ hx)

lemma loss_count (d : Data 9 c) {i : ℕ} (lo : 0 < i) (hi : i ≤ 3) :
    (disPairs (d.layer i) (d.layer i)).card ≤ 2 * (losses d i).card := by
  let L := losses d i
  have cover : disPairs (d.layer i) (d.layer i) ⊆
      L.image d.decode ∪ L.image (fun Y => (d.decode Y).swap) := by
    rintro ⟨A,B⟩ h
    have hit : (A ∪ B)ᶜ ∈ L := mem_image_of_mem remSet h
    obtain ⟨m,dj⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp m
    rcases collision d lo hi ha hb dj with ⟨_,e⟩|⟨_,e⟩
    · exact mem_union_left _ (mem_image.mpr ⟨_,hit,e⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨_,hit,show (d.decode (A ∪ B)ᶜ).swap = (A,B) by rw [e,Prod.swap_prod_mk]⟩)
  rw [two_mul]
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)

-- Removing the selected representative of every remainder colour
-- leaves an intersecting subfamily of the selected triples.
lemma trim (d : Data 9 c) :
    ∃ F ⊆ d.layer 3, (F : Set E).Intersecting ∧
      (d.layer 3).card ≤ F.card + (losses d 3).card := by
  let L := losses d 3
  let M := L.image fun Y => d.R (d.f Y)
  refine ⟨d.layer 3 \ M,sdiff_subset,?_,?_⟩
  · intro A ha B hb dj
    obtain ⟨a,na⟩ := mem_sdiff.mp ha
    obtain ⟨b,nb⟩ := mem_sdiff.mp hb
    have hit : (A ∪ B)ᶜ ∈ L := mem_image_of_mem remSet
      (show (A,B) ∈ disPairs (d.layer 3) (d.layer 3) from
        mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,dj⟩)
    rcases collision d (by decide : 0 < 3) le_rfl a b dj with ⟨e,_⟩|⟨e,_⟩
    · exact na (mem_image.mpr ⟨_,hit,e⟩)
    exact nb (mem_image.mpr ⟨_,hit,e⟩)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)

-- The 20 triples disjoint from A come in ten complementary pairs.
-- At most one pair can have both members selected, since it decodes from A.
lemma triple_neighbors (d : Data 9 c) {A : E} (ca : A.card = 3) :
    ((d.layer 3).filter fun B => Disjoint A B).card ≤ 11 := by
  let X := (d.layer 3).filter fun B => Disjoint A B
  let g := fun B : E => (A ∪ B)ᶜ
  let U := powersetCard 3 Aᶜ
  have size : U.card = 20 := by
    unfold U
    rw [card_powersetCard,card_compl,Fintype.card_fin,ca]
    decide
  have inv {B} (h : B ∈ X) : g (g B) = B := by
    have dj : Disjoint A B := (mem_filter.mp h).2
    ext x
    have a : x ∈ A → x ∉ B := fun t => disjoint_left.mp dj t
    simp only [g,mem_compl,mem_union]
    tauto
  have inj : Set.InjOn g X :=
    fun _ ha _ hb e => (inv ha).symm.trans ((congrArg g e).trans (inv hb))
  have sub : X ∪ X.image g ⊆ U := by
    intro B h
    rcases mem_union.mp h with b|b
    · obtain ⟨m,dj⟩ := mem_filter.mp b
      exact mem_powersetCard.mpr ⟨fun _ t => mem_compl.mpr (disjoint_right.mp dj t),
        (d.at_layer m).1⟩
    obtain ⟨T,t,rfl⟩ := mem_image.mp b
    obtain ⟨m,dj⟩ := mem_filter.mp t
    refine mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr
      (fun a => mem_compl.mp h (mem_union_left _ a)),?_⟩
    unfold g
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dj,ca,(d.at_layer m).1]
  have overlap : X ∩ X.image g ⊆ {(d.decode A).1,(d.decode A).2} := by
    intro B h
    obtain ⟨b,s⟩ := mem_inter.mp h
    obtain ⟨T,t,rfl⟩ := mem_image.mp s
    obtain ⟨m,dj⟩ := mem_filter.mp t
    have e : (T ∪ g T)ᶜ = A := by
      ext x
      have a : x ∈ A → x ∉ T := fun u => disjoint_left.mp dj u
      simp only [g,mem_compl,mem_union]
      tauto
    have jt : Disjoint T (g T) := disjoint_right.mpr fun _ h h' =>
      mem_compl.mp h (mem_union_right _ h')
    have y := collision d (by decide : 0 < 3) le_rfl m (mem_filter.mp b).1 jt
    dsimp only at y
    rw [e] at y
    rcases y with ⟨_,v⟩|⟨_,v⟩ <;> simp [v]
  have one := (card_le_card sub).trans size.le
  have two := (card_le_card overlap).trans card_le_two
  have eq := card_union_add_card_inter X (X.image g)
  rw [card_image_of_injOn inj] at eq
  change X.card ≤ 11
  omega

lemma triple_cap (d : Data 9 c) : (d.layer 3).card ≤ 33 := by
  let U := powersetCard 3 (univ : E)
  let G := d.layer 3
  have size : U.card = 84 := by simp [U]; decide
  have sub : G ⊆ U := d.layer_subsets 3
  have rest := card_sdiff_add_card_eq_card sub
  have losses_sub : losses d 3 ⊆ U \ G := by
    intro Y h
    obtain ⟨cy,_,out⟩ := loss_data d (by decide : 0 < 3) le_rfl h
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cy⟩,out⟩
  have inside : (disPairs G G).card ≤ 2 * (U \ G).card :=
    (loss_count d (by decide : 0 < 3) le_rfl).trans
      (Nat.mul_le_mul_left 2 (card_le_card losses_sub))
  have outside : (disPairs (U \ G) G).card ≤ (U \ G).card * 11 := by
    rw [disPairs_card]
    have b : (∑ A ∈ U \ G, (G.filter fun B => Disjoint A B).card) ≤ ∑ _ ∈ U \ G, 11 :=
      sum_le_sum fun A h => triple_neighbors d (mem_powersetCard.mp (mem_sdiff.mp h).1).2
    rwa [sum_const,nsmul_eq_mul,Nat.cast_id] at b
  have degree : (disPairs U G).card = G.card * 20 := by
    rw [disPairs_symm,disPairs_card]
    have eq (A) (h : A ∈ G) : (U.filter fun B => Disjoint A B).card = 20 := by
      have e : U.filter (fun B => Disjoint A B) = powersetCard 3 Aᶜ := by
        ext B
        simp only [U,mem_filter,mem_powersetCard,subset_univ,true_and]
        constructor
        · exact fun z => ⟨fun _ hx => mem_compl.mpr (disjoint_right.mp z.2 hx),z.1⟩
        exact fun z => ⟨z.2,disjoint_right.mpr fun _ hx => mem_compl.mp (z.1 hx)⟩
      rw [e,card_powersetCard,card_compl,Fintype.card_fin,(d.at_layer h).1]
      decide
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id]
  have cover : disPairs U G ⊆ disPairs G G ∪ disPairs (U \ G) G := by
    intro z hz
    obtain ⟨m,dj⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp m
    by_cases h : z.1 ∈ G
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h,b⟩,dj⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨a,h⟩,b⟩,dj⟩)
  have b := (card_le_card cover).trans (card_union_le _ _)
  change G.card ≤ 33
  omega

-- For maximum degree j, each edge misses at least p-2j edges.
-- Each edge away from the maximum star misses at least j-2 of its edges.
lemma degree_test : ∀ p : Fin 37, ∀ j : Fin 9,
    8*(p.val-8) ≤ max (p.val*(p.val-2*j.val)) (2*((p.val-j.val)*(j.val-2))) := by
  decide +kernel

lemma edge_count (d : Data 9 c) : 4*((d.layer 2).card-8) ≤ (losses d 2).card := by
  let P := d.layer 2
  let star (x : Fin 9) := P.filter fun A => x ∈ A
  obtain ⟨v,_,best⟩ := univ.exists_max_image (fun x => (star x).card) univ_nonempty
  let S := star v
  let g := fun x => ({v,x} : E)
  have repr {A} (h : A ∈ S) : ∃ x, x ≠ v ∧ A = g x := by
    obtain ⟨a,m⟩ := mem_filter.mp h
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (d.at_layer a).1
    simp only [mem_insert,mem_singleton] at m
    rcases m with eq|eq
    · exact ⟨y,by omega,by unfold g; rw [eq]⟩
    exact ⟨x,by omega,by unfold g; rw [eq,pair_comm]⟩
  have ps : P.card ≤ 36 := by
    have z := card_le_card (d.layer_subsets 2)
    rw [card_powersetCard,card_univ,Fintype.card_fin] at z
    exact z.trans (by decide)
  have ds : S.card ≤ 8 := by
    have sub : S ⊆ (univ.erase v).image g := by
      intro A h
      obtain ⟨x,n,e⟩ := repr h
      exact mem_image.mpr ⟨x,mem_erase.mpr ⟨n,mem_univ _⟩,e.symm⟩
    have z := (card_le_card sub).trans card_image_le
    rwa [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin] at z
  have first : P.card * (P.card-2*S.card) ≤ (disPairs P P).card := by
    rw [disPairs_card]
    have low (A) (h : A ∈ P) : P.card-2*S.card ≤ (P.filter fun B => Disjoint A B).card := by
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (d.at_layer h).1
      have sub : P.filter (fun B => ¬ Disjoint {x,y} B) ⊆ star x ∪ star y := by
        intro B b
        obtain ⟨m,u⟩ := mem_filter.mp b
        by_cases hit : x ∈ B
        · exact mem_union_left _ (mem_filter.mpr ⟨m,hit⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨m,by
          by_contra no
          exact u (by simp [hit,no])⟩)
      have z := ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add (best x (mem_univ _)) (best y (mem_univ _)))
      have t := card_filter_add_card_filter_not (s := P) (fun B => Disjoint {x,y} B)
      change _ ≤ S.card + S.card at z
      omega
    have z := sum_le_sum low
    rwa [sum_const,nsmul_eq_mul,Nat.cast_id] at z
  let N := P \ S
  have sub : S ⊆ P := filter_subset _ _
  have second : 2*((P.card-S.card)*(S.card-2)) ≤ (disPairs P P).card := by
    have lower : (P.card-S.card)*(S.card-2) ≤ (disPairs N S).card := by
      rw [disPairs_card,← card_sdiff_of_subset sub]
      have low (A) (h : A ∈ N) : S.card-2 ≤ (S.filter fun B => Disjoint A B).card := by
        obtain ⟨m,n⟩ := mem_sdiff.mp h
        have no : v ∉ A := fun t => n (mem_filter.mpr ⟨m,t⟩)
        have inc : S.filter (fun B => ¬ Disjoint A B) ⊆ A.image g := by
          intro B b
          obtain ⟨s,u⟩ := mem_filter.mp b
          obtain ⟨x,_,rfl⟩ := repr s
          refine mem_image.mpr ⟨x,?_,rfl⟩
          by_contra bad
          exact u (by simp [g,no,bad])
        have z := ((card_le_card inc).trans card_image_le).trans (d.at_layer m).1.le
        have t := card_filter_add_card_filter_not (s := S) (fun B => Disjoint A B)
        omega
      have z := sum_le_sum low
      rwa [sum_const,nsmul_eq_mul,Nat.cast_id] at z
    have cover : disPairs N S ∪ disPairs S N ⊆ disPairs P P := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · obtain ⟨a,b⟩ := mem_filter.mp h
        obtain ⟨x,y⟩ := mem_product.mp a
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp x).1,sub y⟩,b⟩
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨x,y⟩ := mem_product.mp a
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub x,(mem_sdiff.mp y).1⟩,b⟩
    have dis : Disjoint (disPairs N S) (disPairs S N) := by
      refine disjoint_left.mpr fun z h i => ?_
      exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp h).1).1).2
        (mem_product.mp (mem_filter.mp i).1).1
    have z := card_le_card cover
    rw [card_union_of_disjoint dis,disPairs_symm S N] at z
    omega
  have lower := (degree_test ⟨P.card,by omega⟩ ⟨S.card,by omega⟩).trans (max_le first second)
  have upper := loss_count d (by decide : 0 < 2) (by decide)
  change 8*(P.card-8) ≤ (disPairs P P).card at lower
  change (disPairs P P).card ≤ _ at upper
  change 4*(P.card-8) ≤ _
  omega

-- A singleton left over from a split cannot have either non-singleton rank.
lemma adjacent (d : Data 9 c) {S T : E} (cs : 0 < S.card) (ct : T.card < 9)
    (gap : T.card = S.card+1) (sub : S ⊆ T)
    (a : 1 < (d.R (d.f S)).card) (b : 1 < (d.R (d.f T)).card) :
    d.f T = d.f S := by
  have u := card_sdiff_of_subset sub
  have ne : (T \ S).Nonempty := card_pos.mp (by omega)
  have small := d.least _ ne (lt_univ (by omega))
  have un := union_sdiff_of_subset sub
  have col := d.tri S (T \ S) (card_pos.mp cs) ne disjoint_sdiff_self_right
    (by rw [un]; exact lt_univ ct)
  rw [un] at col
  rcases col with e|e|e
  · rw [← e] at small
    omega
  · exact e
  rw [← e] at small
  omega

lemma reserved (d : Data 9 c) {S : E} (h : S ∈ (losses d 2)ᶜˢ) :
    S ∈ d.holes 4 ∧ (d.R (d.f S)).card = 2 := by
  obtain ⟨z,e,_⟩ := loss_data d (by decide : 0 < 2) (by decide) (mem_compls.mp h)
  rw [d.flip] at e
  rw [card_compl,Fintype.card_fin] at z
  have cs : S.card = 4 := by omega
  refine ⟨d.mem_holes.mpr ⟨cs,?_,?_⟩,e⟩
  · intro hs
    rw [(d.at_layer hs).2,cs] at e
    omega
  intro T ht dj
  have ct : Tᶜ.card = 5 := by rw [card_compl,Fintype.card_fin,(d.at_layer ht).1]
  have rt : (d.R (d.f Tᶜ)).card = 4 := by rw [d.flip,(d.at_layer ht).2,(d.at_layer ht).1]
  have eq := adjacent d (S := S) (T := Tᶜ) (by omega) (by omega) (by omega)
    (subset_compl_iff_disjoint_right.mpr dj) (by omega) (by omega)
  rw [eq] at rt
  omega

-- The selected triples and their remainders all have rank three.
-- Their 4-extensions lie in holes disjoint from the unions of disjoint edges.
lemma hole_usage (d : Data 9 c) {n : ℕ}
    (hn : n ≤ (d.layer 3).card + (losses d 3).card) :
    4*((d.layer 2).card-8) + ARShadow.sh 9 n 6 ≤ (d.holes 4).card := by
  let F := d.layer 3 ∪ losses d 3
  let V := (∂ Fᶜˢ)ᶜˢ
  let W := (losses d 2)ᶜˢ
  have prop {T} (h : T ∈ F) : T.card = 3 ∧ (d.R (d.f T)).card = 3 := by
    rcases mem_union.mp h with a|a
    · obtain ⟨ct,r⟩ := d.at_layer a
      exact ⟨ct,by rw [r,ct]⟩
    obtain ⟨ct,r,_⟩ := loss_data d (by decide : 0 < 3) le_rfl a
    exact ⟨ct,r⟩
  have fs : (Fᶜˢ : Set E).Sized 6 := by
    intro B h
    have z := (prop (mem_compls.mp h)).1
    rw [card_compl,Fintype.card_fin] at z
    omega
  have apart : Disjoint (d.layer 3) (losses d 3) :=
    disjoint_right.mpr fun _ h => (loss_data d (by decide : 0 < 3) le_rfl h).2.2
  have size : n ≤ (Fᶜˢ).card := by
    rw [card_compls]
    unfold F
    rwa [card_union_of_disjoint apart]
  have big : ARShadow.sh 9 n 6 ≤ V.card := by
    unfold V
    rw [card_compls]
    exact ARShadow.sh_le fs size
  have val {S} (h : S ∈ V) : S ∈ d.holes 4 ∧ S ∉ W := by
    have z := mem_compls.mp h
    have s := fs.shadow z
    rw [card_compl,Fintype.card_fin] at s
    have cs : S.card = 4 := by omega
    obtain ⟨B,b,sub,_⟩ := mem_shadow_iff_exists_sdiff.mp z
    obtain ⟨cb,rb⟩ := prop (mem_compls.mp b)
    have inc : Bᶜ ⊆ S := by
      intro x hx
      by_contra no
      exact mem_compl.mp hx (sub (mem_compl.mpr no))
    refine ⟨d.high_hole (k := 4) (by decide) (card_pos.mp (by omega))
      (by omega) (by omega) inc cs,fun w => ?_⟩
    have r := (reserved d w).2
    have eq := adjacent d (S := Bᶜ) (T := S) (by omega) (by omega) (by omega)
      inc (by omega) (by omega)
    rw [eq] at r
    omega
  have cover : W ∪ V ⊆ d.holes 4 := fun S h =>
    (mem_union.mp h).elim (fun w => (reserved d w).1) (fun v => (val v).1)
  have dis : Disjoint W V := disjoint_right.mpr fun _ v => (val v).2
  have cap := card_le_card cover
  rw [card_union_of_disjoint dis] at cap
  unfold W at cap
  rw [card_compls] at cap
  exact (Nat.add_le_add (edge_count d) big).trans cap

-- Thresholds for the trimmed intersecting family. Each only needs the
-- strict shadow inequality at the next integer.
def penult (q : ℕ) : ℕ :=
  [28,25,23,22,22,20,19,19,18,18,18,16,15,15,14,14,14,13,13,13,13,11,10,10,9,9,
    9,8,8,8,8,7,7,7,7,7,5,4,4,3,3,3,2,2,2,2,1,1,1,1,1,0].getD q 0

lemma penult_test : ∀ i : Fin 52,
    56-i.val < ARShadow.sh 9 (penult i.val+1) 6 := by
  decide +kernel

def pairLimit (p : ℕ) : ℕ :=
  if p = 0 then 9 else if p ≤ 1 then 8 else if p ≤ 3 then 7 else if p ≤ 6 then 6
  else if p ≤ 10 then 5 else if p ≤ 15 then 4 else if p ≤ 21 then 3 else
  if p ≤ 28 then 2 else 1

lemma pair_test : ∀ i : Fin 10, ∀ j : Fin 37,
    j.val ≤ (10-i.val).choose 2 → i.val ≤ pairLimit j.val := by
  decide +kernel

def singleLimit (p q : ℕ) := min (pairLimit p) (210 / max q 1 - 1)

lemma single_limit (d : Data 9 c) (hp : (d.layer 2).card ≤ 36) :
    (d.layer 1).card ≤ singleLimit (d.layer 2).card (d.layer 4).card := by
  have h := d.trace_singleton_points
  apply le_min
  · exact pair_test ⟨(d.layer 1).card,by omega⟩ ⟨(d.layer 2).card,by omega⟩ d.pairs_singletons
  have hq := d.trace_singleton_capacity (k := 4) rfl
  change ((d.layer 1).card + 1) * (d.layer 4).card ≤ 210 at hq
  by_cases z : (d.layer 4).card = 0
  · rw [z]
    change (d.layer 1).card ≤ 209
    omega
  rw [max_eq_left (show 1 ≤ (d.layer 4).card by omega)]
  have w := (Nat.le_div_iff_mul_le (by omega : 0 < (d.layer 4).card)).mpr hq
  omega

-- In a violation g triples are necessary, and at least 2g-penult(q)
-- triples have rank three after counting the remainders.
def need (p q : ℕ) := 59-q-p-singleLimit p q
def mass (p q : ℕ) := max (need p q) (2*need p q-penult q)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma table : ∀ i : Fin 52, ∀ j : Fin 37,
    let p := j.val
    let q := i.val
    p*(q-35) ≤ 36+(84-ARShadow.sh 9 q 4) →
    need p q ≤ 33 →
    4*(p-8) + ARShadow.sh 9 (mass p q) 6 ≤ 126-q-ARShadow.sh 9 q 5 → False := by
  intro i
  fin_cases i <;> decide +kernel

end ARSmall.Nine

namespace ARSmall.Data
open Finset Nine

lemma odd9 {c : ℕ} (d : Data 9 c) (large : 58 < c) : 52 ≤ (d.layer 4).card := by
  by_contra! small
  let p := (d.layer 2).card
  let q := (d.layer 4).card
  have qs : q < 52 := small
  have ps : p ≤ 36 := by
    have z := card_le_card (d.layer_subsets 2)
    rw [card_powersetCard,card_univ,Fintype.card_fin] at z
    exact z.trans (by decide)
  have low : need p q ≤ (d.layer 3).card := by
    have s := single_limit d ps
    have sum := d.sum_eq (k := 4) rfl
    rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide] at sum
    rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at sum
    unfold need p q
    omega
  apply Nine.table ⟨q,qs⟩ ⟨p,by omega⟩
  · have b := d.trace_pair_capacity (k := 4) rfl (by decide)
    have e := d.uncovered_bound (by decide : 3 ≤ 4) (le_refl (d.layer 4).card)
    exact b.trans (Nat.add_le_add_left e _)
  · exact low.trans (triple_cap d)
  obtain ⟨F,sub,inter,count⟩ := trim d
  have trimBound : F.card ≤ penult q :=
    anti_ramsey_partition_finite_penultimate d (k := 4) rfl (by decide) sub inter (penult_test ⟨q,qs⟩)
  have enough : mass p q ≤ (d.layer 3).card + (losses d 3).card := by
    unfold mass
    omega
  exact (hole_usage d enough).trans (d.holes_cap (k := 4) rfl (le_refl (d.layer 4).card))

end ARSmall.Data

theorem anti_ramsey_partition_sharp_nine :
    anti_ramsey_partition_number 9 ≤
      (9 - 1).choose ((9 + 1) / 2) + rainbow_zero_sum_free_number ((9 + 1) / 2) := by
  refine ARSmall.reduce (by decide) _ (fun {c} d => ?_)
  by_cases h : 58 < c
  · exact anti_ramsey_partition_finite_cut d (.inl ⟨rfl,d.odd9 h⟩)
  change c ≤ 56 + rainbow_zero_sum_free_number 5
  have t := ARRate.two_low (by decide : 4 ≤ 5)
  omega
