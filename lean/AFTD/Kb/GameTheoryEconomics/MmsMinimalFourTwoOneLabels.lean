import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_minimal_four_two_one_labels

Topic: fair_division   Node: 0db395eda45d

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. The count needed for the four-phase argument. See state/campaigns/subadditive_half_mms_five/lifetimes.md and experiment 80591.

On a finite pool of goods in any type with decidable equality, five rows have five internally disjoint cut classes each. No row wins on the empty set. No four distinct rows can pack mutually disjoint wins with multiplicities 2,2,1,1. Let G be an inclusion-minimal finite pool supporting four disjoint wins of one row i, two of another j and one of a third k, minimizing over all choices of these roles. Every fourth row l has exactly four classes meeting G.
-/

namespace MmsFourTwoOne
open MmsDouble Finset
open scoped Classical
noncomputable section
abbrev I := Fin 5
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {i j k l : I} {G A B X Y U V Z : Finset α}

def No (W : I → Finset α → Prop) :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ A B X Y, Pack W 2 i A → Pack W 2 j B → W k X → W l Y →
    Disjoint A B → Disjoint A X → Disjoint A Y →
    Disjoint B X → Disjoint B Y → Disjoint X Y → False

structure Stock (W : I → Finset α → Prop) (G : Finset α) (i j k : I)
    (A B Z : Finset α) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sub : A ∪ B ∪ Z ⊆ G
  a : Pack W 4 i A
  b : Pack W 2 j B
  c : W k Z
  ab : Disjoint A B
  az : Disjoint A Z
  bz : Disjoint B Z

def Least (W : I → Finset α → Prop) (G : Finset α) :=
  ∀ H ⊆ G, ∀ i j k A B Z, Stock W H i j k A B Z → G ⊆ H

structure Parts (W : I → Finset α → Prop) (G : Finset α) (i j k : I)
    (X Y U V Z : Finset α) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sub : X ∪ Y ∪ (U ∪ V) ∪ Z ⊆ G
  x : Pack W 2 i X
  y : Pack W 2 i Y
  u : W j U
  v : W j V
  c : W k Z
  xy : Disjoint X Y
  uv : Disjoint U V
  ab : Disjoint (X ∪ Y) (U ∪ V)
  az : Disjoint (X ∪ Y) Z
  bz : Disjoint (U ∪ V) Z

theorem two (p : Pack W 2 j B) :
    ∃ U V, U ∪ V ⊆ B ∧ W j U ∧ W j V ∧ Disjoint U V := by
  obtain ⟨f,w,g,d⟩ := p
  exact ⟨_,_,union_subset (g 0) (g 1),w 0,w 1,d (by decide)⟩

theorem pair (u : W j U) (v : W j V) (d : Disjoint U V) : Pack W 2 j (U ∪ V) := by
  refine ⟨![U,V],?_,?_,?_⟩
  · intro a; fin_cases a
    · exact u
    · exact v
  · intro a; fin_cases a
    · exact subset_union_left
    · exact subset_union_right
  · intro a b ab
    fin_cases a <;> fin_cases b <;> first | exact (ab rfl).elim | exact d | exact d.symm

theorem Stock.parts (s : Stock W G i j k A B Z)
    (v : U ∪ V ⊆ B) (u : W j U) (w : W j V) (d : Disjoint U V) :
    ∃ f : Fin 4 → Finset α, univ.biUnion f ⊆ A ∧ Pack W 4 i (univ.biUnion f) ∧
      ∀ J : Finset (Fin 4), J.card = 2 →
      Parts W G i j k (J.biUnion f) ((univ \ J).biUnion f) U V Z := by
  obtain ⟨f,r,p,q⟩ := s.a
  have sub (J : Finset (Fin 4)) : J.biUnion f ⊆ A :=
    biUnion_subset.mpr fun t _ => p t
  refine ⟨f,sub _,subfamily r q (by simp),?_⟩
  intro J c
  have a := union_subset (sub J) (sub (univ \ J))
  refine ⟨s.ij,s.ik,s.jk,((union_subset_union (union_subset_union a v) (Subset.refl _)).trans s.sub),
    subfamily r q c.ge,subfamily r q ?_,u,w,s.c,?_,d,s.ab.mono a v,
    s.az.mono_left a,s.bz.mono_left v⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c]
  · refine (disjoint_biUnion_left _ _ _).mpr fun a ha => (disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
    exact q fun e => (mem_sdiff.mp hb).2 (e ▸ ha)

theorem Parts.retain (p : Parts W G i j k X Y U V Z) :
    Disjoint (X ∪ U ∪ Z) (Y ∪ V) ∧ Disjoint Y V ∧ X ∪ U ∪ Z ∪ (Y ∪ V) ⊆ G := by
  obtain ⟨_,_,_,s,_,_,_,_,_,a,b,c,d,e⟩ := p
  simp only [disjoint_union_left,disjoint_union_right] at c d e ⊢
  refine ⟨⟨⟨⟨a,c.1.2.symm⟩,d.2.symm⟩,⟨c.2.1,b⟩,e.2.symm⟩,c.2.2,?_⟩
  rw [show X ∪ U ∪ Z ∪ (Y ∪ V) = X ∪ Y ∪ (U ∪ V) ∪ Z by ac_rfl]
  exact s

theorem rotate (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G)
    (p : Parts W G i j k X Y U V Z) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    Stock W G l i j (X ∪ U ∪ Z) Y V ∧
    (touch (C l) (X ∪ U ∪ Z)).card = 4 ∧ 3 ≤ (touch (C l) Z).card ∧
    ∀ a ∈ touch (C l) (X ∪ U ∪ Z), W l (C l a ∩ (X ∪ U ∪ Z)) := by
  let K := X ∪ U ∪ Z
  let F := univ.filter fun a => W l (C l a ∩ K)
  have enough : 4 ≤ F.card := by
    by_contra! low
    have size : 2 ≤ (univ \ F).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
    let f := fun a => C l a \ K
    have b : Pack W 2 l ((univ \ F).biUnion f) := by
      apply pick f size (fun _ _ h => Disjoint.mono sdiff_subset sdiff_subset ((cut l).1 h))
      · exact fun a h => ((cut l).2 a K).resolve_left fun r =>
          (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,r⟩)
      exact fun _ h => subset_biUnion_of_mem _ h
    have d : Disjoint K ((univ \ F).biUnion f) :=
      (disjoint_biUnion_right _ _ _).mpr fun _ _ => disjoint_sdiff
    obtain ⟨d1,d2⟩ := disjoint_union_left.mp d
    obtain ⟨dx,du⟩ := disjoint_union_left.mp d1
    exact no i l j k il p.ij p.ik jl.symm kl.symm p.jk X _ U Z
      p.x b p.u p.c dx (p.ab.mono subset_union_left subset_union_left)
      (p.az.mono_left subset_union_left) du.symm d2.symm (p.bz.mono_left subset_union_left)
  obtain ⟨L,u,c⟩ := exists_subset_card_eq enough
  let M := L.biUnion (C l) ∩ K
  have a : Pack W 4 l M := by
    apply pick (fun t => C l t ∩ K) c.ge
      (fun _ _ h => Disjoint.mono inter_subset_left inter_subset_left ((cut l).1 h))
      (fun _ h => (mem_filter.mp (u h)).2)
    exact fun _ h => inter_subset_inter (subset_biUnion_of_mem _ h) (Subset.refl _)
  obtain ⟨d,yv,g⟩ := p.retain
  have sub : M ∪ (Y ∪ V) ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans g
  have dy := (disjoint_union_right.mp d).1
  have dv := (disjoint_union_right.mp d).2
  have stock : Stock W (M ∪ (Y ∪ V)) l i j M Y V :=
    ⟨il.symm,jl.symm,p.ij,by rw [union_assoc],a,p.y,p.v,dy.mono_left inter_subset_right,
      dv.mono_left inter_subset_right,yv⟩
  have fill := mn _ sub l i j M Y V stock
  have cover : K ⊆ L.biUnion (C l) := by
    intro x hx
    exact (mem_inter.mp ((mem_union.mp (fill (g (mem_union_left _ hx)))).resolve_right
      (disjoint_left.mp d hx))).1
  have t : touch (C l) K = L := by
    refine Subset.antisymm (thin (cut l).1 cover) ?_
    intro r h
    refine touched.mpr fun d => ne l ?_
    have g' := (mem_filter.mp (u h)).2
    rwa [disjoint_iff_inter_eq_empty.mp d] at g'
  have new : Stock W G l i j K Y V :=
    ⟨il.symm,jl.symm,p.ij,by rw [union_assoc]; exact g,a.up inter_subset_right,p.y,p.v,dy,dv,yv⟩
  refine ⟨new,t ▸ c,?_,fun a ha => (mem_filter.mp (u (t ▸ ha))).2⟩
  by_contra! small
  have many : 2 ≤ (L \ touch (C l) Z).card := by
    have := le_card_sdiff (touch (C l) Z) L
    omega
  let R := (L \ touch (C l) Z).biUnion (C l) ∩ K
  have r : Pack W 2 l R := by
    apply pick (fun a => C l a ∩ K) many
      (fun _ _ h => Disjoint.mono inter_subset_left inter_subset_left ((cut l).1 h))
      (fun _ h => (mem_filter.mp (u (mem_sdiff.mp h).1)).2)
    exact fun _ h => inter_subset_inter (subset_biUnion_of_mem _ h) (Subset.refl _)
  have rz : Disjoint R Z := by
    refine Disjoint.mono_left inter_subset_left ((disjoint_biUnion_left _ _ _).mpr fun a h => ?_)
    exact not_not.mp (mt touched.mpr (mem_sdiff.mp h).2)
  exact no l i j k il.symm jl.symm kl.symm p.ij p.ik p.jk R Y V Z r p.y p.v p.c
    (dy.mono_left inter_subset_right) (dv.mono_left inter_subset_right) rz yv
    (p.az.mono_left subset_union_right) (p.bz.mono_left subset_union_right)

def first : Finset (Fin 4) := {0,1}
theorem size_first : first.card = 2 := by decide

theorem singleton (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G) (s : Stock W G i j k A B Z)
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) : 3 ≤ (touch (C l) Z).card := by
  obtain ⟨_,_,u,v,w,d⟩ := two s.b
  obtain ⟨_,_,_,f⟩ := s.parts u v w d
  exact (rotate cut ne no mn (f first size_first) il jl kl).2.2.1

theorem exclusive (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G) (s : Stock W G i j k A B Z)
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) (big : 4 < (touch (C l) G).card)
    (sub : U ∪ V ⊆ B) (u : W j U) (v : W j V) (d : Disjoint U V) :
    ∃ a, C l a ∩ G ⊆ V ∧ W l (C l a ∩ G) := by
  obtain ⟨f,fa,ff,ps⟩ := s.parts sub u v d
  let H := univ.biUnion f ∪ (U ∪ Z)
  have small : (touch (C l) H).card ≤ 4 := by
    refine gather (k := 2) (C l) H (U ∪ Z) f (Subset.refl _)
      ((singleton cut ne no mn s il jl kl).trans (card_le_card (touch_up subset_union_right))) ?_
    intro J c
    rw [← union_assoc]
    exact (rotate cut ne no mn (ps J c) il jl kl).2.1.le
  have fg : G ⊆ H ∪ V := by
    have eq : H ∪ V = univ.biUnion f ∪ (U ∪ V) ∪ Z := by unfold H; ac_rfl
    rw [eq]
    exact mn _ ((union_subset_union (union_subset_union fa sub) (Subset.refl _)).trans s.sub)
      i j k _ _ _ ⟨s.ij,s.ik,s.jk,Subset.rfl,ff,pair u v d,s.c,s.ab.mono fa sub,
        s.az.mono_left fa,s.bz.mono_left sub⟩
  obtain ⟨a,g,h⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt big)
  have off := not_not.mp (mt touched.mpr h)
  have inc : C l a ∩ G ⊆ V := fun _ r =>
    (mem_union.mp (fg (mem_inter.mp r).2)).resolve_left (disjoint_left.mp off (mem_inter.mp r).1)
  refine ⟨a,inc,?_⟩
  obtain ⟨f',_,_,ps'⟩ := s.parts (U := V) (V := U) (by rwa [union_comm]) v u d.symm
  let p := ps' first size_first
  let K := first.biUnion f' ∪ V ∪ Z
  have kg : K ⊆ G := subset_union_left.trans p.retain.2.2
  have eq : C l a ∩ G = C l a ∩ K := Subset.antisymm
    (subset_inter inter_subset_left (inc.trans (subset_union_right.trans subset_union_left)))
    (inter_subset_inter (Subset.refl _) kg)
  rw [eq]
  exact (rotate cut ne no mn p il jl kl).2.2.2 a
    (touched.mpr fun q => touched.mp g (disjoint_iff_inter_eq_empty.mpr
      (eq.trans (disjoint_iff_inter_eq_empty.mp q))))

theorem exactFour (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G) (s : Stock W G i j k A B Z)
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    (touch (C l) G).card = 4 := by
  obtain ⟨U,V,sub,u,v,d⟩ := two s.b
  obtain ⟨_,_,_,ps⟩ := s.parts sub u v d
  have part := ps first size_first
  have low : 4 ≤ (touch (C l) G).card := by
    rw [← (rotate cut ne no mn part il jl kl).2.1]
    exact card_le_card (touch_up (subset_union_left.trans part.retain.2.2))
  refine le_antisymm (le_of_not_gt ?_) low
  intro big
  obtain ⟨a,r,h⟩ := exclusive cut ne no mn s il jl kl big sub u v d
  obtain ⟨b,t,w⟩ := exclusive cut ne no mn s il jl kl big
    (U := V) (V := U) (by rwa [union_comm]) v u d.symm
  let H := C l b ∩ G ∪ C l a ∩ G
  have hb : H ⊆ B := (union_subset_union t r).trans sub
  have cov : G ⊆ A ∪ H ∪ Z := mn _ ((union_subset_union
    (union_subset_union (Subset.refl _) hb) (Subset.refl _)).trans s.sub)
    i l k A H Z ⟨il,s.ik,kl.symm,Subset.rfl,s.a,pair w h (d.mono t r),s.c,
      s.ab.mono_right hb,s.az,s.bz.mono_left hb⟩
  have vg : V ⊆ G := (subset_union_right.trans sub).trans
    ((subset_union_right.trans subset_union_left).trans s.sub)
  have vc : V ⊆ C l a := by
    have vb : V ⊆ B := subset_union_right.trans sub
    intro x hx
    have t' := (mem_union.mp (cov (vg hx))).resolve_right (disjoint_left.mp s.bz (vb hx))
    have xh := (mem_union.mp t').resolve_left (disjoint_left.mp s.ab.symm (vb hx))
    exact (mem_inter.mp ((mem_union.mp xh).resolve_left
      (disjoint_left.mp (d.symm.mono_right t) hx))).1
  have le : (touch (C l) V).card ≤ 1 := by
    have m : V ⊆ ({a} : Finset I).biUnion (C l) := by simpa using vc
    exact (card_le_card (thin (cut l).1 m)).trans (card_singleton _).le
  have q : ({i,j,k,l} : Finset I).card < (univ : Finset I).card := by
    have r : ({i,j,k,l} : Finset I).card ≤ 4 :=
      (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ
          ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨e,_,m⟩ := exists_mem_notMem_of_card_lt_card q
  simp only [mem_insert,mem_singleton,not_or] at m
  have u' := (rotate cut ne no mn part (Ne.symm m.1) (Ne.symm m.2.1) (Ne.symm m.2.2.1)).1
  have high := singleton cut ne no mn u' m.2.2.2 il jl
  omega

end
end MmsFourTwoOne

open MmsFourTwoOne MmsDouble

theorem mms_minimal_four_two_one_labels {α : Type} [DecidableEq α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : MmsFourTwoOne.No W) {G : Finset α} (mn : MmsFourTwoOne.Least W G)
    {i j k l : Fin 5} {A B Z : Finset α} (s : MmsFourTwoOne.Stock W G i j k A B Z)
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    (touch (C l) G).card = 4 := by
  exact exactFour cut ne no mn s il jl kl
