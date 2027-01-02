import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.UnconditionalSectionCoverSupports
import AFTD.Kb.Tcs.UnconditionalFullSupportOfFacetExchange

/-!
# unconditional_facet_support_growth

Topic: combinatorics   Node: 3199ca8d4f61

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Local strengthening of the full support exchange argument for a specified vertex and a specified missing coordinate.

Let F be a family of d-element chains in the proper part of an unconditional lattice, with a replacement available at every rank of each chain. For any vertex z on those chains and any coordinate i fixing z, some vertex x on a common chain with z is moved by i and has support containing the support of z.
-/

open Finset
open scoped Classical

theorem unconditional_facet_support_growth {d : ℕ} {L : Type*}
    [Fintype L] [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s)
    (F : Finset (Finset L))
    (valid : ∀ C ∈ F, C.card = d ∧ (∀ z ∈ C, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (C : Set L))
    (swap : ∀ C ∈ F, ∀ x ∈ C, ∃ y, y ∉ C ∧ insert y (C.erase x) ∈ F)
    (z : L) (hz : z ∈ F.biUnion id)
    (i : Fin d) (fixz : s i z = z) :
    ∃ x ∈ F.biUnion id, (∃ C ∈ F, x ∈ C ∧ z ∈ C) ∧
      lattice_involution_support s z ⊆ lattice_involution_support s x ∧ s i x ≠ x := by
  by_contra fail
  obtain ⟨r,rb,rt,inc⟩ := h.2.2.2 univ
  rw [card_univ,Fintype.card_fin] at rt
  have mono : StrictMono r := fun {x y} xy =>
    (inc x y (subset_univ _) (subset_univ _) xy).1
  have ranks (C : Finset L) (hc : C ∈ F) :
      Set.InjOn r (C : Set L) ∧ C.image r = Icc 1 d := by
    obtain ⟨sz,ins,chain⟩ := valid _ hc
    obtain ⟨inj,sub⟩ := UnconditionalFacet.rank_image chain r rt
      (fun x hx => ⟨rb ▸ mono (ins x hx).1, mono (ins x hx).2⟩)
      (fun _ _ _ _ xy => mono xy)
    refine ⟨inj,eq_of_subset_of_card_le sub ?_⟩
    rw [card_image_of_injOn inj,sz,Nat.card_Icc,Nat.add_sub_cancel]
  have compare (C : Finset L) (hc : C ∈ F) {x y : L}
      (hx : x ∈ C) (hy : y ∈ C) (lt : r x < r y) : x < y := by
    have nexy : x ≠ y := fun e => lt.ne (congrArg r e)
    rcases (valid _ hc).2.2 hx hy nexy with p|p
    · exact lt_of_le_of_ne p nexy
    · exact False.elim (lt.not_ge (mono.monotone p))
  have adjacent (x y : L) (xy : x < y) (step : r y = r x + 1) :
      ∀ t : L, x < t → t < y → False := by
    intro t xt ty
    have := mono xt
    have := mono ty
    omega
  let around := (F.filter fun C => z ∈ C).biUnion id
  let moving := around.filter fun x => s i x ≠ x
  have witness : moving.Nonempty := by
    obtain ⟨C,hc,hzc⟩ := mem_biUnion.mp hz
    obtain ⟨card,ins,ch⟩ := valid _ hc
    obtain ⟨x,hx,mov⟩ := UnconditionalFacet.active h card ins ch i
    exact ⟨x,mem_filter.mpr ⟨mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc,hzc⟩,hx⟩,mov⟩⟩
  let dist := fun y => (r y - r z) + (r z - r y)
  obtain ⟨x,mx,closest⟩ := exists_min_image moving dist witness
  obtain ⟨ax,move⟩ := mem_filter.mp mx
  obtain ⟨C,hc',hx⟩ := mem_biUnion.mp ax
  obtain ⟨hc,hzc⟩ := mem_filter.mp hc'
  change x ∈ C at hx
  have xz : x ≠ z := by rintro rfl; exact move fixz
  have nr : r x ≠ r z := fun e => xz ((ranks _ hc).1 hx hzc e)
  have bad : ¬ (lattice_involution_support s x ⊆ lattice_involution_support s z ∨
      lattice_involution_support s z ⊆ lattice_involution_support s x) := by
    have mi : i ∈ lattice_involution_support s x := (lattice_involution_support_mem _ _ _).mpr move
    have ni : i ∉ lattice_involution_support s z :=
      fun hi => (lattice_involution_support_mem _ _ _).mp hi fixz
    rintro (sub|sub)
    · exact ni (sub mi)
    · exact fail ⟨x,mem_biUnion.mpr ⟨C,hc,hx⟩,⟨C,hc,hx,hzc⟩,sub,move⟩
  have far : r x + 1 < r z ∨ r z + 1 < r x := by
    by_contra! near
    rcases lt_or_gt_of_ne nr with lt|gt
    · have p := compare _ hc hx hzc lt
      exact bad (unconditional_section_cover_supports (J := univ) h (subset_univ _) p
        (fun t _ => adjacent x z p (by omega) t))
    · have p := compare _ hc hzc hx gt
      exact bad (unconditional_section_cover_supports (J := univ) h (subset_univ _) p
        (fun t _ => adjacent z x p (by omega) t)).symm
  let j := if r x < r z then r x + 1 else r x - 1
  have step : (j = r x + 1 ∧ j < r z) ∨ (j + 1 = r x ∧ r z < j) := by
    unfold j
    split <;> omega
  have inj := (ranks _ hc).1
  have jy : j ∈ C.image r := by
    have low := mono ((valid _ hc).2.1 _ hzc).1
    have high := mono ((valid _ hc).2.1 _ hzc).2
    have highx := mono ((valid _ hc).2.1 _ hx).2
    rw [(ranks _ hc).2,mem_Icc]
    omega
  obtain ⟨y,hy,ry⟩ := mem_image.mp jy
  have distlt : dist y < dist x := by unfold dist; omega
  have fixed (D : Finset L) (hd' : D ∈ F) (zd : z ∈ D)
      (w : L) (wd : w ∈ D) (wr : r w = j) : s i w = w := by
    by_contra mov
    have ww : w ∈ moving := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd',zd⟩,wd⟩,mov⟩
    have := closest _ ww
    unfold dist at *
    omega
  have fy := fixed _ hc hzc _ hy ry
  obtain ⟨w,fresh,hd'⟩ := swap _ hc _ hy
  let D := insert w (C.erase y)
  have wd : w ∈ D := mem_insert_self _ _
  have xd : x ∈ D := mem_insert_of_mem <| mem_erase.mpr ⟨by
    intro e; have := congrArg r e; omega, hx⟩
  have zd : z ∈ D := mem_insert_of_mem <| mem_erase.mpr ⟨by
    intro e; have := congrArg r e; omega, hzc⟩
  have rw' : r w = j := by
    have jd : j ∈ D.image r := by rw [(ranks D hd').2,← (ranks C hc).2]; exact jy
    obtain ⟨t,ht,eq⟩ := mem_image.mp jd
    rcases mem_insert.mp ht with rfl | t'
    · exact eq
    · have tt := mem_erase.mp t'
      exact False.elim (tt.1 (inj tt.2 hy (eq.trans ry.symm)))
  have fw := fixed D hd' zd _ wd rw'
  have same : w = y := by
    rcases step with st|st
    · have upper (t : L) (xt : x < t) (et : r t = j) (ft : s i t = t) :
          x ⊔ s i x = t := by
        have up : x < x ⊔ s i x := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro e
          have le := sup_eq_left.mp e.symm
          have rev := (s i).monotone le
          rw [h.1 i x] at rev
          exact move (le_antisymm le rev)
        have le : x ⊔ s i x ≤ t := sup_le xt.le (ft ▸ (s i).monotone xt.le)
        exact le.eq_or_lt.resolve_right (adjacent _ _ xt (by omega) _ up)
      exact (upper w (compare _ hd' xd wd (by omega)) rw' fw).symm.trans
        (upper y (compare _ hc hx hy (by omega)) ry fy)
    · have lower (t : L) (tx : t < x) (et : r t = j) (ft : s i t = t) :
          x ⊓ s i x = t := by
        have down : x ⊓ s i x < x := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro e
          have le := inf_eq_left.mp e
          have rev := (s i).monotone le
          rw [h.1 i x] at rev
          exact move (le_antisymm rev le)
        have le : t ≤ x ⊓ s i x := le_inf tx.le (ft ▸ (s i).monotone tx.le)
        exact le.eq_or_lt.resolve_right (fun tt => adjacent _ _ tx (by omega) _ tt down)
          |>.symm
      exact (lower w (compare _ hd' wd xd (by omega)) rw' fw).symm.trans
        (lower y (compare _ hc hy hx (by omega)) ry fy)
  exact fresh (same.symm ▸ hy)
