import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.FiniteFunctionExistsPositivePeriod
import AFTD.Kb.GameTheoryEconomics.EfxOfferReservedBundle

/-!
# efx_first_offer_from_pairs

Topic: fair_division   Node: 50786a3b160e

Provenance: original. Related work: IN-4034, OP-7. Step 84 and efx_rotate_for_deletion. Compare https://hexagonmath.org/pdf/2612.11073v1#page=3 on universally small goods, arXiv:2612.45371 Section 4 on payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103025 and 103056.

For n ≥ 5 and any m let u be nonnegative real additive utilities on Fin n and Fin m. Suppose X is a partial allocation of disjoint pairs to all n agents, U a set of size one disjoint from every pair, and X together with U covers every good. For every agent i and every good g, including the spare, suppose u i g is at most the value to i of X i. Then EfxDepth.Start u 1 holds. That is, there exists a disjoint partial EFX assignment with a nonempty pool of at most n−3 goods, no agent envying the pool, such that each spare considered separately can be inserted into some bundle while every other agent passes every deletion from that enlarged bundle.
-/

set_option maxHeartbeats 1400000
namespace EfxPairPool
open Finset EfxTwin

lemma favorite {n m : ℕ} (h : 0 < n) (u : Fin n → Fin m → ℝ)
    (X : Fin n → Bag m) (U : Bag m) (dis : is_partial_allocation X)
    (free : ∀ i, Disjoint U (X i)) (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (sz : ∀ i, (X i).card = 2) :
    ∃ (Y : Fin n → Bag m) (P : Bag m) (s : Fin n) (x : Fin m),
      is_partial_allocation Y ∧ (∀ i, Disjoint P (Y i)) ∧
      (∀ g, g ∈ P ∨ ∃ i, g ∈ Y i) ∧ (∀ i, (Y i).card = 2) ∧ P.card = U.card ∧
      (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) ∧
      x ∈ Y s ∧ ∀ g, u s g ≤ u s x := by
  classical
  have occ (i) : ∃ g, g ∈ X i := card_pos.mp (by rw [sz]; decide)
  choose a ha using occ
  have fav (i) : ∃ x, ∀ g, u i g ≤ u i x := by
    obtain ⟨x,_,best⟩ := univ.exists_max_image (u i) ⟨a i,mem_univ _⟩
    exact ⟨x,fun g => best g (mem_univ _)⟩
  choose x top using fav
  have swap (i) (y z) (hy : y ∈ X i) (hz : z ∉ (X i).erase y) (ge : u i y ≤ u i z) :
      EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (insert z ((X i).erase y)) := by
    unfold EfxTwin.V additive_valuation
    rw [sum_insert hz,← sum_erase_add _ (u i) hy,add_comm]
    exact add_le_add_left ge _
  by_cases spare : ∃ i, x i ∈ U
  · obtain ⟨s,xu⟩ := spare
    have fr (i) : x s ∉ X i := disjoint_left.mp (free i) xu
    have au : a s ∉ U := disjoint_right.mp (free s) (ha s)
    have xe : x s ∉ (X s).erase (a s) := fun e => fr s (mem_erase.mp e).2
    let Y := Function.update X s (insert (x s) ((X s).erase (a s)))
    let P := insert (a s) (U.erase (x s))
    have ys : Y s = insert (x s) ((X s).erase (a s)) := Function.update_self ..
    have yo (i) (ne : i ≠ s) : Y i = X i := Function.update_of_ne ne _ _
    refine ⟨Y,P,s,x s,?_,?_,?_,?_,?_,?_,by rw [ys]; exact mem_insert_self _ _,top s⟩
    · intro i j ne
      by_cases si : i = s
      · subst i
        rw [ys,yo j ne.symm]
        exact disjoint_insert_left.mpr ⟨fr j,(dis _ _ ne).mono_left (erase_subset _ _)⟩
      rw [yo i si]
      by_cases sj : j = s
      · subst j
        rw [ys]
        exact disjoint_insert_right.mpr ⟨fr i,(dis _ _ si).mono_right (erase_subset _ _)⟩
      rw [yo j sj]
      exact dis i j ne
    · intro i
      by_cases si : i = s
      · subst i
        rw [ys]
        have ax : a s ≠ x s := fun e => fr s (e ▸ ha s)
        exact disjoint_insert_left.mpr ⟨fun t => (mem_insert.mp t).elim ax
          (fun e => (mem_erase.mp e).1 rfl), disjoint_insert_right.mpr
          ⟨notMem_erase _ _,(free s).mono (erase_subset _ _) (erase_subset _ _)⟩⟩
      rw [yo i si]
      exact disjoint_insert_left.mpr ⟨disjoint_left.mp (dis s i (Ne.symm si)) (ha s),
        (free i).mono_left (erase_subset _ _)⟩
    · intro g
      by_cases gx : g = x s
      · exact .inr ⟨s,by rw [ys,gx]; exact mem_insert_self _ _⟩
      rcases full g with gu|⟨i,gi⟩
      · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨gx,gu⟩))
      by_cases si : i = s
      · subst i
        by_cases ga : g = a s
        · exact .inl (mem_insert.mpr (.inl ga))
        exact .inr ⟨s,by rw [ys]; exact mem_insert_of_mem (mem_erase.mpr ⟨ga,gi⟩)⟩
      exact .inr ⟨i,by rwa [yo i si]⟩
    · intro i
      by_cases si : i = s
      · subst i
        rw [ys,card_insert_of_notMem xe,card_erase_add_one (ha s),sz]
      rw [yo i si,sz]
    · have ae : a s ∉ U.erase (x s) := fun e => au (mem_erase.mp e).2
      unfold P
      rw [card_insert_of_notMem ae,card_erase_add_one xu]
    · intro i
      by_cases si : i = s
      · subst i
        rw [ys]
        exact swap s _ _ (ha s) xe (top s _)
      rw [yo i si]
  have own (i) : ∃ j, x i ∈ X j := (full _).resolve_left (fun e => spare ⟨i,e⟩)
  choose f hf using own
  let : Nonempty (Fin n) := ⟨⟨0,h⟩⟩
  obtain ⟨k,hk,s,hs⟩ := finite_function_exists_positive_period f
  let C := Function.ptsOfPeriod f k
  let e : Equiv.Perm C := Equiv.ofBijective
    ((Function.bijOn_ptsOfPeriod f hk).mapsTo.restrict f C C)
    (Function.bijOn_ptsOfPeriod f hk).bijective
  let p : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype e
  let z (i) := if i ∈ C then x i else a i
  have old (i) : z i ∈ X (p i) := by
    by_cases t : i ∈ C
    · rw [show p i = f i from Equiv.Perm.ofSubtype_apply_of_mem e t,show z i = x i from if_pos t]
      exact hf i
    rw [show p i = i from Equiv.Perm.ofSubtype_apply_of_not_mem e t,show z i = a i from if_neg t]
    exact ha i
  let d (i) := z (p.symm i)
  have paid (i) : d i ∈ X i := by simpa [d] using old (p.symm i)
  have skip (i j) : z i ∉ (X j).erase (d j) := by
    intro h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    by_cases eq : p i = j
    · subst j
      exact ne (by simp [d])
    exact disjoint_left.mp (dis _ _ eq) (old i) t
  let Y (i) := insert (z i) ((X i).erase (d i))
  refine ⟨Y,U,s,x s,?_,?_,?_,?_,rfl,?_,?_,top s⟩
  · intro i j ne
    have zn : z i ≠ z j := fun eq => disjoint_left.mp (dis _ _ (p.injective.ne ne)) (old i)
      (eq.symm ▸ old j : z i ∈ X (p j))
    exact disjoint_insert_left.mpr ⟨fun t => (mem_insert.mp t).elim zn (skip i j),
      disjoint_insert_right.mpr ⟨skip j i,(dis i j ne).mono (erase_subset _ _) (erase_subset _ _)⟩⟩
  · intro i
    exact disjoint_insert_right.mpr ⟨disjoint_right.mp (free _) (old i),
      (free i).mono_right (erase_subset _ _)⟩
  · intro g
    rcases full g with gu|⟨i,gi⟩
    · exact .inl gu
    by_cases eq : g = d i
    · exact .inr ⟨p.symm i,mem_insert.mpr (.inl eq)⟩
    exact .inr ⟨i,mem_insert_of_mem (mem_erase.mpr ⟨eq,gi⟩)⟩
  · intro i
    unfold Y
    rw [card_insert_of_notMem (skip i i),card_erase_add_one (paid i),sz]
  · intro i
    apply swap i _ _ (paid i) (skip i i)
    by_cases t : i ∈ C
    · rw [show z i = x i from if_pos t]
      exact top i _
    have fi : p i = i := Equiv.Perm.ofSubtype_apply_of_not_mem e t
    rw [show d i = z i from congrArg z (p.symm_apply_eq.mpr fi.symm)]
  · exact mem_insert.mpr (Or.inl (show z s = x s from if_pos hs).symm)

end EfxPairPool

open Finset EfxTwin EfxPairPool EfxDepth

theorem efx_first_offer_from_pairs {n m : ℕ} (hn : 5 ≤ n) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i) (size : ∀ i, (X i).card = 2)
    (count : U.card = 1) (pay : ∀ i g, u i g ≤ EfxTwin.V (u i) (X i)) :
    EfxDepth.Start u 1 := by
  classical
  obtain ⟨Y,P,s,x,dy,fp,cp,sy,sp,rich,xs,top⟩ :=
    EfxPairPool.favorite (by omega) u X U dis free full size
  let Z i := if i = s then ({x} : Bag m) else Y i
  have sub (i) : Z i ⊆ Y i := by
    unfold Z
    split
    next h => subst i; exact singleton_subset_iff.mpr xs
    exact Subset.rfl
  have zs : Z s = {x} := if_pos rfl
  have zr (i) (ne : i ≠ s) : Z i = Y i := if_neg ne
  apply efx_offer_reserved_bundle (r:=2) u Z (P ∪ (Y s).erase x) s
    (fun i j ne => (dy _ _ ne).mono (sub i) (sub j))
  · intro i
    refine disjoint_union_left.mpr ⟨(fp i).mono_right (sub i),?_⟩
    by_cases h : i = s
    · subst i
      rw [zs]
      simp
    exact (dy s i (Ne.symm h)).mono (erase_subset _ _) (sub _)
  · intro g
    rcases cp g with h|⟨i,h⟩
    · exact .inl (mem_union_left _ h)
    by_cases e : i = s
    · subst i
      by_cases t : g = x
      · exact .inr ⟨s,by rw [zs,t]; simp⟩
      exact .inl (mem_union_right _ (mem_erase.mpr ⟨t,h⟩))
    exact .inr ⟨i,by rwa [zr i e]⟩
  · exact fun i e => by rw [zr i e, sy]
  · simp [zs]
  · simp [zs]
  · rw [card_union_of_disjoint ((fp s).mono_right (erase_subset _ _)),sp,count,card_erase_of_mem xs,sy]
  · omega
  intro i T t
  by_cases c : T.card = 0
  · rw [card_eq_zero.mp c,EfxTwin.V,additive_valuation,sum_empty]
    exact sum_nonneg (fun g _ => hu i g)
  obtain ⟨g,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  rw [EfxTwin.V,additive_valuation,sum_singleton]
  by_cases e : i = s
  · subst i
    rw [zs,additive_valuation,sum_singleton]
    exact top g
  rw [zr i e]
  exact (pay i g).trans (rich i)
