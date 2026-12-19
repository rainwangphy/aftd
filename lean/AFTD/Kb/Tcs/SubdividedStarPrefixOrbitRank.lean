import AFTD.Prelude
import AFTD.Kb.Tcs.GroupedSkeletonShortPrefixIsolation
import AFTD.Kb.Tcs.GroupedSkeletonSingleExtraLayerSums
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# subdivided_star_prefix_orbit_rank

Topic: graphs   Node: b52ac5222f96

Provenance: helper lemma. OP-2803, arXiv:2612.02091v1, Conjecture 4.4. Internal lemma for two_scale_grouped_core_single_extra_orbit_rank.

For a star of equal positive stem lengths with a nonempty group of equal positive terminal arms at each hub and at least two arms in total, a rational weighting constant at each depth and group size within each of the arm and stem families is determined by the single-extra records.
-/

open Finset SimpleGraph
namespace StarPrefix
open Classical GroupedSkeletonCore GroupedSkeletonGlue
noncomputable section
set_option maxHeartbeats 1200000
variable {b q A h m : ℕ}

lemma iso_dist {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (hG : G.Connected) (x y : V) :
    J.dist (e x) (e y) = G.dist x y := by
  have le {U T : Type} {K : SimpleGraph U} {D : SimpleGraph T}
      (f : K ≃g D) (hc : K.Connected) (i j : U) : D.dist (f i) (f j) ≤ K.dist i j := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist i j
    rw [← hp,← Walk.length_map f.toHom p]
    exact dist_le _
  apply le_antisymm (le e hG x y)
  have h := le e.symm (e.connected_iff.mp hG) (e x) (e y)
  change G.dist (e.toEquiv.symm (e.toEquiv x)) (e.toEquiv.symm (e.toEquiv y)) ≤ _ at h
  rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h

abbrev Star (b h : ℕ) := Vertex 1 b h
abbrev Index (b h m : ℕ) := Fin m ≃ Star b h
def base (b h : ℕ) : SimpleGraph (Star b h) := Gr h ⊥ (fun _ => 0)
def net (e : Index b h m) := SimpleGraph.comap e (base b h)
def stem (e : Index b h m) (i : Fin b) (k : Fin h) : Fin m := e.symm (.inr (i,k))
def root (e : Index b h m) : Fin m := e.symm (.inl 0)
def hub (e : Index b h m) (hh : 0<h) (i : Fin b) : Fin m := stem e i ⟨h-1,by omega⟩

lemma conn (e : Index b h m) : (net e).Connected :=
  (Iso.comap e (base b h)).connected_iff.mpr
    (Gr_conn (K:=⊥) Connected.of_subsingleton (by decide : 0<1))

lemma spec (e : Index b h m) (x y : Star b h) :
    (net e).dist (e.symm x) (e.symm y) = dl (⊥ : SimpleGraph (Fin 1)) (fun _ => 0) x y := by
  have d := iso_dist (Iso.comap e (base b h)) (conn e) (e.symm x) (e.symm y)
  change (base b h).dist (e (e.symm x)) (e (e.symm y)) = _ at d
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at d
  exact d.symm.trans (dist_eq (K:=⊥) Connected.of_subsingleton x y)

lemma cases_index (e : Index b h m) (x : Fin m) :
    x = root e ∨ ∃ i k, x = stem e i k := by
  rcases e.symm.surjective x with ⟨i,rfl⟩
  rcases i with i|⟨i,k⟩
  · rw [Subsingleton.elim i (0 : Fin 1)]; left; rfl
  · exact .inr ⟨i,k,rfl⟩

lemma near (e : Index b h m) (hh : 0<h) (u : Fin m) (i : Fin b) (k : Fin h)
    (le : (net e).dist u (hub e hh i) ≤ h-1-k.val) :
    ∃ l : Fin h, u = stem e i l ∧ k ≤ l := by
  rcases cases_index e u with rfl|⟨j,l,rfl⟩
  · simp only [root,hub,stem,spec,dl,dist_self] at le
    omega
  simp only [hub,stem,spec,dl,dist_self] at le
  split at le
  · next he => subst j; exact ⟨l,rfl,by omega⟩
  · omega

lemma interval (e : Index b h m) (hh : 0<h) (i : Fin b) (k : Fin h) :
    (Iv (net e) (stem e i k) (hub e hh i)).card ≤ h-1-k.val+1 := by
  have hin : Iv (net e) (stem e i k) (hub e hh i) ⊆ (Ici k).image (stem e i) := by
    intro z hz
    rw [mem_Iv] at hz
    have de : (net e).dist (stem e i k) (hub e hh i) = h-1-k.val := by
      simp only [hub,stem,spec,dl,↓reduceIte]; omega
    obtain ⟨l,rfl,hkl⟩ := near e hh z i k (by omega)
    exact mem_image.mpr ⟨l,mem_Ici.mpr hkl,rfl⟩
  apply le_trans (card_le_card hin)
  apply le_trans card_image_le
  rw [Fin.card_Ici]
  omega

lemma hub_inj (e : Index b h m) (hh : 0<h) : Function.Injective (hub e hh) := by
  intro i j he
  exact (Prod.mk.inj (Sum.inr.inj (e.symm.injective he))).1

lemma size (e : Index b h m) (hh : 0<h) (g : Fin q → Fin b) (i : Fin b) :
    groupSize (hub e hh ∘ g) (hub e hh i) = groupSize g i := by
  simp [groupSize,(hub_inj e hh).eq_iff]

lemma arm_vanish (e : Index b h m) (hh : 0<h) (ha : 0<A) (hq : 2≤q)
    (g : Fin q → Fin b) (a : Vertex m q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha (net e) (hub e hh ∘ g) x w : ℚ) = 0)
    (arm_eq : ∀ i j, groupSize g (g i) = groupSize g (g j) →
      ∀ l, a (.inr (i,l)) = a (.inr (j,l))) :
    ∀ i l, a (.inr (i,l)) = 0 := by
  intro i l
  let g' := hub e hh ∘ g
  have hm : 0 < m := Fin.pos (root e)
  let d := A-1-l.val
  have hd : d < A := by unfold d; omega
  let F := fun j => groupSize g' (g' j) - 1
  have hsum : ∑ j ∈ univ.filter (fun j => F j = F i), a (.inr (j,l)) = 0 := by
    have he := GroupedSkeletonGlue.sep F (fun j => a (.inr (j,⟨A-1-d,by omega⟩)))
      (fun t => moment_arm (conn e) hm ha hq a hw d hd t) (F i)
    rw [show (⟨A-1-d,by omega⟩ : Fin A) = l by ext; unfold d; simp; omega] at he
    exact he
  have pos (j : Fin q) : 0 < groupSize g (g j) := card_pos.mpr ⟨j,by simp⟩
  have eq (j) (hj : j ∈ univ.filter fun j => F j = F i) :
      a (.inr (j,l)) = a (.inr (i,l)) := by
    apply arm_eq
    have he := (mem_filter.mp hj).2
    simp only [F,g',Function.comp_apply,size] at he
    have := pos i
    have := pos j
    omega
  rw [sum_congr rfl eq, sum_const,nsmul_eq_mul] at hsum
  apply (mul_eq_zero.mp hsum).resolve_left
  exact_mod_cast (card_pos.mpr ⟨i,by simp⟩ : 0 < (univ.filter fun j => F j = F i).card).ne'

lemma stem_vanish (e : Index b h m) (hh : 0<h) (ha : 0<A)
    (g : Fin q → Fin b) (hs : ∀ i, ∃ j, g j = i) (a : Vertex m q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha (net e) (hub e hh ∘ g) x w : ℚ) = 0)
    (arms : ∀ j l, a (.inr (j,l)) = 0)
    (stem_eq : ∀ i j, groupSize g i = groupSize g j →
      ∀ k, a (.inl (stem e i k)) = a (.inl (stem e j k))) :
    ∀ i k, a (.inl (stem e i k)) = 0 := by
  by_contra! bad
  let alive (k) := univ.filter (fun i => a (.inl (stem e i k)) ≠ 0)
  let levels := univ.filter (fun k => (alive k).Nonempty)
  have live : levels.Nonempty := by
    obtain ⟨i,k,hik⟩ := bad
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,i,mem_filter.mpr ⟨mem_univ _,hik⟩⟩⟩
  obtain ⟨k,hk,maxK⟩ := exists_max_image levels id live
  obtain ⟨i,hi,maxI⟩ := exists_max_image (alive k) (groupSize g) (mem_filter.mp hk).2
  let L := univ.filter fun j => g j = i
  apply (mem_filter.mp hi).2
  apply grouped_skeleton_short_prefix_isolation (conn e) ha a hw arms _ (hub e hh i)
    _ L (fun j hj => congrArg (hub e hh) (mem_filter.mp hj).2) (interval e hh i k)
  intro u hu S hs' close
  have pos : 0 < S.card := by
    obtain ⟨j,hj⟩ := hs i
    rw [hs']
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨l,rfl,hkl⟩ := near e hh u (g j) k (close j hj)
  have hm : g j ∈ alive l := mem_filter.mpr ⟨mem_univ _,hu⟩
  have hl : l ≤ k := maxK l (mem_filter.mpr ⟨mem_univ _,g j,hm⟩)
  have el := le_antisymm hl hkl
  subst l
  apply stem_eq
  apply le_antisymm (maxI (g j) hm)
  change L.card ≤ (univ.filter (fun j' => g j' = g j)).card
  rw [← hs']
  apply card_le_card
  intro j' hj'
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  obtain ⟨_,eq,_⟩ := near e hh _ (g j') k (close j' hj')
  exact (Prod.mk.inj (Sum.inr.inj (e.symm.injective eq))).1.symm

end
end StarPrefix

open StarPrefix GroupedSkeletonCore in
theorem subdivided_star_prefix_orbit_rank
    {b q A h m : ℕ} (e : Index b h m) (hh : 0<h) (ha : 0<A) (hq : 2≤q)
    (g : Fin q → Fin b) (hs : ∀ i, ∃ j, g j = i) (a : Vertex m q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha (net e) (hub e hh ∘ g) x w : ℚ) = 0)
    (arm_eq : ∀ i j, groupSize g (g i) = groupSize g (g j) →
      ∀ l, a (.inr (i,l)) = a (.inr (j,l)))
    (stem_eq : ∀ i j, groupSize g i = groupSize g j →
      ∀ k, a (.inl (stem e i k)) = a (.inl (stem e j k))) :
    ∀ x, a x = 0 := by
  have arms := arm_vanish e hh ha hq g a hw arm_eq
  have stems := stem_vanish e hh ha g hs a hw arms stem_eq
  have out (x : Vertex m q A) (hx : x ≠ .inl (root e)) : a x = 0 := by
    rcases x with u|⟨j,l⟩
    · rcases cases_index e u with rfl|⟨i,k,rfl⟩
      · contradiction
      · exact stems i k
    · exact arms j l
  intro x
  by_cases he : x = .inl (root e)
  · subst x
    have hz := GroupedPrefix.total_zero ha a hw
    rwa [Finset.sum_eq_single (.inl (root e)) (fun i _ hi => out i hi) (by simp)] at hz
  · exact out x he
