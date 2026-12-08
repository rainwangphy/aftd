import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanFreeWindowHasTwo
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_ceiling_deep_window_strict_expansion

Topic: combinatorics   Node: 62924b5eb3fb

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§7–8. Seeded zero-area period construction and ceiling argument developed here.

Any nonempty family of deep witnessed rises landing at the ceiling of the walk has strictly more unreserved descents in its latest windows than targets. There is no bound on window length or on the number of targets.
-/

namespace RecamanCeiling

theorem fresh_in_later {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a b : Fin N) (lt : a<b) (ceiling : ∀ i, u i≤u a.succ)
    (hb : b∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u) :
    ∃ d∈recaman_deep_free_window_descents u b, a<d := by
  classical
  obtain ⟨wb,db⟩:=Finset.mem_sdiff.mp hb
  have bu := (Finset.mem_filter.mp wb).2.1
  have an : a.val+1<N := by have ha : a.val<b.val := lt; have h := b.isLt; omega
  let d : Fin N:=⟨a.val+1,an⟩
  have dc : d.castSucc=a.succ := Fin.ext rfl
  have ad : a<d := by change a.val<a.val+1; omega
  have toB : d<b := by
    have le : d≤b := by change a.val+1≤b.val; exact lt
    apply lt_of_le_of_ne le
    rintro rfl
    rw [dc] at bu
    have := ceiling d.succ; omega
  have down : u d.succ=u d.castSucc-1 := by
    rcases hu d with up|dn
    · have := ceiling d.succ
      rw [dc] at up; omega
    · exact dn
  have fr : d∈finite_walk_down_steps u \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,down⟩,?_⟩
    intro inUse
    obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp inUse
    have charge:=recaman_shallow_charge_is_latest_witness u hu t ht
    dsimp only at charge
    rw [eq,dc] at charge
    have h:=charge.1.2.1
    have := ceiling t.castSucc; omega
  by_cases allBefore : ∀ s, finite_walk_witness u s b → s≤d.castSucc
  · exact ⟨d,Finset.mem_filter.mpr ⟨fr,toB,allBefore⟩,ad⟩
  · push_neg at allBefore
    obtain ⟨s,hw,late⟩:=allBefore
    have two:=recaman_free_window_has_two u hu b wb db
    obtain ⟨e,he⟩:=Finset.card_pos.mp (by omega : 0<(recaman_deep_free_window_descents u b).card)
    have se: s≤e.castSucc := (Finset.mem_filter.mp he).2.2 s hw
    have de : d<e := Fin.castSucc_lt_castSucc_iff.mp (late.trans_le se)
    exact ⟨e,he,ad.trans de⟩

end RecamanCeiling

theorem recaman_ceiling_deep_window_strict_expansion {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (T : Finset (Fin N)) (ne : T.Nonempty)
    (deep : T⊆finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u)
    (high : ∀ a∈T, ∀ i : Fin (N+1), u i≤u a.succ) :
    T.card<(T.biUnion (recaman_deep_free_window_descents u)).card := by
  classical
  let A:=recaman_deep_free_window_descents u
  have two (a : Fin N) (ha : a∈T) : 2≤(A a).card := by
    obtain ⟨w,d⟩:=Finset.mem_sdiff.mp (deep ha)
    exact recaman_free_window_has_two u hu a w d
  have non (a : Fin N) (h : a∈T) : (A a).Nonempty := Finset.card_pos.mp (by have := two a h; omega)
  let e (a : Fin N) := if h : a∈T then (A a).max' (non a h) else a
  have mem (a : Fin N) (ha : a∈T) : e a∈A a := by simpa [e,ha] using Finset.max'_mem (A a) (non a ha)
  have above (a x : Fin N) (ha : a∈T) (hx : x∈A a) : x≤e a := by
    simpa only [e,dif_pos ha] using Finset.le_max' (A a) x hx
  have sep (a b : Fin N) (ha : a∈T) (hb : b∈T) (ab : a<b) : a<e b := by
    obtain ⟨d,hd,after⟩:=RecamanCeiling.fresh_in_later u hu a b ab (high a ha) (deep hb)
    exact after.trans_le (above b d hb hd)
  have past (a : Fin N) (ha : a∈T) : e a<a := (Finset.mem_filter.mp (mem a ha)).2.1
  have inj : Set.InjOn e (T : Set (Fin N)) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with ab|same|ba
    · exact (((past a ha).trans (sep a b ha hb ab)).ne eq).elim
    · exact same
    · exact (((past b hb).trans (sep b a hb ha ba)).ne eq.symm).elim
  have sub : T.image e⊆T.biUnion A := by
    rintro _ hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨a,ha,mem a ha⟩
  let first:=T.min' ne
  have ht : first∈T:=Finset.min'_mem _ _
  have room : ∃ x∈A first, x≠e first := by
    by_contra! all
    have small : A first⊆{e first} := fun x hx => Finset.mem_singleton.mpr (all x hx)
    have cap := Finset.card_le_card small
    simp only [Finset.card_singleton] at cap
    have := two first ht; omega
  obtain ⟨x,hx,diff⟩:=room
  have bx : x∈T.biUnion A := Finset.mem_biUnion.mpr ⟨first,ht,hx⟩
  have nx : x∉T.image e := by
    intro het
    obtain ⟨t,ht',eq⟩:=Finset.mem_image.mp het
    rcases lt_or_eq_of_le (Finset.min'_le _ _ ht') with lt|same
    · have a:=sep first t ht ht' lt
      have b : x<first := (Finset.mem_filter.mp hx).2.1
      omega
    · exact diff (eq.symm.trans (congrArg e same.symm))
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => nx (eq ▸ bx)⟩)
  rwa [Finset.card_image_of_injOn inj] at lt
