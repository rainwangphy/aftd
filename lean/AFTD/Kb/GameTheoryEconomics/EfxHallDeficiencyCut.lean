import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# efx_hall_deficiency_cut

Topic: fair_division   Node: ccc2b4748bd4

Provenance: helper lemma. OP-7, IN-4063. Steps 91 and 93. Uses the maximum deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4 and arXiv:2612.45371 §3. Experiment 103497.

In a finite family of square list graphs choose a graph minimizing maximum deficiency and then the weight of the neighborhood H of the largest maximizing group S. Consider a second permitted graph giving H strictly smaller weight and having weights monotone in the set of columns. If S retains its edges except possibly those to a in H, and a is seen by a row common to all old maximizing groups seeing a, some nonempty outside group loses its strict surplus of neighbors outside H.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
namespace EfxDeficit
variable {α : Type} [Fintype α] {n : ℕ}
def Opt (ok : α → Prop) (G : α → Graph n) (w : α → Finset (Fin n) → ℕ)
    (x : α) (S : Finset (Fin n)) :=
  ok x ∧ PeakAt (G x) S ∧ ∀ y, ok y → ∀ T, PeakAt (G y) T →
    gap (G x) S ≤ gap (G y) T ∧
    (gap (G y) T = gap (G x) S → w x (nb (G x) S) ≤ w y (nb (G y) T))

lemma optExists (ok : α → Prop) (G : α → Graph n) (w : α → Finset (Fin n) → ℕ)
    (existsOk : ∃ x, ok x) : ∃ x S, Opt ok G w x S := by
  classical
  let C := univ.filter (fun p : α × Finset (Fin n) => ok p.1 ∧ PeakAt (G p.1) p.2)
  have ne : C.Nonempty := by
    obtain ⟨x,hx⟩ := existsOk
    obtain ⟨S,p⟩ := largest (G x)
    exact ⟨(x,S),mem_filter.mpr ⟨mem_univ _,hx,p⟩⟩
  let v (p : α × Finset (Fin n)) := gap (G p.1) p.2
  obtain ⟨p,pm,least⟩ := C.exists_min_image v ne
  let D := C.filter (fun q => v q = v p)
  obtain ⟨q,qm,low⟩ := D.exists_min_image (fun q => w q.1 (nb (G q.1) q.2))
    ⟨p,mem_filter.mpr ⟨pm,rfl⟩⟩
  obtain ⟨qc,eq⟩ := mem_filter.mp qm
  obtain ⟨o,pk⟩ := (mem_filter.mp qc).2
  refine ⟨q.1,q.2,o,pk,fun y oy T pt => ?_⟩
  have yt : (y,T) ∈ C := mem_filter.mpr ⟨mem_univ _,oy,pt⟩
  exact ⟨eq.le.trans (least _ yt),fun h => low _ (mem_filter.mpr ⟨yt,h.trans eq⟩)⟩
end EfxDeficit

theorem efx_hall_deficiency_cut {α : Type} [Fintype α] {n : ℕ}
    {ok : α → Prop} {G : α → Graph n} {w : α → Finset (Fin n) → ℕ}
    {x y : α} {S : Finset (Fin n)} {i a : Fin n}
    (best : Opt ok G w x S) (oy : ok y)
    (monoY : ∀ A B, A ⊆ B → w y A ≤ w y B)
    (less : w y (nb (G x) S) < w x (nb (G x) S))
    (first : key (G x) (gap (G x) S) i a) (ha : a ∈ nb (G x) S)
    (hold : a ∈ G y i)
    (keep : ∀ b ∈ S, ∀ j ∈ G x b, j ≠ a → j ∈ G y b) :
    ∃ W : Finset (Fin n), Disjoint W S ∧ W.Nonempty ∧
      (nb (G y) W \ nb (G x) S).card ≤ W.card ∧
      W.card < (nb (G x) W \ nb (G x) S).card := by
  classical
  by_contra fail
  have out : extra (G y) S (nb (G x) S) :=
    fun W dis ne => lt_of_not_ge fun h => fail ⟨W,dis,ne,h,surplus best.2.1 W dis ne⟩
  obtain ⟨bound,step⟩ := efx_hall_deficiency_transport best.2.1 first ha hold keep out
  obtain ⟨T,pt⟩ := largest (G y)
  obtain ⟨lower,le⟩ := best.2.2 y oy T pt
  have eq := le_antisymm (bound T) lower
  exact not_lt_of_ge ((le eq).trans (monoY _ _ (step _ eq).2)) less
