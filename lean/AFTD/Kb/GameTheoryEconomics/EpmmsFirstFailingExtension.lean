import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsLastMatchablePrefix
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# epmms_first_failing_extension

Topic: fair_division   Node: b8406769bf7b

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

In a supported family failing Hall, extend any matchable lower segment to a largest one. Before adding the slot that first breaks Hall there is already a nonempty tight subfamily containing every voter who occurs in the neighborhood of every deficient set.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
def hits (d : B → Finset I) (P : Finset B) (j : I) :=
  ∀ X ⊆ P, 0 < gap d X → j ∈ nb d X
def tightBlock (d : B → Finset I) (R : Finset B) :=
  R.Nonempty ∧ halls d R ∧ gap d R = 0
def lowerBlock (f : B → ℝ) (P F : Finset B) :=
  ∀ a ∈ F, ∀ b ∈ P, b ∉ F → f a ≤ f b
lemma nonpos {d : B → Finset I} {F : Finset B} (h : halls d F)
    {X : Finset B} (hx : X ⊆ F) : gap d X ≤ 0 := by
  have le := h _ hx
  unfold gap
  omega
lemma hitOfCut {d : B → Finset I} {F Q : Finset B} {j : I}
    (hf : halls d F) (new : ∀ b ∈ Q, b ∉ F → j ∈ d b) : hits d Q j := by
  intro X hx g
  have ns : ¬ X ⊆ F := fun h => g.not_ge (nonpos hf h)
  obtain ⟨b,hb,bf⟩ := not_subset.mp ns
  exact incl hb (new _ (hx hb) bf)
lemma adjoinTight {d : B → Finset I} {P T R : Finset B}
    (pt : peak d P T) (rp : R ⊆ P) (rt : tightBlock d R) : peak d P (R ∪ T) := by
  refine ⟨union_subset rp pt.1,?_⟩
  intro X hx
  have g := supergap d R T
  have z := rt.2.2
  have l := nonpos rt.2.1 (show R ∩ T ⊆ R from inter_subset_left)
  have a := pt.2 _ hx
  omega
end E3130

theorem epmms_first_failing_extension {I B : Type} [DecidableEq I] [DecidableEq B]
    (d : B → Finset I) (v : B → ℝ) (P : Finset B)
    (ha : ∀ b ∈ P, (d b).Nonempty) (fail : ¬ halls d P)
    (L : Finset B) (lp : L ⊆ P) (lh : halls d L) (ll : lowerBlock v P L) :
    ∃ F ⊆ P, L ⊆ F ∧ halls d F ∧ lowerBlock v P F ∧
      ∃ R ⊆ F, tightBlock d R ∧ ∀ j, hits d P j → j ∈ nb d R := by
  classical
  let W := P.powerset.filter fun F => L ⊆ F ∧ halls d F ∧
    ∀ a ∈ F, ∀ b ∈ P, b ∉ F → v a ≤ v b
  have hw : W.Nonempty := by
    exact ⟨L,mem_filter.mpr ⟨mem_powerset.mpr lp,Subset.refl _,lh,ll⟩⟩
  obtain ⟨F,hf,mx⟩ := exists_max_image W Finset.card hw
  obtain ⟨fp,lf,hall,low⟩ := mem_filter.mp hf
  have sub := mem_powerset.mp fp
  have ne : (P \ F).Nonempty := by
    by_contra no
    have e := not_nonempty_iff_eq_empty.mp no
    exact fail ((Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp e)) ▸ hall)
  obtain ⟨z,hz,small⟩ := exists_min_image (P \ F) v ne
  obtain ⟨zp,zf⟩ := mem_sdiff.mp hz
  have bad : ¬ halls d (insert z F) := by
    intro good
    have h : insert z F ∈ W := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zp sub),lf.trans (subset_insert _ _),good,?_⟩
      intro a ha b bp bn
      have bf : b ∉ F := fun h => bn (mem_insert_of_mem h)
      rcases mem_insert.mp ha with rfl | aF
      · exact small b (mem_sdiff.mpr ⟨bp,bf⟩)
      exact low _ aF _ bp bf
    have w := mx _ h
    rw [card_insert_of_notMem zf] at w
    omega
  unfold halls at bad
  push Not at bad
  obtain ⟨U,hu,lt⟩ := bad
  have zu : z ∈ U := by
    by_contra nz
    exact lt.not_ge (hall _ (fun b hb => (mem_insert.mp (hu hb)).resolve_left
      (fun e => nz (e ▸ hb))))
  have tf : U.erase z ⊆ F := by
    intro b hb
    exact (mem_insert.mp (hu (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
  have le := hall _ tf
  have use := card_le_card (E3130.mono d (erase_subset z U))
  have e := card_erase_add_one zu
  have pos := card_pos.mpr ((ha _ zp).mono (incl (d:=d) zu))
  have eq := eq_of_subset_of_card_le (E3130.mono d (erase_subset z U)) (by omega)
  refine ⟨F,sub,lf,hall,low,_,tf,⟨card_pos.mp (by omega),
    fun X hx => hall X (hx.trans tf),by unfold gap;omega⟩,?_⟩
  intro j hitsj
  rw [eq]
  exact hitsj _ (hu.trans (insert_subset zp sub)) (by unfold gap; omega)
