import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightClassification
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleNineLiftTree
import AFTD.Kb.Tcs.TwoWeaklyCompatibleLiftTreeSound

/-!
# two_weakly_compatible_eight_lift_bound

Topic: combinatorics   Node: b90d98fc5cfc

Provenance: helper lemma. OP-3554. Uses the six-label exclusion of arXiv:2612.01710 §2, the projection method in Appendix A, and the AFTD technique note 2026-12-13-op-2807-3. Experiments 92344, 92355, 92368 and 92371. All nodes of the certificate are checked by kernel reduction.

A complement-closed 2-weakly compatible family on nine labels whose projection away from label 8 equals Lift8.full has fewer than 162 sides.
-/

namespace Lift9
open Finset SplitLiftTest SplitTransport
def old (B : SideSet 9) := (univ : SideSet 8).filter fun i => i.castSucc ∈ B
def reroot (A : SideSet 8) := A.image (fun i => i.castSucc)
def Lift (F : Family 9) :=
  ∀ A : SideSet 8, A ∈ Lift8.full ↔ reroot A ∈ F ∨ insert 8 (reroot A) ∈ F

lemma back {B : SideSet 9} (h : 8 ∉ B) : reroot (old B) = B := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    have no : Fin.last 8 ∉ B := h
    simp only [reroot,mem_image,no,Fin.castSucc_ne_last,and_false,exists_false]
  | cast i =>
    simp [reroot,old]

lemma arrange (S : Family 9) (x : Fin 9) (sym : ∀ A, A ∈ S ↔ Aᶜ ∈ S)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ A : SideSet 9, A.card ≤ 2 → A ∈ S)
    (sz : 120 ≤ (SplitPuncture.del S x).card) :
    ∃ f : Fin 9 → Fin 9, Function.Injective f ∧ Lift (pull S f) := by
  obtain ⟨T,g,sym8,ok8,small8,sz8,avoid,lifts⟩ := SplitNineBridge.project S x sym ok hp sz
  obtain ⟨e,inj,cls⟩ := Lift8.classify T sym8 ok8 small8 sz8
  let j := fun i => g (e i)
  have hj : Function.Injective j := g.injective.comp inj
  have hx : x ∉ Set.range j := by rintro ⟨i,b⟩; exact avoid (e i) b
  let f : Fin 9 → Fin 9 := Fin.snoc (α := fun _ => Fin 9) j x
  have fi : Function.Injective f := Fin.snoc_injective_of_injective hj hx
  have last : f 8 = x := Fin.snoc_last (α := fun _ => Fin 9) (n := 8) (p := j) (x := x)
  refine ⟨f,fi,?_⟩
  intro A
  have E : (reroot A).image f = (A.image e).map g := by
    rw [reroot,map_eq_image,image_image,image_image]
    apply image_congr
    intro i _
    exact Fin.snoc_castSucc (α := fun _ => Fin 9) (n := 8) (p := j) (x := x) (i := i)
  rw [cls,lifts,mem_pull fi,mem_pull fi,image_insert,E,last]

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
lemma candidates : ∀ A ∈ Lift8.full, 3 ≤ A.card → A.card + 3 ≤ 9 →
    reroot A ∈ (range 74).image tab := by decide +kernel

lemma paired : ∀ i ∈ range 46, mate 23 i < 74 ∧ old (tab i) ∈ Lift8.full ∧
    reroot (old (tab i)) = tab i ∧ (insert 8 (tab i))ᶜ = tab (mate 23 i) := by
  decide +kernel

lemma small_eq : (small 9).card = 46 := by decide +kernel

lemma impossible {F : Family 9} (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F)
    (ok : split_sides_two_weakly_compatible F) (h : Lift F) (sz : 162 ≤ F.card) : False := by
  have need : Need tab 74 23 F := by
    intro i hi
    obtain ⟨e,m,r,c⟩ := paired i (mem_range.mpr hi)
    have q := (h _).mp m
    rw [r] at q
    exact ⟨e,q.imp_right (fun z => c ▸ (sym _).mp z)⟩
  have l := lower (width := 74) sym 8 tab (by
    intro B b nb g t
    have z := back nb
    have m : old B ∈ Lift8.full := (h _).mpr (Or.inl (z.symm ▸ b))
    have eq : (old B).card = B.card := by
      have q := congrArg Finset.card z
      rwa [reroot,card_image_of_injective _ (Fin.castSucc_injective 8)] at q
    rw [← z]
    exact candidates _ m (by omega) (by omega))
  rw [small_eq] at l
  have n : 35 ≤ (live tab 74 F).card := by omega
  have low : Lower tab 74 F start0 := by intro i _ z; simp [start0] at z
  have up : Upper tab 74 F (2^74-1) := by
    have a : ∀ i ∈ range 74, (2^74-1 : ℕ).testBit i = true := by decide +kernel
    exact fun i v _ => a i (mem_range.mpr v)
  obtain ⟨w,u,_⟩ := sound ok need n _ pass0 low up
  exact List.not_mem_nil u


end Lift9

theorem two_weakly_compatible_eight_lift_bound (F : Finset (Finset (Fin 9)))
    (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F) (ok : split_sides_two_weakly_compatible F)
    (h : Lift9.Lift F) : ¬ 162 ≤ F.card := by
  exact Lift9.impossible sym ok h
