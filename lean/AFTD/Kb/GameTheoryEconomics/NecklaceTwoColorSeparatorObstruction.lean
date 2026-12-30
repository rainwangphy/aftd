import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# necklace_two_color_separator_obstruction

Topic: fair_division   Node: fe455b06e0d5

Provenance: helper lemma. OP-3243, arXiv:2612.09956 §6.1–2. Tests an extension of the repeated bisection separator to arbitrary positions.

There is a path of nine six-bead words with color counts four and two. From all values zero to all values two, each step replaces a bead by one of its color with strictly larger value inserted anywhere, preserving the order of the others. No fair three-cut bisection at any step admits level 3/2 in both bundles’ EF1 intervals.
-/

namespace NecklaceBadPath
open Finset
abbrev Word := Fin 6 → Fin 2 × ℕ
def path : Fin 9 → Word :=
  ![![(1,0),(1,0),(0,0),(0,0),(0,0),(0,0)],
    ![(1,1),(1,0),(0,0),(0,0),(0,0),(0,0)],
    ![(0,1),(1,1),(1,0),(0,0),(0,0),(0,0)],
    ![(0,1),(0,2),(1,1),(1,0),(0,0),(0,0)],
    ![(0,1),(0,2),(1,2),(1,1),(0,0),(0,0)],
    ![(0,2),(0,2),(1,2),(1,1),(0,0),(0,0)],
    ![(1,2),(0,2),(0,2),(1,2),(0,0),(0,0)],
    ![(0,2),(1,2),(0,2),(0,2),(1,2),(0,0)],
    ![(0,2),(0,2),(1,2),(0,2),(0,2),(1,2)]]

lemma move : ∀ r : Fin 8, ∃ a b : Fin 6,
    (path r.castSucc a).1 = (path r.succ b).1 ∧ (path r.castSucc a).2 < (path r.succ b).2 ∧
    ∀ i : Fin 5, path r.castSucc (a.succAbove i) = path r.succ (b.succAbove i) := by
  let x : Fin 8 → Fin 6 := ![0,2,3,3,0,3,4,5]
  let y : Fin 8 → Fin 6 := ![0,0,1,2,0,0,0,0]
  have h : ∀ r : Fin 8,
      (path r.castSucc (x r)).1 = (path r.succ (y r)).1 ∧
      (path r.castSucc (x r)).2 < (path r.succ (y r)).2 ∧
      ∀ i : Fin 5, path r.castSucc ((x r).succAbove i) = path r.succ ((y r).succAbove i) := by
    unfold x y
    decide +kernel
  exact fun r => ⟨x r,y r,h r⟩

def count (w : Word) (s : Fin 6 → Fin 2) (i c : Fin 2) :=
  ((bundle_of s i).filter (fun j => (w j).1 = c)).card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fail : ∀ a b c d e f : Fin 2, ∀ r : Fin 9,
    let s := ![a,b,c,d,e,f]
    let w := path r
    open_necklace_cuts s ≤ 3 →
    count w s 0 0 = count w s 1 0 → count w s 0 1 = count w s 1 1 →
    ¬ ∀ i, 3 ≤ 2 * ∑ j ∈ bundle_of s i, (w j).2 ∧
      ∃ b ∈ bundle_of s i, 2 * ∑ j ∈ (bundle_of s i).erase b, (w j).2 ≤ 3 := by
  decide +kernel
end NecklaceBadPath

open Finset in
theorem necklace_two_color_separator_obstruction :
    ∃ w : Fin 9 → Fin 6 → Fin 2 × ℕ,
      (∀ i, (w 0 i).2 = 0) ∧ (∀ i, (w 8 i).2 = 2) ∧
      (∀ r c, (univ.filter (fun j => (w r j).1 = c)).card = (![4,2] c : ℕ)) ∧
      (∀ r : Fin 8, ∃ a b : Fin 6,
        (w r.castSucc a).1 = (w r.succ b).1 ∧ (w r.castSucc a).2 < (w r.succ b).2 ∧
        ∀ i : Fin 5, w r.castSucc (a.succAbove i) = w r.succ (b.succAbove i)) ∧
      ∀ r (s : Fin 6 → Fin 2), open_necklace_cuts s ≤ 3 →
        is_fair_necklace_splitting (fun b => (w r b).1) s →
        ¬ ∀ i, 3 ≤ 2 * ∑ j ∈ bundle_of s i, (w r j).2 ∧
          ∃ b ∈ bundle_of s i, 2 * ∑ j ∈ (bundle_of s i).erase b, (w r j).2 ≤ 3 := by
  refine ⟨NecklaceBadPath.path,by decide,by decide,by decide +kernel,NecklaceBadPath.move,?_⟩
  intro r s hs hf
  have hs' : s = ![s 0,s 1,s 2,s 3,s 4,s 5] := by funext i; fin_cases i <;> rfl
  have h := NecklaceBadPath.fail (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) r
  dsimp only at h
  rw [← hs'] at h
  exact h hs (hf 0 1 0) (hf 0 1 1)
