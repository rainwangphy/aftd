import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable

/-!
# pinwheel_seven_calendars_for_six_period_reduction

Topic: algorithms   Node: 376dfa226752

Provenance: helper lemma. Constructive partial reduction for OP-2742, arXiv:2612.00099, experiment 48949.

The following seven lists of positive periods each admit an infinite pinwheel covering schedule: [4,4,8,8,12,12,12], [3,4,5,5,8], [5,5,5,7,7,7,15], [4,7,7,7,7,14,14,14], [4,7,7,7,7,9,9], [4,7,7,7,10,11,16,16,16], [4,7,7,7,9,9,28,28,28,28]. Each listed period represents a separate agent.
-/

set_option Elab.async false
set_option autoImplicit false
namespace SevenTemplates2742

theorem periodic {n L : ℕ} (positive : 0<L) (p : Fin n→ℕ) (w : Fin L→Fin n)
    (bounded : ∀ i,p i≤L)
    (good : ∀ (r d : Fin L), 0<d.val → w r=w (r+d) → p (w r)≤d.val) :
    pinwheel_cover_schedulable p := by
  let f (t : ℕ) := w ⟨t%L,Nat.mod_lt _ positive⟩
  refine ⟨f,?_⟩
  intro t u tu same
  by_contra! small
  have short : u-t<L := small.trans_le (bounded _)
  let r : Fin L := ⟨t%L,Nat.mod_lt _ positive⟩
  let gap : Fin L := ⟨u-t,short⟩
  have shift : r+gap=⟨u%L,Nat.mod_lt _ positive⟩ := by
    apply Fin.ext
    change (t%L+(u-t))%L=u%L
    rw [Nat.mod_add_mod,show t+(u-t)=u by omega]
  have hit : w r=w (r+gap) := by rw [shift];exact same
  exact (Nat.not_le_of_gt small) (good r gap (by dsimp [gap];omega) hit)

def periods1 : Fin 7→ℕ := ![4,4,8,8,12,12,12]
def word1 : Fin 24→Fin 7 := ![3,0,1,4,2,0,1,5,3,0,1,6,2,0,1,4,3,0,1,5,2,0,1,6]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template1 : pinwheel_cover_schedulable periods1 := periodic (by decide) periods1 word1 (by decide +kernel) (by decide +kernel)

def periods2 : Fin 5→ℕ := ![3,4,5,5,8]
def word2 : Fin 16→Fin 5 := ![2,4,1,3,0,2,1,0,3,4,1,2,0,3,1,0]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template2 : pinwheel_cover_schedulable periods2 := periodic (by decide) periods2 word2 (by decide +kernel) (by decide +kernel)

def periods3 : Fin 7→ℕ := ![5,5,5,7,7,7,15]
def word3 : Fin 15→Fin 7 := ![3,1,0,5,2,4,1,3,6,2,5,1,0,4,2]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template3 : pinwheel_cover_schedulable periods3 := periodic (by decide) periods3 word3 (by decide +kernel) (by decide +kernel)

def periods4 : Fin 8→ℕ := ![4,7,7,7,7,14,14,14]
def word4 : Fin 14→Fin 8 := ![0,1,5,2,0,3,4,6,1,0,2,7,3,4]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template4 : pinwheel_cover_schedulable periods4 := periodic (by decide) periods4 word4 (by decide +kernel) (by decide +kernel)

def periods5 : Fin 7→ℕ := ![4,7,7,7,7,9,9]
def word5 : Fin 28→Fin 7 := ![5,2,1,0,3,6,4,0,2,1,5,3,0,4,6,2,1,0,3,5,4,0,2,1,6,3,0,4]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template5 : pinwheel_cover_schedulable periods5 := periodic (by decide) periods5 word5 (by decide +kernel) (by decide +kernel)

def periods6 : Fin 9→ℕ := ![4,7,7,7,10,11,16,16,16]
def word6 : Fin 66→Fin 9 := ![0,6,1,4,0,2,3,7,0,1,5,8,2,3,0,4,1,6,0,2,3,5,0,7,1,4,0,2,3,8,0,1,5,6,2,3,0,4,1,7,0,2,3,5,0,8,1,4,0,2,3,6,0,1,5,7,2,3,0,4,1,8,0,2,3,5]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template6 : pinwheel_cover_schedulable periods6 := periodic (by decide) periods6 word6 (by decide +kernel) (by decide +kernel)

def periods7 : Fin 10→ℕ := ![4,7,7,7,9,9,28,28,28,28]
def word7 : Fin 28→Fin 10 := ![0,1,4,2,0,3,5,6,1,0,2,4,3,8,0,1,5,2,0,3,4,7,1,0,2,5,3,9]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem template7 : pinwheel_cover_schedulable periods7 := periodic (by decide) periods7 word7 (by decide +kernel) (by decide +kernel)

end SevenTemplates2742

theorem pinwheel_seven_calendars_for_six_period_reduction :
    pinwheel_cover_schedulable ((![4,4,8,8,12,12,12]) : Fin 7→ℕ) ∧
    pinwheel_cover_schedulable ((![3,4,5,5,8]) : Fin 5→ℕ) ∧
    pinwheel_cover_schedulable ((![5,5,5,7,7,7,15]) : Fin 7→ℕ) ∧
    pinwheel_cover_schedulable ((![4,7,7,7,7,14,14,14]) : Fin 8→ℕ) ∧
    pinwheel_cover_schedulable ((![4,7,7,7,7,9,9]) : Fin 7→ℕ) ∧
    pinwheel_cover_schedulable ((![4,7,7,7,10,11,16,16,16]) : Fin 9→ℕ) ∧
    pinwheel_cover_schedulable ((![4,7,7,7,9,9,28,28,28,28]) : Fin 10→ℕ) := by exact ⟨SevenTemplates2742.template1,SevenTemplates2742.template2,SevenTemplates2742.template3,SevenTemplates2742.template4,SevenTemplates2742.template5,SevenTemplates2742.template6,SevenTemplates2742.template7⟩
