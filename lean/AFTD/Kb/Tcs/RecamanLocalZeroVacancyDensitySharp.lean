import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.G

/-!
# recaman_local_zero_vacancy_density_sharp

Topic: combinatorics   Node: 735e82a37f23

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

A finite walk has a positive-length interval with no unreserved descent on which twice length minus five times displacement equals 19.
-/

namespace ShallowDensitySharp

def path : Fin 18 → ℤ := ![0,-1,-2,-1,0,1,0,-1,0,1,2,1,2,1,2,1,2,3]

def pairSet : List (Fin 17 × Fin 17) := [(4,1),(9,6),(11,0),(16,5)]

def cert (u : Fin 18 → ℤ) (t d : Fin 17) : Prop :=
  u t.succ = u t.castSucc+1 ∧ finite_walk_witness u d.castSucc t ∧
  (∀ s, finite_walk_witness u s t → s ≤ d.castSucc) ∧
  (∀ i j : Fin 18, d.castSucc≤ i → i≤ j → j≤ t.castSucc → u i≤ u j+2)

instance {u : Fin 18 → ℤ} {t d : Fin 17} : Decidable (cert u t d) := by
  unfold cert finite_walk_witness
  infer_instance

theorem verified : pairSet.all (fun p => decide (cert path p.1 p.2))=true := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 8192 in decide +kernel

theorem paid (hu : finite_walk 17 path) (t d : Fin 17) (p : (t,d)∈pairSet) :
    d ∈ (recaman_shallow_witness_targets path).image (recaman_shallow_area_assignment path) := by
  classical
  obtain ⟨up,w,latest,depth⟩ := of_decide_eq_true (List.all_eq_true.mp verified (t,d) p)
  have mem : t∈finite_walk_witnessed_up_steps path :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,up,d.castSucc,w⟩
  have sh : t∈recaman_shallow_witness_targets path := Finset.mem_filter.mpr ⟨mem,d.castSucc,w,latest,depth⟩
  have g := recaman_shallow_charge_is_latest_witness path hu t sh
  have e := le_antisymm (latest _ g.1) (g.2.1 _ w)
  exact Finset.mem_image.mpr ⟨t,sh,Fin.castSucc_inj.mp e⟩

end ShallowDensitySharp

theorem recaman_local_zero_vacancy_density_sharp :
    ∃ (u : Fin 18 → ℤ) (i j : Fin 18), finite_walk 17 u ∧ i≤ j ∧
      2*((j.val:ℤ)-(i.val:ℤ))-5*(u j-u i)=19 ∧
      (((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
        (fun d : Fin 17 => i≤ d.castSucc ∧ d.castSucc< j)).card=0 := by
  classical
  let u := ShallowDensitySharp.path
  have hu : finite_walk 17 u := by unfold finite_walk; decide +kernel
  refine ⟨u,0,7,hu,by decide,by decide,?_⟩
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨free,_,lt⟩ := Finset.mem_filter.mp hd
  obtain ⟨down,unused⟩ := Finset.mem_sdiff.mp free
  have ds := (Finset.mem_filter.mp down).2
  have casesChecked : ∀ d : Fin 17, d.castSucc < (7 : Fin 18) →
      u d.succ=u d.castSucc-1 → d=0 ∨ d=1 ∨ d=5 ∨ d=6 := by decide +kernel
  rcases casesChecked d lt ds with e|e|e|e <;> subst d
  · exact unused (ShallowDensitySharp.paid hu 11 0 (by decide))
  · exact unused (ShallowDensitySharp.paid hu 4 1 (by decide))
  · exact unused (ShallowDensitySharp.paid hu 16 5 (by decide))
  · exact unused (ShallowDensitySharp.paid hu 9 6 (by decide))
