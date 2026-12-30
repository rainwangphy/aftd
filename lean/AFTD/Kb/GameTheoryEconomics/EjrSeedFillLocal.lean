import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_fill_local

Topic: social_choice   Node: 745f1326aa67

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

At fresh purchase counts at most t and seed counts below t, the specified prices and balances satisfy both prepaid endpoints when the discount parameter d lies between zero and k.
-/

namespace EJRFork
open EJRPrepaid EJRThree Finset
variable {n : ℕ}
def income (D : Finset (Fin n)) (L : Blocks n) (t : ℕ) (i : Fin n) :=
  (if i ∈ D then t else t-1)*deg L i
def fees (D : Finset (Fin n)) (L : Blocks n) (t k d : ℕ) (i : Fin n) :=
  if i ∈ spare D L t then t*k - t*d
  else if i ∈ D ∨ deg L i = t then t*k else (t-1)*k
def storeBal (D : Finset (Fin n)) (L : Blocks n) (t k d : ℕ) (i : Fin n) :=
  t*k*(1+jr D i) + k*income D L t i + t*d*jr (spare D L t) i
end EJRFork

open EJRPrepaid EJRThree EJRFork Finset

theorem ejr_seed_fill_local {n t k d : ℕ} {D S : Finset (Fin n)} {L : Blocks n}
    (ht : 4 ≤ t) (dk : d ≤ k) (i : Fin n) (si : i ∈ S)
    (cap : deg L i + jr D i ≤ t) :
    let h := initial D L i
    let b := jr (rest S D ∅) i
    fees D L t k d i ≤ t*k ∧ storeBal D L t k d i ≤ t*k*(1+h) ∧
    storeBal D L t k d i + fees D L t k d i*(t+1-h-b)+t*k*b ≤ t*k*(1+t) := by
  have v := Nat.mul_le_mul_left t dk
  by_cases seed : i ∈ D
  · simp [jr,seed] at cap
    have eq := Nat.sub_add_cancel v
    by_cases low : 2+deg L i ≤ t
    · have z : i ∈ spare D L t := mem_filter.mpr ⟨seed,by simpa [initial,bonus,seed] using low⟩
      simp [fees,z,initial,bonus,seed,storeBal,jr,income,rest]
      have pos : 1 ≤ t+1-(2+deg L i) := by omega
      have a := Nat.mul_le_mul_left (t*d) pos
      have b := congrArg (fun m => t*k*m) (Nat.sub_add_cancel (show 2+deg L i ≤ t+1 by omega))
      repeat' apply And.intro
      all_goals linarith only [v,b,a,congrArg (fun m => m*(t+1-(2+deg L i))) eq,
        Nat.sub_le (t*k) (t*d)]
    have e : deg L i+1 = t := by omega
    have hw : t+1-(2+deg L i)=0 := by omega
    have z : i ∉ spare D L t := fun h => low (by simpa [initial,bonus,seed] using (mem_filter.mp h).2)
    simp [fees,z,initial,bonus,seed,storeBal,jr,income,rest,hw]
    repeat' apply And.intro
    all_goals linarith only [congrArg (fun m => t*k*m) e,Nat.zero_le (t*k)]
  have z : i ∉ spare D L t := fun h => seed (mem_filter.mp h).1
  have ht' : 1 ≤ t := by omega
  simp [jr,seed] at cap
  have b := Nat.mul_le_mul_right k (Nat.sub_le t 1)
  have p := Nat.mul_le_mul_right (deg L i) b
  have f := congrArg (fun m => t*k*m) (Nat.sub_add_cancel ht')
  have e : t+1-deg L i-1 = t-deg L i := by omega
  have y := congrArg (fun m => (t-1)*k*m) (Nat.sub_add_cancel cap)
  by_cases eq : deg L i = t
  · simp [fees,z,initial,bonus,seed,si,storeBal,jr,income,rest,eq]
    repeat' apply And.intro
    all_goals linarith only [f,Nat.zero_le (t*k)]
  simp [fees,z,initial,bonus,seed,si,storeBal,jr,income,rest,eq,e]
  repeat' apply And.intro
  all_goals linarith only [b,p,y,f]
