import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairThreeBundles
import AFTD.Kb.GameTheoryEconomics.Ef1RepairBundleAverage
import AFTD.Kb.GameTheoryEconomics.Ef1RepairTieExchange
import AFTD.Kb.Tcs.V

/-!
# ef1_repair_one_third_selection

Topic: fair_division   Node: fdfa99cdcc94

Provenance: helper lemma. OP-3600, arXiv:2612.18859 Section 3. Three candidate repairs, experiment 66417.

Assume the old first-agent EF1 inequality is tight after deleting a good of value b. The changed good either belongs to X with positive value or is outside with value below b. For any predicate accepting strict first-agent EF1 comparisons and ties after moving that good, find a bundle it accepts within (m+16)/3 of X that is also EF1 for the second agent.
-/

namespace RepairChoice
open Finset
variable {m : ℕ} {X S T U : Finset (Fin m)} {h e g : Fin m} {v f : Fin m → ℝ}

private theorem worst {b : ℝ} (he : ∀ x, v x ≤ v e) (eb : b ≤ v e)
    (ep : 0 < v e)
    (tot : (∑ x, v x) = 2 * (∑ x ∈ X, v x) + b)
    (eq : (∑ x ∈ S, v x) + (∑ x ∈ T, v x) + (∑ x ∈ U, v x) =
      (∑ x, v x) + (∑ x ∈ X, v x) + v e)
    (gap : ∀ V ∈ ({T,U} : Finset (Finset (Fin m))),
      (∑ x ∈ S, v x) < (∑ x ∈ V, v x) →
      ∃ y, y ∉ S ∧ (∑ x ∈ V, v x) - (∑ x ∈ S, v x) ≤ v y)
    (small : 2 * (∑ x ∈ S, v x) ≤ ∑ x, v x)
    (bad : ∀ y, y ∉ S → 2 * (∑ x ∈ S, v x) + v y ≤ ∑ x, v x) :
    b = v e ∧ (∑ x ∈ S, v x) = (∑ x ∈ X, v x) ∧
      (∑ x ∈ T, v x) = (∑ x ∈ X, v x) + v e ∧
      (∑ x ∈ U, v x) = (∑ x ∈ X, v x) + v e ∧
      ∃ y, y ∉ S ∧ v e ≤ v y := by
  have aux (V) (hV : V ∈ ({T,U} : Finset (Finset (Fin m)))) :
      (∑ x ∈ V, v x) ≤ (∑ x ∈ S, v x) + v e ∧
      (∑ x ∈ S, v x) + (∑ x ∈ V, v x) ≤ ∑ x, v x := by
    by_cases lt : (∑ x ∈ S, v x) < (∑ x ∈ V, v x)
    · obtain ⟨y,hy,le⟩ := gap V hV lt
      exact ⟨by linarith only [le,he y],by linarith only [le,bad y hy]⟩
    · constructor <;> linarith
  obtain ⟨t1,t2⟩ := aux T (by simp)
  obtain ⟨u1,u2⟩ := aux U (by simp)
  have be : b = v e := by linarith
  have se : (∑ x ∈ S, v x) = (∑ x ∈ X, v x) := by linarith
  have te : (∑ x ∈ T, v x) = (∑ x ∈ X, v x) + v e := by linarith
  refine ⟨be,se,te,by linarith,?_⟩
  obtain ⟨y,hy,le⟩ := gap T (by simp) (by linarith)
  exact ⟨y,hy,by linarith⟩

private theorem reorder (hh : h ∈ X)
    (eq : ∀ w : Fin m → ℝ, (∑ x ∈ S, w x) + (∑ x ∈ T, w x) + (∑ x ∈ U, w x) =
      (∑ x, w x) + (∑ x ∈ X, w x) + w e)
    (hg : (g ∉ X ∧ v g < v e) ∨ (g ∈ X ∧ 0 < v g))
    (same : ¬(g ∈ S ↔ g ∉ X)) :
    ∃ B C, ((B = T ∧ C = U) ∨ (B = U ∧ C = T)) ∧
      ((g ∉ X ∧ g ∉ S ∧ g ∈ B ∧ v g < v e) ∨
       (g ∈ X ∧ g ∈ S ∧ 0 < v g ∧ ((g ≠ e ∧ g ∉ B) ∨ (g = e ∧ h ∈ C)))) := by
  have a := eq (fun x => if x = g then 1 else 0)
  have b := eq (fun x => if x = h then 1 else 0)
  simp only [sum_ite_eq',mem_univ,hh,if_true] at a b
  rcases hg with ⟨gx,gl⟩ | ⟨gx,gp⟩
  · have gs : g ∉ S := by tauto
    have w : g ∈ T ∨ g ∈ U := by grind
    rcases w with w|w
    · exact ⟨T,U,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨gx,gs,w,gl⟩⟩
    · exact ⟨U,T,Or.inr ⟨rfl,rfl⟩,Or.inl ⟨gx,gs,w,gl⟩⟩
  · have gs : g ∈ S := by tauto
    by_cases ge : g = e
    · have w : h ∈ T ∨ h ∈ U := by grind
      rcases w with w|w
      · exact ⟨U,T,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨gx,gs,gp,Or.inr ⟨ge,w⟩⟩⟩
      · exact ⟨T,U,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨gx,gs,gp,Or.inr ⟨ge,w⟩⟩⟩
    · have w : g ∉ T ∨ g ∉ U := by grind
      rcases w with w|w
      · exact ⟨T,U,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨gx,gs,gp,Or.inl ⟨ge,w⟩⟩⟩
      · exact ⟨U,T,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨gx,gs,gp,Or.inl ⟨ge,w⟩⟩⟩

end RepairChoice

theorem ef1_repair_one_third_selection {m : ℕ} {X : Finset (Fin m)} {h g : Fin m}
    {v f : Fin m → ℝ} {b : ℝ}
    (hv : ∀ x, 0 ≤ v x) (hh : h ∈ X) (hb : ∃ y, v y = b)
    (hx : 2 * (∑ x ∈ X, f x) ≤ (∑ x, f x) + f h)
    (tot : (∑ x, v x) = 2 * (∑ x ∈ X, v x) + b)
    (hg : (g ∉ X ∧ v g < b) ∨ (g ∈ X ∧ 0 < v g))
    (G : Finset (Fin m) → Prop)
    (high : ∀ V, (∑ x, v x) < 2 * (∑ x ∈ V, v x) → G V)
    (strict : ∀ V y, y ∉ V → (∑ x, v x) < 2 * (∑ x ∈ V, v x) + v y → G V)
    (tie : ∀ V y, y ∉ V → (g ∈ V ↔ g ∉ X) →
      (∑ x, v x) ≤ 2 * (∑ x ∈ V, v x) + v y → G V) :
    ∃ V, G V ∧ 3 * (symmDiff X V).card ≤ m + 16 ∧
      ∃ z ∈ V, 2 * (∑ x ∈ V, f x) ≤ (∑ x, f x) + f z := by
  classical
  obtain ⟨e,_,me⟩ := Finset.univ.exists_max_image v
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨h,Finset.mem_univ _⟩)
  have he (x) := me x (Finset.mem_univ _)
  have eb : b ≤ v e := by obtain ⟨y,rfl⟩ := hb; exact he y
  have ep : 0 < v e := by
    rcases hg with ⟨_,a⟩ | ⟨_,a⟩ <;> linarith [hv g,he g]
  obtain ⟨R,ro,rc,rd,rg⟩ := ef1_repair_three_bundles X h e hh v hv he
  by_cases all : ∀ i, G (R i)
  · simp only [Fin.sum_univ_three] at ro
    obtain ⟨V,hV,z⟩ := ef1_repair_bundle_average hh f hx ro (rc 0) (rc 1) (rc 2)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hV
    rcases hV with rfl|rfl|rfl
    · exact ⟨_,all 0,by have := rd 0; omega,z⟩
    · exact ⟨_,all 1,by have := rd 1; omega,z⟩
    · exact ⟨_,all 2,by have := rd 2; omega,z⟩
  push Not at all
  obtain ⟨i,ni⟩ := all
  let p := Equiv.swap (0 : Fin 3) i
  let S := R (p 0)
  let T := R (p 1)
  let U := R (p 2)
  have n : ¬ G S := by simpa [S,p] using ni
  have eq (w : Fin m → ℝ) : (∑ x ∈ S, w x) + (∑ x ∈ T, w x) + (∑ x ∈ U, w x) =
      (∑ x, w x) + (∑ x ∈ X, w x) + w e := by
    have r := (Equiv.sum_comp p (fun j => ∑ x ∈ R j, w x)).trans (ro w)
    rw [Fin.sum_univ_three] at r
    exact r
  have gap (V) (hV : V ∈ ({T,U} : Finset (Finset (Fin m)))) :
      (∑ x ∈ S, v x) < (∑ x ∈ V, v x) →
      ∃ y, y ∉ S ∧ (∑ x ∈ V, v x) - (∑ x ∈ S, v x) ≤ v y := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hV
    rcases hV with rfl|rfl
    · exact rg (p 0) (p 1)
    · exact rg (p 0) (p 2)
  obtain ⟨be,se,te,ue,wit⟩ := RepairChoice.worst he eb ep tot (eq v) gap
    (le_of_not_gt fun hl => n (high _ hl)) (fun y hy => le_of_not_gt fun hl => n (strict _ y hy hl))
  subst b
  have same : ¬ (g ∈ S ↔ g ∉ X) := by
    obtain ⟨y,ys,ye⟩ := wit
    exact fun a => n (tie _ _ ys a (by linarith only [ye,se,tot]))
  have hhg (V) (hV : (∑ x ∈ X, v x) + v e = ∑ x ∈ V, v x) :=
    high V (by linarith only [tot,ep,hV])
  rw [tot] at strict tie
  obtain ⟨B,C,r,hg'⟩ := RepairChoice.reorder hh eq hg same
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ef1_repair_tie_exchange hv he hh hx eq (rc _) (rc _) (rc _) (rd _) (rd _) (rd _)
      se te ue hg' G hhg strict tie wit
  · have eq' (w : Fin m → ℝ) : (∑ x ∈ S, w x) + (∑ x ∈ U, w x) + (∑ x ∈ T, w x) =
        (∑ x, w x) + (∑ x ∈ X, w x) + w e := by linarith only [eq w]
    exact ef1_repair_tie_exchange hv he hh hx eq' (rc _) (rc _) (rc _) (rd _) (rd _) (rd _)
      se ue te hg' G hhg strict tie wit
