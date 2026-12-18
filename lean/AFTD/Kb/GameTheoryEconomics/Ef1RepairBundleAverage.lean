import AFTD.Prelude

/-!
# ef1_repair_bundle_average

Topic: fair_division   Node: fa543857cd48

Provenance: helper lemma. OP-3600, arXiv:2612.18859 Section 3. Three candidate repairs, experiment 66417.

Let X be the first bundle and h a good whose removal from it certifies the second agent’s EF1 constraint for values f. Suppose three candidate bundles S, T, U contain each good once, every member of X once more and e once more, and each contains at least one of h and e. Then the second agent can delete one good to avoid envy for at least one of the three candidates.
-/

theorem ef1_repair_bundle_average {m : ℕ} {X S T U : Finset (Fin m)} {h e : Fin m}
    (hh : h ∈ X) (f : Fin m → ℝ)
    (hx : 2 * (∑ x ∈ X, f x) ≤ (∑ x, f x) + f h)
    (eq : ∀ w : Fin m → ℝ, (∑ x ∈ S, w x) + (∑ x ∈ T, w x) + (∑ x ∈ U, w x) =
      (∑ x, w x) + (∑ x ∈ X, w x) + w e)
    (hs : e ∈ S ∨ h ∈ S) (ht : e ∈ T ∨ h ∈ T) (hu : e ∈ U ∨ h ∈ U) :
    ∃ V ∈ ({S,T,U} : Finset (Finset (Fin m))), ∃ g ∈ V,
      2 * (∑ x ∈ V, f x) ≤ (∑ x, f x) + f g := by
  classical
  have h1 := eq (fun x => if x = h then 1 else 0)
  have h2 := eq (fun x => if x = e then 1 else 0)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,hh,if_true] at h1 h2
  have cover : (h ∈ S ∧ e ∈ T ∧ e ∈ U) ∨ (e ∈ S ∧ h ∈ T ∧ e ∈ U) ∨
      (e ∈ S ∧ e ∈ T ∧ h ∈ U) := by
    grind
  by_contra! hno
  have s := hno S (by simp)
  have t := hno T (by simp)
  have u := hno U (by simp)
  rcases cover with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩
  · linarith only [s _ p,t _ q,u _ r,hx,eq f]
  · linarith only [s _ p,t _ q,u _ r,hx,eq f]
  · linarith only [s _ p,t _ q,u _ r,hx,eq f]
