import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling

/-!
# fixed_core_dwell_observation_inversion

Topic: graphs   Node: 991110167edc

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

Suppose two mass schedules on the same nonempty finite space, with a common size-profile assignment, have identical size-filtered dwell-kernel transforms after multiplying by respective constant natural weights, the first positive. Then a single permutation of the finite space matches both the size profiles and the full hidden schedules.
-/

open Finset SimpleGraph

noncomputable def terminalDwellCount {q m : ℕ} {I : Type*} [Fintype I]
    (D : I → Fin q → ℕ) (U : I → dwellSchedule q m) (d : Fin q → ℕ) (u : dwellSchedule q m) : ℕ := by
  classical
  exact (univ.filter fun p => D p = d ∧ U p = u).card

theorem terminalDwellCount_transform {q m : ℕ} {I : Type*} [Fintype I]
    (D : I → Fin q → ℕ) (U : I → dwellSchedule q m) (d : Fin q → ℕ) (e : dwellSchedule q m) (c : ℕ) :
    ∑ u, dwellKernel e u * (c*terminalDwellCount D U d u) =
      ∑ p, if D p=d then c*dwellKernel e (U p) else 0 := by
  classical
  unfold terminalDwellCount
  simp_rw [Finset.card_filter]
  calc _ = ∑ u, ∑ p : I, if D p=d ∧ U p=u then c * dwellKernel e u else 0 := by
              apply sum_congr rfl
              intro u _
              rw [←mul_assoc,mul_sum]
              apply sum_congr rfl
              intro p _; split_ifs <;> simp [mul_comm]
       _ = _ := by
              rw [sum_comm]
              apply sum_congr rfl
              intro p _
              by_cases hd : D p=d <;> simp [hd,eq_comm]

theorem terminalDwellCount_total {q m : ℕ} {I : Type*} [Fintype I]
    (D : I → Fin q → ℕ) (U : I → dwellSchedule q m) (d : Fin q → ℕ) :
    ∑ u, terminalDwellCount D U d u = (univ.filter fun p => D p=d).card := by
  classical
  unfold terminalDwellCount
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases h : D p=d <;> simp [h,eq_comm]

open Finset SimpleGraph in
theorem fixed_core_dwell_observation_inversion {q m : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (D : I → Fin q → ℕ) (U V : I → dwellSchedule q m) {c b : ℕ} (hc : 0 < c)
    (he : ∀ d e, (∑ p, if D p=d then c*dwellKernel e (U p) else 0) =
      ∑ p, if D p=d then b*dwellKernel e (V p) else 0) :
    ∃ E : Equiv.Perm I, ∀ p, D (E p) = D p ∧ V (E p) = U p := by
  classical
  have hw (d : Fin q → ℕ) : (fun u => c * terminalDwellCount D U d u) =
      fun u => b * terminalDwellCount D V d u := by
    apply fixed_core_dwell_kernel_invertible
    intro e
    rw [terminalDwellCount_transform,terminalDwellCount_transform,he]
  let p₀ : I := Classical.choice inferInstance
  let d₀ := D p₀
  have hd : 0 < (univ.filter fun p => D p=d₀).card := card_pos.mpr ⟨p₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hs := congrArg (fun z : dwellSchedule q m → ℕ => ∑ u, z u) (hw d₀)
  change (∑ u, c * terminalDwellCount D U d₀ u) = ∑ u, b * terminalDwellCount D V d₀ u at hs
  rw [←mul_sum,←mul_sum,terminalDwellCount_total,terminalDwellCount_total] at hs
  have hcb := Nat.eq_of_mul_eq_mul_right hd hs
  subst b
  let f := fun i => (D i,U i)
  let g := fun i => (D i,V i)
  obtain ⟨E,hE⟩ := terminal_flag_histogram_relabel f g (by
    rintro ⟨d,u⟩
    have h := Nat.eq_of_mul_eq_mul_left hc (congrFun (hw d) u)
    simpa only [f,g,Prod.mk.injEq,terminalDwellCount] using h)
  exact ⟨E,fun i => ⟨congrArg Prod.fst (hE i),congrArg Prod.snd (hE i)⟩⟩
