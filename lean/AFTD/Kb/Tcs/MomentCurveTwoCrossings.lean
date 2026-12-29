import AFTD.Prelude
import AFTD.Kb.Tcs.MomentCurveTranslateTree

/-!
# moment_curve_two_crossings

Topic: graphs   Node: 71a47463b190

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Two parallel final crossings for the shift-two construction. See state/campaigns/wenger_cycle_length_conjecture/prime.md.

In dimension n at least two below the characteristic of a finite field of order q, the translates of the negative moment curve admit a forest with q components, containing every translate with initial center coordinate zero and having the tight count |B|(q−1)+q=q^n. Its components are exactly the fibres of a map to the field. Two more translates meet these components in parameter order and in that order shifted by one.
-/

open Finset Function

theorem finite_difference_crossing_forest {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (hn : 0 < n) (c : F → Fin n → F)
    (hc : ∀ i : Fin n, ∃ a b : F, a ≠ 0 ∧ ∀ x : F,
      (fwdDiff (1 : F))^[i.val] (fun t => c t i) x = a*x+b) :
    ∃ (B : Finset (Fin n → F)) (u v : Fin n → F) (π : (Fin n → F) → F),
      B.card * (Fintype.card F - 1) + Fintype.card F = Fintype.card F ^ n ∧
      (2 ≤ n → ∀ b : Fin n → F, b ⟨0, hn⟩ = 0 → b ∈ B) ∧
      (∀ b ∈ B, ∀ s t : F, π (b - c s) = π (b - c t)) ∧
      (∀ P : (Fin n → F) → Prop, (∀ b ∈ B, ∀ s t : F, P (b - c s) → P (b - c t)) →
        ∀ x y, π x = π y → P x → P y) ∧
      (∀ s : F, π (u - c s) = s) ∧ (∀ s : F, π (v - c s) = s+1) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b,ha,h0⟩ := hc 0
    change ∀ x, c x 0 = a*x+b at h0
    by_cases hn0 : n = 0
    · subst n
      let π := fun y : Fin 1 → F => (-y 0 - b)/a
      refine ⟨∅,0,fun _ => -a,π,by simp,by omega,by simp,?_,?_,?_⟩
      · intro P _ x y h
        have e : x = y := by
          funext i
          have h' : -x 0 - b = -y 0 - b := (div_left_inj' ha).mp h
          rw [show i = 0 by omega]
          exact neg_injective (sub_left_inj.mp h')
        rw [e]
        exact id
      · intro s
        simp [π,h0]
        field_simp
      · intro s
        simp [π,h0]
        field_simp
        ring
    let d : F → Fin n → F := fun x i => c (x+1) i.succ - c x i.succ
    have hd (i : Fin n) : ∃ u v : F, u ≠ 0 ∧ ∀ x : F,
        (fwdDiff (1 : F))^[i.val] (fun t => d t i) x = u*x+v := by
      obtain ⟨u,v,hu,h⟩ := hc i.succ
      refine ⟨u,v,hu,fun x => ?_⟩
      specialize h x
      rw [Fin.val_succ, iterate_succ_apply] at h
      exact h
    obtain ⟨B,u,v,π,hB,_,hpi,hconn,hu,hv⟩ := ih (by omega) d hd
    let L (r : F) (z : Fin n → F) : Fin (n+1) → F :=
      Fin.cons (α := fun _ => F) r z
    have inj (r : F) : Injective (L r) := by
      intro x y h
      funext i
      simpa [L] using congrFun h i.succ
    let A := univ.image (L 0)
    let D := B.image (fun z => L (-a) (-z))
    have hdis : Disjoint A D := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨z,_,rfl⟩ := mem_image.mp hw
      obtain ⟨z',_,e⟩ := mem_image.mp hw'
      exact ha (by simpa [L] using congrFun e 0)
    have lift (z : Fin n → F) (s : F) :
        L (-a) (-z) - c s = L 0 (-(z - d s)) - c (s+1) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [L,h0]; ring
      | succ i => simp [L,d]; ring

    let idx (x : Fin (n+1) → F) : Fin n → F :=
      fun i => -(x i.succ + c ((-x 0-b)/a) i.succ)
    have ix (z : Fin n → F) (s : F) : idx (L 0 (-z) - c s) = z := by
      have et : (-(L 0 (-z) - c s) 0 - b)/a = s := by
        simp [L,h0]
        field_simp
      funext i
      unfold idx
      rw [et]
      simp [L]
    refine ⟨A ∪ D,L (-a) (-u),L (-a) (-v),π ∘ idx,?_,?_,?_,?_,?_,?_⟩
    · have hA : A.card = Fintype.card F ^ n := by
        unfold A
        rw [card_image_of_injective _ (inj 0),card_univ]
        simp
      have hD : D.card = B.card :=
        card_image_of_injective _ (fun _ _ h => neg_injective ((inj (-a)) h))
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [card_union_of_disjoint hdis,hA,hD,add_mul,add_assoc,hB,pow_succ]
      conv_rhs => rhs; rw [← Nat.sub_add_cancel hq]
      rw [mul_add,mul_one]

    · intro _ x hx
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨fun i => x i.succ,mem_univ _,?_⟩
      funext j
      cases j using Fin.cases with
      | zero => simpa [L] using hx.symm
      | succ i => simp [L]
    · intro x hx s t
      rcases mem_union.mp hx with h|h
      · obtain ⟨z,_,rfl⟩ := mem_image.mp h
        have e (r : F) : idx (L 0 z - c r) = -z := by simpa using ix (-z) r
        simp only [comp_apply,e]
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        simp only [comp_apply,lift,ix]
        exact hpi z hz s t
    · intro P hP
      have base (z : Fin n → F) (s t : F) : P (L 0 z - c s) → P (L 0 z - c t) :=
        hP _ (mem_union_left _ (mem_image_of_mem _ (mem_univ z))) s t
      let Q : (Fin n → F) → Prop := fun z => P (L 0 (-z) - c 0)
      have step : ∀ z ∈ B, ∀ s t, Q (z - d s) → Q (z - d t) := by
        intro z hz s t h
        have hh := hP _ (mem_union_right A (mem_image_of_mem (fun u => L (-a) (-u)) hz)) s t
        rw [lift,lift] at hh
        exact base _ (t+1) 0 (hh (base _ 0 (s+1) h))
      have rep (x : Fin (n+1) → F) : ∃ z s, x = L 0 (-z) - c s := by
        let s := (-x 0 - b) / a
        refine ⟨fun i => -(x i.succ + c s i.succ), s, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero => simp [L,h0,s]; field_simp; ring
        | succ i => simp [L]
      intro x y
      obtain ⟨u,s,rfl⟩ := rep x
      obtain ⟨v,t,rfl⟩ := rep y
      simp only [comp_apply,ix]
      exact fun eq hx => base _ 0 t (hconn Q step u v eq (base _ s 0 hx))


    · intro s
      simpa only [comp_apply,lift,ix] using hu s
    · intro s
      simpa only [comp_apply,lift,ix] using hv s

open Nat

theorem moment_curve_two_crossings {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (hn : 2 ≤ n) (hp : n < ringChar F) :
    let u := fun (s : F) (i : Fin n) => s^(i.val+1)
    ∃ (B : Finset (Fin n → F)) (c d : Fin n → F) (π : (Fin n → F) → F),
      B.card * (Fintype.card F - 1) + Fintype.card F = Fintype.card F ^ n ∧
      (∀ b : Fin n → F, b ⟨0, by omega⟩ = 0 → b ∈ B) ∧
      (∀ b ∈ B, ∀ s t : F, π (b - u s) = π (b - u t)) ∧
      (∀ P : (Fin n → F) → Prop, (∀ b ∈ B, ∀ s t : F, P (b - u s) → P (b - u t)) →
        ∀ x y, π x = π y → P x → P y) ∧
      (∀ s : F, π (c - u s) = s) ∧ (∀ s : F, π (d - u s) = s+1) := by
  have affine (m : ℕ) (hm : m < n) : ∃ a b : F, a ≠ 0 ∧ ∀ x : F,
      (fwdDiff (1 : F))^[m] (fun t => t^(m+1)) x = a*x+b := by
    induction m with
    | zero => exact ⟨1,0,one_ne_zero,fun x => by simp⟩
    | succ m ih =>
      obtain ⟨a,b,ha,h⟩ := ih (by omega)
      have hnz : ((m+2 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F (ringChar F)]
        intro he
        have := Nat.le_of_dvd (show 0 < m+2 by omega) he
        omega
      have e : (fwdDiff (1 : F) fun r => r^(m+2)) =
          ∑ i ∈ range (m+2), (m+2).choose i • (fun r : F => r ^ i) := by
        ext x
        simp [nsmul_eq_mul, fwdDiff, add_pow, sum_range_succ, mul_comm]
      have z : (∑ i ∈ range m, (m+2).choose i •
          (fwdDiff (1 : F))^[m] (fun r => r ^ i)) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hi), smul_zero]
      refine ⟨((m+2 : ℕ) : F)*a, ((m+2).choose m : F)*(m.factorial : F)+((m+2 : ℕ) : F)*b,
        mul_ne_zero hnz ha, fun x => ?_⟩
      rw [iterate_succ_apply, e, fwdDiff_iter_finsetSum]
      simp only [fwdDiff_iter_const_smul,sum_range_succ,z,zero_add]
      simp only [Pi.add_apply,
        Pi.smul_apply, fwdDiff_iter_eq_factorial, Pi.natCast_apply, h,
        Nat.choose_succ_self_right]
      simp only [nsmul_eq_mul]
      ring

  obtain ⟨B,u,v,π,hB,hbase,hpi,hconn,hu,hv⟩ :=
    finite_difference_crossing_forest n (by omega) (fun s i => s^(i.val+1)) fun i => affine i.val i.isLt
  exact ⟨B,u,v,π,hB,hbase hn,hpi,hconn,hu,hv⟩
