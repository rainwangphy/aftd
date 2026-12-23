import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFloorForcing
import AFTD.Kb.GameTheoryEconomics.CondorcetFloorClockTable

/-!
# condorcet_ideal_fold_clock_obstruction

Topic: social_choice   Node: 92bd69d42d15

Provenance: helper lemma. OP-4157, IN-2587. Obstruction to the particular fold certificate for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The mixture in 74479 and the cumulative arithmetic in 74506 are described in state/campaigns/condorcet_four_tools/floor_laws.md.

There is no convex, pointwise sequentially closed family of monotone functions on the open unit interval, valued in [0,1], with the regular source and the given seeded gate closure, for which each member has a four-copy gate with truncated loss at every threshold at most 4998/10000.
-/

set_option maxHeartbeats 3200000

theorem condorcet_ideal_fold_clock_obstruction
    (Q : Set (ℝ → ℝ))
    (valid : ∀ f ∈ Q, MonotoneOn f (Set.Ioo 0 1) ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ∈ Set.Icc (0:ℝ) 1)
    (closed : ∀ f : ℕ → ℝ → ℝ, (∀ n, f n ∈ Q) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ l : ℝ, Filter.Tendsto (fun n => f n t) Filter.atTop (nhds l)) →
      ∃ L ∈ Q, ∀ t ∈ Set.Ioo (0:ℝ) 1, Filter.Tendsto (fun n => f n t) Filter.atTop (nhds (L t)))
    (act : ∀ H ∈ Q, ∀ F ∈ Q, ∀ a b e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ e → a+b+e=1 →
      ∃ Y ∈ Q,
        let V := fun x => a*F x + b*(1-(1-F x)^4)
        (∀ x ∈ Set.Ioo (0:ℝ) 1, Y x ≤ e*H x+x*V x) ∧
        (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, x ≤ y →
          e*(H y-H x)+x*(V y-V x) ≤ Y y-Y x ∧ Y y-Y x ≤ e*(H y-H x)+y*(V y-V x)))
    (H : ℝ → ℝ) (hq : H ∈ Q) (zero : H (1/4) = 0)
    (reg : ∀ t ∈ Set.Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3=1)
    (mix : Convex ℝ Q)
    (test : ∀ F ∈ Q, ∃ Y ∈ Q,
      let V := fun t => 1-(1-F t)^4
      (∀ x ∈ Set.Ioo (0:ℝ) 1, Y x ≤ x*V x ∧ x*V x-Y x ≤ 4998/10000) ∧
      (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, x ≤ y →
        x*(V y-V x) ≤ Y y-Y x ∧ Y y-Y x ≤ y*(V y-V x))) :
    False := by
  classical
  obtain ⟨q,w,t,hq',sum,t0,tb,table⟩ := condorcet_floor_clock_table
  have tm (i) (hi : i ≤ 127) : t i ∈ Set.Ioo (0:ℝ) 1 := ⟨(tb i hi).1,(tb i hi).2.1⟩
  have one (j : ℕ) : ∃ L : ℝ → ℝ, j < 28 → L ∈ Q ∧ L (1/4) = 0 ∧
      ∀ i ≤ 127, L (t i) ≤ 1 ∧
        (if t i*(1+q j)*(1+(q j)^2) ≤ 1 then L (t i)=0 else
          1-q j ≤ L (t i) ∧ 4*t i*(1-L (t i))^3 ≤ 1 ∧
          (L (t i)=1-q j ∨ 4*t i*(1-L (t i))^3=1)) := by
    by_cases hj : j < 28
    · obtain ⟨qp,qu,_⟩ := hq' j hj
      have pos : 0 < (1+q j)*(1+(q j)^2) := by positivity
      let a := 1/((1+q j)*(1+(q j)^2))
      have q2 : (q j)^2 < q j := by nlinarith
      have q3 : (q j)^3 < (q j)^2 := by nlinarith [mul_lt_mul_of_pos_right q2 qp]
      have ap : 1/4 < a := (lt_div_iff₀ pos).mpr (by linarith)
      have au : a < 1 := (div_lt_iff₀ pos).mpr (by linarith [sq_nonneg (q j),pow_pos qp 3])
      have eq : a*(1+q j)*(1+(q j)^2)=1 := by rw [mul_assoc]; exact div_mul_cancel₀ _ pos.ne'
      obtain ⟨L,hl,z,prop⟩ := condorcet_clock_floor_forcing Q valid closed act H hq zero reg
        (q j) a qp qu ap au eq
      have small (x) (hx : x ∈ Set.Ioo (0:ℝ) 1) (xa : x ≤ a) : L x = 0 :=
        le_antisymm (((valid _ hl).1 hx ⟨by linarith,au⟩ xa).trans_eq z) ((valid _ hl).2 x hx).1
      refine ⟨L,fun _ => ⟨hl,small _ ⟨by norm_num,by norm_num⟩ ap.le,?_⟩⟩
      intro i hi
      refine ⟨((valid _ hl).2 _ (tm i hi)).2,?_⟩
      have e : t i*(1+q j)*(1+(q j)^2) ≤ 1 ↔ t i ≤ a := by
        unfold a
        rw [mul_assoc (t i),le_div_iff₀ pos]
      split
      next l => exact small _ (tm i hi) (e.mp l)
      next l => exact prop _ ⟨lt_of_not_ge (mt e.mpr l),(tm i hi).2⟩
    exact ⟨H,fun h => (hj h).elim⟩
  choose L hL using one
  let J := ∑ j ∈ Finset.range 28, w j • L j
  have jQ : J ∈ Q := mix.sum_mem
    (fun i hi => (hq' i (Finset.mem_range.mp hi)).2.2) sum
    (fun i hi => (hL i (Finset.mem_range.mp hi)).1)
  have je (x) : J x = ∑ j ∈ Finset.range 28, w j * L j x := by
    simp [J,Finset.sum_apply]
  have z0 : J (1/4) = 0 := by
    rw [je]
    exact Finset.sum_eq_zero (fun i hi => by rw [(hL i (Finset.mem_range.mp hi)).2.1,mul_zero])
  let W (f : Q) := test f.val f.property
  let op (f : Q) : Q := ⟨(W f).choose,(W f).choose_spec.1⟩
  let Y (d : ℕ) := op^[d] (⟨J,jQ⟩ : Q)
  let F (d : ℕ) (i : ℕ) := (Y d).val (t i)
  have bd (d i) (hi : i ≤ 127) : F d i ∈ Set.Icc (0:ℝ) 1 :=
    (valid _ (Y d).property).2 _ (tm i hi)
  have suc (d) : (Y (d+1)).val = (W (Y d)).choose := by
    unfold Y
    rw [Function.iterate_succ_apply']
  have control (d i) (hi : i ≤ 127) : F (d+1) i ≤ t i*(1-(1-F d i)^4) ∧
      t i*(1-(1-F d i)^4)-F (d+1) i ≤ 4998/10000 := by
    unfold F
    rw [suc]
    exact (W (Y d)).choose_spec.2.1 (t i) (tm i hi)
  have silent (d : ℕ) : F d 0 = 0 := by
    induction d with
    | zero => change J (t 0) = 0; rw [t0,z0]
    | succ d ih =>
      have v := (control d 0 (by decide)).1
      rw [ih] at v
      exact le_antisymm (by simpa using v) (bd _ _ (by decide)).1
  apply (not_lt.mpr (control 5 127 le_rfl).2)
  refine table (fun j i => L j (t i)) F (fun j hj => (hL j hj).2.2) (fun i _ => je _)
    (fun d _ => ⟨silent d,bd d⟩) ?_
  intro d _ i hi
  have m := (W (Y d)).choose_spec.2.2 _ (tm i hi.le) _ (tm (i+1) hi) ((tb i hi.le).2.2 hi)
  dsimp only at m ⊢
  unfold F
  rw [suc]
  simpa only [sub_sub_sub_cancel_left] using m
