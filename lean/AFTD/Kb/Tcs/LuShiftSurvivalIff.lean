import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftNextDropIff

/-!
# lu_shift_survival_iff

Topic: graphs   Node: 9c30656bf57d

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

For n ≥ 3, nonzero K, and any state (B,P) of degree n−1 over a field with 2 nonzero, and any j ≤ n−2, all shifts from zero through j have first degree n−1 exactly when B divides no f−Pg with f and g nonzero, deg f+deg g+4 ≤ n and deg g < j.
-/

open Polynomial LUShift LUCurve in
theorem lu_shift_survival_iff {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    {n j : ℕ} {K : F} {B P : F[X]} (hn : 3 ≤ n) (hk : K ≠ 0)
    (h : State n K B P) (hb : B.natDegree=n-1) (hj : j ≤ n-2) :
    (∀ i ≤ j, ((shift n K)^[i] (B,P)).1.natDegree=n-1) ↔
      ¬ ∃ f g : F[X], f ≠ 0 ∧ g ≠ 0 ∧ B ∣ f-P*g ∧ f.natDegree+g.natDegree+4 ≤ n ∧ g.natDegree<j := by
  constructor
  · rintro run ⟨f,g,hf,hg,rel,df,dg⟩
    apply (lu_shift_next_drop_iff h2 hn hk h (show g.natDegree ≤ n-2 by omega)
        (fun i hi => run i (by omega))).mpr ⟨f,g,hf,hg,rel,df,rfl⟩
    exact run _ (by omega)
  · intro free i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => exact hb
      | succ i =>
        by_contra bad
        obtain ⟨f,g,hf,hg,rel,df,dg⟩ := (lu_shift_next_drop_iff h2 hn hk h
          (show i ≤ n-2 by omega) (fun k hk' => ih k (by omega) (by omega))).mp bad
        exact free ⟨f,g,hf,hg,rel,by omega,by omega⟩
