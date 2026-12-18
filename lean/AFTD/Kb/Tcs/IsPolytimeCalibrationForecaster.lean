import AFTD.Prelude
import AFTD.Kb.Tcs.ReluEncodeRat

/-!
# is_polytime_calibration_forecaster

Topic: online_algorithms   Node: b8011582f481

Provenance: helper lemma. OP-3720. Computational model for the efficiency question in arXiv:2612.20611 Sections 2 and 6. Rational reports, a finite random tape and the encoding conventions are choices made here.

One fixed finite multistack machine, with finite alphabets on every stack and binary input and output, computes the rational report F T r ys in the closed unit interval within q(T) steps for a fixed natural-coefficient polynomial q. The input consists of T ones, a zero, the p(T) private bits r and a list ys of fewer than T past outcomes, newest first. The output uses the self-delimiting binary rational encoding relu_encode_rat. Every such input is covered.
-/

def is_polytime_calibration_forecaster (p : Polynomial ℕ)
    (F : ℕ → List Bool → List Bool → ℚ) : Prop := ∃ (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    (q : Polynomial ℕ), (∀ i, Finite (tm.Γ i)) ∧
    ∀ (T : ℕ) (r ys : List Bool), r.length = p.eval T → ys.length < T →
      F T r ys ∈ Set.Icc (0 : ℚ) 1 ∧
      Nonempty (Turing.TM2OutputsInTime tm
        ((List.replicate T true ++ false :: (r ++ ys)).map ein.symm)
        (some ((relu_encode_rat (F T r ys)).map eout.symm)) (q.eval T))
