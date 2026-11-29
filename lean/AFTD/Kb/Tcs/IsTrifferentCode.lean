import AFTD.Prelude
import AFTD.Kb.Tcs.TrifferentIsBad

/-!
# IsTrifferentCode

Topic: information   Node: e427c55c18a0

Provenance: formalization of a published result. Source: arXiv:2611.33212, Section 1

For an implicit natural number $n$, a finite set of ternary words $C : \mathrm{Finset}\,(\mathrm{Fin}\,n \to \mathrm{Fin}\,3)$ satisfies `IsTrifferentCode` if for all $x, y, z \in C$, if $x \ne y$, $y \ne z$, and $x \ne z$, then $\neg\,\mathrm{trifferent\_is\_bad}\,x\,y\,z$.
-/

/-- A ternary code is trifferent if every three distinct codewords have a rainbow coordinate. -/
def IsTrifferentCode {n : ℕ} (C : Finset (Fin n → Fin 3)) : Prop := ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → ¬ trifferent_is_bad x y z
