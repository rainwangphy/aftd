import AFTD.Prelude

/-!
# IsTernaryListFourCode

Topic: information   Node: 64abcd5c4ec0

Provenance: formalization of a published result. Source: Girardi, Della Fiore, Lami & Dalai, arXiv:2612.20309

A ternary code $C$ of length $n$ is a list-4 code if for every sequence of 2-element subsets $B_i \subset \mathrm{Fin}\,3$ for $i \in \mathrm{Fin}\,n$, the number of codewords in $C$ lying in the box $B_1 \times \dots \times B_n$ is at most 4.
-/

/-- A ternary code is list-4 if every binary box contains at most four codewords. -/
def IsTernaryListFourCode {n : ℕ} (C : Finset (Fin n → Fin 3)) : Prop := ∀ (B : Fin n → Finset (Fin 3)), (∀ i, (B i).card = 2) →
  (C.filter (fun x => ∀ i, x i ∈ B i)).card ≤ 4
