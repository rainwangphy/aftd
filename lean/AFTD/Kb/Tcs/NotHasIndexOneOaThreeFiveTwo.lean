import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.HasIndexOneOaShorten
import AFTD.Kb.Tcs.HasIndexOneOaTwoFourIff
import AFTD.Kb.Tcs.LatinSquareIs

/-!
# not_has_index_one_oa_three_five_two

Topic: combinatorics   Node: e60e48e60a0e

Provenance: helper lemma. Lower endpoint of OP-4505 using shortening and the two Latin squares characterization.

There is no index-one OA(3,5,2).
-/

theorem not_has_index_one_oa_three_five_two : ¬ has_index_one_oa 3 5 2 := by
  intro h
  obtain ⟨L,M,hL,hM,ho⟩ := (has_index_one_oa_two_four_iff (v := 2) (by decide)).mp
    (has_index_one_oa_shorten (t := 2) (k := 4) h)
  have eq (A : Fin 2 → Fin 2 → Fin 2) (hA : latin_square_is A) : A 0 0 = A 1 1 := by
    have h1 := (hA.1 0).ne (show (0 : Fin 2) ≠ 1 by decide)
    have h2 := (hA.2 1).ne (show (0 : Fin 2) ≠ 1 by decide)
    change A 0 1 ≠ A 1 1 at h2
    omega
  have e : ((0,0) : Fin 2 × Fin 2) = (1,1) := ho (Prod.ext (eq L hL) (eq M hM))
  exact absurd e (by decide)
