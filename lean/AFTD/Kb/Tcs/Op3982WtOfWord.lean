import AFTD.Prelude

/-!
# op_3982_wtOfWord

Topic: combinatorics   Node: 6425abd34cf4

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Integer weight of a word w over Bool: 29^(number of true letters) * 47^(number of false letters), i.e. 76^|w| times the product measure ∏ p(w_i) for the witness law p(true)=29/76, p(false)=47/76.
-/

/-- Numerator weight of a Bool word, 76^n times its product-measure probability. -/
def op_3982_wtOfWord {n : ℕ} (w : Fin n → Bool) : ℤ := (29 : ℤ) ^ (Finset.univ.filter (fun i => w i = true)).card *
    47 ^ (Finset.univ.filter (fun i => w i = false)).card
