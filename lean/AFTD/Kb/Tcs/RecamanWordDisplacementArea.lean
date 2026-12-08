import AFTD.Prelude

/-!
# recaman_word_displacement_area

Topic: combinatorics   Node: 82e9f8f04fc1

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; finite sign walks and exact witness windows.

For a sign word, return its net height change and the sum of all departure heights starting from zero.
-/

def recaman_word_displacement_area : List Bool → ℤ × ℤ
  | [] => (0,0)
  | b::w =>
    let d : ℤ := if b then 1 else -1
    (d+(recaman_word_displacement_area w).1,
     (recaman_word_displacement_area w).2+(w.length:ℤ)*d)
