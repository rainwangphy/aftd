import AFTD.Prelude
import AFTD.Kb.Tcs.Zmod2ToZmod3Sign
import AFTD.Kb.Tcs.Zmod2ToZmod3SignZero

/-!
# zmod2_to_zmod3_sign_one

Topic: circuits   Node: 63c888f75f72

Provenance: helper lemma. arXiv:2612.45030, Section 3.1

The sign of $1 \in \mathbb{Z}/2\mathbb{Z}$ under $\operatorname{zmod2\_to\_zmod3\_sign}$ is $-1 \in \mathbb{Z}/3\mathbb{Z}$.
-/

/-- The sign of 1 in ZMod 3 is -1. -/
theorem zmod2_to_zmod3_sign_one : zmod2_to_zmod3_sign 1 = -1 := by first | exact zmod2_to_zmod3_sign_zero | (apply zmod2_to_zmod3_sign_zero <;> assumption) | (apply zmod2_to_zmod3_sign_zero <;> simp_all) | simpa using zmod2_to_zmod3_sign_zero | (simp only [zmod2_to_zmod3_sign] at *; first | exact zmod2_to_zmod3_sign_zero | (apply zmod2_to_zmod3_sign_zero <;> assumption) | (apply zmod2_to_zmod3_sign_zero <;> simp_all) | simpa using zmod2_to_zmod3_sign_zero)
