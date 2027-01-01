import AFTD.Prelude
import AFTD.Kb.Tcs.Zmod2ToZmod3Sign
import AFTD.Kb.Tcs.WengerExtensionSize

/-!
# zmod2_to_zmod3_sign_zero

Topic: circuits   Node: 1ace164d19e7

Provenance: helper lemma. arXiv:2612.45030, Section 3.1

The sign of $0 \in \mathbb{Z}/2\mathbb{Z}$ under $\operatorname{zmod2\_to\_zmod3\_sign}$ is $1 \in \mathbb{Z}/3\mathbb{Z}$.
-/

/-- The sign of 0 in ZMod 3 is 1. -/
theorem zmod2_to_zmod3_sign_zero : zmod2_to_zmod3_sign 0 = 1 := by first | exact wenger_extension_size | (apply wenger_extension_size <;> assumption) | (apply wenger_extension_size <;> simp_all) | simpa using wenger_extension_size | (simp only [zmod2_to_zmod3_sign] at *; first | exact wenger_extension_size | (apply wenger_extension_size <;> assumption) | (apply wenger_extension_size <;> simp_all) | simpa using wenger_extension_size)
