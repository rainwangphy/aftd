import AFTD.Prelude
import AFTD.Kb.Tcs.Zmod2ToZmod3Sign

/-!
# zmod2_to_zmod3_sign_mul

Topic: circuits   Node: 6d6609625850

Provenance: helper lemma. arXiv:2612.45030, Section 3.1, proof of Lemma 2

For any $a, b \in \mathbb{Z}/2\mathbb{Z}$, the product $\operatorname{zmod2\_to\_zmod3\_sign}(a) * \operatorname{zmod2\_to\_zmod3\_sign}(b)$ in $\mathbb{Z}/3\mathbb{Z}$ equals $\operatorname{zmod2\_to\_zmod3\_sign}(a + b)$.
-/

/-- The sign map converts addition in ZMod 2 into multiplication in ZMod 3. -/
theorem zmod2_to_zmod3_sign_mul (a b : ZMod 2) : zmod2_to_zmod3_sign a * zmod2_to_zmod3_sign b = zmod2_to_zmod3_sign (a + b) := by
  fin_cases a <;> fin_cases b <;> rfl
