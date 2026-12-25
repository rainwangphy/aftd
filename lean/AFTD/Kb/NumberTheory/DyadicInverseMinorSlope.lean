import AFTD.Prelude
import AFTD.Kb.NumberTheory.DyadicFourthDifferenceOfCorner

/-!
# dyadic_inverse_minor_slope

Topic: elementary_number_theory   Node: e093d71389a6

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

For two triples a,b,c and u,v,w in the ring modulo 1024 assume a is four modulo eight, b is zero modulo eight, u−a+2c is 32 modulo 64, v−b is 4c modulo 64 and w−c is 128 modulo 256. If 64 divides ac−b² then the difference (uw−v²)−(ac−b²) is 512.
-/

lemma dyadic_inverse_minor_slope_512_mul_succ_self (z : ZMod 1024) : 512 * (z * (z + 1)) = 0 := by
  have hz : z = (z.val : ZMod 1024) := (ZMod.natCast_zmod_val z).symm
  have h : Even (z.val * (z.val + 1)) := Nat.even_mul_succ_self z.val
  rcases h with ⟨k, hk⟩
  rw [hz]
  have h1 : ((z.val : ZMod 1024) * (z.val + 1)) = ((z.val * (z.val + 1) : ℕ) : ZMod 1024) := by push_cast; rfl
  rw [h1, hk]
  push_cast
  have : (1024 : ZMod 1024) = 0 := rfl
  linear_combination k * this

lemma dyadic_inverse_minor_slope_dvd_of_four_mul_dvd (c : ZMod 1024) (m : ZMod 1024) (h : 4 * c = 64 * m) :
    (16 : ZMod 1024) ∣ c := by
  have hval : (4 * c).val = (64 * m).val := by rw [h]
  have h4 : (4 : ZMod 1024).val = 4 := by decide
  have h64 : (64 : ZMod 1024).val = 64 := by decide
  rw [ZMod.val_mul, h4] at hval
  rw [ZMod.val_mul, h64] at hval
  have hdvd : 16 ∣ c.val := by omega
  rcases hdvd with ⟨k, hk⟩
  use (k : ZMod 1024)
  have hc : c = (c.val : ZMod 1024) := (ZMod.natCast_zmod_val c).symm
  rw [hc, hk]
  push_cast
  ring

theorem dyadic_inverse_minor_slope (a b c u v w : ZMod 1024)
    (ha : (8:ZMod 1024) ∣ a-4) (hb : (8:ZMod 1024) ∣ b)
    (hu : (64:ZMod 1024) ∣ u-a+2*c-32)
    (hv : (64:ZMod 1024) ∣ v-b-4*c)
    (hw : (256:ZMod 1024) ∣ w-c-128) (h : (64:ZMod 1024) ∣ a*c-b^2) :
    (u*w-v^2)-(a*c-b^2)=512 := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  rcases hu with ⟨ku, hku⟩
  rcases hv with ⟨kv, hkv⟩
  rcases hw with ⟨kw, hkw⟩
  rcases h with ⟨kac, hkac⟩
  have hzero : (1024 : ZMod 1024) = 0 := rfl
  let y : ZMod 1024 := 1 - 2*ka + 4*ka^2 - 8*ka^3 + 16*ka^4 - 32*ka^5 + 64*ka^6 - 128*ka^7 + 256*ka^8 - 512*ka^9
  have hy : (4 + 8 * ka) * y = 4 := by
    dsimp [y]
    linear_combination -4 * ka ^ 10 * hzero
  have h4c : 4 * c = 64 * ((kb^2 + kac) * y) := by
    linear_combination
      c * hy - c * y * hka + y * hkac + y * (b + 8 * kb) * hkb + 8 * c * ka ^ 10 * hzero
  have hc16 : (16 : ZMod 1024) ∣ c := dyadic_inverse_minor_slope_dvd_of_four_mul_dvd c ((kb^2 + kac) * y) h4c
  rcases hc16 with ⟨kc, hkc⟩
  have ha' : a = 4 + 8 * ka := by linear_combination hka
  have hu' : u = a - 2 * c + 32 + 64 * ku := by linear_combination hku
  have hv' : v = b + 4 * c + 64 * kv := by linear_combination hkv
  have hw' : w = c + 128 + 256 * kw := by linear_combination hkw
  rw [hu', hv', hw', ha', hkb, hkc]
  have heven : 512 * (kc * (kc + 1)) = 0 := dyadic_inverse_minor_slope_512_mul_succ_self kc
  let quot : ZMod 1024 := 2*ka*kw + ka - kb*kc - kb*kv - 5*kc^2 + kc*ku - 8*kc*kv - 8*kc*kw - 4*kc + 16*ku*kw + 8*ku - 4*kv^2 + 9*kw + 4
  linear_combination quot * hzero + heven
