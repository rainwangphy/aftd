import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveFourDvd

/-!
# has_index_one_oa_three_five_odd

Topic: combinatorics   Node: 394159b8acd7

Provenance: formalization of a published result. Source: Theorem 1.1 in arXiv:2612.40199, odd part, from J. Combin. Theory Ser. A 117 (2010), 236–247, https://doi.org/10.1016/j.jcta.2009.06.002. The proof uses the orthogonal orthomorphisms from Discrete Math. 243 (2002), Theorem 1, https://doi.org/10.1016/S0012-365X(01)00211-4, reconstructed in Electron. J. Combin. 25(1) (2018), P1.43, Theorem 17 and equations (1), (20)–(22), https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i1p43/pdf/#page=16.

For every odd natural number n at least five there is an index-one orthogonal array of strength three, degree five and order n.
-/

set_option maxHeartbeats 1500000
namespace OAOdd

variable {k : ℕ}

-- Alternating labels around an odd cycle. The single repeated sign is at the wrap.
private def d (x : ZMod k) : ZMod 3 := -(k : ZMod 3) * (-1)^x.val
private def s (x : ZMod k) : ZMod 3 := x.val
private def triple (x : ZMod k) : ZMod 3 := d (x-1) + d x + d (x+1)

private lemma nz (h3 : ¬ 3 ∣ k) (x : ZMod k) : d x ≠ 0 := by
  have ne : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp h3
  exact mul_ne_zero (neg_ne_zero.mpr ne) (pow_ne_zero _ (by decide))

private lemma flip [NeZero k] (hk : 5 ≤ k) (x : ZMod k) (h : x.val+1 < k) :
    d (x+1) = -d x := by
  unfold d
  rw [ZMod.val_add, ZMod.val_one'' (show k ≠ 1 by omega), Nat.mod_eq_of_lt h, pow_succ]
  ring

private lemma triple_ne [NeZero k] (hk : 5 ≤ k) (h3 : ¬ 3 ∣ k) (x : ZMod k) :
    triple x ≠ 0 := by
  unfold triple
  by_cases h : x.val + 1 < k
  · rw [flip hk x h, add_assoc, add_neg_cancel, add_zero]
    exact nz h3 _
  have h1 : (1 : ZMod k).val = 1 := ZMod.val_one'' (by omega)
  have lt : (x-1).val+1 < k := by
    rw [ZMod.val_sub (show (1 : ZMod k).val ≤ x.val by omega), h1]
    have := x.val_lt
    omega
  have f := flip hk (x-1) lt
  rw [sub_add_cancel] at f
  rw [f, add_neg_cancel, zero_add]
  exact nz h3 _

private lemma step [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) (x : ZMod k) :
    s (x+1) - s x = 1 - d x - d (x+1) := by
  have h1 : (1 : ZMod k).val = 1 := ZMod.val_one'' (by omega)
  by_cases h : x.val + 1 < k
  · rw [flip hk x h]
    unfold s
    rw [ZMod.val_add, h1, Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
    ring
  have ex : x.val + 1 = k := by have := x.val_lt; omega
  have ev : Even x.val := Nat.even_iff.mpr (by omega)
  have ce : (x.val : ZMod 3) + 1 = (k : ZMod 3) := by
    rw [← Nat.cast_one, ← Nat.cast_add, ex]
  unfold s d
  rw [ZMod.val_add, h1, ex, Nat.mod_self, Nat.cast_zero, pow_zero, ev.neg_one_pow, ← ce]
  exact (show ∀ z : ZMod 3, 0 - z = 1 - (-(z+1))*1 - (-(z+1))*1 by decide +kernel) _

private def t (k : ℕ) (y : ZMod 3) : ZMod k :=
  if y = 0 then 0 else if y = 1 then 1 else -1

private lemma advance [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) (x : ZMod k) (y : ZMod 3) :
    s (x+t k y) - s x = y * (1 - d x - d (x+t k y)) := by
  rcases (show ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = -1 by decide +kernel) y with rfl|rfl|rfl
  · simp [t]
  · simpa [t] using step hk h2 x
  · have h := step hk h2 (x-1)
    rw [sub_add_cancel] at h
    rw [show t k (-1) = -1 by
      simp [t, show (-1 : ZMod 3) ≠ 1 by decide], ← sub_eq_add_neg]
    linear_combination -h

private lemma back [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) (x : ZMod k) (y : ZMod 3) :
    s (x+t k y) + y*d (x+t k y) - y = s x + y*(-d x) := by
  linear_combination advance hk h2 x y

private lemma across [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) (x : ZMod k) (y : ZMod 3) :
    s (x-t k y) + y*d (x-t k y) - (s (x+2*t k y) + y*d (x+2*t k y)) =
      y * (-triple x) := by
  have a := advance hk h2 (x-t k y) y
  have b := advance hk h2 x y
  have c := advance hk h2 (x+t k y) y
  rw [sub_add_cancel] at a
  rw [show x+t k y+t k y = x+2*t k y by ring] at c
  let u := d (x-t k y) + d x + d (x+t k y)
  have h : s (x-t k y) + y*d (x-t k y) - (s (x+2*t k y) + y*d (x+2*t k y)) =
      y * (-u) - 3*y*(1-u) := by
    unfold u
    linear_combination -a - b - c
  rw [h, show (3 : ZMod 3) = 0 by decide, zero_mul, zero_mul, sub_zero]
  rcases (show ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = -1 by decide +kernel) y with rfl|rfl|rfl
  · simp
  · simp [u, triple, t]
  · simp only [u, triple, show t k (-1) = -1 by
      simp [t, show (-1 : ZMod 3) ≠ 1 by decide], sub_neg_eq_add, ← sub_eq_add_neg]
    ring

private def block (r : ZMod k) (shift : ZMod 3 → ZMod k) (p q : ZMod k → ZMod 3)
    (z : ZMod k × ZMod 3) : ZMod k × ZMod 3 :=
  let x := z.1 + shift z.2
  (r*x, p x + z.2*q x)

private lemma block_inj {r : ZMod k} (hr : IsUnit r) (shift : ZMod 3 → ZMod k)
    (p q : ZMod k → ZMod 3) (hq : ∀ x, q x ≠ 0) :
    Function.Injective (block r shift p q) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  change (r*(x+shift y), p (x+shift y) + y*q (x+shift y)) =
    (r*(a+shift b), p (a+shift b) + b*q (a+shift b)) at eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  have same := hr.mul_right_inj.mp e
  rw [same] at f
  have yy := mul_right_cancel₀ (hq _) (add_left_cancel f)
  subst b
  exact Prod.ext (add_right_cancel same) rfl

private def theta : ZMod k × ZMod 3 → ZMod k × ZMod 3 :=
  block 2 (fun y => -t k y) s d
private def phi : ZMod k × ZMod 3 → ZMod k × ZMod 3 :=
  block (-1) (fun y => 2*t k y) s d

private lemma theta_sub [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) :
    (fun z : ZMod k × ZMod 3 => theta z - z) =
      block 1 (fun y => -(2*t k y)) s (fun x => -d x) := by
  funext z
  obtain ⟨x,y⟩ := z
  apply Prod.ext
  · change 2*(x + -t k y) - x = 1*(x + -(2*t k y))
    ring
  · have h := back hk h2 (x + -(2*t k y)) y
    rw [show x + -(2*t k y) + t k y = x + -t k y by ring] at h
    exact h

private lemma phi_sub [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) :
    (fun z : ZMod k × ZMod 3 => phi z - z) =
      block (-2) (t k) s (fun x => -d x) := by
  funext z
  obtain ⟨x,y⟩ := z
  apply Prod.ext
  · change (-1)*(x + 2*t k y) - x = (-2)*(x+t k y)
    ring
  · have h := back hk h2 (x+t k y) y
    rw [show x+t k y+t k y = x+2*t k y by ring] at h
    exact h

private lemma theta_phi [NeZero k] (hk : 5 ≤ k) (h2 : ¬ 2 ∣ k) :
    (fun z : ZMod k × ZMod 3 => theta z - phi z) =
      block 3 (fun _ => 0) (fun _ => 0) (fun x => -triple x) := by
  funext z
  obtain ⟨x,y⟩ := z
  apply Prod.ext
  · change 2*(x + -t k y) - (-1)*(x+2*t k y) = 3*(x+0)
    ring
  · change s (x + -t k y) + y*d (x + -t k y) - (s (x+2*t k y) + y*d (x+2*t k y)) =
      0 + y*(-triple (x+0))
    rw [zero_add, add_zero, ← sub_eq_add_neg]
    exact across hk h2 x y

theorem good (hk : 5 ≤ k) (hc : k.Coprime 6) : OAadditive.Good (3*k) := by
  let _ : NeZero k := ⟨by omega⟩
  have cp2 : Nat.Coprime 2 k := hc.symm.of_dvd_left (by decide)
  have cp3 : Nat.Coprime 3 k := hc.symm.of_dvd_left (by decide)
  have h2 : ¬ 2 ∣ k := Nat.prime_two.coprime_iff_not_dvd.mp cp2
  have h3 : ¬ 3 ∣ k := Nat.prime_three.coprime_iff_not_dvd.mp cp3
  have u2 : IsUnit (2 : ZMod k) := by simpa using (ZMod.isUnit_iff_coprime 2 k).mpr cp2
  have u3 : IsUnit (3 : ZMod k) := by simpa using (ZMod.isUnit_iff_coprime 3 k).mpr cp3
  have hd : ∀ x : ZMod k, d x ≠ 0 := nz h3
  have hn : ∀ x : ZMod k, -d x ≠ 0 := fun x => neg_ne_zero.mpr (hd x)
  have ht : Function.Injective (theta (k := k)) := block_inj u2 _ _ _ hd
  have hp : Function.Injective (phi (k := k)) := block_inj isUnit_neg_one _ _ _ hd
  have hts : Function.Injective (fun z : ZMod k × ZMod 3 => theta z - z) := by
    rw [theta_sub hk h2]
    exact block_inj isUnit_one _ _ _ hn
  have hps : Function.Injective (fun z : ZMod k × ZMod 3 => phi z - z) := by
    rw [phi_sub hk h2]
    exact block_inj u2.neg _ _ _ hn
  have htp : Function.Injective (fun z : ZMod k × ZMod 3 => theta z - phi z) := by
    rw [theta_phi hk h2]
    exact block_inj u3 _ _ _ (fun x => neg_ne_zero.mpr (triple_ne hk h3 x))
  refine ⟨ZMod k × ZMod 3, inferInstance, inferInstance, fun z => theta z - phi z, theta,
    by simp [Fintype.card_prod, Nat.mul_comm], ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ e => htp e
  · exact fun _ _ e => ht e
  · exact fun _ _ e => hts e
  · intro i j e
    rw [sub_sub_cancel, sub_sub_cancel] at e
    exact hp e
  · intro i j e
    have eq (z : ZMod k × ZMod 3) : theta z - z - (theta z - phi z) = phi z - z := by abel
    rw [eq, eq] at e
    exact hps e

end OAOdd

theorem oa_three_five_triple_coprime {k : ℕ} (hk : 5 ≤ k) (hc : k.Coprime 6) :
    has_index_one_oa 3 5 (3*k) :=
  OAadditive.array (by omega) (OAOdd.good hk hc)
namespace OAweave

theorem split_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    ∃ a m : ℕ, n = 3^a * m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ m.Coprime 6 := by
  obtain ⟨a,k,hk,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 3 (by decide)
  have h₂ : ¬ 2 ∣ k := fun e =>
    (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h.symm ▸ dvd_mul_of_dvd_right e (3^a)))
  refine ⟨a,k,h,h₂,hk,?_⟩
  rw [show 6 = 2*3 by rfl, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr hk).symm⟩

end OAweave

theorem has_index_one_oa_three_five_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    has_index_one_oa 3 5 n := by
  obtain ⟨a,k,h,h₂,hk,co⟩ := OAweave.split_odd hn ho
  by_cases one : a = 1
  · rw [one,pow_one] at h
    rw [h]
    exact oa_three_five_triple_coprime (by omega) co
  apply OAadditive.array (by omega)
  rw [h]
  by_cases z : a = 0
  · simpa [z] using OAadditive.rest k h₂ hk
  exact OAadditive.mul (OAadditive.primePower 3 a Nat.prime_three
    (le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) (by omega))))
    (OAadditive.rest k h₂ hk)
