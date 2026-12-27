import AFTD.Prelude

/-!
# op_3013_dyadic_width_arithmetic

Topic: automata   Node: b68dcfc2546c

Provenance: helper lemma. Counting lemma for OP-3013. Uniform bound on the costs of the dyadic levels.

For natural d ≤ n and a positive u with n+2 ≤ u squared, a common bound C for all the displayed level costs, 1 ≤ m ≤ u, keeps the base cost plus one copy of C per binary digit of n+2 within 32 u cubed times the cube of the number of binary digits of n+2.
-/

theorem op_3013_dyadic_width_arithmetic (n d u : ℕ)
    (hd : d ≤ n) (hu : 1 ≤ u) (hn : n+2 ≤ u^2) :
    ∃ C : ℕ, n+1 + (d+1 + (d/u+2)*n + (Nat.log 2 (n+2)+1)*C) ≤
        32*u^3*(Nat.log 2 (n+2)+1)^3 ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ u →
        (d/m+2)*(m*u) + (d/(m*u)+1)*(2*m)*
          (n+2*n*(Nat.log 2 n+1)*(Nat.log 2 n+1)*2) ≤ C := by
  let L := Nat.log 2 (n+2) + 1
  have hlog : Nat.log 2 n + 1 ≤ L :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega : n ≤ n+2))
  have hp : 0 < L := by omega
  have hL2 : 1 ≤ L^2 := by
    simpa only [pow_zero] using Nat.pow_le_pow_right hp (by omega : 0 ≤ (2 : ℕ))
  have hL3 : 1 ≤ L^3 := by
    simpa only [pow_zero] using Nat.pow_le_pow_right hp (by omega : 0 ≤ (3 : ℕ))
  have hu2 : u ≤ u^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hu (by omega : 1 ≤ (2 : ℕ))
  have h2 : n ≤ u^2 := by omega
  have h32 : u^3 ≤ u^3 * L^2 := by simpa using Nat.mul_le_mul_left (u^3) hL2
  have h33 : u^3 ≤ u^3 * L^3 := by simpa using Nat.mul_le_mul_left (u^3) hL3
  have hq : d/u ≤ u := by
    apply Nat.div_le_of_le_mul
    rw [← pow_two]
    omega
  refine ⟨23*(u^3*L^2), ?_, ?_⟩
  · have hn3 : n+1 ≤ u^3*L^3 :=
      (show n+1 ≤ u^2 by omega).trans ((Nat.pow_le_pow_right hu (by omega : 2 ≤ 3)).trans h33)
    have hwait : (d/u+2)*n ≤ 3*(u^3*L^3) := calc
      _ ≤ 3*u*u^2 := Nat.mul_le_mul (by omega) h2
      _ = 3*u^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 h33
    calc
      _ ≤ u^3*L^3 + (u^3*L^3 + 3*(u^3*L^3) + L*(23*(u^3*L^2))) :=
        Nat.add_le_add hn3 (Nat.add_le_add
          (Nat.add_le_add ((Nat.succ_le_succ hd).trans hn3) hwait) le_rfl)
      _ = 28*(u^3*L^3) := by ring
      _ ≤ 32*(u^3*L^3) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold L; ring
  · intro m _ hmu
    have hshort : (d/m+2)*(m*u) ≤ 3*(u^3*L^2) := by
      have hh : (d/m+2)*m ≤ 3*u^2 := by
        rw [Nat.add_mul]
        have := Nat.div_mul_le_self d m
        omega
      calc
        _ = ((d/m+2)*m)*u := by ring
        _ ≤ 3*u^2*u := Nat.mul_le_mul_right u hh
        _ = 3*u^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left 3 h32
    have hmult : (d/(m*u)+1)*(2*m) ≤ 4*u := by
      have hh : d/(m*u)*m ≤ u := by
        rw [Nat.mul_comm m u, ← Nat.div_div_eq_div_mul]
        exact (Nat.div_mul_le_self (d/u) m).trans hq
      rw [show (d/(m*u)+1)*(2*m) = 2*(d/(m*u)*m + m) by ring]
      omega
    have hcost : n+2*n*(Nat.log 2 n+1)*(Nat.log 2 n+1)*2 ≤ 5*(u^2*L^2) := by
      have hm : u^2 ≤ u^2*L^2 := by simpa using Nat.mul_le_mul_left (u^2) hL2
      calc
        _ ≤ u^2*L^2 + 2*u^2*L*L*2 :=
          Nat.add_le_add (h2.trans hm) (Nat.mul_le_mul_right 2
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) hlog) hlog))
        _ = _ := by ring
    calc
      _ ≤ 3*(u^3*L^2) + 4*u*(5*(u^2*L^2)) :=
        Nat.add_le_add hshort (Nat.mul_le_mul hmult hcost)
      _ = _ := by ring
