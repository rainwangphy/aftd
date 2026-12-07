import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CommandCostBound
import AFTD.Kb.Tcs.Ks2DyadicPhaseRealTransfer
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.Ks2SignedFractionCode
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode

/-!
# ks2_coordinate_atoms_correct

Topic: np_completeness   Node: aef44dab3aaf

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

The exact reduced numerator and denominator bitwords of the i-th dyadic phase applied to any of the values minus one, zero or one are expansions of fixed literal and repeat templates, using a unary counter i. This yields both rational components of a Gaussian-rational coordinate.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
abbrev ks2_phase_atom := Bool ⊕ Bool

def ks2_phase_literal (x : List Bool) : List ks2_phase_atom := x.map Sum.inl

def ks2_denominator_atoms : List ks2_phase_atom :=
  ks2_phase_literal ([true,true] ++ ks2_bit_run 3 false) ++ [Sum.inr false,Sum.inr false] ++
    ks2_phase_literal [true,true,false]

def ks2_numerator_cos_atoms : List ks2_phase_atom :=
  ks2_phase_literal (ks2_bit_run 4 true) ++ [Sum.inr true,Sum.inr true] ++ ks2_phase_literal [false]

def ks2_numerator_sin_atoms : List ks2_phase_atom :=
  ks2_phase_literal (ks2_bit_run 3 false) ++ [Sum.inr false] ++ ks2_phase_literal [true,true,false]

def ks2_coordinate_atoms : Option Bool → List ks2_phase_atom
  | none => ks2_phase_literal (rat_self_delimiting_code 0 ++ rat_self_delimiting_code 0)
  | some s => ks2_phase_literal [s] ++ ks2_numerator_cos_atoms ++ ks2_denominator_atoms ++
    ks2_phase_literal [s] ++ ks2_numerator_sin_atoms ++ ks2_denominator_atoms

theorem ks2_dyadic_fraction_reduced (i : ℕ) :
    Nat.Coprime (2^(2*i+4)-1) (2^(2*i+4)+1) ∧
    Nat.Coprime (2^(i+3)) (2^(2*i+4)+1) := by
  let n := 2^(2*i+3)
  have hn : 0 < n := by dsimp [n]; positivity
  have hh : 2^(2*i+4) = 2*n := by dsimp [n]; rw [show 2*i+4 = (2*i+3)+1 by omega, pow_succ']
  rw [hh]
  have odd1 : Odd (2*n-1) := ⟨n-1,by omega⟩
  have odd2 : Odd (2*n+1) := ⟨n,rfl⟩
  constructor
  · rw [show 2*n+1 = 2 + (2*n-1) by omega, Nat.coprime_add_self_right]
    exact odd1.coprime_two_right
  · exact odd2.coprime_two_left.pow_left _

theorem ks2_bit_run_add (m n : ℕ) (b : Bool) :
    ks2_bit_run (m+n) b = ks2_bit_run m b ++ ks2_bit_run n b := by
  unfold ks2_bit_run
  rw [List.replicate_add,List.flatten_append]

theorem ks2_bits_power (j : ℕ) : (2^j).bits = List.replicate j false ++ [true] := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]; rfl

theorem ks2_bits_power_pred (j : ℕ) : (2^j-1).bits = List.replicate j true := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 2^(j+1)-1 = 2*(2^j-1)+1 := by
      rw [pow_succ']; have : 0 < 2^j := by positivity
      omega
    rw [h,Nat.bit1_bits,ih,List.replicate_succ]

theorem ks2_bits_power_succ (j : ℕ) :
    (2^(j+1)+1).bits = true :: (List.replicate j false ++ [true]) := by
  rw [pow_succ',Nat.bit1_bits,ks2_bits_power]

def ks2_phase_atoms_value (n : ℕ) (xs : List ks2_phase_atom) : List Bool :=
  xs.flatMap fun a => Sum.elim (fun b => [b]) (ks2_bit_run n) a

theorem ks2_phase_atoms_append (n : ℕ) (x y : List ks2_phase_atom) :
    ks2_phase_atoms_value n (x++y) = ks2_phase_atoms_value n x ++ ks2_phase_atoms_value n y :=
  List.flatMap_append

theorem ks2_phase_literal_value (n : ℕ) (x : List Bool) : ks2_phase_atoms_value n (ks2_phase_literal x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simpa [ks2_phase_literal,ks2_phase_atoms_value] using congrArg (a::·) ih

theorem ks2_phase_atom_codes (n : ℕ) :
    ks2_phase_atoms_value n ks2_numerator_cos_atoms = nat_self_delimiting_code (2^(2*n+4)-1) ∧
    ks2_phase_atoms_value n ks2_numerator_sin_atoms = nat_self_delimiting_code (2^(n+3)) ∧
    ks2_phase_atoms_value n ks2_denominator_atoms = nat_self_delimiting_code (2^(2*n+4)+1) := by
  have HC : 2*n+4 = 4+n+n := by omega
  have HS : n+3 = 3+n := by omega
  have HD : 2*n+4 = (3+n+n)+1 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [ks2_numerator_cos_atoms, ks2_phase_atoms_append, ks2_phase_atoms_append, ks2_phase_literal_value,
      ks2_phase_literal_value, nat_self_delimiting_code, ks2_bits_power_pred,List.flatMap_replicate]
    change _ = ks2_bit_run (2*n+4) true ++ [false]
    rw [HC,ks2_bit_run_add,ks2_bit_run_add]
    simp [ks2_phase_atoms_value, List.append_assoc]
  · rw [ks2_numerator_sin_atoms,ks2_phase_atoms_append,ks2_phase_atoms_append,ks2_phase_literal_value,
      ks2_phase_literal_value,nat_self_delimiting_code,ks2_bits_power,List.flatMap_append,List.flatMap_replicate]
    change _ = (ks2_bit_run (n+3) false ++ [true,true]) ++ [false]
    rw [HS,ks2_bit_run_add]
    simp [ks2_phase_atoms_value, List.append_assoc]
  · rw [ks2_denominator_atoms, ks2_phase_atoms_append,ks2_phase_atoms_append,ks2_phase_literal_value,
      ks2_phase_literal_value,nat_self_delimiting_code,HD,ks2_bits_power_succ]
    simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_replicate,List.flatMap_nil,List.append_nil]
    change _ = ([true,true] ++ (ks2_bit_run (3+n+n) false ++ [true,true])) ++ [false]
    rw [ks2_bit_run_add,ks2_bit_run_add]
    simp [ks2_phase_atoms_value, List.append_assoc]

theorem ks2_rotation_dyadic_fractions (i : ℕ) :
    ks2_rotation_cos (ks2_dyadic_label i) = (((2^(2*i+4)-1 : ℕ):ℚ) / ((2^(2*i+4)+1 : ℕ):ℚ)) ∧
    ks2_rotation_sin (ks2_dyadic_label i) = (((2^(i+3) : ℕ):ℚ) / ((2^(2*i+4)+1 : ℕ):ℚ)) := by
  have h1 : (2:ℕ)^(2*i+4) = (2^(i+2))^2 := by rw [← pow_mul]; congr 1; omega
  have h2 : (2:ℕ)^(i+3) = 2*2^(i+2) := by rw [show i+3=(i+2)+1 by omega, pow_succ']
  have hpos : 1 ≤ (2:ℕ)^(2*i+4) := Nat.succ_le_of_lt (by positivity)
  rw [Nat.cast_sub hpos]
  simp only [ks2_rotation_cos,ks2_rotation_sin,ks2_dyadic_label,h1,h2,
    Nat.cast_pow, Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,true_and]

def ks2_ternary_value : Option Bool → ℚ
  | none => 0
  | some false => 1
  | some true => -1

theorem ks2_coordinate_atoms_correct (n : ℕ) (z : Option Bool) :
    ks2_phase_atoms_value n (ks2_coordinate_atoms z) =
      rat_self_delimiting_code (ks2_ternary_value z * ks2_rotation_cos (ks2_dyadic_label n)) ++
      rat_self_delimiting_code (ks2_ternary_value z * ks2_rotation_sin (ks2_dyadic_label n)) := by
  cases z with
  | none => simp [ks2_coordinate_atoms,ks2_ternary_value,ks2_phase_literal_value]
  | some s =>
    have hv : ks2_ternary_value (some s) = if s then -1 else 1 := by cases s <;> rfl
    obtain ⟨h1,h2,h3⟩ := ks2_phase_atom_codes n
    obtain ⟨hc,hs⟩ := ks2_dyadic_fraction_reduced n
    have hp : 0 < 2^(2*n+4)-1 := by
      have hh : (1:ℕ) < 2^(2*n+4) := one_lt_pow₀ (by norm_num) (by omega)
      omega
    simp only [ks2_coordinate_atoms,ks2_phase_atoms_append,ks2_phase_literal_value,h1,h2,h3,hv,
      (ks2_rotation_dyadic_fractions n).1,(ks2_rotation_dyadic_fractions n).2,
      ks2_signed_fraction_code _ _ hp (by positivity) hc,
      ks2_signed_fraction_code _ _ (by positivity) (by positivity) hs, List.append_assoc]
