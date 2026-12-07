import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CommandCostBound
import AFTD.Kb.Tcs.Ks2CoordinateAtomsCorrect
import AFTD.Kb.Tcs.Ks2CountScan
import AFTD.Kb.Tcs.Ks2CounterOutputTm2
import AFTD.Kb.Tcs.Ks2DistinctPhaseTwist
import AFTD.Kb.Tcs.Ks2DyadicPhaseRealTransfer
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode
import AFTD.Kb.Tcs.C

/-!
# ks2_phase_wire_correct

Topic: np_completeness   Node: c8a9c6e43cd4

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

Given the structured sequence of header bits, row separators and ternary coordinates of a real scaled-rational frame, the dyadic phase command expander outputs precisely the native binary code of the index-tagged frame, including every rational sign, numerator and denominator.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_encoded_row (p : ℚ × List (ℚ × ℚ)) : List Bool :=
  rat_self_delimiting_code p.1 ++ nat_self_delimiting_code p.2.length ++
    p.2.flatMap (fun z => rat_self_delimiting_code z.1 ++ rat_self_delimiting_code z.2)

abbrev ks2_ternary_token := Bool ⊕ Option (Option Bool)

def ks2_token_commands : ks2_ternary_token → List ks2_count_command
  | .inl b => [some (.inl b)]
  | .inr none => [none]
  | .inr (some z) => (ks2_coordinate_atoms z).map some

theorem ks2_expand_raw_bits (n : ℕ) (x : List Bool) (y : List ks2_count_command) :
    ks2_expand_commands n ((x.map Sum.inl).flatMap ks2_token_commands ++ y) =
    x ++ ks2_expand_commands n y := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [ks2_token_commands, ks2_expand_commands] using congrArg (b::·) ih

theorem ks2_expand_phase_atoms (n : ℕ) (x : List ks2_phase_atom) (y : List ks2_count_command) :
    ks2_expand_commands n (x.map some ++ y) = ks2_phase_atoms_value n x ++ ks2_expand_commands n y := by
  induction x with
  | nil => rfl
  | cons a x ih => rcases a with a | a <;> simp [ks2_expand_commands, ks2_phase_atoms_value, ← ih, List.append_assoc] at * <;> exact ih

theorem ks2_expand_coordinates (n : ℕ) (xs : List (Option Bool)) (y : List ks2_count_command) :
    ks2_expand_commands n ((xs.map (fun z => Sum.inr (some z))).flatMap ks2_token_commands ++ y) =
    xs.flatMap (fun z => rat_self_delimiting_code (ks2_ternary_value z * ks2_rotation_cos (ks2_dyadic_label n)) ++
      rat_self_delimiting_code (ks2_ternary_value z * ks2_rotation_sin (ks2_dyadic_label n))) ++
      ks2_expand_commands n y := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.append_assoc,ks2_token_commands]
    rw [ks2_expand_phase_atoms,ks2_coordinate_atoms_correct,ih,List.append_assoc]

def ks2_ternary_entry (p : ℚ × List (Option Bool)) : ℚ × List (ℚ × ℚ) :=
  (p.1, p.2.map fun b => (ks2_ternary_value b,0))

def ks2_ternary_row_tokens (p : ℚ × List (Option Bool)) : List ks2_ternary_token :=
  (rat_self_delimiting_code p.1 ++ nat_self_delimiting_code p.2.length).map Sum.inl ++
    p.2.map (fun z => Sum.inr (some z)) ++ [.inr none]

theorem ks2_phase_row_tokens_correct (n : ℕ) (p : ℚ × List (Option Bool)) (y : List ks2_count_command) :
    ks2_expand_commands n ((ks2_ternary_row_tokens p).flatMap ks2_token_commands ++ y) =
      ks2_encoded_row (ks2_twist (ks2_dyadic_label n) (ks2_ternary_entry p)) ++ ks2_expand_commands (n+1) y := by
  simp only [ks2_ternary_row_tokens,List.flatMap_append,List.append_assoc,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,ks2_token_commands,List.singleton_append]
  rw [ks2_expand_raw_bits,ks2_expand_coordinates]
  simp [ks2_encoded_row,ks2_twist,ks2_ternary_entry,ks2_rotation_cos,ks2_rotation_sin,ks2_expand_commands,
    List.flatMap_map,Function.comp_def,List.append_assoc]

theorem ks2_phase_rows_correct (n : ℕ) (ps : List (ℚ × List (Option Bool))) :
    ks2_expand_commands n ((ps.flatMap ks2_ternary_row_tokens).flatMap ks2_token_commands) =
      (ps.mapIdx (fun j p => ks2_twist (ks2_dyadic_label (n+j)) (ks2_ternary_entry p))).flatMap ks2_encoded_row := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.flatMap_append,List.mapIdx_cons,Nat.add_zero]
    rw [ks2_phase_row_tokens_correct,ih]
    congr 1
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def ks2_command_bits : ks2_count_command → List Bool
  | none => [false,false,false]
  | some (.inl b) => [false,true,b]
  | some (.inr b) => [true,false,b]

def ks2_tag_stream (xs : List ks2_ternary_token) : List Bool :=
  ks2_counter_output (xs.flatMap (fun t => (ks2_token_commands t).flatMap ks2_command_bits))

theorem ks2_commands_roundtrip (cmds : List ks2_count_command) :
    ks2_read_commands (cmds.flatMap ks2_command_bits) = cmds := by
  induction cmds with
  | nil => rfl
  | cons c cs ih =>
    rcases c with _ | (b | b) <;> simp [ks2_command_bits, ks2_read_commands, ih]

theorem ks2_tag_stream_expands (xs : List ks2_ternary_token) :
    ks2_tag_stream xs = ks2_expand_commands 0 (xs.flatMap ks2_token_commands) := by
  unfold ks2_tag_stream ks2_counter_output
  rw [← List.flatMap_assoc, ks2_commands_roundtrip]

def ks2_ternary_tokens (a : ℚ) (d : ℕ) (v : List (ℚ × List (Option Bool))) : List ks2_ternary_token :=
  (nat_self_delimiting_code d ++ rat_self_delimiting_code a ++ nat_self_delimiting_code v.length).map Sum.inl ++
    v.flatMap (fun p => (rat_self_delimiting_code p.1 ++ nat_self_delimiting_code p.2.length).map Sum.inl ++
      p.2.map (fun b => Sum.inr (some b)) ++ [Sum.inr none])

theorem ks2_phase_wire_correct (a : ℚ) (d : ℕ) (ps : List (ℚ × List (Option Bool))) :
    ks2_tag_stream (ks2_ternary_tokens a d ps) =
      ks2_instance_code a d (ks2_dyadic_phase_list (ps.map ks2_ternary_entry)) := by
  rw [ks2_tag_stream_expands]
  change ks2_expand_commands 0 (((_ : List Bool).map Sum.inl ++ ps.flatMap ks2_ternary_row_tokens).flatMap ks2_token_commands) = _
  rw [List.flatMap_append, ks2_expand_raw_bits, ks2_phase_rows_correct]
  have hm : ps.mapIdx (fun j p => ks2_twist (ks2_dyadic_label (0+j)) (ks2_ternary_entry p)) =
      ks2_dyadic_phase_list (ps.map ks2_ternary_entry) := by
    apply List.ext_getElem <;> simp [ks2_dyadic_phase_list]
  rw [hm]
  simp [ks2_instance_code,ks2_encoded_row,ks2_dyadic_phase_list,List.append_assoc]
  congr 1
  funext p
  simp [ks2_encoded_row,List.append_assoc]
