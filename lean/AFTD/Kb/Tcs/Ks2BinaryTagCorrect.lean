import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CommandCostBound
import AFTD.Kb.Tcs.Ks2CoordinateAtomsCorrect
import AFTD.Kb.Tcs.Ks2DyadicPhaseRealTransfer
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect
import AFTD.Kb.Tcs.Ks2SignedFractionCode
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode

/-!
# ks2_binary_tag_correct

Topic: np_completeness   Node: 6615890f8838

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

Read native binary scaled-rational frames in one finite-state pass emitting three-bit unary-counter commands. When every raw coordinate is zero or plus or minus one and each scale is the reciprocal of a positive even integer, the output is exactly the native binary code of the phase-tagged frame with the same scale parameter and dimension.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
abbrev ks2_wire_state := Bool × Fin 31

def ks2_scale_prefix : List Bool := [false,true,true,false,true,false]

def ks2_wire_step (s : ks2_wire_state) (b : Bool) : ks2_wire_state × List ks2_ternary_token :=
  match s.2.val with
  | 0 => ((s.1,if b then 1 else 2),[.inl b])
  | 3 => ((s.1,if b then 4 else 5),[.inl b])
  | 5 => ((s.1,if b then 6 else 7),[.inl b])
  | 7 => ((s.1,if b then 8 else 9),[.inl b])
  | 15 => ((s.1,if b then 16 else 17),[.inl b])
  | 17 => ((s.1,if b then 18 else 9),[.inl b])
  | 1 => ((s.1,0),[.inl b])
  | 4 => ((s.1,3),[.inl b])
  | 6 => ((s.1,5),[.inl b])
  | 8 => ((s.1,7),[.inl b])
  | 16 => ((s.1,15),[.inl b])
  | 18 => ((s.1,17),[.inl b])
  | 2 => ((s.1,3),[.inl b])
  | 9 => if b then ((s.1,29),[.inr (some (some true))]) else ((s.1,10),[])
  | 10 => if b then ((s.1,11),[]) else ((s.1,26),[.inr (some none)])
  | 11 => ((s.1,12),[])
  | 12 => ((s.1,13),[])
  | 13 => ((s.1,14),[])
  | 14 => if b then ((s.1,24),[.inr (some (some false))]) else
      ((true,15),(if s.1 then [.inr none] else []) ++ ks2_scale_prefix.map Sum.inl)
  | 19 => ((s.1,9),[])
  | 20 => ((s.1,19),[])
  | 21 => ((s.1,20),[])
  | 22 => ((s.1,21),[])
  | 23 => ((s.1,22),[])
  | 24 => ((s.1,23),[])
  | 25 => ((s.1,24),[])
  | 26 => ((s.1,25),[])
  | 27 => ((s.1,26),[])
  | 28 => ((s.1,27),[])
  | 29 => ((s.1,28),[])
  | _ => ((s.1,9),[])

def ks2_wire_decode : ks2_wire_state → List Bool → List ks2_ternary_token
  | _, [] => []
  | s, b::xs => (ks2_wire_step s b).2 ++ ks2_wire_decode (ks2_wire_step s b).1 xs

def ks2_binary_tag (w : List Bool) : List Bool := ks2_tag_stream (ks2_wire_decode (false,0) w)

def ks2_ternary_row_body (p : ℚ × List (Option Bool)) : List ks2_ternary_token :=
  (rat_self_delimiting_code p.1 ++ nat_self_delimiting_code p.2.length).map Sum.inl ++
  p.2.map (fun z => Sum.inr (some z))

def ks2_separated_rows : Bool → List (ℚ × List (Option Bool)) → List ks2_ternary_token
  | _, [] => []
  | seen, p::ps => (if seen then [.inr none] else []) ++ ks2_ternary_row_body p ++ ks2_separated_rows true ps

theorem ks2_wire_coord (z : Option Bool) (xs : List Bool) :
    ks2_wire_decode (true,9) ((rat_self_delimiting_code (ks2_ternary_value z) ++ rat_self_delimiting_code 0) ++ xs) =
      Sum.inr (some z) :: ks2_wire_decode (true,9) xs := by
  rcases z with _ | b
  · rfl
  · cases b <;> rfl

theorem ks2_wire_coords (z : List (Option Bool)) (xs : List Bool) :
    ks2_wire_decode (true,9) (z.flatMap (fun b => rat_self_delimiting_code (ks2_ternary_value b) ++
      rat_self_delimiting_code 0) ++ xs) =
      z.map (fun b => Sum.inr (some b)) ++ ks2_wire_decode (true,9) xs := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.map_cons,List.cons_append]
    rw [← List.append_assoc (rat_self_delimiting_code (ks2_ternary_value a))
      (rat_self_delimiting_code 0),ks2_wire_coord,ih]

theorem ks2_reciprocal_even_scale_bits (k : ℕ) :
    rat_self_delimiting_code (1 / ((2*(k+1):ℕ):ℚ)) =
      ks2_scale_prefix ++ nat_self_delimiting_code (k+1) := by
  have h := ks2_signed_fraction_code 1 (2*(k+1)) (by decide) (by positivity) (by simp) false
  simp only [Bool.false_eq_true, if_false, one_mul, Nat.cast_one] at h
  rw [h]
  simp [nat_self_delimiting_code, Nat.bit0_bits, ks2_scale_prefix]

theorem ks2_wire_field (f u g : Fin 31) (seen : Bool)
    (h1 : ks2_wire_step (seen,f) true = ((seen,u),[.inl true]))
    (h0 : ks2_wire_step (seen,f) false = ((seen,g),[.inl false]))
    (hd : ∀ b, ks2_wire_step (seen,u) b = ((seen,f),[.inl b])) (m : ℕ) (xs : List Bool) :
    ks2_wire_decode (seen,f) (nat_self_delimiting_code m ++ xs) =
      (nat_self_delimiting_code m).map Sum.inl ++ ks2_wire_decode (seen,g) xs := by
  unfold nat_self_delimiting_code
  induction m.bits with
  | nil => simp [ks2_wire_decode,h0]
  | cons b bs ih =>
    simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ks2_wire_decode,
      h1,hd,List.singleton_append] using congrArg (Sum.inl true :: Sum.inl b :: ·) ih

theorem ks2_wire_scale_prefix (seen : Bool) (xs : List Bool) :
    ks2_wire_decode (seen,9) (ks2_scale_prefix ++ xs) =
      ((if seen then [Sum.inr none] else []) ++ ks2_scale_prefix.map Sum.inl) ++
        ks2_wire_decode (true,15) xs := by
  cases seen <;> rfl

theorem ks2_wire_row_header (seen : Bool) (k m : ℕ) (xs : List Bool) :
    ks2_wire_decode (seen,9) ((rat_self_delimiting_code (1 / ((2*(k+1):ℕ):ℚ)) ++
      nat_self_delimiting_code m) ++ xs) =
      (if seen then [.inr none] else []) ++
        (rat_self_delimiting_code (1 / ((2*(k+1):ℕ):ℚ)) ++ nat_self_delimiting_code m).map Sum.inl ++
      ks2_wire_decode (true,9) xs := by
  rw [ks2_reciprocal_even_scale_bits]
  simp only [List.append_assoc,List.map_append]
  rw [ks2_wire_scale_prefix]
  rw [ks2_wire_field 15 16 17 true rfl rfl (by intro b; rfl),
      ks2_wire_field 17 18 9 true rfl rfl (by intro b; rfl)]
  simp only [List.append_assoc]

theorem ks2_decode_rows (seen : Bool) (ps : List (ℚ × List (Option Bool)))
    (hc : ∀ p ∈ ps, ∃ k : ℕ, p.1 = 1 / ((2*(k+1):ℕ):ℚ)) :
    ks2_wire_decode (seen,9) ((ps.map ks2_ternary_entry).flatMap ks2_encoded_row) =
      ks2_separated_rows seen ps := by
  induction ps generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,hk⟩ := hc p List.mem_cons_self
    have hrow : ks2_encoded_row (ks2_ternary_entry p) =
        (rat_self_delimiting_code p.1 ++ nat_self_delimiting_code p.2.length) ++
        p.2.flatMap (fun z => rat_self_delimiting_code (ks2_ternary_value z) ++ rat_self_delimiting_code 0) := by
      simp [ks2_encoded_row,ks2_ternary_entry,List.flatMap_map,Function.comp_def]
    rw [List.map_cons,List.flatMap_cons,hrow,List.append_assoc,hk,ks2_wire_row_header,ks2_wire_coords,
      ih true (fun q hq => hc q (List.mem_cons_of_mem _ hq))]
    simp [ks2_separated_rows,ks2_ternary_row_body,hk,List.append_assoc]

theorem ks2_separated_rows_append (ps : List (ℚ × List (Option Bool))) :
    ks2_separated_rows true ps ++ [Sum.inr none] = Sum.inr none :: ps.flatMap ks2_ternary_row_tokens := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp [ks2_separated_rows,ks2_ternary_row_body,ks2_ternary_row_tokens,List.append_assoc,ih]

theorem ks2_separated_rows_last (p : ℚ × List (Option Bool)) (ps : List (ℚ × List (Option Bool))) :
    ks2_separated_rows false (p::ps) ++ [Sum.inr none] = (p::ps).flatMap ks2_ternary_row_tokens := by
  simp [ks2_separated_rows,ks2_ternary_row_body,ks2_ternary_row_tokens,List.append_assoc,ks2_separated_rows_append]

theorem ks2_expand_last_increment (n : ℕ) (cmds : List ks2_count_command) :
    ks2_expand_commands n (cmds ++ [none]) = ks2_expand_commands n cmds := by
  induction cmds generalizing n with
  | nil => rfl
  | cons a cs ih => rcases a with _ | (b | b) <;> simp [ks2_expand_commands,ih]

theorem ks2_tag_last_separator (tokens : List ks2_ternary_token) :
    ks2_tag_stream (tokens ++ [.inr none]) = ks2_tag_stream tokens := by
  simp [ks2_tag_stream_expands,List.flatMap_append,ks2_token_commands,ks2_expand_last_increment]

theorem ks2_wire_header (d m : ℕ) (a : ℚ) (xs : List Bool) :
    ks2_wire_decode (false,0) ((nat_self_delimiting_code d ++ rat_self_delimiting_code a ++
      nat_self_delimiting_code m) ++ xs) =
    (nat_self_delimiting_code d ++ rat_self_delimiting_code a ++ nat_self_delimiting_code m).map Sum.inl ++
      ks2_wire_decode (false,9) xs := by
  unfold rat_self_delimiting_code
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.map_append,List.map_cons,List.map_nil]
  rw [ks2_wire_field 0 1 2 false rfl rfl (by intro b; rfl)]
  change _ ++ (.inl _ :: ks2_wire_decode (false,3) _) = _
  rw [ks2_wire_field 3 4 5 false rfl rfl (by intro b; rfl),
      ks2_wire_field 5 6 7 false rfl rfl (by intro b; rfl),
      ks2_wire_field 7 8 9 false rfl rfl (by intro b; rfl)]

theorem ks2_binary_tag_correct (a : ℚ) (d : ℕ) (ps : List (ℚ × List (Option Bool)))
    (hc : ∀ p ∈ ps, ∃ k : ℕ, p.1 = 1 / ((2*(k+1):ℕ):ℚ)) :
    ks2_binary_tag (ks2_instance_code a d (ps.map ks2_ternary_entry)) =
      ks2_instance_code a d (ks2_dyadic_phase_list (ps.map ks2_ternary_entry)) := by
  rw [← ks2_phase_wire_correct]
  unfold ks2_binary_tag
  let h := nat_self_delimiting_code d ++ rat_self_delimiting_code a ++ nat_self_delimiting_code ps.length
  have hh : ks2_instance_code a d (ps.map ks2_ternary_entry) = h ++ (ps.map ks2_ternary_entry).flatMap ks2_encoded_row := by
    simp [h,ks2_instance_code,ks2_encoded_row]
    congr 1
    funext p
    simp [ks2_encoded_row,List.append_assoc]
  rw [hh,ks2_wire_header,ks2_decode_rows _ _ hc]
  change ks2_tag_stream (h.map Sum.inl ++ ks2_separated_rows false ps) =
    ks2_tag_stream (h.map Sum.inl ++ ps.flatMap ks2_ternary_row_tokens)
  cases ps with
  | nil => rfl
  | cons p ps => rw [← ks2_separated_rows_last, ← List.append_assoc, ks2_tag_last_separator]
