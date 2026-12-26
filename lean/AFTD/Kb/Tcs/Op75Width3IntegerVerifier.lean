import AFTD.Prelude
import AFTD.Kb.Tcs.Op75Width3DecodeSpec
import AFTD.Kb.Tcs.Op75Width3IntegerEvaluation
import AFTD.Kb.Tcs.Op75ParseNatSpec
import AFTD.Kb.Tcs.PairEncode
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.Op75ParseNat
import AFTD.Kb.Tcs.Op75ParseNatComplete
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.Op75ParseNatSound

/-!
# op75_width3_integer_verifier

Topic: np_completeness   Node: b1baf4e21aa3

Provenance: helper lemma. OP-75, arXiv:2610.06092, Corollary 5.12 and Remark 5.15. Explicit binary certificate verification for the width-three NP membership direction.

Check that a word consists of a canonical network and two canonical natural numbers separated from the network by one delimiter. Require a positive denominator, a fraction in the unit interval and a zero scaled integer output.
-/

namespace Op75Check

def unwrap : List (Bool ⊕ Unit) → List Bool
  | [] => []
  | .inl b :: xs => b :: unwrap xs
  | .inr _ :: xs => unwrap xs

def words : List (Bool ⊕ Unit) → List Bool × List Bool
  | [] => ([],[])
  | .inr _ :: xs => ([],unwrap xs)
  | .inl b :: xs =>
    let wc := words xs
    (b :: wc.1, wc.2)

theorem words_pair (w c : List Bool) : words (pairEncode w c) = (w,c) := by
  have hc : unwrap (c.map Sum.inl) = c := by
    induction c with
    | nil => rfl
    | cons b c ih => simp only [List.map_cons, unwrap, ih]
  induction w with
  | nil => exact congrArg (fun s => ([],s)) hc
  | cons b w ih =>
    change (b :: (words (pairEncode w c)).1, (words (pairEncode w c)).2) = _
    rw [ih]

def cert (c : List Bool) : Option (ℕ × ℕ) :=
  match op75_parse_nat c with
  | none => none
  | some (a,r,_) =>
    match op75_parse_nat r with
    | some (b,[],_) => some (a,b)
    | _ => none

theorem cert_spec (c : List Bool) (a b : ℕ) :
    cert c = some (a,b) ↔ relu_encode_nat a ++ relu_encode_nat b = c := by
  constructor
  · unfold cert
    cases h1 : op75_parse_nat c with
    | none => simp
    | some val =>
      rcases val with ⟨u,r,i⟩
      dsimp only
      cases h2 : op75_parse_nat r with
      | none => simp
      | some val =>
        rcases val with ⟨v,t,j⟩
        cases t with
        | cons => simp
        | nil =>
          intro h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rw [(op75_parse_nat_sound _ _ _ _ h1).1, (op75_parse_nat_sound _ _ _ _ h2).1,
            List.append_nil]
  · rintro rfl
    have h := op75_parse_nat_complete b []
    rw [List.append_nil] at h
    simp only [cert, op75_parse_nat_complete, h]

def test (w c : List Bool) : Bool :=
  match Op75Decode.net w, cert c with
  | some N, some (a,b) => decide (0 < b ∧ a ≤ b ∧ Op75Int.eval N a b = 0)
  | _, _ => false

theorem test_spec (w c : List Bool) :
    test w c = true ↔ ∃ (N : ReLUNetwork 3) (a b : ℕ),
      relu_network3_encode N = w ∧ relu_encode_nat a ++ relu_encode_nat b = c ∧
      0 < b ∧ a ≤ b ∧ evalNetwork N ((a:ℝ) / (b:ℝ)) = 0 := by
  constructor
  · intro h
    unfold test at h
    cases h1 : Op75Decode.net w with
    | none => simp [h1] at h
    | some N =>
      cases h2 : cert c with
      | none => simp [h1,h2] at h
      | some ab =>
        rcases ab with ⟨a,b⟩
        simp only [h1, h2, decide_eq_true_eq] at h
        exact ⟨N,a,b,(op75_width3_decode_spec _ _).1 h1,(cert_spec _ _ _).1 h2,h.1,h.2.1,
          (Op75Int.eval_zero N a b h.1).1 h.2.2⟩
  · rintro ⟨N,a,b,hw,hc,hb,hab,he⟩
    unfold test
    rw [(op75_width3_decode_spec _ _).2 hw, (cert_spec _ _ _).2 hc]
    exact decide_eq_true ⟨hb,hab,(Op75Int.eval_zero N a b hb).2 he⟩

end Op75Check

/-- Check that a word consists of a canonical network and two canonical natural numbers separated from the network by one delimiter. Require a positive denominator, a fraction in the unit interval and a zero scaled integer output. -/
def op75_width3_integer_verifier (z : List (Bool ⊕ Unit)) : Bool :=
  let wc := Op75Check.words z
  if pairEncode wc.1 wc.2 = z then Op75Check.test wc.1 wc.2 else false
