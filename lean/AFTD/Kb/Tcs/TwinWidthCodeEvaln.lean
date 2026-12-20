import AFTD.Prelude

/-!
# twin_width_code_evaln

Topic: algorithms   Node: a0c8b150336b

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

A finite-fuel evaluator for Turing.ToPartrec.Code on lists of naturals; zero fuel returns none, and recursive constructs spend one unit of fuel at each constructor and each fix iteration.
-/

/-- Finite-fuel evaluator for ToPartrec.Code on lists of naturals. -/
def twin_width_code_evaln : ℕ → Turing.ToPartrec.Code → List ℕ → Option (List ℕ) := fun n => match n with
  | 0 => fun _ _ => none
  | n + 1 => fun c v =>
    match c with
    | .zero' => some (0 :: v)
    | .succ => some [v.headI.succ]
    | .tail => some v.tail
    | .cons f fs => (twin_width_code_evaln n f v).bind fun x =>
        (twin_width_code_evaln n fs v).map fun y => x.headI :: y
    | .comp f g => (twin_width_code_evaln n g v).bind fun x => twin_width_code_evaln n f x
    | .case f g =>
      match v with
      | [] => twin_width_code_evaln n f []
      | 0 :: w => twin_width_code_evaln n f w
      | (m + 1) :: w => twin_width_code_evaln n g (m :: w)
    | .fix f =>
      match twin_width_code_evaln n f v with
      | none => none
      | some [] => some []
      | some (0 :: w) => some w
      | some ((_ + 1) :: w) => twin_width_code_evaln n (.fix f) w
