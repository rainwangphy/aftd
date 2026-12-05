import AFTD.Prelude
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# abm_labelled_boundary_encode

Topic: combinatorics   Node: ac6b1d2dc0a3

Provenance: helper lemma. Helper encoding serving OP-2941 (arXiv:2612.03877 (Monotone Boolean functions with antichain boundary), Sec. 7: the input monotone function f is given by a listing of its boundary B(f)). Each boundary point carries its value f x, so the listing is minT(f) together with maxF(f), i.e. the irredundant DNF and CNF the section treats as the natural representations; the bit-level layout is a choice made here, of length polynomial in n·|B(f)| + log k.

Encoding of an instance of the closest-ABM problem as a Bool word: given n : ℕ, a list pts of labelled points (x, b) with x : Fin n → Bool and b : Bool, and k : ℕ, the word is n copies of true followed by false (n in unary); then, for each pair (x, b) in pts in list order, the word true :: b :: List.ofFn x; then a closing false; then relu_encode_nat k (k in self-delimiting binary).
-/

/-- Bool-word encoding of an instance (n, labelled point list, k): n in unary, then each labelled point, then k in binary. -/
def abm_labelled_boundary_encode (n : ℕ) (pts : List ((Fin n → Bool) × Bool)) (k : ℕ) : List Bool :=
  List.replicate n true ++ false ::
    (pts.flatMap (fun p => true :: p.2 :: List.ofFn p.1) ++ [false]) ++ relu_encode_nat k
