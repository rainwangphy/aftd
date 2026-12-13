import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreInstance
import AFTD.Kb.Tcs.ReluEncodeRat
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# prescribed_quota_chore_encode

Topic: fair_division   Node: 70f6ca11ba8a

Provenance: helper lemma. Helper encoding serving OP-2763 (arXiv:2612.00556, Sec. 2 and Sec. 8). The paper takes rational costs and weights as input without fixing a bit layout; the layout is a choice made here (n and m in unary, rationals as numerator/denominator in binary), of length polynomial in n, m and the bit sizes of the numbers.

Encoding of an instance I : PrescribedQuotaChoreInstance as a word over Bool: I.n copies of true followed by false (n in unary); then I.m copies of true followed by false (m in unary); then, for each agent i : Fin I.n in increasing order, the concatenation of relu_encode_rat (I.α i), relu_encode_nat (I.q i), and relu_encode_rat (I.c i j) for j : Fin I.m in increasing order.
-/

/-- Bool-word encoding of a prescribed-quota chore instance: n and m in unary, then for each agent its weight, quota and cost row in binary. -/
def prescribed_quota_chore_encode (I : PrescribedQuotaChoreInstance) : List Bool :=
  List.replicate I.n true ++ false :: (List.replicate I.m true ++ false ::
    (List.ofFn fun i : Fin I.n =>
      relu_encode_rat (I.α i) ++ relu_encode_nat (I.q i) ++
        (List.ofFn fun j : Fin I.m => relu_encode_rat (I.c i j)).flatten).flatten)
