import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedShortestLinkagePoly
import AFTD.Kb.Tcs.LinkageMonomial
import AFTD.Kb.Tcs.IsShortestLinkage

/-!
# directed_shortest_linkage_poly_eval_ones

Topic: algorithms   Node: cafa690404ee

Provenance: helper lemma. arXiv:2611.02154, Section 3

Evaluating the formal polynomial directed_shortest_linkage_poly adj pairs at the all-ones assignment fun _ => (1 : ZMod 2) equals the cardinality in ZMod 2 of the set of all tuples P : Fin k → { l : List V // l.Nodup } in Finset.univ satisfying is_shortest_linkage adj pairs (fun i => (P i).val).
-/

lemma directed_shortest_linkage_poly_eval_ones_helper {V : Type*} [DecidableEq V] {k : ℕ}
    (P : Fin k → List V) :
    MvPolynomial.eval (fun _ => (1 : ZMod 2)) (linkage_monomial P) = 1 := by
  unfold linkage_monomial
  rw [map_prod]
  have h (i : Fin k) : MvPolynomial.eval (fun _ => (1 : ZMod 2))
      (((P i).zip (P i).tail |>.map MvPolynomial.X).prod) = 1 := by
    rw [map_list_prod]
    rw [List.map_map]
    have h2 : ((MvPolynomial.eval (fun (_ : V × V) => (1 : ZMod 2))) ∘ (MvPolynomial.X : V × V → MvPolynomial (V × V) (ZMod 2))) =
              (fun _ => 1) := by
      funext x
      simp [MvPolynomial.eval_X]
    rw [h2]
    induction ((P i).zip (P i).tail) with
    | nil => simp
    | cons head tail ih => simp
  rw [Finset.prod_congr rfl (fun i _ => h i)]
  exact Finset.prod_const_one

open scoped Classical in
/-- Evaluating the linkage polynomial at the all-ones assignment yields the parity of the number of solutions. -/
theorem directed_shortest_linkage_poly_eval_ones {V : Type*} [DecidableEq V] [Fintype V]
    (adj : V → V → Prop) {k : ℕ} (pairs : Fin k → V × V) :
    MvPolynomial.eval (fun _ => (1 : ZMod 2)) (directed_shortest_linkage_poly adj pairs) =
    ((Finset.univ.filter (fun P : Fin k → { l : List V // l.Nodup } =>
      is_shortest_linkage adj pairs (fun i => (P i).val))).card : ZMod 2) := by
  unfold directed_shortest_linkage_poly
  rw [map_sum]
  have h (P : Fin k → { l : List V // l.Nodup }) :
      MvPolynomial.eval (fun _ => (1 : ZMod 2)) (linkage_monomial (fun i => (P i).val)) = 1 :=
    directed_shortest_linkage_poly_eval_ones_helper (fun i => (P i).val)
  simp_rw [h]
  simp
