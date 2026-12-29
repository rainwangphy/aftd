import AFTD.Prelude
import AFTD.Kb.Tcs.ResLineSize
import AFTD.Kb.Tcs.CnfClauseToLin
import AFTD.Kb.Tcs.CnfLit
import AFTD.Kb.Tcs.CnfLitDecidableEq
import AFTD.Kb.Tcs.LinIneq

/-!
# res_tree

Topic: proof_complexity   Node: 4cdda0b579d6

Provenance: formalization of a published result. Source: arXiv:2612.38111 §§2.1 and 2.3. Binary rational version, clauses as lists with duplicate literals removed on embedding, linear right sides moved across zero. A refutation concludes the singleton 0 ≥ 1.

An inductive proposition res_tree with parameters (cp : Bool) (n : ℕ) (F : List (List (CnfLit (Fin n)))) and indices D : Finset ((Fin n → ℚ) × ℚ) and s : ℕ. It records a treelike Res(LP) derivation when cp is false, Res(CP) when true, with conclusion D and exact total size s. An atom (a,b) means a·x ≥ b and D is the disjunction. Every constructor charges res_line_size of its conclusion plus the sum of the sizes of all direct premise occurrences. A leaf therefore has size exactly res_line_size D. Use precisely the following nine constructors.

Input for each list C ∈ F gives the singleton {(a,b)} where L = cnf_clause_to_lin n C.toFinset, a j is L.coeffs j cast to ℚ and b is L.const cast to ℚ. For each i : Fin n let x be the rational coordinate vector x j = if j=i then 1 else 0. Lower, upper and boolean are respectively the three leaves {(x,0)}, {(-x,-1)}, {(x,1),(-x,0)}. The integer leaf requires cp = true, a : Fin n → ℤ and b : ℤ and gives {(a,b+1),(-a,-b)}, casting integers componentwise into ℚ.

Use arbitrary finite set contexts Γ of the same type as D. Weaken infers insert f Γ from Γ for any atom f. Remove infers Γ from insert (0,b) Γ for any rational b > 0. Combine takes k : ℕ with k > 0, atoms f indexed by Fin k, weights w : Fin k → ℚ with every w i ≥ 0, subtree costs s : Fin k → ℕ, and for each i a derivation of insert (f i) Γ of size s i. It concludes insert (∑ i, w i • f i) Γ, with size res_line_size of that line plus ∑ i, s i. Round requires cp = true, a : Fin n → ℤ and b : ℚ, and infers insert (a,⌈b⌉) Γ from insert (a,b) Γ, with integral quantities cast to rationals. In every rule insert is ordinary Finset insertion, with no freshness requirement. No other constructors.
-/

inductive res_tree (cp : Bool) (n : ℕ) (F : List (List (CnfLit (Fin n)))) :
    Finset ((Fin n → ℚ) × ℚ) → ℕ → Prop | input (C : List (CnfLit (Fin n))) (h : C ∈ F) :
      res_tree cp n F {(fun j => ((cnf_clause_to_lin n C.toFinset).coeffs j : ℚ), ((cnf_clause_to_lin n C.toFinset).const : ℚ))}
        (res_line_size (n := n) {(fun j => ((cnf_clause_to_lin n C.toFinset).coeffs j : ℚ), ((cnf_clause_to_lin n C.toFinset).const : ℚ))})
  | lower (i : Fin n) :
      res_tree cp n F {(fun j => if j = i then 1 else 0, 0)}
        (res_line_size (n := n) {(fun j => if j = i then 1 else 0, 0)})
  | upper (i : Fin n) :
      res_tree cp n F {(fun j => if j = i then -1 else 0, -1)}
        (res_line_size (n := n) {(fun j => if j = i then -1 else 0, -1)})
  | boolean (i : Fin n) :
      res_tree cp n F {(fun j => if j = i then 1 else 0, 1), (fun j => if j = i then -1 else 0, 0)}
        (res_line_size (n := n) {(fun j => if j = i then 1 else 0, 1), (fun j => if j = i then -1 else 0, 0)})
  | integer (h : cp = true) (a : Fin n → ℤ) (b : ℤ) :
      res_tree cp n F {(fun j => (a j : ℚ), (b : ℚ) + 1), (fun j => -(a j : ℚ), -(b : ℚ))}
        (res_line_size (n := n) {(fun j => (a j : ℚ), (b : ℚ) + 1), (fun j => -(a j : ℚ), -(b : ℚ))})
  | weaken (Γ : Finset ((Fin n → ℚ) × ℚ)) (f : (Fin n → ℚ) × ℚ)
      (s : ℕ) (d : res_tree cp n F Γ s) :
      res_tree cp n F (insert f Γ) (res_line_size (insert f Γ) + s)
  | remove (Γ : Finset ((Fin n → ℚ) × ℚ)) (b : ℚ) (h : 0 < b)
      (s : ℕ) (d : res_tree cp n F (insert (0, b) Γ) s) :
      res_tree cp n F Γ (res_line_size Γ + s)
  | combine (Γ : Finset ((Fin n → ℚ) × ℚ)) (k : ℕ) (hk : 0 < k)
      (f : Fin k → (Fin n → ℚ) × ℚ) (w : Fin k → ℚ) (hw : ∀ i, 0 ≤ w i)
      (s : Fin k → ℕ) (d : ∀ i, res_tree cp n F (insert (f i) Γ) (s i)) :
      res_tree cp n F (insert (∑ i, w i • f i) Γ)
        (res_line_size (insert (∑ i, w i • f i) Γ) + ∑ i, s i)
  | round (h : cp = true) (Γ : Finset ((Fin n → ℚ) × ℚ)) (a : Fin n → ℤ)
      (b : ℚ) (s : ℕ)
      (d : res_tree cp n F (insert ((fun j => (a j : ℚ)), b) Γ) s) :
      res_tree cp n F (insert (fun j => (a j : ℚ), (⌈b⌉ : ℚ)) Γ)
        (res_line_size (insert (fun j => (a j : ℚ), (⌈b⌉ : ℚ)) Γ) + s)
