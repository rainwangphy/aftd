import AFTD.Prelude
import AFTD.Kb.Tcs.RootedTreeAntichainProbeSeparation
import AFTD.Kb.Tcs.Monomial

/-!
# fixed_tree_antichain_orbit_separation

Topic: graphs   Node: 4052e17c659d

Provenance: helper lemma. Rooted-hierarchy separating invariants for OP-2803. Compare the invariant theory of iterated symmetric wreath products, https://doi.org/10.1093/qmathj/50.1.93.

Fix an indexed rooted shape of any bounded height and rational vertex signals. Take a nonempty finite family of permutations which preserve the unordered marked hierarchy for every signal. Suppose the two signals give the same sums, over those permutations, for every monomial obtained by taking the root mark or independently choosing an antichain monomial in each child subtree, allowing the empty monomial. Then the two marked unordered hierarchies are equal.
-/

open Finset MvPolynomial
open scoped Pointwise

def hierarchySites (V : Type*) : ℕ → Type _
  | 0 => V
  | h+1 => V × List (hierarchySites V h)

def hierarchyColor {V : Type*} (c : V → ℚ) : (h : ℕ) → hierarchySites V h → markedHierarchy h
  | 0,x => c x
  | h+1,s => (c s.1, (s.2.map (hierarchyColor c h) : List (markedHierarchy h)))

/- The empty monomial or the root mark at a leaf. At a branching point select
its root mark, or independently select one antichain monomial per child. -/
noncomputable def hierarchyAntichainMonomials {V : Type*} : (h : ℕ) → hierarchySites V h → Set (MvPolynomial V ℚ)
  | 0,x => {1, X x}
  | h+1,s => {X s.1} ∪ (s.2.map (hierarchyAntichainMonomials h)).prod

theorem hierarchy_antichain_unit {V : Type*} (h : ℕ) (s : hierarchySites V h) :
    1 ∈ hierarchyAntichainMonomials h s := by
  induction h with
  | zero => exact Or.inl rfl
  | succ h ih =>
    right
    have aux (l : List (hierarchySites V h)) : (1 : MvPolynomial V ℚ) ∈ (l.map (hierarchyAntichainMonomials h)).prod := by
      induction l with
      | nil => exact Set.mem_one.mpr rfl
      | cons b l il => exact (mul_one (1:MvPolynomial V ℚ)) ▸ Set.mul_mem_mul (ih b) il
    exact aux s.2

theorem hierarchy_product_span {A V : Type*} (C : A → Set (MvPolynomial V ℚ)) (P : A → MvPolynomial V ℚ)
    (h : ∀ a, P a ∈ Submodule.span ℚ (C a)) (l : List A) :
    (l.map P).prod ∈ Submodule.span ℚ (l.map C).prod := by
  induction l with
  | nil => exact Submodule.subset_span (Set.mem_one.mpr rfl)
  | cons b l ih =>
    change P b*(l.map P).prod ∈ Submodule.span ℚ (C b*(l.map C).prod)
    rw [←Submodule.span_mul_span]
    exact Submodule.mul_mem_mul (h b) ih

theorem hierarchy_antichain_polynomial_realization {V : Type*} (h : ℕ) (s : hierarchySites V h)
    (g : markedHierarchy h → ℚ) (hg : g ∈ hierarchyAntichainProbes h) :
    ∃ P ∈ Submodule.span ℚ (hierarchyAntichainMonomials h s), ∀ c, eval c P=g (hierarchyColor c h s) := by
  classical
  let W := Submodule.span ℚ (hierarchyAntichainMonomials h s)
  let good : Submodule ℚ (markedHierarchy h → ℚ) := {
    carrier := {g | ∃ p ∈ W, ∀ c, eval c p=g (hierarchyColor c h s)}
    zero_mem' := ⟨0,W.zero_mem,fun _ => by simp⟩
    add_mem' := by
      rintro g j ⟨p,hp,he⟩ ⟨q,hq,hj⟩
      exact ⟨p+q,W.add_mem hp hq,fun c => by simp [he,hj]⟩
    smul_mem' := by
      rintro z g ⟨p,hp,he⟩
      exact ⟨z • p,W.smul_mem z hp,fun c => by simp [he,Algebra.smul_def]⟩ }
  change g ∈ good
  have const_ : (1:markedHierarchy h → ℚ) ∈ good := ⟨1,Submodule.subset_span (hierarchy_antichain_unit h s),by simp⟩
  induction h generalizing V with
  | zero =>
    apply Submodule.span_le.mpr _ hg
    rintro u (rfl|he)
    · exact const_
    · have eq_ : u=id := he
      subst u
      exact ⟨X s,Submodule.subset_span (Or.inr rfl),fun c => by change eval c (X (s : V)) = c (s : V); exact eval_X ..⟩
  | succ h ih =>
    apply Submodule.span_le.mpr _ hg
    rintro u (hu|⟨f,hf,rfl⟩)
    · rcases hu with rfl|he
      · exact const_
      · have eq_ : u=Prod.fst := he
        subst u
        exact ⟨X s.1,Submodule.subset_span (Or.inl rfl),fun c => by simp [hierarchyColor]⟩
    · choose P hP ev using fun (b : hierarchySites V h) => ih b f hf ⟨1,Submodule.subset_span (hierarchy_antichain_unit h b),by simp⟩
      refine ⟨(s.2.map P).prod,?_,?_⟩
      · exact Submodule.span_mono Set.subset_union_right (hierarchy_product_span _ P hP s.2)
      · intro c
        change eval c (s.2.map P).prod = (((s.2.map (hierarchyColor c h) : List _) : Multiset _).map f).prod
        simp [map_list_prod,List.map_map,Function.comp_def,ev]

open Finset SimpleGraph in
theorem fixed_tree_antichain_orbit_separation {V I : Type*} [Fintype I] [Nonempty I]
    (h : ℕ) (s : hierarchySites V h) (E : I → Equiv.Perm V)
    (hs : ∀ i c, hierarchyColor (fun x => c (E i x)) h s = hierarchyColor c h s)
    (a b : V → ℚ) (he : ∀ p ∈ hierarchyAntichainMonomials h s,
      (∑ i, eval (fun x => a (E i x)) p) = ∑ i, eval (fun x => b (E i x)) p) :
    hierarchyColor a h s=hierarchyColor b h s := by
  classical
  let A (c : V → ℚ) : (MvPolynomial V ℚ) →ₗ[ℚ] ℚ := ∑ i, (aeval (fun x => c (E i x))).toLinearMap
  have valA (c : V → ℚ) (p : MvPolynomial V ℚ) : A c p=∑ i, eval (fun x => c (E i x)) p := by
    simp [A,aeval_eq_eval]
  have heq : Submodule.span ℚ (hierarchyAntichainMonomials h s) ≤ LinearMap.ker (A a-A b) := by
    apply Submodule.span_le.mpr
    intro p hp
    simp [LinearMap.mem_ker,valA,he p hp]
  apply rooted_tree_antichain_probe_separation
  intro g hg
  obtain ⟨p,hp,hev⟩ := hierarchy_antichain_polynomial_realization h s g hg
  have ho := heq hp
  change A a p-A b p=0 at ho
  simp only [valA,hev,hs,sum_const,card_univ,nsmul_eq_mul] at ho
  have hcard : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_left_cancel₀ hcard) (sub_eq_zero.mp ho)
