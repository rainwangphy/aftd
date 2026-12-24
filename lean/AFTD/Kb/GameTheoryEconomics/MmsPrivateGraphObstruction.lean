import AFTD.Prelude

/-!
# mms_private_graph_obstruction

Topic: fair_division   Node: a44518bb36b8

Provenance: helper lemma. Exact limit of the matching and cover conditions in OP-4106. Experiment 77337, IN-2718. See state/campaigns/subadditive_half_mms/session8.md. No claim that this graph can be realized by simultaneous blocking.

For two groups of size n+1 and n(n+1) choices, an incidence relation can have every choice touching both groups, no matching covering all but one vertex even after excluding a choice, and the following property. For any choice a and one group, the sets of other choices collectively covering its neighbors in that group can be assigned nonneighbors of a in the opposite group, with disjoint covers assigned different vertices.
-/

theorem mms_private_graph_obstruction (n : ℕ) :
    ∃ F : (Fin n × Fin (n+1)) → (Bool × Fin (n+1)) → Prop,
      (∀ e b, ∃ x, x.1 = b ∧ F e x) ∧
      (∀ a r (f : (Bool × Fin (n+1)) → Fin n × Fin (n+1)), Set.InjOn f {x | x ≠ r} →
       (∀ x, x ≠ r → f x ≠ a) → ¬ ∀ x, x ≠ r → F (f x) x) ∧
      ∀ (a : Fin n × Fin (n+1)) (b : Bool),
        ∃ g : Finset (Fin n × Fin (n+1)) → Bool × Fin (n+1),
        ∀ L, a ∉ L → (∀ x, x.1 = b → F a x → ∃ e ∈ L, F e x) →
          (g L).1 ≠ b ∧ ¬ F a (g L) ∧
          ∀ K, a ∉ K → (∀ x, x.1 = b → F a x → ∃ e ∈ K, F e x) →
            Disjoint L K → g L ≠ g K := by
  classical
  let F (e : Fin n × Fin (n+1)) (x : Bool × Fin (n+1)) := x.2 = e.1.castSucc
  refine ⟨F,fun e b => ⟨(b,e.1.castSucc),rfl,rfl⟩,?_,?_⟩
  · intro _ r f _ _ h
    let x := (!r.1,Fin.last n)
    have d : x ≠ r := fun eq => Bool.not_ne_self _ (congrArg Prod.fst eq)
    exact Fin.castSucc_ne_last _ (h x d).symm
  intro a b
  let E := Fin n × Fin (n+1)
  let pick (L : Finset E) : E :=
    if h : ∃ e ∈ L, e.1 = a.1 then Classical.choose h else a
  let p := Equiv.swap a.2 a.1.castSucc
  let g (L : Finset E) := (!b,p (pick L).2)
  have get (L : Finset E) (u : ∀ x, x.1 = b → F a x → ∃ e ∈ L, F e x) :
      pick L ∈ L ∧ (pick L).1 = a.1 := by
    obtain ⟨e,v,t⟩ := u (b,a.1.castSucc) rfl rfl
    have eq : e.1 = a.1 := Fin.castSucc_injective _ t.symm
    have h : ∃ e ∈ L, e.1 = a.1 := ⟨e,v,eq⟩
    unfold pick
    rw [dif_pos h]
    exact Classical.choose_spec h
  refine ⟨g,?_⟩
  intro L n u
  obtain ⟨v,t⟩ := get L u
  refine ⟨Bool.not_ne_self _,?_,?_⟩
  · intro r
    have y : p (pick L).2 = a.1.castSucc := r
    have z : p a.2 = a.1.castSucc := Equiv.swap_apply_left _ _
    exact n ((show pick L = a from Prod.ext t (p.injective (y.trans z.symm))) ▸ v)
  intro K _ q d h
  obtain ⟨m,w⟩ := get K q
  have eq : pick L = pick K :=
    Prod.ext (t.trans w.symm) (p.injective (congrArg Prod.snd h))
  exact Finset.disjoint_left.mp d v (eq.symm ▸ m)
