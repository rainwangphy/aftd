import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPlanar
import AFTD.Kb.Tcs.SimpleGraphIsMinor

/-!
# planar_pair_attachment_bound

Topic: graphs   Node: 31fe07ae42d8

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §3, auxiliary separation argument replacing regions by branch sets.

In a planar simple graph take distinct vertices y,z outside a connected induced vertex set A. At most two members of a finite set T outside A can be adjacent to both y and z and have a neighbor in A, if all members of T have these properties.
-/

theorem planar_pair_attachment_bound {V : Type*} (G : SimpleGraph V)
    (pl : simple_graph_is_planar G) {y z : V} (ne : y ≠ z)
    (A : Set V) (conn : (G.induce A).Connected) (ya : y ∉ A) (za : z ∉ A)
    (T : Finset V) (touch : ∀ x ∈ T, x ∉ A ∧ G.Adj y x ∧ G.Adj z x ∧ ∃ a ∈ A, G.Adj a x) :
    T.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp h
  let t : Fin 3 → V := ![a,b,c]
  have inj : Function.Injective t := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t,ab,ac,bc,ab.symm,ac.symm,bc.symm]
  have tm (i : Fin 3) : t i ∈ T := by fin_cases i <;> simp [t,ha,hb,hc]
  let L : Fin 3 → Set V := ![{y},{z},A]
  let B : Fin 3 ⊕ Fin 3 → Set V := Sum.elim L (fun i => {t i})
  have singleton (v : V) : (G.induce {v}).Connected :=
    SimpleGraph.Connected.of_subsingleton
  have side (i j : Fin 3) : Disjoint (L i) ({t j} : Set V) := by
    obtain ⟨no,hy,hz,_⟩ := touch _ (tm j)
    fin_cases i <;> simp [L,hy.ne,hz.ne,no]
  have across (i j : Fin 3) : ∃ u ∈ L i, G.Adj u (t j) := by
    obtain ⟨_,hy,hz,hA⟩ := touch _ (tm j)
    fin_cases i
    · exact ⟨y,Set.mem_singleton _,hy⟩
    · exact ⟨z,Set.mem_singleton _,hz⟩
    exact hA
  apply pl.2
  refine ⟨B,?_,?_,?_⟩
  · rintro (i|i)
    · fin_cases i
      · exact singleton y
      · exact singleton z
      exact conn
    exact singleton _
  · rintro (i|i) (j|j) hne
    · change Disjoint (L i) (L j)
      fin_cases i <;> fin_cases j <;> simp [L,ne,ne.symm,ya,za] at hne ⊢
    · exact side i j
    · exact (side j i).symm
    change Disjoint ({t i} : Set V) {t j}
    exact Set.disjoint_singleton.mpr (fun e => hne (congrArg Sum.inr (inj e)))
  · rintro (i|i) (j|j) adj
    · simp [completeBipartiteGraph] at adj
    · obtain ⟨u,hu,e⟩ := across i j
      exact ⟨u,hu,t j,Set.mem_singleton _,e⟩
    · obtain ⟨u,hu,e⟩ := across j i
      exact ⟨t i,Set.mem_singleton _,u,hu,e.symm⟩
    simp [completeBipartiteGraph] at adj
