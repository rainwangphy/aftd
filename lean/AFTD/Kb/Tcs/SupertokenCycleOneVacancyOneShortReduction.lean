import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleRemovableAntipodalLayer
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_one_vacancy_one_short_reduction

Topic: graphs   Node: 105b0f74d0d5

Provenance: helper lemma. Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

For a fixed odd cycle, the conjectured cost bound at one vacancy when exactly one label has distance m−1 and all others have distance m follows at every capacity from the capacity-two case.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_one_vacancy_one_short_reduction (m : ℕ) (hm : 2 ≤ m)
    (core : ∀ k, k+1=(2*m+1)*2 →
      ∀ x y : {f : Fin k→Fin (2*m+1) // ∀v, (Finset.univ.filter fun i => f i=v).card ≤ 2},
      ∀e, (SimpleGraph.cycleGraph (2*m+1)).dist (x.val e) (y.val e)+1=m →
        (∀i, i≠e → (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) →
        ∃p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k 2).Walk x y,p.length ≤ k*m)
    (s k : ℕ) (hs : 2 ≤ s) (vacancy : k+1=(2*m+1)*s)
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ s})
    (e : Fin k) (short : (SimpleGraph.cycleGraph (2*m+1)).dist (x.val e) (y.val e)+1=m)
    (far : ∀ i, i≠e → (SimpleGraph.cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m) :
    ∃p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k s).Walk x y,p.length ≤ k*m := by
  classical
  induction s using Nat.strong_induction_on generalizing k with
  | h s ih =>
    by_cases base : s=2
    · subst s; exact core k vacancy x y e short far
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
      have eq : (univ.filter fun i => (cycleGraph (2*m+1)).dist (x.val i) (y.val i)≠m)={e} := by
        ext i
        by_cases same : i=e
        · subst i
          simp only [mem_filter,mem_univ,true_and,mem_singleton,iff_true]; omega
        · simp [far i same,same]
      have vac : k+1=(2*m+1)*(s+1) := vacancy
      obtain ⟨T,tc,_,_,fixed,a,b,sub,lift⟩ := supertoken_cycle_removable_antipodal_layer m k s (by omega)
        (by omega) x y (by rw [eq,card_singleton]; omega)
      have et : e∈T := by by_contra nf; have := fixed e nf; omega
      let j := (T.orderIsoOfFin rfl).symm ⟨e,et⟩
      have mapj : T.orderEmbOfFin rfl j=e := by simp [j,←Finset.coe_orderIsoOfFin_apply]
      have vc : T.card+1=(2*m+1)*s := by rw [Nat.mul_succ] at vacancy; omega
      obtain ⟨p,hp⟩ := ih s (by omega) T.card (by omega) vc a b j (by
        simpa only [(sub j).1,(sub j).2,mapj] using short) (by
        intro i ne
        rw [(sub i).1,(sub i).2]
        exact far _ (fun h => ne ((T.orderEmbOfFin rfl).injective (h.trans mapj.symm))))
      obtain ⟨q,hq⟩ := lift p
      refine ⟨q,?_⟩
      have mult := congrArg (·*m) tc
      rw [Nat.add_mul] at mult
      omega
