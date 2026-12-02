import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleOneShortDirectionChoice

/-!
# supertoken_cycle_one_short_from_direction_branches

Topic: graphs   Node: 5e5b7ea67516

Provenance: helper lemma. Reduction step for the single-vacancy, one-short case of Conjecture 4.5 in arXiv:2611.06275.

For one short coordinate and all remaining coordinates antipodal, the desired km walk follows from the sparse-direction geodesic branch and its complementary non-sparse branch.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_one_short_from_direction_branches (m k : ℕ) (hm : 2 ≤ m)
    (x y : {f : Fin k→Fin (2*m+1) // ∀ v, (Finset.univ.filter fun i => f i=v).card ≤ 2})
    (e : Fin k) (short : (cycleGraph (2*m+1)).dist (x.val e) (y.val e)+1=m)
    (far : ∀ i, i≠e → (cycleGraph (2*m+1)).dist (x.val i) (y.val i)=m)
    (sparsecase : ∀ d : Fin k→Bool,
      (∀ i, let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
        y.val i=if d i then x.val i+t else x.val i-t) →
      (∃ b : Bool, (∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
        ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j) →
      ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y, p.length+1=k*m)
    (densecase : ∀ d : Fin k→Bool,
      (∀ i, let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
        y.val i=if d i then x.val i+t else x.val i-t) →
      (∀ b : Bool, ¬ ((∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
        ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j)) →
      ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m) :
    ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x y, p.length ≤ k*m := by
  classical
  obtain ⟨d,dir⟩ := supertoken_cycle_one_short_direction_choice m k hm x.val y.val e short far
  by_cases h : ∃ b : Bool, (∀ i j,d i=b → d j=b → x.val i=x.val j → i=j) ∧
      ∀ i j,d i=b → d j=b → y.val i=y.val j → i=j
  · obtain ⟨p,hp⟩ := sparsecase d dir h
    exact ⟨p,by omega⟩
  · exact densecase d dir (by simpa only [not_exists] using h)
