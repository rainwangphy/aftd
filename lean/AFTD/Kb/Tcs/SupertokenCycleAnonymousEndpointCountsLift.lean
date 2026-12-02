import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleAnonymousDirectedWalkLift
import AFTD.Kb.Tcs.CycleDirectedEdgeQuotasFromEndpointCounts
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_anonymous_endpoint_counts_lift

Topic: graphs   Node: 8527df76923c

Provenance: helper lemma. Independent routing argument for the odd-cycle diameter question, Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

For ordered directed routes on a cycle, any sequence of anonymous moves realizing the final populations and correct total for each direction lifts to a labelled walk of the same length.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_anonymous_endpoint_counts_lift (n k s M N : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hm : M < n) (sg : Fin k→Bool) (r : Fin k→ℕ)
    (x y : {f : Fin k→Fin n // ∀ v,(univ.filter fun i => f i=v).card ≤ s})
    (c : ℕ→{f : Fin k→Fin n // ∀ v,(univ.filter fun i => f i=v).card ≤ s})
    (a : ℕ→Fin k) (start : c 0=x) (age : ∀ i,r i ≤ M)
    (move : ∀ t, t<N → (c (t+1)).val=Function.update (c t).val (a t)
      (if sg (a t) then (c t).val (a t)+1 else (c t).val (a t)-1))
    (ord : ∀ i j, sg i=sg j → x.val i≠x.val j →
      r j ≤ r i+((if sg i then x.val j else -x.val j)-(if sg i then x.val i else -x.val i)).val)
    (goal : ∀ i, (if sg i then y.val i else -y.val i) =
      (if sg i then x.val i else -x.val i)+((M-r i:ℕ):Fin n))
    (finish : ∀ (d : Bool) (v : Fin n),
      (univ.filter fun i => sg i=d ∧ (c N).val i=v).card =
      (univ.filter fun i => sg i=d ∧ y.val i=v).card)
    (total : ∀ d : Bool,
      (∑ t ∈ range N, if sg (a t)=d then 1 else 0) = ∑ i, if sg i=d then M-r i else 0) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y, p.length=N := by
  classical
  apply supertoken_cycle_anonymous_directed_walk_lift n k s M N hn hm sg r x y c a start age move ord goal
  intro d v
  let A := univ.filter (fun i => sg i=d)
  let sign (w : Fin n) := if d then w else -w
  have inj : Function.Injective sign := by cases d <;> simp [sign,Function.Injective]
  have amem (i) : i∈A ↔ sg i=d := by simp [A]
  have quo := cycle_directed_edge_quotas_from_endpoint_counts hn A (fun t i => sign ((c t).val i)) a N
    (fun i => sign (y.val i)) (fun i => M-r i) (by intro i _; omega)
    (by intro i hi; have z := goal i; simpa [sign,start,(amem i).mp hi] using z)
    (by
      intro t ht i hi
      rw [move t ht]; by_cases eq : i=a t
      · subst i; have eqd := (amem (a t)).mp hi
        cases d <;> simp [sign,eqd] <;> abel
      · simp [eq])
    (by
      intro w
      have bij (p : Fin k→Fin n) : (A.filter (fun i => sign (p i)=w)) =
          univ.filter (fun i => sg i=d ∧ p i=sign w) := by
        ext i; cases d <;> simp [A,sign,neg_eq_iff_eq_neg]
      rw [bij,bij]; apply finish)
    (by simpa [A,sum_filter] using total d) (sign v)
  simpa [A,sign,sum_filter,inj.eq_iff,start,filter_filter] using quo
