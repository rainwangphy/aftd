import AFTD.Prelude
import AFTD.Kb.Tcs.OAWInstance

/-!
# is_online_adwords_allocator

Topic: online_algorithms   Node: b5d228d4b37f

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 1.1

A policy mapping AdWords instances to allocations is an online allocator if it always produces a feasible allocation and its assignment of query t depends only on advertiser budgets and the query history up to step t.
-/

/-- A policy taking an AdWords instance to an allocation is an online allocator if it is feasible and causal. -/
def is_online_adwords_allocator {n m : ℕ} (policy : OAWInstance n m → (Fin m → Option (Fin n))) : Prop := (∀ I, (∀ j i, policy I j = some i → i ∈ I.E j) ∧
        (∀ i, (∑ j, if policy I j = some i then I.b i j else 0) ≤ I.B i)) ∧
  (∀ (I I' : OAWInstance n m) (t : Fin m),
    I.B = I'.B →
    (∀ (s : Fin m), s ≤ t → (∀ i, I.b i s = I'.b i s) ∧ I.E s = I'.E s) →
    policy I t = policy I' t)
