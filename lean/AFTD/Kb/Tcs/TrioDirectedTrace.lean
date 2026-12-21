import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# trio_directed_trace

Topic: combinatorics   Node: 32387a73d856

Provenance: formalization of a published result. Source: arXiv:2612.25518, Definition 2.2 and Lemma 2.3. Projected run indices encode the word. Every index occurs and is nondecreasing, so none can be skipped. Alternating target parity makes their fibers exactly the monochromatic runs. Initial parity zero is forced for hard patterns. Inactive positions can be filled by the previous position, initially zero.

Define the following predicate of a list s of natural numbers, a natural L, letters l from Fin L to Fin 3, and positions p from Fin L and Fin 3 to natural numbers. Times have type Fin L. Cursors A,B,C are 0,1,2 in Fin 3. At time t exactly the cursors q different from l(t) participate, so x,y,z are encoded by 2,1,0 respectively. Write v(t,q) for s.getD (p t q) 0 and N for s.length minus one in natural arithmetic. The weight w(t) is the minimum of the two participating values, using pair (1,2) for letter 0, (0,2) for letter 1, (0,1) for letter 2.
For every q the function t ↦ p(t,q) is nondecreasing on all times, including when inactive. At each participating q,t require p(t,q) < s.length and its remainder modulo two equal to 1 if l(t)=0 or both l(t)=1 and q=0, and 0 otherwise. For every q and every list index i there must exist a time t with q participating, p(t,q)=i and w(t)=s.getD i 0. At this same t, if q=2, 1 < i < N−1, i is even and s.getD i 0=2, additionally require l(t)=1 and p(t,0)>i. Finally for each letter a in Fin 3 there exist times u,v with l(u)=l(v)=a, w(u)=w(v)=2, and every t with l(t)=a satisfies u ≤ t ≤ v. There are no other conditions.
-/

def trio_directed_trace (s : List ℕ) (L : ℕ) (l : Fin L → Fin 3)
    (p : Fin L → Fin 3 → ℕ) : Prop :=
  let N := s.length - 1
  let v := fun t q => s.getD (p t q) 0
  let w := fun t => if l t = 0 then min (v t 1) (v t 2)
    else if l t = 1 then min (v t 0) (v t 2) else min (v t 0) (v t 1)
  (∀ q, Monotone (fun t => p t q)) ∧
  (∀ t q, q ≠ l t → p t q < s.length ∧
    p t q % 2 = if l t = 0 ∨ (l t = 1 ∧ q = 0) then 1 else 0) ∧
  (∀ q, ∀ i : Fin s.length, ∃ t, q ≠ l t ∧ p t q = i.val ∧ w t = s.getD i.val 0 ∧
    (q = 2 → 1 < i.val → i.val < N-1 → i.val % 2 = 0 →
      s.getD i.val 0 = 2 → l t = 1 ∧ i.val < p t 0)) ∧
  (∀ a : Fin 3, ∃ u v, l u = a ∧ l v = a ∧ w u = 2 ∧ w v = 2 ∧
    ∀ t, l t = a → u ≤ t ∧ t ≤ v)
