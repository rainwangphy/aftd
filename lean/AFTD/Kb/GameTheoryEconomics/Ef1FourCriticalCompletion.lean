import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCriticalRows

/-!
# ef1_four_critical_completion

Topic: fair_division   Node: 9dbacd29dbd0

Provenance: original. Related work: OP-4560. The three-slot critical-assignment lemma in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf, Lemma 4, uses unique majorities. Section 6 of https://hexagonmath.org/2612.03439v2 leaves four agents open.

For four agents with arbitrary real valuations on subsets of Fin m, let A be any four bundles indexed by Fin 4, without a disjointness or coverage requirement. Let x and y be distinct items absent from all four. Each agent i strictly prefers slot i to every other slot, and has a strict second choice d(i) different from i, beating each slot other than i and d(i). For each slot p, add only x to slot p. Each agent i chooses any favorite slot X(p,i) in this configuration and a(p) is a slot receiving at least two votes. Define Y and b independently by adding only y to p. If neither row a,b is constant and together they use all four labels, then there are slots p and q, possibly equal, such that adding x to p and y to q yields an EF1 matching. That is, some permutation assigns each agent i a slot which i values at least as highly as each comparison slot, either directly or after removing one item of the union from both bundles wherever present, with the removal allowed to depend on the comparison.
-/

namespace EfCritical

open Finset
variable {m : ℕ}

def update (A : Fin 4 → Finset (Fin m)) (x : Fin m) (p k : Fin 4) : Finset (Fin m) :=
  if k = p then insert x (A k) else A k

def full (A : Fin 4 → Finset (Fin m)) (x y : Fin m) (p q : Fin 4) :=
  update (update A x p) y q

def Accept (u : Finset (Fin m) → ℝ) (B : Fin 4 → Finset (Fin m)) (k : Fin 4) : Prop :=
  ∀ j, u (B j) ≤ u (B k) ∨ ∃ g ∈ B k ∪ B j, u ((B j).erase g) ≤ u ((B k).erase g)

def NoMatch (v : Fin 4 → Finset (Fin m) → ℝ) (A : Fin 4 → Finset (Fin m)) (x y : Fin m) : Prop :=
  ∀ p q, ¬ ∃ σ : Equiv.Perm (Fin 4), ∀ i, Accept (v i) (full A x y p q) (σ i)

def Tops (v : Fin 4 → Finset (Fin m) → ℝ) (A : Fin 4 → Finset (Fin m)) (x : Fin m)
    (X : Fin 4 → Fin 4 → Fin 4) : Prop :=
  ∀ p i j, v i (update A x p j) ≤ v i (update A x p (X p i))

variable {v : Fin 4 → Finset (Fin m) → ℝ} {A : Fin 4 → Finset (Fin m)}
  {x y : Fin m} {d : Fin 4 → Fin 4} {X Y : Fin 4 → Fin 4 → Fin 4}

lemma update_other {j p : Fin 4} (h : j ≠ p) : update A x p j = A j := if_neg h

lemma full_swap (A : Fin 4 → Finset (Fin m)) (x y : Fin m) (p q : Fin 4) :
    full A x y p q = full A y x q p := by
  funext j
  unfold full update
  split_ifs <;> simp only [insert_comm]

lemma accept_after_update {u : Finset (Fin m) → ℝ} {k : Fin 4}
    (hx : ∀ j, x ∉ A j) (ht : ∀ j, u (A j) ≤ u (A k)) (p : Fin 4) :
    Accept u (update A x p) k := by
  have he (j : Fin 4) : (update A x p j).erase x = A j := by
    unfold update
    split
    · exact erase_insert (hx j)
    · exact erase_eq_of_notMem (hx j)
  intro j
  have h : u ((update A x p j).erase x) ≤ u ((update A x p k).erase x) := by
    rw [he,he]
    exact ht j
  by_cases hm : x ∈ update A x p k ∪ update A x p j
  · exact Or.inr ⟨x,hm,h⟩
  rw [mem_union,not_or] at hm
  rw [erase_eq_of_notMem hm.2,erase_eq_of_notMem hm.1] at h
  exact Or.inl h

lemma accept_child (hxy : x ≠ y) (hy : ∀ j, y ∉ A j) (hX : Tops v A x X) (p q i : Fin 4) :
    Accept (v i) (full A x y p q) (X p i) := by
  apply accept_after_update _ (hX p i)
  intro j
  unfold update
  split
  · exact fun h => hy j ((mem_insert.mp h).resolve_left hxy.symm)
  · exact hy j

lemma accept_unchanged {u : Finset (Fin m) → ℝ} {i p q : Fin 4}
    (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (ht : ∀ j, u (A j) ≤ u (A i)) (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q) :
    Accept u (full A x y p q) i := by
  intro j
  have hi : full A x y p q i = A i := by
    rw [full,update_other hiq,update_other hip]
  rw [hi]
  by_cases hj : j = p
  · subst j
    rw [full,update_other hpq,update,if_pos rfl]
    exact Or.inr ⟨x,mem_union_right _ (mem_insert_self ..),
      by rw [erase_insert (hx p),erase_eq_of_notMem (hx i)]; exact ht p⟩
  by_cases hj' : j = q
  · subst j
    rw [full,update,if_pos rfl,update_other hpq.symm]
    exact Or.inr ⟨y,mem_union_right _ (mem_insert_self ..),
      by rw [erase_insert (hy q),erase_eq_of_notMem (hy i)]; exact ht q⟩
  rw [full,update_other hj',update_other hj]
  exact Or.inl (ht j)

lemma blocked_of_values (hxy : x ≠ y) (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (ht : ∀ i j, v i (A j) ≤ v i (A i))
    (hX : Tops v A x X) (hY : Tops v A y Y) (hno : NoMatch v A x y) :
    Blocked X Y := by
  intro p q f hf h
  apply hno p q
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i => ?_⟩
  change Accept (v i) (full A x y p q) (f i)
  rcases h i with h|h|⟨hip,hiq,hpq,h⟩
  · rw [h]
    exact accept_child hxy hy hX p q i
  · rw [h,full_swap]
    exact accept_child hxy.symm hx hY q p i
  · rw [h]
    exact accept_unchanged hx hy (ht i) hip hiq hpq

lemma row_of_values (ht : ∀ i j, j ≠ i → v i (A j) < v i (A i))
    (hd : ∀ i, d i ≠ i)
    (hr : ∀ i j, j ≠ i → j ≠ d i → v i (A j) < v i (A (d i)))
    (hX : Tops v A x X) : Row d X := by
  constructor
  · intro p i hip
    by_cases h : X p i = p
    · exact Or.inr h
    left
    by_contra hne
    have hu := hX p i i
    rw [update_other hip,update_other h] at hu
    exact (ht i _ hne).not_ge hu
  · intro p
    by_cases h : X p p = p
    · exact Or.inl h
    right
    by_contra hne
    have hu := hX p p (d p)
    rw [update_other (hd p),update_other h] at hu
    exact (hr p _ h hne).not_ge hu

lemma from_values (hxy : x ≠ y) (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (ht : ∀ i j, j ≠ i → v i (A j) < v i (A i))
    (hd : ∀ i, d i ≠ i)
    (hr : ∀ i j, j ≠ i → j ≠ d i → v i (A j) < v i (A (d i)))
    (hX : Tops v A x X) (hY : Tops v A y Y) (hno : NoMatch v A x y) :
    Row d X ∧ Row d Y ∧ Blocked X Y := by
  refine ⟨row_of_values ht hd hr hX,row_of_values ht hd hr hY,
    blocked_of_values hxy hx hy ?_ hX hY hno⟩
  intro i j
  by_cases h : j = i
  · rw [h]
  exact (ht i j h).le

end EfCritical

open EfCritical in
theorem ef1_four_critical_completion {m : ℕ} (v : Fin 4 → Finset (Fin m) → ℝ)
    (A : Fin 4 → Finset (Fin m)) (x y : Fin m) (hxy : x ≠ y)
    (hx : ∀ j, x ∉ A j) (hy : ∀ j, y ∉ A j)
    (d : Fin 4 → Fin 4) (hd : ∀ i, d i ≠ i)
    (ht : ∀ i j, j ≠ i → v i (A j) < v i (A i))
    (hr : ∀ i j, j ≠ i → j ≠ d i → v i (A j) < v i (A (d i)))
    (X Y : Fin 4 → Fin 4 → Fin 4) (hX : Tops v A x X) (hY : Tops v A y Y)
    (a b : Fin 4 → Fin 4)
    (ha : ∀ p, 2 ≤ (Finset.univ.filter fun i => X p i = a p).card)
    (hb : ∀ p, 2 ≤ (Finset.univ.filter fun i => Y p i = b p).card)
    (h₁ : ¬ ∃ p, ∀ i, a i = p) (h₂ : ¬ ∃ p, ∀ i, b i = p)
    (hall : ∀ p, (∃ i, a i = p) ∨ ∃ i, b i = p) :
    ∃ p q : Fin 4, ∃ σ : Equiv.Perm (Fin 4), ∀ i, Accept (v i) (full A x y p q) (σ i) := by
  by_contra hn
  have hno : NoMatch v A x y := fun p q he => hn ⟨p,q,he⟩
  obtain ⟨hx',hy',h⟩ := from_values hxy hx hy ht hd hr hX hY hno
  exact (ef1_four_critical_rows d a b X Y hd hx' hy' h ha hb hall).elim h₁ h₂
