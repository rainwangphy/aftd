import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourEqualLayerSecretive
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_omission_criterion

Topic: fair_division   Node: ad230414130d

Provenance: helper lemma. Conditional reduction for ef1_four_agents_six_items, OP-4560. The six-item premise at n = 3 has computational evidence only. The proof covers the implication for any m and n.

Consider any four real set valuations. For each omitted agent s, consider whether the three remaining agents have a partition into four slots of size at most three such that they can be assigned distinct acceptable unreserved slots after every reservation. Acceptability is EF1 against all four slots using one deletion total per comparison. Suppose that whenever this fails there are item sets K contained in H with the following properties, all relative to the remaining three agents. H has a fixed size n independent of s and consists of the singleton items valued above empty by someone. Two agents together like all of H, where liking means strictly above empty. For x in K nobody likes any pair consisting of x and an item outside H. For each x in H outside K two distinct agents each like some such pair. For every x in K some agent does not like x. One agent likes every singleton in K and a different agent likes at least one. Then the four agents admit a complete EF1 allocation.
-/

namespace EfOmit
open EfBalanced Finset

abbrev Profile (m : ℕ) := Fin 4 → Finset (Fin m) → ℝ
variable {m : ℕ}

def High (v : Profile m) (i : Fin 4) (x : Fin m) := v i ∅ < v i {x}

def Mixed (v : Profile m) (H : Finset (Fin m)) (i : Fin 4) (x : Fin m) :=
  ∃ y, y ∉ H ∧ v i ∅ < v i {x,y}

structure Pattern (v : Profile m) (n : ℕ) (s : Fin 4) (H K : Finset (Fin m)) : Prop where
  size : H.card = n
  upper : ∀ i, i ≠ s → ∀ x, High v i x → x ∈ H
  cover : ∃ i j, i ≠ s ∧ j ≠ s ∧ ∀ x ∈ H, High v i x ∨ High v j x
  sub : K ⊆ H
  quiet : ∀ x ∈ K, ∀ i, i ≠ s → ¬ Mixed v H i x
  loud : ∀ x ∈ H, x ∉ K → ∃ i j, i ≠ j ∧ i ≠ s ∧ j ≠ s ∧ Mixed v H i x ∧ Mixed v H j x
  reject : ∀ x ∈ K, ∃ i, i ≠ s ∧ ¬ High v i x
  popular : ∃ i j, i ≠ j ∧ i ≠ s ∧ j ≠ s ∧ (∀ x ∈ K, High v i x) ∧ ∃ x ∈ K, High v j x

def Exception (v : Profile m) (n : ℕ) (s : Fin 4) := ∃ H K, Pattern v n s H K

lemma fourth (i j k : Fin 4) : ∃ s : Fin 4, i ≠ s ∧ j ≠ s ∧ k ≠ s := by
  exact (show ∀ i j k : Fin 4, ∃ s : Fin 4, i ≠ s ∧ j ≠ s ∧ k ≠ s
    from by decide +kernel) i j k

lemma impossible (v : Profile m) (n : ℕ) : ¬ ∀ s, Exception v n s := by
  intro h
  unfold Exception at h
  choose H K h using h
  obtain ⟨a,b,_,_,hab⟩ := (h 0).cover
  have upper (i : Fin 4) (x) (hx : High v i x) : x ∈ H 0 := by
    obtain ⟨s,ha,hb,hi⟩ := fourth a b i
    have sub : H 0 ⊆ H s := by
      intro y hy
      exact (hab y hy).elim ((h s).upper a ha y) ((h s).upper b hb y)
    have eq : H 0 = H s := eq_of_subset_of_card_le sub (by rw [(h s).size,(h 0).size])
    rw [eq]
    exact (h s).upper i hi x hx
  have same (s) : H s = H 0 := by
    refine eq_of_subset_of_card_le ?_ (by rw [(h s).size,(h 0).size])
    intro x hx
    obtain ⟨i,j,_,_,hc⟩ := (h s).cover
    exact (hc x hx).elim (upper i x) (upper j x)
  have mono (s t : Fin 4) : K s ⊆ K t := by
    intro x hx
    have hxt : x ∈ H t := by
      rw [same t,← same s]
      exact (h s).sub hx
    by_contra hn
    obtain ⟨i,j,hij,_,_,hi,hj⟩ := (h t).loud x hxt hn
    rw [same t,← same s] at hi hj
    by_cases e : i = s
    · exact (h s).quiet x hx j (fun hjs => hij (e.trans hjs.symm)) hj
    exact (h s).quiet x hx i e hi
  obtain ⟨i,_,_,_,_,hi,_⟩ := (h 0).popular
  obtain ⟨j,k,hjk,hji,hki,hj,x,hx,hk⟩ := (h i).popular
  obtain ⟨s,his,hjs,hks⟩ := fourth i j k
  obtain ⟨l,hl,hlx⟩ := (h s).reject x (mono i s hx)
  have split : l = i ∨ l = j ∨ l = k := by
    exact (show ∀ i j k s l : Fin 4, j ≠ k → j ≠ i → k ≠ i → i ≠ s → j ≠ s → k ≠ s →
      l ≠ s → l = i ∨ l = j ∨ l = k from by decide +kernel) i j k s l hjk hji hki his hjs hks hl
  rcases split with rfl|rfl|rfl
  · exact hlx (hi x (mono _ _ hx))
  · exact hlx (hj x hx)
  exact hlx hk

def Others (v : Profile m) (s : Fin 4) : Values m := fun i => v (Equiv.swap 0 s i.succ)

def Short (w : Values m) := ∃ B : Slots m, Split B ∧ (∀ p, (B p).card ≤ 3) ∧ Ready w B

end EfOmit

open EfOmit EfBalanced in
theorem ef1_four_omission_criterion {m n : ℕ} (v : Fin 4 → Finset (Fin m) → ℝ)
    (h : ∀ s, ¬ Short (Others v s) → Exception v n s) :
    ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  classical
  obtain ⟨s,hs⟩ := not_forall.mp (impossible v n)
  have short : Short (Others v s) := Classical.byContradiction fun hn => hs (h s hn)
  obtain ⟨B,hB,_,hready⟩ := short
  have good : Supported (Others v s) := ⟨B,hB,hready⟩
  let σ := Equiv.swap (0 : Fin 4) s
  obtain ⟨r,hr⟩ := realize (v ∘ σ) good
  refine ⟨σ ∘ r,fun i j => ?_⟩
  obtain ⟨p,rfl⟩ := σ.surjective i
  obtain ⟨q,rfl⟩ := σ.surjective j
  simpa only [Function.comp_apply,σ.injective.eq_iff] using hr p q
