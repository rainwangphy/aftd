import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1MidpointTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer

/-!
# ef1_three_units_split

Topic: fair_division   Node: 938e0068d7dc

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For any positive number of natural-valued rows agreeing on empty, if the sum of widths of integer intervals containing their scores on each bundle is at most three, their disagreements admit the decomposition of ef1_midpoint_transfer.
-/

namespace EfLabels
open EfVacant Finset
variable {m n : ℕ}

lemma pairCost (d : Bag m → ℕ) (small : ∑ x, d x ≤ 3)
    {x y} (ne : x ≠ y) : d x + d y ≤ 3 := by
  have h := (sum_le_sum_of_subset (subset_univ ({x,y} : Finset (Bag m))) (f := d)).trans small
  simpa [ne] using h

lemma tripleCost (d : Bag m → ℕ) (small : ∑ x, d x ≤ 3)
    {x y z} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) : d x + (d y + d z) ≤ 3 := by
  have h := (sum_le_sum_of_subset (subset_univ ({x,y,z} : Finset (Bag m))) (f := d)).trans small
  simpa [a,b,c] using h

lemma fourthCost (d : Bag m → ℕ) (small : ∑ x, d x ≤ 3)
    {w x y z} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) (e : w ≠ x)
    (f : w ≠ y) (g : w ≠ z) : d w + (d x + (d y + d z)) ≤ 3 := by
  have h := (sum_le_sum_of_subset (subset_univ ({w,x,y,z} : Finset (Bag m))) (f := d)).trans small
  simpa [a,b,c,e,f,g] using h

lemma meet {x y : Bag m} (hy : y ≠ ∅) (sub : Short y x) : ¬ Disjoint x y := by
  intro dis
  exact hy (disjoint_self.mp (dis.mono_left (EfEnvelope.subshort sub)))

end EfLabels

open EfLabels EfVacant Finset in
theorem ef1_three_units_split {m n : ℕ} [NeZero n] (v : Fin n → Bag m → ℕ)
    (l d : Bag m → ℕ)
    (empty : ∀ i j, v i ∅ = v j ∅)
    (fit : ∀ i x, l x ≤ v i x ∧ v i x ≤ l x + d x)
    (small : ∑ x, d x ≤ 3) :
    ∃ U D c, Split v l U D c := by
  classical
  let B (x : Bag m) := ∃ i j, v i x ≠ v j x
  have pos (x) (hx : B x) : 1 ≤ d x := by
    obtain ⟨i,j,ne⟩ := hx
    have a := fit i x
    have b := fit j x
    omega
  have ne (x) (hx : B x) : x ≠ ∅ := by
    obtain ⟨i,j,h⟩ := hx
    rintro rfl
    exact h (empty i j)
  have pick (x) : ∃ i, ∀ j, v j x ≤ v i x := by
    obtain ⟨i,_,h⟩ := exists_max_image univ (fun i => v i x) univ_nonempty
    exact ⟨i,fun j => h j (mem_univ _)⟩
  choose p hp using pick
  have upper (x) (hx : B x) (e : d x = 1) : v (p x) x = l x + 1 := by
    obtain ⟨i,j,h⟩ := hx
    have a := hp x i
    have b := hp x j
    have f := fit (p x) x
    have fi := fit i x
    have fj := fit j x
    omega
  let W : Set (Bag m) := {x | B x ∧ d x = 1}
  have tiny (x) (h : x ∈ W) (i) : l x ≤ v i x ∧ v i x ≤ l x + 1 := by
    have he : d x = 1 := h.2
    simpa [he] using fit i x
  by_cases ok : ∀ x ∈ W, ∀ y ∈ W, Disjoint x y → l x = l y → ∀ i, v i x = v i y
  · let D : Set (Bag m) := {x | B x ∧ d x ≠ 1}
    have one {x y} (hx : x ∈ D) (hy : y ∈ D) : x = y := by
      by_contra h
      have a := pairCost d small h
      obtain ⟨u,b⟩ := hx
      obtain ⟨t,c⟩ := hy
      have := pos x u
      have := pos y t
      omega
    refine ⟨W,D,p,tiny,ok,?_,fun x _ i => hp x i,?_,?_⟩
    · intro x u t i j
      by_contra neq
      have bx : B x := ⟨i,j,neq⟩
      exact t ⟨bx,fun e => u ⟨bx,e⟩⟩
    · intro x hx y hy dis
      have h := one hx hy
      subst y
      exact (ne x hx.1 (disjoint_self.mp dis)).elim
    · exact fun _ hx _ hy _ => congrArg p (one hx hy)
  push Not at ok
  obtain ⟨x,hx,y,hy,dis,eq,k,diff⟩ := ok
  have xy : x ≠ y := fun e => diff (congrArg (v k) e)
  have dist : ∃ i j, i ≠ j ∧ (∀ t, v t x ≤ v i x) ∧ ∀ t, v t y ≤ v j y := by
    have mx := upper x hx.1 hx.2
    have my := upper y hy.1 hy.2
    have a := tiny x hx k
    have b := tiny y hy k
    rcases lt_or_gt_of_ne diff with h|h
    · have hk : k ≠ p x := by intro e; rw [e] at h; have := hp y (p x); omega
      exact ⟨p x,k,hk.symm,hp x,fun t => (hp y t).trans (by omega)⟩
    · have hk : k ≠ p y := by intro e; rw [e] at h; have := hp x (p y); omega
      exact ⟨k,p y,hk,fun t => (hp x t).trans (by omega),hp y⟩
  obtain ⟨i,j,ij,hi,hj⟩ := dist
  let D : Set (Bag m) := {x,y}
  let U : Set (Bag m) := {z | B z ∧ z ∉ D}
  let c := fun z => if z = x then i else j
  have dz (z) (hz : z ∈ U) : z ≠ x ∧ z ≠ y := by simpa [D] using hz.2
  have px := pos x hx.1
  have py := pos y hy.1
  have one {a b} (ha : a ∈ U) (hb : b ∈ U) : a = b := by
    by_contra h
    have t := fourthCost d small xy (dz b hb).1.symm (dz b hb).2.symm
      (dz a ha).1 (dz a ha).2 h
    have := pos a ha.1
    have := pos b hb.1
    omega
  have nx := ne x hx.1
  have ny := ne y hy.1
  refine ⟨U,D,c,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    have q := tripleCost d small xy (dz z hz).1.symm (dz z hz).2.symm
    have := pos z hz.1
    exact tiny z ⟨hz.1,by omega⟩
  · exact fun _ ha _ hb _ _ t => congrArg (v t) (one ha hb)
  · intro z u t a b
    by_contra e
    exact u ⟨⟨a,b,e⟩,t⟩
  · intro z hz a
    simp only [D,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · simpa [c] using hi a
    · simpa [c,xy.symm] using hj a
  · intro z hz r hr e
    simp only [D,Set.mem_insert_iff,Set.mem_singleton_iff] at hz hr
    rcases hz with rfl|rfl <;> rcases hr with rfl|rfl
    · exact (nx (disjoint_self.mp e)).elim
    · simpa [c,xy.symm] using ij
    · simpa [c,xy.symm] using ij.symm
    · exact (ny (disjoint_self.mp e)).elim
  · intro z hz r hr t
    simp only [D,Set.mem_insert_iff,Set.mem_singleton_iff] at hz hr
    rcases hz with rfl|rfl <;> rcases hr with rfl|rfl
    · rfl
    · exact (meet ny t dis).elim
    · exact (meet nx t dis.symm).elim
    · rfl
