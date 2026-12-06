import AFTD.Prelude

/-!
# positive_early_nested_terminal_incidence_suffices

Topic: graphs   Node: 2f981d4ba91c

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

When at least two terminal labels are present and all singleton hulls give the same observation, signed two-time terminal-incidence counts with at least two early terminals imply every signed count.
-/

open Finset
namespace TerminalPositive
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def count (f : Finset I → ℕ) (b : I → ℚ) (k l u w : ℕ) : ℚ :=
  ∑ T∈(univ : Finset I).powersetCard l,if f T=w then
    ∑ S∈T.powersetCard k,if f S=u then ∑ i∈S,b i else 0 else 0

private theorem diag (f : Finset I → ℕ) (b : I → ℚ) (l w : ℕ) :
    count f b l l w w = ∑ T∈(univ : Finset I).powersetCard l,
       if f T=w then ∑ i∈T,b i else 0 := by
  unfold count
  apply sum_congr rfl; intro T hT
  have e : T.powersetCard l={T} := (mem_powersetCard.mp hT).2 ▸ powersetCard_self T
  by_cases h:f T=w <;> simp [e,h]

theorem singleton (f : Finset I → ℕ) (b : I → ℚ) (h : ℕ)
    (one : ∀ i,f {i}=h) (l u w : ℕ) :
    count f b 1 l u w = if u=h then count f b l l w w else 0 := by
  rw [diag,count]
  have run (T : Finset I) : (∑ S∈T.powersetCard 1,if f S=u then ∑ i∈S,b i else 0)=
      if u=h then ∑ i∈T,b i else 0 := by
    rw [powersetCard_one]
    simp [one,eq_comm (a:=h) (b:=u),sum_ite_irrel]
  simp_rw [run]
  split_ifs with eq <;> simp_all

theorem total (f : Finset I → ℕ) (b : I → ℚ) (h : ℕ) (one : ∀ i,f {i}=h) :
    count f b 1 1 h h=count f b (Fintype.card I) (Fintype.card I) (f univ) (f univ) := by
  rw [diag,diag]
  change _ = ∑ T∈(univ : Finset I).powersetCard univ.card,_
  rw [powersetCard_self,powersetCard_one]
  simp [one]

end TerminalPositive

open Finset TerminalPositive in
theorem positive_early_nested_terminal_incidence_suffices
    {I : Type*} [Fintype I] [DecidableEq I] (size : 2≤Fintype.card I)
    (f : Finset I → ℕ) (b : I → ℚ) (h : ℕ) (one : ∀ i,f {i}=h)
    (positive : ∀ k l u w,2≤k → count f b k l u w=0) :
    ∀ k l u w,count f b k l u w=0 := by
  intro k l u w
  rcases k with _|k
  · simp [count]
  rcases k with _|k
  · rw [singleton f b h one]
    split_ifs with hut
    · rcases l with _|l
      · simp [count]
      rcases l with _|l
      · by_cases eq : w=h
        · subst w; rw [total f b h one]; exact positive _ _ _ _ size
        · rw [singleton f b h one,if_neg eq]
      · exact positive _ _ _ _ (by omega)
    · rfl
  · exact positive _ _ _ _ (by omega)
