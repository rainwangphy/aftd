import AFTD.Prelude
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# pk_free_hole_tail_attachment_outside_short_arc

Topic: graphs   Node: 7a051dab1788

Provenance: helper lemma. OP-606, residual longest-hole route for arXiv:2610.36290, Conjecture 1.1. Experiment 44743.

In a graph with no induced path on k vertices, fix an induced k-cycle in cyclic order and an induced path on d vertices disjoint from it, with 1 ≤ d and d+1 < k. Only the final path vertex sees the cycle, and it has at least one cycle neighbor. This final vertex has a neighbor at an index at least d+1. Thus its attachments cannot all belong to the first d+1 vertices of the given cyclic ordering.
-/

namespace Op606Tail

private theorem arc_adj {k : ℕ} (a b : Fin k) (h₁ : a.val+1 < k+b.val) (h₂ : b.val+1 < k+a.val) :
    (SimpleGraph.cycleGraph k).Adj a b ↔ a.val+1=b.val ∨ b.val+1=a.val := by
  rw [SimpleGraph.cycleGraph_adj']
  rcases lt_trichotomy a b with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have ha : a.val < b.val := h
    omega
  · simp [Fin.sub_val_of_le (le_refl a)]
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have hb : b.val < a.val := h
    omega

theorem force {V : Type*} (G : SimpleGraph V) {k d : ℕ} (hd : 0 < d) (hk : d+1 < k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (p : SimpleGraph.pathGraph d ↪g G)
    (apart : ∀ i j, p i ≠ f j) (e : Fin d) (he : e.val+1=d)
    (onlyEnd : ∀ i j, G.Adj (p i) (f j) → i=e)
    (touch : ∃ j, G.Adj (p e) (f j)) :
    ∃ j : Fin k, d+1 ≤ j.val ∧ G.Adj (p e) (f j) := by
  classical
  by_contra! hn
  let S := Finset.univ.filter (fun j : Fin k => G.Adj (p e) (f j))
  have mem (j : Fin k) : j ∈ S ↔ G.Adj (p e) (f j) := by simp [S]
  have hS : S.Nonempty := by obtain ⟨j,hj⟩ := touch; exact ⟨j,(mem _).mpr hj⟩
  let a := S.max' hS
  have hA := (mem a).mp (S.max'_mem hS)
  have ha : a.val ≤ d := by by_contra! h; exact hn a h hA
  have hmax (j : Fin k) (h : G.Adj (p e) (f j)) : j.val ≤ a.val := Finset.le_max' S j ((mem j).mpr h)
  let idx (i : Fin k) : Fin k := ⟨a.val+(i.val-d),by have := i.isLt; omega⟩
  let F (i : Fin k) : V := if h : i.val < d then p ⟨i.val,h⟩ else f (idx i)
  have cross (i j : Fin k) (hi : i.val < d) (hj : d ≤ j.val) :
      G.Adj (p ⟨i.val,hi⟩) (f (idx j)) ↔ i.val+1 = j.val := by
    constructor
    · intro h
      have h₁ := congrArg Fin.val (onlyEnd _ _ h)
      have h₂ := hmax _ (by rwa [← onlyEnd _ _ h])
      change i.val = e.val at h₁
      change a.val + (j.val-d) ≤ a.val at h₂
      omega
    · intro h
      have hi' : (⟨i.val,hi⟩ : Fin d) = e := Fin.ext (by change i.val=e.val; omega)
      have hj' : idx j = a := Fin.ext (by change a.val+(j.val-d)=a.val; omega)
      rwa [hi',hj']
  have inj : Function.Injective F := by
    intro i j h
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp only [F,dif_pos hi,dif_pos hj] at h
      exact Fin.ext (congrArg (fun z : Fin d => z.val) (p.injective h))
    · simp only [F,dif_pos hi,dif_neg hj] at h
      exact (apart _ _ h).elim
    · simp only [F,dif_neg hi,dif_pos hj] at h
      exact (apart _ _ h.symm).elim
    · simp only [F,dif_neg hi,dif_neg hj] at h
      have h₁ := congrArg Fin.val (f.injective h)
      change a.val+(i.val-d)=a.val+(j.val-d) at h₁
      exact Fin.ext (by omega)
  apply hp
  refine ⟨{ toFun := F, inj' := inj, map_rel_iff' := ?_ }⟩
  intro i j
  change G.Adj (F i) (F j) ↔ (SimpleGraph.pathGraph k).Adj i j
  rw [SimpleGraph.pathGraph_adj]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp only [F,dif_pos hi,dif_pos hj,p.map_rel_iff,SimpleGraph.pathGraph_adj]
  · simp only [F,dif_pos hi,dif_neg hj,cross i j hi (by omega)]
    omega
  · simp only [F,dif_neg hi,dif_pos hj]
    rw [G.adj_comm,cross j i hj (by omega)]
    omega
  · simp only [F,dif_neg hi,dif_neg hj,f.map_rel_iff]
    have hir := i.isLt
    have hjr := j.isLt
    rw [arc_adj _ _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)]
    dsimp [idx]
    omega

end Op606Tail

theorem pk_free_hole_tail_attachment_outside_short_arc {V : Type*} (G : SimpleGraph V) {k d : ℕ}
    (hd : 0 < d) (hk : d+1 < k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (p : SimpleGraph.pathGraph d ↪g G) (apart : ∀ i j, p i ≠ f j)
    (e : Fin d) (he : e.val+1=d) (onlyEnd : ∀ i j, G.Adj (p i) (f j) → i=e)
    (touch : ∃ j, G.Adj (p e) (f j)) :
    ∃ j : Fin k, d+1 ≤ j.val ∧ G.Adj (p e) (f j) := by
  exact Op606Tail.force G hd hk hp f p apart e he onlyEnd touch
