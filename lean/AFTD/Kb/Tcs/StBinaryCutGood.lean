import AFTD.Prelude
import AFTD.Kb.Tcs.StBinaryRing
import AFTD.Kb.Tcs.StOrderedCutGain
import AFTD.Kb.Tcs.StBinaryChoice

/-!
# st_binary_cut_good

Topic: graphs   Node: 5b72a9d97ce8

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Compare arXiv:0903.4405 and arXiv:1607.04233 for the general relation between interlacement and circuit partitions. Experiment 103743.

Take a nonempty matching of path cuts with a label on each endpoint, each used label occurring twice. The first cut has labels k then 0. Each of the remaining k cuts carries some consecutive pair i,i+1 in the indicated orientation, in arbitrary position order. Nonsingularity of their binary inversion matrix implies STJoin.Good, including connectivity of the matched segments.
-/

open STBinary STJoin

theorem st_binary_cut_good {k : ℕ} (N b : ℕ)
    (p : Fin k → Bool → ℕ) (x : Fin k → Bool)
    (inj : Function.Injective (fun i => p i (x i)))
    (det : (invMatrix p x).det ≠ 0)
    (D : ℕ → ℕ → Prop) (f : ℕ → Fin (k+1))
    (sym : ∀ {u v}, D u v → D v u)
    (edge : ∀ {u v}, D u v → u ≤ N ∧ v ≤ N ∧ (u+1 = v ∨ v+1 = u))
    (single : ∀ {u v w}, D u v → D u w → v = w)
    (twice : ∀ u, Hit D u → {w | Hit D w ∧ f w = f u}.ncard = 2)
    (sites : ∀ t, D t (t+1) ↔ t = b ∨ ∃ i, t = b+1 + p i (x i))
    (base : (f b).val = k ∧ (f (b+1)).val = 0)
    (step : ∀ i, let t := b+1 + p i (x i)
      (f t).val = (if x i then i.val+1 else i.val) ∧
      (f (t+1)).val = (if x i then i.val else i.val+1)) : Good N D f := by
  classical
  have db := (sites b).mpr (.inl rfl)
  refine ⟨sym,edge,single,⟨b,b+1,db⟩,twice,?_⟩
  intro A az uncut join
  let v : ℕ → ZMod 2 := fun t => if min t N ∈ A then 1 else 0
  let u : ℕ → ZMod 2 := fun r =>
    if ∃ t ∈ A, Hit D t ∧ (f t).val = min r k then 1 else 0
  have station (t : ℕ) (h : Hit D t) (ltk : (f t).val ≤ k) : v t = u (f t).val := by
    obtain ⟨w,hw⟩ := h
    have ht : Hit D t := ⟨w,hw⟩
    simp only [v,u,min_eq_left (edge hw).1,min_eq_left ltk]
    have heq : (∃ i ∈ A, Hit D i ∧ (f i).val = (f t).val) ↔ t ∈ A := by
      constructor
      · rintro ⟨i,hi,hit,e⟩
        exact join i hi hit t ht (Fin.ext e)
      · exact fun ha => ⟨t,ha,ht,rfl⟩
    simp only [heq]
  have same (t : ℕ) (nd : ¬D t (t+1)) : v (t+1) = v t := by
    by_cases h : t < N
    · simp only [v,min_eq_left (show t+1 ≤ N by omega),min_eq_left h.le,uncut t h nd]
    · simp only [v,min_eq_right (show N ≤ t by omega),min_eq_right (show N ≤ t+1 by omega)]
  have before (t : ℕ) (le : t ≤ b) : v t = 1 := by
    induction t with
    | zero => simp [v,az]
    | succ t ih =>
      refine (same t ?_).trans (ih (by omega))
      intro h
      rcases (sites t).mp h with e|⟨i,e⟩ <;> omega
  let c := fun t => v (b+1 + t)
  have front : c 0 = u 0 := by
    simpa [c,base.2] using station (b+1) ⟨b,sym db⟩ (Nat.le_of_lt_succ (f _).isLt)
  have outside (t : ℕ) (ht : ∀ i, p i (x i) ≠ t) : c (t+1) = c t := by
    refine same (b+1 + t) ?_
    intro h
    rcases (sites _).mp h with e|⟨i,e⟩
    · omega
    · exact ht i (by omega)
  have last (t : ℕ) (ht : k ≤ t) : u (t+1) = u t := by
    simp only [u,min_eq_right ht,min_eq_right (show k ≤ t+1 by omega)]
  have pairs (i : Fin k) :
      c (p i (x i)) = (if x i then u (i.val+1) else u i.val) ∧
      c (p i (x i)+1) = (if x i then u i.val else u (i.val+1)) := by
    have atI := (sites (b+1 + p i (x i))).mpr (.inr ⟨i,rfl⟩)
    obtain ⟨h₁,h₂⟩ := step i
    have left := station _ ⟨_,atI⟩ (by rw [h₁]; split <;> omega)
    have right := station _ ⟨_,sym atI⟩ (by rw [h₂]; split <;> omega)
    rw [h₁] at left
    rw [h₂] at right
    cases hx : x i <;> simp only [hx, Bool.false_eq_true, if_false, if_true] at left right ⊢ <;>
      exact ⟨left,right⟩
  obtain ⟨cs,us⟩ := st_binary_ring p x inj det c u front outside last pairs
  have uk : v b = u k := by
    simpa [base.1] using station b ⟨_,db⟩ (Nat.le_of_lt_succ (f b).isLt)
  have start : c 0 = 1 := front.trans ((us k).symm.trans (uk.symm.trans (before b le_rfl)))
  intro t ht
  have vt : v t = 1 := by
    by_cases h : t ≤ b
    · exact before t h
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ t by omega)
      exact (cs a).trans start
  by_contra bad
  simp [v,min_eq_left ht,bad] at vt
