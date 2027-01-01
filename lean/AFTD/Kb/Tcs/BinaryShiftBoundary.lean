import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryShiftGraphBounds

/-!
# binary_shift_boundary

Topic: graphs   Node: 57af835bbb46

Provenance: helper lemma. OP-4818, Conjecture 1.2 and Problem 3.1 of arXiv:2612.48394, https://arxiv.org/pdf/2612.48394#page=4. Theorem 2.1 establishes the bound for paths on eight vertices. The proposed bound for all larger orders is a conjecture. Boundary estimate for the binary shift construction.

In the graph on binary words of positive length d let S be a set of centers. There are sets D, P and Q such that D contains the closed neighborhoods of S and has size at most five times the size of S, and the sizes of P and Q sum to at most three times the size of S. Every forward shift from outside D into D lands in P or starts in Q.
-/

namespace BinaryShift

variable {d : ℕ}

def flipFirst (s : Word d) : Word d :=
  fun i => if i.val = 0 then (if firstBit s = 0 then 1 else 0) else s i

theorem sharedStep (hd : 0 < d) {s x : Word d} {a b : Fin 2}
    (ne : s ≠ x) (e : step s a = step x b) : flipFirst s = x := by
  have bits : firstBit s ≠ firstBit x := by
    intro h
    apply ne
    calc
      s = prestep (step s a) (firstBit s) := (prestep_step s a).symm
      _ = prestep (step x b) (firstBit x) := by rw [e,h]
      _ = x := prestep_step x b
  funext i
  by_cases hi : i.val = 0
  · have flip : ∀ j k : Fin 2, j ≠ k → (if j = 0 then 1 else 0) = k := by decide
    rw [flipFirst, if_pos hi, flip _ _ bits, firstBit, dif_pos hd]
    exact congrArg x (Fin.ext hi.symm)
  have hs := congrFun (prestep_step s a) i
  have hx := congrFun (prestep_step x b) i
  rw [prestep, if_neg hi, e] at hs
  rw [prestep, if_neg hi] at hx
  rw [flipFirst, if_neg hi]
  exact hs.symm.trans hx

theorem boundary (hd : 0<d) (S : Finset (Word d)) :
    ∃ D P Q : Finset (Word d), D.card ≤ 5*S.card ∧ P.card + Q.card ≤ 3*S.card ∧
      (∀ v∈S, ∀ z, v=z ∨ (graph d).Adj v z → z∈D) ∧
      (∀ x, x∉D → ∀ b, step x b ∈ D → step x b ∈ P ∨ x ∈ Q) := by
  let D := Finset.univ.filter (fun z : Word d => ∃ v∈S, v=z ∨ (graph d).Adj v z)
  let P := S.biUnion (fun v => Finset.univ.image (prestep v))
  let Q := S.image flipFirst
  have inside (v : Word d) (hv : v∈S) (z : Word d)
      (e : v=z ∨ (graph d).Adj v z) : z∈D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,e⟩
  refine ⟨D,P,Q,?_,?_,inside,?_⟩
  · obtain ⟨C,small,contains⟩ := cover S
    refine (Finset.card_le_card ?_).trans small
    intro z hz
    obtain ⟨v,hv,e⟩ := (Finset.mem_filter.mp hz).2
    exact contains v hv z e
  · have hp : P.card ≤ S.card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro v _
      calc
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
        _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]
    have hq : Q.card ≤ S.card := Finset.card_image_le
    omega
  intro x hx b hy
  obtain ⟨s,hs,e⟩ := (Finset.mem_filter.mp hy).2
  have ne : s ≠ x := fun eq => hx (inside s hs x (.inl eq))
  rcases e with rfl | adj
  · exact (hx (inside _ hs x ((step_adj x b).imp Eq.symm SimpleGraph.Adj.symm))).elim
  rcases adj with ⟨_, ⟨a,h⟩ | ⟨a,h⟩⟩
  · exact .inr (Finset.mem_image.mpr ⟨s,hs,sharedStep hd ne h⟩)
  left
  refine Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_image.mpr
    ⟨firstBit (step x b), Finset.mem_univ _, ?_⟩⟩
  rw [← h, prestep_step]

end BinaryShift

theorem binary_shift_boundary (d : ℕ) (hd : 0 < d) (S : Finset (BinaryShift.Word d)) :
    ∃ D P Q : Finset (BinaryShift.Word d), D.card ≤ 5*S.card ∧ P.card + Q.card ≤ 3*S.card ∧
      (∀ v∈S, ∀ z, v=z ∨ (BinaryShift.graph d).Adj v z → z∈D) ∧
      (∀ x, x∉D → ∀ b, BinaryShift.step x b ∈ D → BinaryShift.step x b ∈ P ∨ x ∈ Q) := by
  exact BinaryShift.boundary hd S
