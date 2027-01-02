import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_ordered_gap_vote

Topic: combinatorics   Node: f9b48bab2d5d

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Let O be a nonempty pool of labels in Fin n. Let W p A be a predicate of a word p and a pool A. For every word p, suppose O wins, for every subset A of O the predicate W p A holds iff W p (O ∖ A) fails, and whenever A ⊆ O and B ⊆ O ∖ A at least one of A, B, O ∖ (A ∪ B) wins at p. Suppose any two winning subsets of O at the same word intersect. For all words p,q and subsets A of O, whenever p,q agree in order on A and agree in order on O ∖ A, suppose W p A ↔ W q A. Then there is x ∈ O such that for every p and every A ⊆ O with W p A, x ∈ A.
-/

set_option maxHeartbeats 1200000

namespace UGapChoice
open Finset UBound
open scoped Classical
noncomputable section
variable {n : ℕ}

-- Split a smallest winner at one of its elements. Its complement loses
-- by the binary rule and its proper remainder loses by minimality.
lemma principal (O : Pool n) (V : Pool n → Prop)
    (full : V O) (binary : ∀ A ⊆ O, V A ↔ ¬ V (O \ A))
    (parts : ∀ A ⊆ O, ∀ B ⊆ O \ A, V A ∨ V B ∨ V (O \ (A ∪ B)))
    (meet : ∀ A ⊆ O, ∀ B ⊆ O, V A → V B → (A ∩ B).Nonempty) :
    ∃ x ∈ O, ∀ A ⊆ O, V A ↔ x ∈ A := by
  let F := O.powerset.filter V
  have start : O ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),full⟩
  obtain ⟨S,hS,least⟩ := F.exists_min_image Finset.card ⟨O,start⟩
  obtain ⟨so,win⟩ := mem_filter.mp hS
  have sub : S ⊆ O := mem_powerset.mp so
  obtain ⟨x,hx⟩ := meet S sub O (Subset.refl _) win full
  obtain ⟨xs,xo⟩ := mem_inter.mp hx
  have one : ({x} : Pool n) ⊆ O := singleton_subset_iff.mpr xo
  have rest : S.erase x ⊆ O \ {x} := by
    intro y hy
    obtain ⟨ne,ys⟩ := mem_erase.mp hy
    exact mem_sdiff.mpr ⟨sub ys, fun h => ne (mem_singleton.mp h)⟩
  have single : V {x} := by
    rcases parts _ one _ rest with h | h | h
    · exact h
    · have mem : S.erase x ∈ F :=
        mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans rest sdiff_subset),h⟩
      exact ((not_lt_of_ge (least _ mem)) (card_erase_lt_of_mem xs)).elim
    · rw [singleton_union,insert_erase xs] at h
      exact ((binary S sub).mp win h).elim
  have hits (A : Pool n) (ao : A ⊆ O) (va : V A) : x ∈ A := by
    obtain ⟨y,hy⟩ := meet _ one A ao single va
    obtain ⟨ys,ya⟩ := mem_inter.mp hy
    rwa [← mem_singleton.mp ys]
  refine ⟨x,xo,?_⟩
  intro A ao
  refine ⟨hits A ao,fun xa => (binary A ao).mpr ?_⟩
  intro bad
  exact (mem_sdiff.mp (hits _ sdiff_subset bad)).2 xa

-- A cut separates the two proposed choices and the two swapped labels
-- simultaneously. The swapped labels need not themselves be in O.
lemma separate {O : Pool n} {x y u v : Fin n}
    (hx : x ∈ O) (xy : x ≠ y) (uv : u ≠ v) :
    ∃ A ⊆ O, x ∈ A ∧ y ∉ A ∧ (u ∉ A ∨ v ∉ A) ∧ (u ∉ O \ A ∨ v ∉ O \ A) := by
  have cut (a b : Fin n) (ab : a ≠ b) (xb : x ≠ b) (ya : y ≠ a) :
      ∃ A ⊆ O, x ∈ A ∧ y ∉ A ∧ b ∉ A ∧ a ∉ O \ A := by
    let A := O.filter fun w => w = x ∨ w = a
    refine ⟨A,filter_subset _ _,mem_filter.mpr ⟨hx,Or.inl rfl⟩,?_,?_,?_⟩
    · intro h
      exact ya ((mem_filter.mp h).2.resolve_left xy.symm)
    · intro h
      exact ab.symm ((mem_filter.mp h).2.resolve_left xb.symm)
    intro h
    obtain ⟨ao,an⟩ := mem_sdiff.mp h
    exact an (mem_filter.mpr ⟨ao,Or.inr rfl⟩)
  have orient : (x ≠ v ∧ y ≠ u) ∨ (x ≠ u ∧ y ≠ v) := by
    by_cases xu : x = u
    · subst u
      exact Or.inl ⟨uv,xy.symm⟩
    by_cases yv : y = v
    · subst v
      exact Or.inl ⟨xy,uv.symm⟩
    exact Or.inr ⟨xu,yv⟩
  rcases orient with h | h
  · obtain ⟨A,ao,xa,yn,vn,un⟩ := cut u v uv h.1 h.2
    exact ⟨A,ao,xa,yn,Or.inr vn,Or.inl un⟩
  obtain ⟨A,ao,xa,yn,un,vn⟩ := cut v u uv.symm h.1 h.2
  exact ⟨A,ao,xa,yn,Or.inl un,Or.inr vn⟩

lemma compare_swap {i j : Fin n} (adj : i.val+1 = j.val) (a b : Fin n)
    (h : (a ≠ i ∧ b ≠ i) ∨ (a ≠ j ∧ b ≠ j)) :
    a.val < b.val ↔ (Equiv.swap i j a).val < (Equiv.swap i j b).val := by
  rw [Equiv.swap_apply_def,Equiv.swap_apply_def]
  split_ifs <;> omega

lemma same_swap (p : Word n) {i j : Fin n} (adj : i.val+1 = j.val)
    {A : Pool n} (h : p i ∉ A ∨ p j ∉ A) :
    Same p (p * Equiv.swap i j) A := by
  intro x hx y hy
  have avoid (k : Fin n) (hk : p k ∉ A) : p.symm x ≠ k ∧ p.symm y ≠ k := by
    constructor
    · intro eq
      apply hk
      rwa [← eq,p.apply_symm_apply]
    · intro eq
      apply hk
      rwa [← eq,p.apply_symm_apply]
  exact compare_swap adj (p.symm x) (p.symm y) (h.imp (avoid i) (avoid j))

lemma uniformChoice {α : Type} (hn : 0 < n) (c : Word n → α)
    (step : ∀ p : Word n, ∀ i j : Fin n, i.val+1 = j.val → c p = c (p * Equiv.swap i j))
    (p : Word n) : c 1 = c p := by
  cases n with
  | zero => omega
  | succ m =>
    refine Submonoid.induction_of_closure_eq_top_right
      (motive := fun q : Word (m+1) => c 1 = c q)
      (Equiv.Perm.mclosure_swap_castSucc_succ m) p rfl ?_
    rintro q _ ⟨i,rfl⟩ ih
    exact ih.trans (step q i.castSucc i.succ rfl)

end
end UGapChoice

open UBound Finset

theorem ulam_ordered_gap_vote {n : ℕ} (O : Pool n) (ne : O.Nonempty)
    (W : Word n → Pool n → Prop) (full : ∀ p, W p O)
    (binary : ∀ p, ∀ A ⊆ O, W p A ↔ ¬ W p (O \ A))
    (parts : ∀ p, ∀ A ⊆ O, ∀ B ⊆ O \ A, W p A ∨ W p B ∨ W p (O \ (A ∪ B)))
    (meet : ∀ p, ∀ A ⊆ O, ∀ B ⊆ O, W p A → W p B → (A ∩ B).Nonempty)
    (ord : ∀ p q, ∀ A ⊆ O, Same p q A → Same p q (O \ A) → (W p A ↔ W q A)) :
    ∃ x ∈ O, ∀ p, ∀ A ⊆ O, W p A → x ∈ A := by
  choose c mem pick using fun p =>
    UGapChoice.principal O (W p) (full p) (binary p) (parts p) (meet p)
  have step (p : Word n) (i j : Fin n) (adj : i.val+1 = j.val) :
      c p = c (p * Equiv.swap i j) := by
    by_contra diff
    have uv : p i ≠ p j := p.injective.ne (by omega)
    obtain ⟨A,ao,xa,yn,ab,co⟩ := UGapChoice.separate (mem p) diff uv
    have eq := ord p (p * Equiv.swap i j) A ao
      (UGapChoice.same_swap p adj ab) (UGapChoice.same_swap p adj co)
    exact yn ((pick _ A ao).mp (eq.mp ((pick p A ao).mpr xa)))
  obtain ⟨z,_⟩ := ne
  have hn : 0 < n := Nat.zero_lt_of_lt z.isLt
  refine ⟨c 1,mem 1,?_⟩
  intro p A ao win
  rw [UGapChoice.uniformChoice hn c step p]
  exact (pick p A ao).mp win
