import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIsSplitHypergraph
import AFTD.Kb.Tcs.MatroidIsBasisSequence
import AFTD.Kb.Tcs.MatroidReachableIn
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.MatroidSymmetricExchangeStep

/-!
# op_3030_exchange_distance_lower_example

Topic: combinatorics   Node: c0a73384b06a

Provenance: original. Related work: arXiv:2612.05473 (Exchange distance of basis sequences in split matroids), Section 6 (i): lower bound (k-1)r for the best possible bound, from cyclic shifts of disjoint bases of a uniform matroid (stated in the list entry, not proved in the paper).

For all natural numbers k and r with 2 ≤ k and 1 ≤ r there exist a matroid M : Matroid (Fin (k * r)) and X Y : Fin k → Set (Fin (k * r)) such that matroid_is_split_hypergraph M, every base B of M has B.ncard = r, matroid_is_basis_sequence M X, matroid_is_basis_sequence M Y, {i : Fin k | e ∈ X i}.ncard = {i : Fin k | e ∈ Y i}.ncard for every e, and every m : ℕ with matroid_reachable_in M m X Y satisfies (k - 1) * r ≤ m.
-/

namespace SplitRotation

variable {α : Type} [Finite α] {k : ℕ}

theorem uniform {r : ℕ} (ex : ∃ B : Set α, B.ncard = r) :
    ∃ M : Matroid α, matroid_is_split_hypergraph M ∧ ∀ B, M.IsBase B ↔ B.ncard = r := by
  have exch : Matroid.ExchangeProperty (fun B : Set α => B.ncard = r) := by
    intro X Y hX hY a ha
    have hn : ¬ Y ⊆ X := by
      intro h
      have he : Y = X := Set.eq_of_subset_of_ncard_le h (le_of_eq (hX.trans hY.symm))
      exact ha.2 (he.symm ▸ ha.1)
    obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hn
    refine ⟨b, ⟨hb, hb'⟩, ?_⟩
    change (insert b (X \ {a})).ncard = r
    rw [Set.ncard_insert_of_notMem (fun h => hb' h.1),
      Set.ncard_sdiff_singleton_add_one ha.1, hX]
  let M := Matroid.ofIsBaseOfFinite (Set.finite_univ (α := α)) (fun B => B.ncard = r)
    ex exch (fun B _ => Set.subset_univ B)
  have hr : r ≤ M.E.ncard := by
    obtain ⟨B,hB⟩ := ex
    rw [← hB]
    exact Set.ncard_le_ncard (Set.subset_univ B)
  refine ⟨M, ⟨inferInstance, 0, fun _ => M.E, fun _ => Set.Subset.rfl,
    fun i j h => absurd (Fin.ext (by have := i.2; have := j.2; omega)) h,
    by ext e; exact ⟨fun h => (Set.mem_iUnion.mp h).choose_spec, fun h => Set.mem_iUnion.mpr ⟨0, h⟩⟩, ?_,
    ⟨r, 0, Fin.elim0, Fin.elim0, hr, fun l => l.elim0, fun l => l.elim0,
      fun l => l.elim0, ?_⟩, fun i h => absurd (Fin.ext (by have := i.2; simp)) h⟩, fun _ => Iff.rfl⟩
  · intro B h
    simp [Matroid.restrict_ground_eq_self, Set.inter_eq_self_of_subset_left h]
  · intro B h
    rw [Matroid.restrict_ground_eq_self]
    exact ⟨fun hb => ⟨hb, fun l => l.elim0⟩, fun hb => hb.1⟩

def credit (a : α → Fin k) (i : Fin k) (e : α) := if i < a e then 1 else (0 : ℕ)

noncomputable def score (a : α → Fin k) (i : Fin k) (B : Set α) : ℕ :=
  ∑ e ∈ B.toFinite.toFinset, credit a i e

noncomputable def total (a : α → Fin k) (X : Fin k → Set α) : ℕ :=
  ∑ i, score a i (X i)

theorem swap (a : α → Fin k) (i : Fin k) {B : Set α} {x y : α}
    (hx : x ∈ B) (hy : y ∉ B) :
    score a i (insert y (B \ {x})) + credit a i x = score a i B + credit a i y := by
  classical
  have add (C : Set α) (z : α) (hz : z ∉ C) :
      score a i (insert z C) = credit a i z + score a i C := by
    have eq : (insert z C).toFinite.toFinset = insert z C.toFinite.toFinset := by
      ext; simp
    unfold score
    rw [eq, Finset.sum_insert (by simpa using hz)]
  have h := add (B \ {x}) x (by simp)
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at h
  rw [add _ _ (fun h => hy h.1), h]
  omega

theorem step (a : α → Fin k) {M : Matroid α} {X Z : Fin k → Set α}
    (h : matroid_symmetric_exchange_step M X Z) : total a Z ≤ total a X + 1 := by
  classical
  obtain ⟨i,j,x,y,hij,hx,hy,_,_,hi,hj,hrest⟩ := h
  have si := swap a i hx.1 hy.2
  have sj := swap a j hy.1 hx.2
  rw [← hi] at si
  rw [← hj] at sj
  have gain : credit a i y + credit a j x ≤ credit a i x + credit a j y + 1 := by
    unfold credit
    split_ifs <;> omega
  have hj' : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  have rest : ∑ t ∈ (Finset.univ.erase i).erase j, score a t (Z t) =
      ∑ t ∈ (Finset.univ.erase i).erase j, score a t (X t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨htj,hti,_⟩ := by simpa only [Finset.mem_erase] using ht
    rw [hrest t hti htj]
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj',
    rest, ← Finset.sum_erase_add Finset.univ (fun t => score a t (X t)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun t => score a t (X t)) hj']
  omega

theorem trajectory (a : α → Fin k) {M : Matroid α} {X Y : Fin k → Set α}
    {m : ℕ} (p : matroid_reachable_in M m X Y) : total a Y ≤ total a X + m := by
  obtain ⟨s,h0,hm,_,hs⟩ := p
  have bound (t : ℕ) (ht : t ≤ m) : total a (s ⟨t, by omega⟩) ≤ total a X + t := by
    induction t with
    | zero =>
      change total a (s 0) ≤ total a X + 0
      rw [h0, Nat.add_zero]
    | succ t ih =>
      exact (step a (hs ⟨t, ht⟩)).trans (Nat.add_le_add_right (ih (by omega)) 1)
  rw [← hm]
  exact bound m le_rfl

theorem block_score (a : α → Fin k) (i j : Fin k) :
    score a i {e | a e = j} = if i < j then {e | a e = j}.ncard else 0 := by
  let B := {e | a e = j}
  have eq : score a i B = ∑ _e ∈ B.toFinite.toFinset, if i < j then 1 else (0 : ℕ) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have h : a e = j := by simpa [B] using he
    simp [credit, h]
  rw [eq, Set.ncard_eq_toFinset_card B]
  split <;> simp_all only [if_true, if_false, Finset.sum_const, smul_eq_mul, mul_one, mul_zero]

end SplitRotation

open SplitRotation

theorem op_3030_exchange_distance_lower_example (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ (M : Matroid (Fin (k * r))) (X Y : Fin k → Set (Fin (k * r))),
      matroid_is_split_hypergraph M ∧ (∀ B, M.IsBase B → B.ncard = r) ∧
      matroid_is_basis_sequence M X ∧ matroid_is_basis_sequence M Y ∧
      (∀ e, {i : Fin k | e ∈ X i}.ncard = {i : Fin k | e ∈ Y i}.ncard) ∧
      ∀ m, matroid_reachable_in M m X Y → (k - 1) * r ≤ m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let a : Fin ((n + 1) * r) → Fin (n + 1) := fun e => (finProdFinEquiv.symm e).1
  let X := fun i => {e | a e = i}
  let Y := fun i => X (finRotate (n + 1) i)
  have card (i) : (X i).ncard = r := by
    let f := fun j : Fin r => finProdFinEquiv (i,j)
    have eq : X i = f '' Set.univ := by
      ext e
      constructor
      · intro h
        change a e = i at h
        refine ⟨(finProdFinEquiv.symm e).2, Set.mem_univ _, ?_⟩
        dsimp [f]
        rw [← h]
        exact finProdFinEquiv.apply_symm_apply e
      · rintro ⟨j,_,rfl⟩
        exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
    have hf : Function.Injective f := by
      intro u v h
      exact congrArg Prod.snd (finProdFinEquiv.injective h)
    rw [eq, Set.ncard_image_of_injective _ hf]
    simp [Set.ncard_univ]
  obtain ⟨M, hM, bases⟩ := SplitRotation.uniform ⟨X 0, card 0⟩
  have bx : matroid_is_basis_sequence M X := fun i => (bases _).mpr (card i)
  refine ⟨M, X, Y, hM, fun B => (bases B).mp, bx, fun i => bx _, ?_, ?_⟩
  · intro e
    exact (Set.ncard_preimage_of_injective_subset_range (s := {i | e ∈ X i})
      (finRotate (n+1)).injective (fun i _ => (finRotate _).surjective i)).symm
  intro m p
  have bound := trajectory a p
  have start : total a X = 0 := by
    simp [total, X, block_score]
  have fin (i : Fin n) : score a i.castSucc (Y i.castSucc) = r := by
    have lt : i.castSucc < finRotate (n+1) i.castSucc := by
      change i.castSucc < finRotate (n+1) ⟨i.val, _⟩
      rw [finRotate_of_lt i.isLt]
      exact Nat.lt_succ_self _
    rw [show Y i.castSucc = {e | a e = finRotate (n+1) i.castSucc} from rfl,
      block_score, if_pos lt]
    exact card _
  have stop : total a Y = n * r := by
    unfold total
    rw [Fin.sum_univ_castSucc]
    simp only [fin]
    simp [Y, X, block_score]
  rw [start, stop, zero_add] at bound
  exact bound
