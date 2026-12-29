import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum
import AFTD.Kb.Tcs.MatchingRetentionDistinctSignatures

/-!
# matching_retention_sparse_overlap

Topic: combinatorics   Node: 4234638d8cd5

Provenance: original. Related work: IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. The overlap condition for the retention conjecture. The counting step refines the split by size used in the proof of Theorem 4 of arXiv:1801.05471. No saturation is assumed.

Let H be a finite hypergraph with nonempty edges and W a finite set of vertices. Let p be a natural number such that there are no p+1 pairwise disjoint members of H inside W. Suppose that for any two distinct families M and N of p pairwise disjoint members of H inside W, twice the number of edges belonging to both M and N is strictly less than p. Then 2^p times the number of subsets of W containing p pairwise disjoint members of H is at most 2^|W|.
-/

open Finset Retain Retain.Cuts

theorem matching_retention_sparse_overlap {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (sep : ∀ M N : Finset (Finset V), M.card = p → N.card = p → fits H W M → fits H W N →
      M ≠ N → 2 * (M ∩ N).card < p) :
    2^p * total H W p ≤ 2^W.card := by
  classical
  let mates (A : Finset (Finset V)) : Set (Finset (Finset V)) :=
    {T | Disjoint A T ∧ fits H W (A ∪ T) ∧ A.card + T.card = p}
  let key (A : Finset (Finset V)) := (A.card, if 2*A.card ≤ p then ({A} : Set _) else mates A)
  have eqpack (M N D : Finset (Finset V)) (m : M.card = p) (n : N.card = p)
      (fm : fits H W M) (fn : fits H W N) (a : D ⊆ M) (b : D ⊆ N)
      (d : p ≤ 2 * D.card) : M = N := by
    by_contra ne
    have u := card_le_card (show D ⊆ M ∩ N from fun _ h => mem_inter.mpr ⟨a h,b h⟩)
    have := sep M N m n fm fn ne
    omega
  have single (A T : Finset (Finset V)) (big : p < 2*A.card)
      (d : Disjoint A T) (f : fits H W (A ∪ T)) (c : A.card + T.card = p) :
      mates A = {T} := by
    ext U
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨a,b,r⟩
      have eq := eqpack (A ∪ U) (A ∪ T) A
        (by rwa [card_union_of_disjoint a]) (by rwa [card_union_of_disjoint d]) b f
        subset_union_left subset_union_left big.le
      rw [← union_sdiff_cancel_left a,eq,union_sdiff_cancel_left d]
    rintro rfl
    exact ⟨d,f,c⟩
  refine matching_retention_distinct_signatures H W p hne hp key ?_ ?_
  · intro A B T a b f g m n
    have c : A.card = B.card := by omega
    change (A.card, if 2*A.card ≤ p then ({A} : Set _) else mates A) =
      (B.card, if 2*B.card ≤ p then ({B} : Set _) else mates B)
    by_cases u : 2*A.card ≤ p
    · have eq := eqpack (A ∪ T) (B ∪ T) T
        (by rwa [card_union_of_disjoint a]) (by rwa [card_union_of_disjoint b]) f g
        subset_union_right subset_union_right (by omega)
      have h : A = B := by
        rw [← union_sdiff_cancel_right a,eq,union_sdiff_cancel_right b]
      rw [h]
    have v : ¬ 2*B.card ≤ p := by omega
    rw [if_neg u,if_neg v,single A T (by omega) a f m,single B T (by omega) b g n,c]
  · intro X x t
    obtain ⟨M,mc,f⟩ := pack_iff.mp t
    have localfit : fits H X M := f
    have globalfit := Retain.Cuts.restrict localfit x
    have c : M.card = p := Nat.le_antisymm
      (Nat.le_of_not_gt (fun h => hp (le_trans h (Retain.Cuts.size globalfit)))) mc
    refine ⟨M,c,localfit,?_⟩
    intro A a B b eq
    have am := mem_powerset.mp (show A ∈ M.powerset from a)
    have bm := mem_powerset.mp (show B ∈ M.powerset from b)
    have ca : A.card = B.card := congrArg Prod.fst eq
    have vals := congrArg Prod.snd eq
    dsimp only [key] at vals
    by_cases small : 2*A.card ≤ p
    · rw [if_pos small,if_pos (show 2*B.card ≤ p by omega)] at vals
      simpa using vals
    rw [if_neg small,if_neg (show ¬ 2*B.card ≤ p by omega)] at vals
    have use : M \ A ∈ mates A := by
      refine ⟨disjoint_sdiff_self_right,?_,?_⟩
      · rwa [union_sdiff_of_subset am]
      rw [add_comm,card_sdiff_add_card_eq_card am,c]
    have d : Disjoint B (M \ A) := (show M \ A ∈ mates B from vals ▸ use).1
    symm
    refine eq_of_subset_of_card_le ?_ ca.le
    intro e he
    by_contra ha
    exact disjoint_left.mp d he (mem_sdiff.mpr ⟨bm he,ha⟩)
