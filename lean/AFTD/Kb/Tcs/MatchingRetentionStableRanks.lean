import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount

/-!
# matching_retention_stable_ranks

Topic: combinatorics   Node: e693701d3493

Provenance: helper lemma. IN-3305, OP-4566. Simultaneous rank reservation for arXiv:1801.05471 Conjecture 3, motivated by the coordinate argument in arXiv:2603.18948 Theorem 1.2. Experiment 90389.

Suppose nonempty edges inside W allow no matching larger than p. Let d be the number of subsets of W retaining a matching of size p. Fix any vertex v and any set J of ranks from 0 to p. At least |J|d subsets have matching number in J and have the same matching number after deleting v when both numbers are truncated at p−1 (at 0 if p=0).
-/

namespace Retain.Reserve
open Finset
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)} {X W : Finset V}
  {p j : ℕ}

abbrev level (H : Finset (Finset V)) (X : Finset V) :=
  hypergraph_matching_number (H.filter fun e => e ⊆ X)

abbrev clipped (H : Finset (Finset V)) (p : ℕ) (X : Finset V) :=
  min (level H X) (p-1)

lemma cut_off (hne : ∀ a ∈ H, a.Nonempty) (v : V) (h : Pack H X p) (hj : j ≤ p) :
    ∃ U ⊆ X, Pack H U j ∧ Pack H (X \ U) (p-j) ∧ (j < p → v ∉ U) := by
  by_cases eq : j = p
  · subst j
    exact ⟨X, Subset.refl _, h, by rw [Nat.sub_self]; exact pack_zero, by omega⟩
  by_cases t : Pack H (X.erase v) p
  · obtain ⟨U,u,l,r⟩ := split_pack (k := j) (l := p-j) hne (by rw [Nat.add_sub_of_le hj]; exact t)
    have s := mem_powerset.mp u
    exact ⟨U,s.trans (erase_subset _ _),l,grow r (sdiff_subset_sdiff_left U (erase_subset _ _)),
      fun _ hv => notMem_erase v X (s hv)⟩
  have hv : v ∈ X := by
    by_contra h'
    exact t (by rwa [erase_eq_of_notMem h'])
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨e,he,ve,ex,r⟩ := peel (show Pack H (insert v (X.erase v)) (p+1) by
      rwa [insert_erase hv]) t
    rw [insert_erase hv] at ex
    obtain ⟨U,u,a,b⟩ := split_pack (k := j) (l := p-j) hne
      (show Pack H (X.erase v \ e) (j+(p-j)) by rwa [Nat.add_sub_of_le (show j ≤ p by omega)])
    have s := mem_powerset.mp u
    refine ⟨U,s.trans (sdiff_subset.trans (erase_subset _ _)),a,?_,fun _ h' =>
      (mem_sdiff.mp (s h')).2 ve⟩
    rw [show p+1-j = p-j+1 by omega]
    apply extend he (hne _ he)
    · intro i hi
      exact mem_sdiff.mpr ⟨ex hi, fun hu => (mem_sdiff.mp (s hu)).2 hi⟩
    · apply grow b
      intro i hi
      obtain ⟨hin,hn⟩ := mem_sdiff.mp hi
      obtain ⟨hie,hne'⟩ := mem_sdiff.mp hin
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase hie,hn⟩,hne'⟩

lemma lose_one (H : Finset (Finset V)) (X : Finset V) (v : V) :
    level H (X.erase v) ≤ level H X ∧ level H X ≤ level H (X.erase v)+1 := by
  refine ⟨grow (H := H) (k := level H (X.erase v)) (X := X.erase v) le_rfl (erase_subset _ _),?_⟩
  have hh : Pack H (insert v (X.erase v)) (level H X) :=
    grow (H := H) (X := X) le_rfl (by
      intro i hi
      by_cases he : i = v
      · simp [he]
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,hi⟩)))
  cases h : level H X with
  | zero => omega
  | succ k =>
    rw [h] at hh
    exact Nat.succ_le_succ (drop hh)

end Retain.Reserve

open Finset Retain Retain.Reserve in
theorem matching_retention_stable_ranks {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (v : V) (J : Finset ℕ) (hj : ∀ j ∈ J, j ≤ p) :
    J.card * total H W p ≤ (W.powerset.filter fun Y =>
      level H Y ∈ J ∧ clipped H p (Y.erase v) = clipped H p Y).card := by
  let S := W.powerset.filter fun X => Pack H X p
  let K := W.powerset.filter fun Y =>
    level H Y ∈ J ∧ clipped H p (Y.erase v) = clipped H p Y
  have a := matching_retention_label_count W S K (fun _ => J) (fun i Y => level H Y = i)
    (filter_subset _ _) (fun _ _ _ _ h k => h.symm.trans k)
  have z : (∑ _X ∈ S, J.card) ≤ K.card := by
    apply a
    intro X h j t
    obtain ⟨s,r⟩ := mem_filter.mp h
    have x := mem_powerset.mp s
    have jp := hj j t
    obtain ⟨U,u,l,b,avoid⟩ := cut_off hne v r jp
    refine ⟨U,u,?_⟩
    intro Y y e
    have uy : U ⊆ Y := e ▸ inter_subset_left
    have low : j ≤ level H Y := grow l uy
    have outside : X \ U ⊆ W \ Y := by
      intro i hi
      obtain ⟨xi,ui⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨x xi, fun yi => ui (e ▸ mem_inter.mpr ⟨yi,xi⟩)⟩
    have upper : level H Y + (p-j) ≤ p := by
      have z := grow (join_pack hne (show Pack H Y (level H Y) from le_rfl)
        (grow b outside) disjoint_sdiff_self_right) (union_subset y sdiff_subset)
      by_contra! h'
      exact hp (le_trans h' z)
    have eq : level H Y = j := by omega
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr y, eq.symm ▸ t, ?_⟩,eq⟩
    have m := lose_one H Y v
    unfold clipped
    by_cases lt : j < p
    · have q : j ≤ level H (Y.erase v) := grow l (by
        intro i hi
        exact mem_erase.mpr ⟨fun h' => avoid lt (h' ▸ hi),uy hi⟩)
      omega
    · omega
  rw [sum_const,smul_eq_mul,mul_comm] at z
  exact z
