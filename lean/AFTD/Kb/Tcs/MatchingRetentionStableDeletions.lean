import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_stable_deletions

Topic: combinatorics   Node: b5d105827258

Provenance: helper lemma. IN-3377, OP-4566. Multi-site variance argument toward arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2.

If no p+1 disjoint nonempty edges fit on W and |B|+q≤p, then the matching rank truncated at q is invariant under deleting B on at least (p+1)d masks, where d counts masks retaining p.
-/

namespace Retain.Reserve
open Finset
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {X : Finset V} {p q : ℕ}

lemma cut_away (hne : ∀ a ∈ H, a.Nonempty) (B : Finset V)
    (h : Pack H X p) (hb : B.card + q ≤ p) :
    ∃ U ⊆ X \ B, Pack H U q ∧ Pack H (X \ U) (p-q) := by
  induction B using Finset.induction_on generalizing X p with
  | empty =>
    have hq : q ≤ p := by simpa using hb
    obtain ⟨U,u,l,r⟩ := split_pack (k := q) (l := p-q) hne
      (show Pack H X (q+(p-q)) by rwa [Nat.add_sub_of_le hq])
    exact ⟨U,by simpa using mem_powerset.mp u,l,r⟩
  | @insert v B hv ih =>
    rw [card_insert_of_notMem hv] at hb
    obtain ⟨T,t,ht,rest,avoid⟩ := cut_off (j := p-1) hne v h (by omega)
    obtain ⟨U,u,l,r⟩ := ih ht (by omega)
    have ut : U ⊆ T := u.trans sdiff_subset
    refine ⟨U,?_,l,?_⟩
    · intro i hi
      refine mem_sdiff.mpr ⟨t (ut hi),?_⟩
      intro hi'
      rcases mem_insert.mp hi' with eq | hB
      · exact avoid (by omega) (eq ▸ ut hi)
      · exact (mem_sdiff.mp (u hi)).2 hB
    · have z := join_pack hne r rest (Disjoint.mono_left sdiff_subset
        disjoint_sdiff_self_right)
      rw [show p-1-q + (p-(p-1)) = p-q by omega] at z
      apply grow z
      apply union_subset (sdiff_subset_sdiff_left U t)
      intro i hi
      obtain ⟨xi,ti⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨xi,fun ui => ti (ut ui)⟩

end Retain.Reserve

open Finset Retain Retain.Reserve in
/-- If no p+1 disjoint nonempty edges fit on W and |B|+q≤p, then the matching rank truncated at q is invariant under deleting B on at least (p+1)d masks, where d counts masks retaining p. -/
theorem matching_retention_stable_deletions {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p q : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (B : Finset V) (hb : B.card + q ≤ p) :
    (p+1) * total H W p ≤ (W.powerset.filter fun Y =>
      min (level H (Y \ B)) q = min (level H Y) q).card := by
  let S := W.powerset.filter fun X => Pack H X p
  let K := W.powerset.filter fun Y =>
    min (level H (Y \ B)) q = min (level H Y) q
  have a := matching_retention_label_count W S K (fun _ => range (p+1))
    (fun i Y => level H Y = i) (filter_subset _ _) (fun _ _ _ _ h k => h.symm.trans k)
  have z : (∑ _X ∈ S, (range (p+1)).card) ≤ K.card := by
    apply a
    intro X h j t
    obtain ⟨s,r⟩ := mem_filter.mp h
    have x := mem_powerset.mp s
    have jp : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp t)
    obtain ⟨U,u,l,b⟩ := cut_away (q := min j q) hne B r (by omega)
    have ux : U ⊆ X := u.trans sdiff_subset
    obtain ⟨D,d,l',b'⟩ := split_pack (k := j-min j q) (l := p-j) hne
      (show Pack H (X \ U) (j-min j q+(p-j)) by
        rwa [show j-min j q+(p-j) = p-min j q by omega])
    have du := mem_powerset.mp d
    have left := join_pack hne l l' (Disjoint.mono_right du disjoint_sdiff_self_right)
    rw [Nat.add_sub_of_le (min_le_left j q)] at left
    refine ⟨U ∪ D,union_subset ux (du.trans sdiff_subset),?_⟩
    intro Y y e
    have uy : U ∪ D ⊆ Y := e ▸ inter_subset_left
    have low : j ≤ level H Y := grow left uy
    have outside : (X \ U) \ D ⊆ W \ Y := by
      intro i hi
      obtain ⟨xi,di⟩ := mem_sdiff.mp hi
      obtain ⟨ix,ui⟩ := mem_sdiff.mp xi
      refine mem_sdiff.mpr ⟨x ix, fun yi => ?_⟩
      have hu : i ∈ U ∪ D := e ▸ mem_inter.mpr ⟨yi,ix⟩
      exact (mem_union.mp hu).elim ui di
    have upper : level H Y + (p-j) ≤ p := by
      have z := grow (join_pack hne (show Pack H Y (level H Y) from le_rfl)
        (grow b' outside) disjoint_sdiff_self_right) (union_subset y sdiff_subset)
      by_contra! h'
      exact hp (le_trans h' z)
    have eq : level H Y = j := by omega
    have keep : min j q ≤ level H (Y \ B) := grow l (by
      intro i hi
      exact mem_sdiff.mpr ⟨uy (mem_union.mpr (.inl hi)),(mem_sdiff.mp (u hi)).2⟩)
    have mono : level H (Y \ B) ≤ level H Y :=
      grow (show Pack H (Y \ B) (level H (Y \ B)) from le_rfl) sdiff_subset
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr y,by omega⟩,eq⟩
  rw [sum_const,card_range,smul_eq_mul,mul_comm] at z
  exact z
