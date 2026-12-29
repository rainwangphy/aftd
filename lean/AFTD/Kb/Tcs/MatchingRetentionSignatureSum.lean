import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount

/-!
# matching_retention_signature_sum

Topic: combinatorics   Node: fcf97fa3709b

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. General form of the all-ranks split count, using common completions instead of just matching sizes. Tested the rank-two orientation alternatives in 88802.

Suppose no p+1 nonempty edges pack in W. Label submatchings in such a way that any two submatchings that complete the same remaining matching to size p have equal labels. For each X count the different labels occurring on submatchings of any p-matching within X. Summed over all vertex subsets of W, this count is at most 2 to the size of W.
-/

namespace Retain.Cuts
open Finset
variable {V ι : Type} [DecidableEq V] [DecidableEq ι] {H : Finset (Finset V)}
  {W X Y : Finset V} {p : ℕ} {M N : Finset (Finset V)}
def fits (H : Finset (Finset V)) (X : Finset V) (M : Finset (Finset V)) :=
  (∀ e ∈ M, e ∈ H ∧ e ⊆ X) ∧ ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b

omit [DecidableEq V] in
lemma part (h : fits H X M) (s : N ⊆ M) (u : ∀ e ∈ N, e ⊆ Y) :
    fits H Y N :=
  ⟨fun e he => ⟨(h.1 e (s he)).1,u e he⟩,
   fun a ha b hb => h.2 a (s ha) b (s hb)⟩

lemma restrict (h : fits H X M) (s : X ⊆ Y) : fits H Y M :=
  part h (Subset.refl _) (fun e he => (h.1 e he).2.trans s)

lemma size (h : fits H X M) : Pack H X M.card :=
  pack_iff.mpr ⟨M,le_rfl,h⟩

lemma join (hne : ∀ a ∈ H, a.Nonempty) (a : fits H X M) (b : fits H Y N)
    (d : Disjoint X Y) : Disjoint M N ∧ fits H (X ∪ Y) (M ∪ N) := by
  have cross (e) (u : e ∈ M) (f) (v : f ∈ N) :=
    Disjoint.mono (a.1 e u).2 (b.1 f v).2 d
  constructor
  · apply disjoint_left.mpr
    intro e m n
    obtain ⟨x,hx⟩ := hne e (a.1 e m).1
    exact disjoint_left.mp (cross e m e n) hx hx
  constructor
  · intro e he
    rcases mem_union.mp he with h|h
    · exact ⟨(a.1 e h).1,(a.1 e h).2.trans subset_union_left⟩
    exact ⟨(b.1 e h).1,(b.1 e h).2.trans subset_union_right⟩
  intro e he f hf ef
  rcases mem_union.mp he with u|u <;> rcases mem_union.mp hf with v|v
  · exact a.2 _ u _ v ef
  · exact cross _ u _ v
  · exact (cross _ v _ u).symm
  exact b.2 _ u _ v ef

def stable (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (key : Finset (Finset V) → ι) :=
  ∀ A B T, Disjoint A T → Disjoint B T → fits H W (A ∪ T) →
    fits H W (B ∪ T) → A.card + T.card = p → B.card + T.card = p → key A = key B

def marks (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (key : Finset (Finset V) → ι) (i : ι) (Y : Finset V) :=
  ∃ A T, fits H Y A ∧ fits H (W \ Y) T ∧ A.card + T.card = p ∧ key A = i

omit [DecidableEq ι] in
lemma unique_mark (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (key : Finset (Finset V) → ι) (hk : stable H W p key) :
    ∀ Y ∈ W.powerset, ∀ i j, marks H W p key i Y → marks H W p key j Y → i = j := by
  intro Y y i j a b
  obtain ⟨A,T,l,r,u,rfl⟩ := a
  obtain ⟨B,S,m,n,v,rfl⟩ := b
  have d : Disjoint Y (W \ Y) := disjoint_sdiff_self_right
  have sub : Y ∪ (W \ Y) ⊆ W := union_subset (mem_powerset.mp y) sdiff_subset
  have cap (k) (h : Pack H (Y ∪ (W \ Y)) k) : k ≤ p := by
    by_contra! t
    exact hp (le_trans t (grow h sub))
  have lt := cap _ (join_pack hne (size l) (size n) d)
  have rt := cap _ (join_pack hne (size m) (size r) d)
  obtain ⟨at',f⟩ := join hne l r d
  obtain ⟨bt,g⟩ := join hne m r d
  exact hk A B T at' bt (restrict f sub) (restrict g sub) u (by omega)

open scoped Classical in
noncomputable def colors (H : Finset (Finset V)) (p : ℕ)
    (key : Finset (Finset V) → ι) (X : Finset V) :=
  (H.powerset.filter fun M => M.card = p ∧ fits H X M).biUnion
    fun M => M.powerset.image key

lemma realizes (key : Finset (Finset V) → ι) (X : Finset V) (x : X ⊆ W)
    (i : ι) (hi : i ∈ colors H p key X) :
    ∃ U ⊆ X, ∀ Y ⊆ W, Y ∩ X = U → Y ∈ W.powerset ∧ marks H W p key i Y := by
  classical
  obtain ⟨M,m,t⟩ := mem_biUnion.mp hi
  obtain ⟨A,a,rfl⟩ := mem_image.mp t
  obtain ⟨_,c,f⟩ := mem_filter.mp m
  have am := mem_powerset.mp a
  refine ⟨A.biUnion id,biUnion_subset.mpr (fun e he => (f.1 e (am he)).2),?_⟩
  intro Y y eq
  refine ⟨mem_powerset.mpr y,A,M \ A,part f am ?_,part f sdiff_subset ?_,?_,rfl⟩
  · intro e he v hv
    have h : v ∈ A.biUnion id := mem_biUnion.mpr ⟨e,he,hv⟩
    rw [← eq] at h
    exact (mem_inter.mp h).1
  · intro e he v hv
    obtain ⟨em,ea⟩ := mem_sdiff.mp he
    have vx := (f.1 e em).2 hv
    refine mem_sdiff.mpr ⟨x vx,?_⟩
    intro vy
    obtain ⟨a,ha,va⟩ := mem_biUnion.mp (eq ▸ mem_inter.mpr ⟨vy,vx⟩ : v ∈ A.biUnion id)
    exact disjoint_left.mp (f.2 e em a (am ha) (by rintro rfl; contradiction)) hv va
  · rw [add_comm,card_sdiff_add_card_eq_card am,c]

end Retain.Cuts

open Finset Retain Retain.Cuts

theorem matching_retention_signature_sum {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (key : Finset (Finset V) → ι) (hk : stable H W p key) :
    ∑ X ∈ W.powerset, (colors H p key X).card ≤ 2 ^ W.card := by
  rw [← card_powerset]
  exact matching_retention_label_count W W.powerset W.powerset (colors H p key)
    (marks H W p key) (Subset.refl _) (unique_mark hne hp key hk)
    (fun X x => realizes key X (mem_powerset.mp x))
