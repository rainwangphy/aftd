import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionPowerRows
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPowerFace
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matching_retention_step_of_shared_sites

Topic: combinatorics   Node: 8cf1fc057171

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. A reduction of the campaign bottleneck via contraction preserving the entire matching rank function in the high section.

At fixed positive matching number p it suffices to prove the power deletion step on systems where each site is the unique point of intersection of two edges on the ground, allowing an edge twice. More precisely, under that hypothesis for all such systems over the vertex type, the step holds on every finite ground of matching number p over the same type. All edges must be nonempty.
-/

set_option maxHeartbeats 1200000
namespace Retain.Shared
open Power Slice Finset
open scoped Classical
variable {V : Type} [DecidableEq V]
  {H K : Finset (Finset V)} {W U X : Finset V} {v : V} {p j : ℕ}

/-- No two edges on this ground meet just at the site. Taking an edge twice
also excludes the singleton at the site. -/
def freeAt (H : Finset (Finset V)) (W : Finset V) (v : V) :=
  ∀ a ∈ H, a ⊆ W → ∀ b ∈ H, b ⊆ W → a ∩ b ≠ {v}

def shrink (H : Finset (Finset V)) (W : Finset V) (v : V) :=
  (H.filter fun a => a ⊆ W).image fun a => a.erase v

lemma apart (q : freeAt H W v) {a b : Finset V} (e : a ∈ H) (s : a ⊆ W)
    (f : b ∈ H) (t : b ⊆ W) (d : Disjoint (a.erase v) (b.erase v)) :
    Disjoint a b := by
  have g : ∀ i ∈ a ∩ b, i = v := by
    intro i h
    by_contra n
    exact disjoint_left.mp d (mem_erase.mpr ⟨n,(mem_inter.mp h).1⟩)
      (mem_erase.mpr ⟨n,(mem_inter.mp h).2⟩)
  apply disjoint_left.mpr
  intro i h k
  have u := mem_inter.mpr ⟨h,k⟩
  apply q a e s b f t
  ext w
  rw [mem_singleton]
  exact ⟨g w,fun r => (show i = w from (g i u).trans r.symm) ▸ u⟩

lemma shrunk_ne (hne : ∀ a ∈ H, a.Nonempty) (q : freeAt H W v) :
    ∀ a ∈ shrink H W v, a.Nonempty := by
  intro a e
  obtain ⟨b,h,rfl⟩ := mem_image.mp e
  obtain ⟨f,t⟩ := mem_filter.mp h
  by_contra z
  have d : Disjoint (b.erase v) (b.erase v) := disjoint_left.mpr fun i s _ => z ⟨i,s⟩
  obtain ⟨i,u⟩ := hne b f
  exact disjoint_left.mp (apart q f t f t d) u u

lemma lift (hne : ∀ a ∈ H, a.Nonempty) (q : freeAt H (insert v U) v)
    (x : X ⊆ U) (r : ℕ) :
    Pack (shrink H (insert v U) v) X r ↔ Pack H (insert v X) r := by
  induction r generalizing X with
  | zero => exact iff_of_true pack_zero pack_zero
  | succ r ih =>
    constructor
    · intro h
      obtain ⟨c,m,s,w⟩ := pick h
      obtain ⟨a,u,rfl⟩ := mem_image.mp m
      obtain ⟨e,b⟩ := mem_filter.mp u
      have l : a ⊆ insert v X := by
        intro z t
        by_cases o : z = v
        · exact mem_insert.mpr (Or.inl o)
        exact mem_insert_of_mem (s (mem_erase.mpr ⟨o,t⟩))
      apply extend e (hne a e) l
      obtain ⟨M,k,y,d⟩ := pack_iff.mp ((ih (sdiff_subset.trans x)).mp w)
      refine pack_iff.mpr ⟨M,k,?_,d⟩
      intro f t
      obtain ⟨g,n⟩ := y f t
      have p : f ⊆ insert v X := n.trans (insert_subset_insert _ sdiff_subset)
      refine ⟨g,subset_sdiff.mpr ⟨p,apart q g (p.trans (insert_subset_insert _ x)) e b ?_⟩⟩
      apply disjoint_left.mpr
      intro i u j
      obtain ⟨o,h⟩ := mem_erase.mp u
      exact (mem_sdiff.mp ((mem_insert.mp (n h)).resolve_left o)).2 j
    · intro h
      obtain ⟨a,e,s,w⟩ := pick h
      have t : a.erase v ∈ shrink H (insert v U) v :=
        mem_image.mpr ⟨a,mem_filter.mpr ⟨e,s.trans (insert_subset_insert _ x)⟩,rfl⟩
      have l : a.erase v ⊆ X := fun _ u =>
        (mem_insert.mp (s (mem_of_mem_erase u))).resolve_left (mem_erase.mp u).1
      apply extend t (shrunk_ne hne q _ t) l
      apply (ih (sdiff_subset.trans x)).mpr
      apply grow w
      intro z u
      obtain ⟨w,f⟩ := mem_sdiff.mp u
      exact mem_insert.mpr ((mem_insert.mp w).imp_right fun i =>
        mem_sdiff.mpr ⟨i,fun j => f (mem_of_mem_erase j)⟩)

lemma preserves (hv : v ∉ U)
    (eq : ∀ Y ⊆ U, ∀ r, Pack K Y r ↔ Pack H (insert v Y) r)
    (x : X ⊆ U) (h : keep K U p j X) : row H U v p j X := by
  have w := (eq _ x j).mp h.1
  have vx : v ∉ X := fun t => hv (x t)
  have safe (Z) (z : Z ⊆ X) (t : Pack H (insert v Z) j) :
      Pack H (insert v (U \ (X \ Z))) p :=
    (eq _ sdiff_subset p).mp (Classical.byContradiction fun a =>
      h.2 ⟨Z,mem_powerset.mpr z,(eq _ (z.trans x) j).mpr t,a⟩)
  by_cases q : followed H (insert v U) p j (insert v X)
  case neg => exact Or.inl ⟨w,q⟩
  obtain ⟨Z,z,t,f⟩ := q
  have zi := mem_powerset.mp z
  have vz : v ∉ Z := by
    intro b
    have sub : Z.erase v ⊆ X := by
      intro a s
      exact (mem_insert.mp (zi (mem_of_mem_erase s))).resolve_left (mem_erase.mp s).1
    have g : Pack H (insert v (Z.erase v)) j := by rwa [insert_erase b]
    have e : insert v X \ Z = X \ (Z.erase v) := by
      conv_lhs => rhs; rw [← insert_erase b]
      rw [insert_sdiff_insert,sdiff_insert_of_notMem vx]
    apply f
    rw [e,insert_sdiff_of_notMem _ (fun m => vx (mem_sdiff.mp m).1)]
    exact safe _ sub g
  have zx := (subset_insert_iff_of_notMem vz).mp zi
  right
  refine ⟨⟨grow t zx,?_⟩,fun r => r.2 ⟨Z,mem_powerset.mpr zx,t,?_⟩⟩
  · rintro ⟨L,l,u,b⟩
    apply b
    rw [insert_sdiff_of_notMem _ (fun m => vx (mem_sdiff.mp m).1)]
    exact safe L (mem_powerset.mp l) (grow u (subset_insert _ _))
  · rwa [insert_sdiff_of_notMem _ vz,insert_sdiff_insert,sdiff_insert_of_notMem hv] at f

lemma three (hv : v ∉ U)
    (eq : ∀ Y ⊆ U, ∀ r, Pack K Y r ↔ Pack H (insert v Y) r)
    (p j : ℕ) : Vj K U p j ≤ Vj H (insert v U) p j - Vj H U p j := by
  have a : cnt U (keep K U p j) ≤ cnt U (row H U v p j) :=
    cnt_le fun _ x h => preserves hv eq x h
  have b : total K U p = (columns H U v p).card := by
    rw [columns_card]
    exact le_antisymm (cnt_le fun _ x => (eq _ x p).mp) (cnt_le fun _ x => (eq _ x p).mpr)
  rw [matching_retention_power_rows _ _ _ _ _ hv,keep_count,b]
  omega

lemma difference (hne : ∀ a ∈ H, a.Nonempty) (q : freeAt H W v) (hv : v ∈ W)
    (p : ℕ) : sumV (shrink H W v) (W.erase v) p ≤ sumV H W p - sumV H (W.erase v) p := by
  have e : ∀ Y ⊆ W.erase v, ∀ r, Pack (shrink H W v) Y r ↔ Pack H (insert v Y) r := by
    intro Y y r
    have z := lift hne (U := W.erase v) (v := v) (by rwa [insert_erase hv]) y r
    rwa [insert_erase hv] at z
  unfold sumV
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have t := three (notMem_erase v W) e p j
  rwa [insert_erase hv] at t
end Retain.Shared

open Retain Retain.Power Retain.Shared Finset in
/-- At fixed positive matching number p it suffices to prove the power deletion step on systems where each site is the unique point of intersection of two edges on the ground, allowing an edge twice. More precisely, under that hypothesis for all such systems over the vertex type, the step holds on every finite ground of matching number p over the same type. All edges must be nonempty. -/
theorem matching_retention_step_of_shared_sites {V : Type} [DecidableEq V] (p : ℕ)
    (localStep : ∀ (G : Finset (Finset V)) (U : Finset V),
      (∀ a ∈ G, a.Nonempty) → 0 < p → Pack G U p → ¬ Pack G U (p+1) →
      (∀ v ∈ U, ¬ freeAt G U v) → Step G U p)
    (H : Finset (Finset V)) (W : Finset V) (hne : ∀ a ∈ H, a.Nonempty)
    (hpos : 0 < p) (hr : Pack H W p) (hp : ¬ Pack H W (p+1)) :
    Step H W p := by
  classical
  induction W using Finset.strongInductionOn generalizing H with
  | _ W ih =>
    by_cases h : ∀ v ∈ W, ¬ freeAt H W v
    · exact localStep H W hne hpos hr hp h
    push Not at h
    obtain ⟨v,hv,q⟩ := h
    have b : ¬ Pack (shrink H W v) (W.erase v) (p+1) := by
      intro a
      have t := Retain.Shared.lift hne (U := W.erase v) (v := v)
        (by rwa [insert_erase hv]) (Subset.refl (W.erase v)) (p+1)
      rw [insert_erase hv] at t
      exact hp (t.mp a)
    have k : 0 ≤ sumV (shrink H W v) (W.erase v) p := by
      apply sumV_nonneg
      intro T y _ r
      have e : T ⊂ W := ⟨y.trans (erase_subset _ _),fun g =>
        notMem_erase v W (y (g hv))⟩
      exact ih T e _ (shrunk_ne hne q) r (fun a => b (grow a y))
    exact ⟨v,hv,sub_nonneg.mp (k.trans (difference hne q hv p))⟩
