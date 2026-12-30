import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionCoverFree
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionLabelCount

/-!
# matching_retention_cover_free_step

Topic: combinatorics   Node: 671055cb1c37

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. A sufficient condition for the raw deletion difference covering every rank, via orientations of minimal top masks. See raw-products.md.

Assume nonempty edges with no p+1 disjoint in W and no minimal p-packing mask covered by two others. Fix a site v of W such that the intersection of any two distinct minimal p-packing masks containing v contains no edge. Deleting v cannot increase the sum of the power gaps at parameter p.
-/

set_option maxHeartbeats 1400000
namespace Retain.Free
open Finset Cuts Power Reserve
open scoped Classical
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {W X Y A B M N : Finset V} {p : ℕ} {v : V}

def isolated (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (v : V) :=
  ∀ M N, base H W p M → base H W p N →
    v ∈ M → v ∈ N → Pack H (M ∩ N) 1 → M = N

noncomputable def bill (H : Finset (Finset V)) (W : Finset V)
    (p : ℕ) (v : V) (X : Finset V) :=
  if Pack H X p then labels H W p X else labels H W p (insert v X)

def above (H : Finset (Finset V)) (W : Finset V)
    (p : ℕ) (v : V) (X : Finset V) (i : Finset V ⊕ Finset V) :=
  ∃ M ⊆ insert v X, base H W p M ∧ ∃ A, side H p M A ∧ tag H W p M A = i ∧
    (v ∈ M → v ∈ A)

noncomputable def upper (H : Finset (Finset V)) (W : Finset V)
    (p : ℕ) (v : V) (X : Finset V) :=
  (bill H W p v X).filter (above H W p v X)
noncomputable def lower (H : Finset (Finset V)) (W : Finset V)
    (p : ℕ) (v : V) (X : Finset V) :=
  (bill H W p v X).filter fun i => ¬ above H W p v X i

lemma charge {S : Finset (Finset V)} (hne : ∀ e ∈ H, e.Nonempty)
    (hp : ¬ Pack H W (p+1)) (s : sparse H W p) (h : S ⊆ (W.erase v).powerset)
    (hv : v ∈ W) :
    (∑ X ∈ S, (upper H W p v X).card) ≤
    cnt (W.erase v) (fun Y => ¬ exceptional H W p (insert v Y)) := by
  let K := (W.erase v).powerset.filter fun Y => ¬ exceptional H W p (insert v Y)
  refine matching_retention_label_count (W.erase v) S K (upper H W p v)
    (fun i Y => mark H W p i (insert v Y)) h ?_ ?_
  · rintro Y _ i j ⟨M,m,a,rfl⟩ ⟨N,n,b,rfl⟩
    exact same_tag hne hp s m n a b
  intro X x i t
  obtain ⟨M,u,m,A,a,rfl,g⟩ := (mem_filter.mp t).2
  have l : A.erase v ⊆ X := by
    intro e h
    obtain ⟨q,r⟩ := mem_erase.mp h
    exact (mem_insert.mp (u (a.1 r))).resolve_left q
  refine ⟨A.erase v,l,?_⟩
  intro Y y e
  have eq : insert v Y ∩ M = A := by
    ext z
    constructor
    · intro t
      obtain ⟨t,k⟩ := mem_inter.mp t
      rcases mem_insert.mp t with rfl | t
      · exact g k
      have ne : z ≠ v := (mem_erase.mp (y t)).1
      have f : z ∈ Y ∩ X := mem_inter.mpr ⟨t,(mem_insert.mp (u k)).resolve_left ne⟩
      rw [e] at f
      exact mem_of_mem_erase f
    · intro q
      refine mem_inter.mpr ⟨?_,a.1 q⟩
      by_cases b : z = v
      · exact mem_insert.mpr (Or.inl b)
      have r : z ∈ A.erase v := mem_erase.mpr ⟨b,q⟩
      rw [← e] at r
      exact mem_insert_of_mem (mem_inter.mp r).1
  have sy : insert v Y ⊆ W := insert_subset hv (y.trans (erase_subset _ _))
  exact ⟨mem_filter.mpr ⟨mem_powerset.mpr y,regular hne sy m (by rwa [eq])⟩,
    M,m,by rwa [eq],by rw [eq]⟩

lemma label_witness {i : Finset V ⊕ Finset V}
    (h : i ∈ labels H W p X) :
    ∃ M ⊆ X, base H W p M ∧ ∃ A, side H p M A ∧ tag H W p M A = i := by
  obtain ⟨M,m,t⟩ := mem_biUnion.mp h
  obtain ⟨x,q⟩ := mem_filter.mp m
  obtain ⟨A,a,rfl⟩ := mem_image.mp t
  exact ⟨M,mem_powerset.mp x,q,A,(mem_filter.mp a).2,rfl⟩

def link (H : Finset (Finset V)) (W : Finset V)
    (p : ℕ) (v : V) (Y X : Finset V) (i : Finset V ⊕ Finset V) :=
  ∃ M, base H W p M ∧ v ∈ M ∧ side H p M (Y ∩ M) ∧
    tag H W p M (Y ∩ M) = i ∧ X = ((W.erase v) \ Y) ∪ (Y ∩ M)

lemma issue {i : Finset V ⊕ Finset V}
    (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (x : X ⊆ W.erase v) (l : i ∈ lower H W p v X) :
    ∃ Y ⊆ W.erase v, (¬ exceptional H W p Y ∧ exceptional H (W.erase v) p Y) ∧
      link H W p v Y X i := by
  obtain ⟨b,r⟩ := mem_filter.mp l
  unfold bill at b
  split at b
  next z =>
    obtain ⟨M,m,q,A,a,g⟩ := label_witness b
    exact (r ⟨M,m.trans (subset_insert _ _),q,A,a,g,
      fun u => (notMem_erase _ _ (x (m u))).elim⟩).elim
  next z =>
    obtain ⟨M,m,q,A,a,g⟩ := label_witness b
    have t : ¬ (v ∈ M → v ∈ A) := fun h => r ⟨M,m,q,A,a,g,h⟩
    have vm : v ∈ M := Classical.byContradiction fun u => t fun w => (u w).elim
    have va : v ∉ A := fun u => t fun _ => u
    have ax : A ⊆ X := by
      intro j u
      rcases mem_insert.mp (m (a.1 u)) with rfl|e
      · exact (va u).elim
      exact e
    let U := W.erase v
    let Y := (U \ X) ∪ A
    have y : Y ⊆ U := union_subset sdiff_subset (ax.trans x)
    have vw : v ∉ Y := fun u => notMem_erase _ _ (y u)
    have e : Y ∩ M = A := by
      refine Subset.antisymm ?_ (subset_inter subset_union_right a.1)
      intro j h
      obtain ⟨l,z⟩ := mem_inter.mp h
      rcases mem_insert.mp (m z) with rfl|q
      · exact (vw l).elim
      exact (mem_union.mp l).resolve_left fun u => (mem_sdiff.mp u).2 q
    have restore : U \ (Y \ A) = X := by
      ext u
      by_cases h : u ∈ X
      · simp [Y,h,show u ∈ U from x h]
      · have l : u ∉ A := fun v => h (ax v)
        simp [Y,h,l]
    refine ⟨Y,y,⟨regular hne (y.trans (erase_subset v W)) q (by rwa [e]),?_⟩,
      M,q,vm,by rwa [e],by rw [e,g],?_⟩
    · obtain ⟨_,j,k,hj,hk,w⟩ := a
      have d : Disjoint Y (M \ A) := by
        apply disjoint_left.mpr
        exact fun j u t => (mem_sdiff.mp t).2
          (e ▸ mem_inter.mpr ⟨u,(mem_sdiff.mp t).1⟩ : j ∈ A)
      have l : level H Y ≤ j := by
        by_contra! u
        have c := grow (join_pack hne (show Pack H Y (level H Y) from le_rfl) hk d)
          (union_subset (y.trans (erase_subset _ _)) (sdiff_subset.trans q.1))
        exact hp (le_trans (by omega : p+1 ≤ level H Y + k) c)
      refine ⟨A,mem_powerset.mpr subset_union_right,l.trans hj,?_⟩
      change ¬ Pack H (U \ (Y \ A)) p
      rwa [restore]
    · rw [e]
      change X = (U \ Y) ∪ A
      ext u
      by_cases h : u ∈ X
      · by_cases b : u ∈ A <;> simp [Y,h,show u ∈ U from x h,b]
      · have l : u ∉ A := fun v => h (ax v)
        simp [Y,h,l]

lemma unique_link {i j : Finset V ⊕ Finset V} {Z : Finset V}
    (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (s : sparse H W p) (iso : isolated H W p v)
    (y : Y ⊆ W.erase v) (r : link H W p v Y X i) (t : link H W p v Y Z j) :
    X = Z ∧ i = j := by
  obtain ⟨M,m,u,a,rfl,rfl⟩ := r
  obtain ⟨N,n,l,b,rfl,rfl⟩ := t
  refine ⟨?_,same_tag hne hp s m n a b⟩
  rcases split_face hne hp s m n a b with e|e
  · rw [e]
  have h : Pack H (M ∩ N) 1 := by
    obtain ⟨_,c,d,f,g,q⟩ := a
    have pos : 1 ≤ d := by
      by_contra! z
      have a : Pack H (Y ∩ M) p := le_trans (by omega : p ≤ c) f
      have eq := m.2.2 _ inter_subset_right a
      exact notMem_erase _ _ (y (mem_inter.mp (eq.symm ▸ u : v ∈ Y ∩ M)).1)
    rw [show M \ (Y ∩ M) = M \ Y by ext i; by_cases o : i ∈ M <;> simp [o]] at g
    exact grow (show Pack H (M \ Y) 1 from pos.trans g)
      (subset_inter sdiff_subset (by rw [e]; exact sdiff_subset))
  rw [iso M N m n u l h]

lemma charge_low {S : Finset (Finset V)} (hne : ∀ e ∈ H, e.Nonempty)
    (hp : ¬ Pack H W (p+1)) (s : sparse H W p) (iso : isolated H W p v)
    (h : S ⊆ (W.erase v).powerset) :
    (∑ X ∈ S, (lower H W p v X).card) ≤
    cnt (W.erase v) (fun Y => ¬ exceptional H W p Y ∧ exceptional H (W.erase v) p Y) := by
  let T := S.sigma (lower H W p v)
  have f : ∀ a ∈ T, ∃ Y ⊆ W.erase v,
      (¬ exceptional H W p Y ∧ exceptional H (W.erase v) p Y) ∧
      link H W p v Y a.1 a.2 := by
    intro a u
    obtain ⟨x,l⟩ := mem_sigma.mp u
    exact issue hne hp (mem_powerset.mp (h x)) l
  choose! F b c e using f
  rw [← card_sigma]
  apply card_le_card_of_injOn F
  · intro a u
    exact mem_filter.mpr ⟨mem_powerset.mpr (b a u),c a u⟩
  · intro a u d r g
    have q := e d r
    rw [← g] at q
    obtain ⟨i,j⟩ := unique_link hne hp s iso (b a u) (e a u) q
    exact Sigma.ext i (heq_of_eq j)
end Retain.Free

open Finset Retain Retain.Free Retain.Power in
/-- Assume nonempty edges with no p+1 disjoint in W and no minimal p-packing mask covered by two others. Fix a site v of W such that the intersection of any two distinct minimal p-packing masks containing v contains no edge. Deleting v cannot increase the sum of the power gaps at parameter p. -/
theorem matching_retention_cover_free_step {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (v : V)
    (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (s : sparse H W p) (hv : v ∈ W) (iso : isolated H W p v) :
    sumV H (W.erase v) p ≤ sumV H W p := by
  classical
  apply (erase_iff hne hp hv).mpr
  let S := (W.erase v).powerset.filter fun X => Pack H (insert v X) p
  have h : S ⊆ (W.erase v).powerset := filter_subset _ _
  have b : ∀ X ∈ S, 2^p ≤ (bill H W p v X).card := by
    intro X q
    have x := (mem_powerset.mp (h q)).trans (erase_subset _ _)
    unfold bill
    split
    · exact many hne hp x (by assumption)
    · exact many hne hp (insert_subset hv x) (mem_filter.mp q).2
  have e := sum_le_sum b
  rw [sum_const,smul_eq_mul,mul_comm] at e
  refine e.trans (le_trans ?_ (Nat.add_le_add (Retain.Free.charge hne hp s h hv)
    (Retain.Free.charge_low hne hp s iso h)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun X _ => (card_filter_add_card_filter_not
    (s := bill H W p v X) (above H W p v X)).symm.le
