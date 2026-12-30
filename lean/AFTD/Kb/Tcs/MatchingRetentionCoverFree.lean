import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_cover_free

Topic: combinatorics   Node: 286bb652332d

Provenance: original. Related work: IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. New sufficient condition on inclusion-minimal supporting sets for the sharp retention bound. This concerns containment of vertex sets in unions, not pairwise counts of shared edges in maximum matchings. The reference states the open conjecture. See the two-cover-free section of raw-products.md.

Let H be a finite hypergraph whose edges are nonempty, and suppose W contains no p+1 pairwise disjoint edges. Call a subset of W top if it contains p pairwise disjoint edges. Suppose that whenever an inclusion-minimal top is contained in the union of two inclusion-minimal tops it equals one of them. Then the total power gap at p on W is nonnegative and 2^p times the number of top subsets of W is at most 2^|W|.
-/

set_option maxHeartbeats 1500000
namespace Retain.Free
open Finset Cuts Power Reserve
open scoped Classical
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}
  {W X Y A B M N : Finset V} {p : ℕ}

def base (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (M : Finset V) :=
  M ⊆ W ∧ Pack H M p ∧ ∀ T ⊆ M, Pack H T p → T = M

def sparse (H : Finset (Finset V)) (W : Finset V) (p : ℕ) :=
  ∀ M N T, base H W p M → base H W p N → base H W p T →
    T ⊆ M ∪ N → T = M ∨ T = N

lemma take_base (x : X ⊆ W) (h : Pack H X p) :
    ∃ M ⊆ X, base H W p M := by
  let D := X.powerset.filter fun T => Pack H T p
  have ne : D.Nonempty :=
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl X),h⟩⟩
  obtain ⟨M,m,f⟩ := Finset.exists_min_image D Finset.card ne
  obtain ⟨s,u⟩ := mem_filter.mp m
  have a := mem_powerset.mp s
  exact ⟨M,a,a.trans x,u,fun T t r => eq_of_subset_of_card_le t
    (f T (mem_filter.mpr ⟨mem_powerset.mpr (t.trans a),r⟩))⟩

def side (H : Finset (Finset V)) (p : ℕ) (M A : Finset V) :=
  A ⊆ M ∧ ∃ a b : ℕ, Pack H A a ∧ Pack H (M \ A) b ∧ a + b = p

noncomputable def tag (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (M A : Finset V) : Finset V ⊕ Finset V :=
  if ∃ N, base H W p N ∧ M ≠ N ∧ A ⊆ N then Sum.inl A else Sum.inr (M \ A)

lemma tag_inj (a : A ⊆ M) (b : B ⊆ M)
    (h : tag H W p M A = tag H W p M B) : A = B := by
  unfold tag at h
  split at h <;> split at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at h <;> try contradiction
  · exact h
  · have e := congrArg (fun T => M \ T) h
    simpa only [Finset.sdiff_sdiff_eq_self a,Finset.sdiff_sdiff_eq_self b] using e

lemma mixed (s : sparse H W p) (m : base H W p M) (n : base H W p N)
    (t : Pack H ((Y ∩ M) ∪ (N \ Y)) p) :
    M \ Y ⊆ N \ Y ∨ Y ∩ N ⊆ Y ∩ M := by
  obtain ⟨L,l,b⟩ := take_base
    (union_subset (inter_subset_right.trans m.1) (sdiff_subset.trans n.1)) t
  rcases s M N L m n b (l.trans (union_subset
    (inter_subset_right.trans subset_union_left) (sdiff_subset.trans subset_union_right))) with e|e
  · subst L
    left
    intro i h
    obtain ⟨a,c⟩ := mem_sdiff.mp h
    exact (mem_union.mp (l a)).resolve_left fun q => c (mem_inter.mp q).1
  · subst L
    right
    intro i h
    obtain ⟨a,c⟩ := mem_inter.mp h
    exact (mem_union.mp (l c)).resolve_right fun q => (mem_sdiff.mp q).2 a

lemma patch (i : Y ∩ M ⊆ Y ∩ N) (j : M \ Y ⊆ N \ Y) : M ⊆ N := by
  intro t h
  by_cases a : t ∈ Y
  · exact (mem_inter.mp (i (mem_inter.mpr ⟨a,h⟩))).2
  · exact (mem_sdiff.mp (j (mem_sdiff.mpr ⟨h,a⟩))).1


lemma split_face (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (s : sparse H W p) (m : base H W p M) (n : base H W p N)
    (a : side H p M (Y ∩ M)) (b : side H p N (Y ∩ N)) :
    Y ∩ M = Y ∩ N ∨ M \ Y = N \ Y := by
  obtain ⟨_,i,j,r,t,eq⟩ := a
  obtain ⟨_,u,v,w,z,eq'⟩ := b
  rw [show M \ (Y ∩ M) = M \ Y by ext e; by_cases q : e ∈ M <;> simp [q]] at t
  rw [show N \ (Y ∩ N) = N \ Y by ext e; by_cases q : e ∈ N <;> simp [q]] at z
  have l := join_pack hne r z (Disjoint.mono_left inter_subset_left disjoint_sdiff_self_right)
  have g := join_pack hne w t (Disjoint.mono_left inter_subset_left disjoint_sdiff_self_right)
  have lo : i + v ≤ p := by
    by_contra! h
    exact hp (grow (show Pack H ((Y ∩ M) ∪ (N \ Y)) (p+1) from (Nat.succ_le_of_lt h).trans l)
      (union_subset (inter_subset_right.trans m.1) (sdiff_subset.trans n.1)))
  have hi : u + j ≤ p := by
    by_contra! h
    exact hp (grow (show Pack H ((Y ∩ N) ∪ (M \ Y)) (p+1) from (Nat.succ_le_of_lt h).trans g)
      (union_subset (inter_subset_right.trans n.1) (sdiff_subset.trans m.1)))
  rw [show i+v=p by omega] at l
  rw [show u+j=p by omega] at g
  rcases mixed s m n l with h|h <;> rcases mixed s n m g with o|o
  · exact Or.inr (Subset.antisymm h o)
  · exact Or.inl (by rw [n.2.2 _ (patch o h) m.2.1])
  · exact Or.inl (by rw [m.2.2 _ (patch h o) n.2.1])
  · exact Or.inl (Subset.antisymm o h)

lemma fixed_side (s : sparse H W p) (m : base H W p M) (n : base H W p N)
    (ne : M ≠ N) (b : M \ Y = N \ Y) :
    tag H W p M (Y ∩ M) = Sum.inr (M \ Y) := by
  have a : ¬ ∃ L, base H W p L ∧ M ≠ L ∧ Y ∩ M ⊆ L := by
    rintro ⟨L,l,u,t⟩
    refine (s L N M l n m ?_).elim u ne
    intro i q
    by_cases h : i ∈ Y
    · exact mem_union_left _ (t (mem_inter.mpr ⟨h,q⟩))
    · exact mem_union_right _ (mem_sdiff.mp
        (b ▸ mem_sdiff.mpr ⟨q,h⟩ : i ∈ N \ Y)).1
  rw [tag,if_neg a]
  congr 1
  ext e
  by_cases q : e ∈ M <;> simp [q]

lemma same_tag (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (s : sparse H W p) (m : base H W p M) (n : base H W p N)
    (a : side H p M (Y ∩ M)) (b : side H p N (Y ∩ N)) :
    tag H W p M (Y ∩ M) = tag H W p N (Y ∩ N) := by
  by_cases e : M = N
  · rw [e]
  rcases split_face hne hp s m n a b with t|t
  · have u : ∃ L, base H W p L ∧ M ≠ L ∧ Y ∩ M ⊆ L :=
      ⟨N,n,e,by rw [t]; exact inter_subset_right⟩
    have v : ∃ L, base H W p L ∧ N ≠ L ∧ Y ∩ N ⊆ L :=
      ⟨M,m,Ne.symm e,by rw [← t]; exact inter_subset_right⟩
    rw [tag,if_pos u,tag,if_pos v,t]
  · rw [fixed_side s m n e t,fixed_side s n m (Ne.symm e) t.symm,t]


noncomputable def labels (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (X : Finset V) :=
  (X.powerset.filter (base H W p)).biUnion fun M =>
    (M.powerset.filter (side H p M)).image (tag H W p M)

def mark (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (i : Finset V ⊕ Finset V)
    (Y : Finset V) :=
  ∃ M, base H W p M ∧ side H p M (Y ∩ M) ∧ tag H W p M (Y ∩ M) = i

lemma restrict_side (_hne : ∀ e ∈ H, e.Nonempty) (_m : base H W p M)
    {F : Finset (Finset V)} (f : fits H M F) (c : F.card = p)
    {R : Finset (Finset V)} (h : R ⊆ F) :
    side H p M (R.biUnion id) := by
  have t : R.biUnion id ⊆ M := biUnion_subset.mpr fun e a => (f.1 e (h a)).2
  refine ⟨t,R.card,(F \ R).card,size (part f h ?_),size (part f sdiff_subset ?_),?_⟩
  · exact fun e a v u => mem_biUnion.mpr ⟨e,a,u⟩
  · intro e a v u
    obtain ⟨r,l⟩ := mem_sdiff.mp a
    refine mem_sdiff.mpr ⟨(f.1 e r).2 u,?_⟩
    intro w
    obtain ⟨b,z,g⟩ := mem_biUnion.mp w
    exact disjoint_left.mp (f.2 e r b (h z) (by rintro rfl; contradiction)) u g
  · rw [add_comm,card_sdiff_add_card_eq_card h,c]

lemma on_subsets (hne : ∀ e ∈ H, e.Nonempty)
    {F : Finset (Finset V)} (f : fits H M F)
    {R S : Finset (Finset V)} (r : R ⊆ F) (s : S ⊆ F)
    (eq : R.biUnion id = S.biUnion id) : R ⊆ S := by
  intro e a
  obtain ⟨v,u⟩ := hne e (f.1 e (r a)).1
  have h : v ∈ R.biUnion id := mem_biUnion.mpr ⟨e,a,u⟩
  rw [eq] at h
  obtain ⟨b,z,g⟩ := mem_biUnion.mp h
  by_cases t : e = b
  · exact t.symm ▸ z
  exact (disjoint_left.mp (f.2 e (r a) b (s z) t) u g).elim

lemma many (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (x : X ⊆ W) (t : Pack H X p) :
    2^p ≤ (labels H W p X).card := by
  obtain ⟨M,m,h⟩ := take_base x t
  obtain ⟨F,c,f⟩ : ∃ F : Finset (Finset V), p ≤ F.card ∧ fits H M F := pack_iff.mp h.2.1
  have e : F.card = p := le_antisymm (by
    by_contra! z
    exact hp ((Nat.succ_le_of_lt z).trans (size (restrict f h.1)))) c
  let w := fun R : Finset (Finset V) => tag H W p M (R.biUnion id)
  have inj : Set.InjOn w (↑F.powerset) := by
    intro R r S s q
    have u := mem_powerset.mp r
    have v := mem_powerset.mp s
    have a := tag_inj (H := H) (W := W) (p := p) (restrict_side hne h f e u).1 (restrict_side hne h f e v).1 q
    exact Subset.antisymm (on_subsets hne f u v a) (on_subsets hne f v u a.symm)
  have sub : F.powerset.image w ⊆ labels H W p X := by
    intro i a
    obtain ⟨R,r,rfl⟩ := mem_image.mp a
    have z := restrict_side hne h f e (mem_powerset.mp r)
    exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mem_powerset.mpr m,h⟩,
      mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr z.1,z⟩,rfl⟩⟩
  have g := card_le_card sub
  rwa [card_image_iff.mpr inj,card_powerset,e] at g


lemma regular (hne : ∀ e ∈ H, e.Nonempty) (y : Y ⊆ W)
    (m : base H W p M) (a : side H p M (Y ∩ M)) :
    ¬ exceptional H W p Y := by
  obtain ⟨_,i,j,h,t,g⟩ := a
  rw [show M \ (Y ∩ M) = M \ Y by ext e; by_cases q : e ∈ M <;> simp [q]] at t
  have k := grow h (show Y ∩ M ⊆ Y from inter_subset_left)
  rintro ⟨L,l,s,f⟩
  have z := mem_powerset.mp l
  have b := join_pack hne (show Pack H L i from k.trans s) t
    (Disjoint.mono_left z disjoint_sdiff_self_right)
  rw [g] at b
  apply f
  apply grow b
  intro e v
  rcases mem_union.mp v with q|q
  · exact mem_sdiff.mpr ⟨y (z q),fun u => (mem_sdiff.mp u).2 q⟩
  · exact mem_sdiff.mpr ⟨m.1 (mem_sdiff.mp q).1,fun u =>
      (mem_sdiff.mp q).2 (mem_sdiff.mp u).1⟩

lemma bound (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1))
    (s : sparse H W p) :
    2^p * total H W p ≤ cnt W (fun Y => ¬ exceptional H W p Y) := by
  let S := W.powerset.filter fun X => Pack H X p
  let K := W.powerset.filter fun Y => ¬ exceptional H W p Y
  have l : (∑ _X ∈ S, 2^p) ≤ ∑ X ∈ S, (labels H W p X).card :=
    sum_le_sum fun _ h => many hne hp (mem_powerset.mp (mem_filter.mp h).1) (mem_filter.mp h).2
  rw [sum_const,smul_eq_mul,mul_comm] at l
  refine l.trans (matching_retention_label_count W S K (labels H W p)
    (mark H W p) (filter_subset _ _) ?_ ?_)
  · rintro Y _ i j ⟨M,m,a,rfl⟩ ⟨N,n,b,rfl⟩
    exact same_tag hne hp s m n a b
  intro X _ i hi
  obtain ⟨M,m,t⟩ := mem_biUnion.mp hi
  obtain ⟨x,q⟩ := mem_filter.mp m
  obtain ⟨A,a,rfl⟩ := mem_image.mp t
  have r := (mem_filter.mp a).2
  refine ⟨A,r.1.trans (mem_powerset.mp x),?_⟩
  intro Y y e
  have eq : Y ∩ M = A := by
    rw [← e]
    apply Subset.antisymm
    · exact subset_inter inter_subset_left (inter_subset_right.trans (mem_powerset.mp x))
    · exact subset_inter inter_subset_left (e.symm ▸ r.1)
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr y,regular hne y q (by rwa [eq])⟩,
    M,q,by rwa [eq],by rw [eq]⟩
end Retain.Free

open Finset Retain Retain.Power Retain.Free in
/-- Let H be a finite hypergraph whose edges are nonempty, and suppose W contains no p+1 pairwise disjoint edges. Call a subset of W top if it contains p pairwise disjoint edges. Suppose that whenever an inclusion-minimal top is contained in the union of two inclusion-minimal tops it equals one of them. Then the total power gap at p on W is nonnegative and 2^p times the number of top subsets of W is at most 2^|W|. -/
theorem matching_retention_cover_free {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬ Pack H W (p+1)) (s : sparse H W p) :
    0 ≤ sumV H W p ∧ 2^p * total H W p ≤ 2^W.card := by
  classical
  have b := Retain.Free.bound hne hp s
  constructor
  · rw [sumV_regular hne hp]
    omega
  · exact b.trans ((card_filter_le _ _).trans (card_powerset W).le)
