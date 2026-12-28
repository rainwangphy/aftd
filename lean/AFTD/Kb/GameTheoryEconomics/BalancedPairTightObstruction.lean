import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSpareLimit
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction

/-!
# balanced_pair_tight_obstruction

Topic: fair_division   Node: 6790a9a080d6

Provenance: helper lemma. IN-3145, OP-3985, arXiv:2612.29275 §7 and Appendix B. A structural obstruction for balanced_pair_single_bad, using the tight-neighborhood principle of epmms_extremal_hall_obstruction and matching two representatives per observer. See packets.md.

Given m at least 3n and arbitrary real set valuations, choose a triple per observer maximizing the sum of their minimum values on pairs inside their respective triples, subject to every row family covering at least twice as many items as rows. There are pairwise disjoint own pairs inside these triples with the following property. If two distinct items outside all pairs are unsafe at the same pair j, witnessed respectively by observers i and l, then a row set S of size at least two contains j and excludes i and l. The union of triples in S equals the union of assigned pairs in S and has size twice the number of rows. An observer witnesses an unsafe spare if it values each pair of the extended triple strictly above its own pair.
-/

set_option maxHeartbeats 1000000
open Finset
namespace Cover3145
variable {n m k : ℕ}
abbrev Bundles (n m : ℕ) := Fin n → Finset (Fin m)
abbrev Values (n m : ℕ) := Fin n → Finset (Fin m) → ℝ

def floorBound (k : ℕ) (u : Finset (Fin m) → ℝ) (X : Finset (Fin m)) (t : ℝ) :=
  X.card = k+1 ∧ ∀ Y ⊆ X, Y.card = k → t ≤ u Y

def feasible (k : ℕ) (v : Values n m) (T : Bundles n m) (t : Fin n → ℝ) :=
  (∀ i, floorBound k (v i) (T i) (t i)) ∧ ∀ S : Finset (Fin n), k*S.card ≤ (S.biUnion T).card

def optimalCover (k : ℕ) (v : Values n m) (T : Bundles n m) (t : Fin n → ℝ) :=
  feasible k v T t ∧ ∀ U r, feasible k v U r → (∑ i, r i) ≤ ∑ i, t i

def packed (k : ℕ) (C T : Bundles n m) :=
  (∀ i, (C i).card = k ∧ C i ⊆ T i) ∧ ∀ i j, i ≠ j → Disjoint (C i) (C j)

def attack (k : ℕ) (v : Values n m) (C : Bundles n m) (i j : Fin n) (d : Fin m) :=
  ∀ Y ⊆ insert d (C j), Y.card = k → v i (C i) < v i Y

variable {C T : Bundles n m} {t : Fin n → ℝ} {v : Values n m} {i j : Fin n} {d : Fin m}

lemma count (pack : packed k C T) (S : Finset (Fin n)) :
    (S.biUnion C).card = k*S.card := by
  rw [card_biUnion (fun x _ y _ ne => pack.2 x y ne)]
  simp [fun a => (pack.1 a).1,Nat.mul_comm]

lemma subset (pack : packed k C T) (S : Finset (Fin n)) :
    S.biUnion C ⊆ S.biUnion T := by
  intro x hx
  obtain ⟨l,hl,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨l,hl,(pack.1 l).2 h⟩

lemma replace (opt : optimalCover k v T t) (pack : packed k C T)
    (free : ∀ l, d ∉ C l) (lose : attack k v C i j d) :
    ∃ S : Finset (Fin n), i ∉ S ∧
      ((insert d (C j)) ∪ S.biUnion T).card ≤ k*S.card+k-1 := by
  classical
  let X := insert d (C j)
  have sz : X.card = k+1 := by unfold X; rw [card_insert_of_notMem (free j),(pack.1 j).1]
  have non : (X.powersetCard k).Nonempty := by
    obtain ⟨D,hD,hk⟩ := exists_subset_card_eq (show k ≤ X.card by omega)
    exact ⟨D,mem_powersetCard.mpr ⟨hD,hk⟩⟩
  obtain ⟨D,hD,mn⟩ := exists_min_image (X.powersetCard k) (v i) non
  obtain ⟨subD,szD⟩ := mem_powersetCard.mp hD
  have strict := lt_of_le_of_lt ((opt.1.1 i).2 _ (pack.1 i).2 (pack.1 i).1)
    (lose D subD szD)
  let U := Function.update T i X
  let r := Function.update t i (v i D)
  have bound (l) : floorBound k (v l) (U l) (r l) := by
    by_cases h : l = i
    · subst l
      simp only [U,r,Function.update_self]
      exact ⟨sz,fun Y sub sy => mn Y (mem_powersetCard.mpr ⟨sub,sy⟩)⟩
    simpa only [U,r,Function.update_of_ne h] using opt.1.1 l
  have bad : ¬∀ A : Finset (Fin n), k*A.card ≤ (A.biUnion U).card := by
    intro hall
    apply (opt.2 U r ⟨bound,hall⟩).not_gt
    apply sum_lt_sum
    · intro l _
      by_cases h : l = i
      · subst l; simpa [r] using strict.le
      simp [r,Function.update_of_ne h]
    exact ⟨i,mem_univ _,by simpa [r] using strict⟩
  push Not at bad
  obtain ⟨A,ha⟩ := bad
  have off (S : Finset (Fin n)) (hi : i ∉ S) : S.biUnion U = S.biUnion T := by
    ext x
    simp only [mem_biUnion]
    constructor <;> rintro ⟨l,hl,hx⟩
    · have ne : l ≠ i := by rintro rfl; contradiction
      exact ⟨l,hl,by simpa only [U,Function.update_of_ne ne] using hx⟩
    have ne : l ≠ i := by rintro rfl; contradiction
    exact ⟨l,hl,by simpa only [U,Function.update_of_ne ne] using hx⟩
  have ia : i ∈ A := by
    by_contra h
    rw [off A h] at ha
    exact (opt.1.2 A).not_gt ha
  refine ⟨A.erase i,notMem_erase _ _,?_⟩
  have bad' : ((insert i (A.erase i)).biUnion U).card < k*(insert i (A.erase i)).card := by
    rwa [insert_erase ia]
  rw [biUnion_insert,off _ (notMem_erase _ _),card_insert_of_notMem (notMem_erase _ _),
    Nat.mul_add,Nat.mul_one] at bad'
  simp only [U,Function.update_self,X] at bad'
  omega

lemma constrained (opt : optimalCover 2 v T t) (pack : packed 2 C T)
    (free : ∀ l, d ∉ C l) (lose : attack 2 v C i j d) :
    ∃ S : Finset (Fin n), j ∈ S ∧ i ∉ S ∧ S.biUnion T ⊆ insert d (S.biUnion C) := by
  classical
  obtain ⟨S,off,low⟩ := replace opt pack free lose
  have fresh : d ∉ S.biUnion C := by
    intro h
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp h
    exact free l hl
  have sub : insert d (S.biUnion C) ⊆ insert d (C j) ∪ S.biUnion T := by
    refine insert_subset (mem_union_left _ (mem_insert_self _ _)) ?_
    exact (subset pack S).trans subset_union_right
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem fresh,count pack S]
    omega)
  have big : C j ⊆ S.biUnion C := by
    intro g hg
    have h : g ∈ insert d (S.biUnion C) :=
      eq.symm ▸ mem_union_left (S.biUnion T) (mem_insert_of_mem hg)
    exact (mem_insert.mp h).resolve_left fun gd => free j (gd ▸ hg)
  have inside : j ∈ S := by
    by_contra hj
    have less : (insert j S).biUnion C ⊆ S.biUnion C := by
      rw [biUnion_insert]
      exact union_subset big (Subset.refl _)
    have sz := card_le_card less
    rw [count pack,count pack,card_insert_of_notMem hj] at sz
    omega
  exact ⟨S,inside,off,by rw [eq]; exact subset_union_right⟩

lemma meet (pack : packed k C T) (A B : Finset (Fin n)) :
    A.biUnion C ∩ B.biUnion C ⊆ (A ∩ B).biUnion C := by
  intro x hx
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp (mem_inter.mp hx).1
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
  have eq : a = b := by
    by_contra ne
    exact disjoint_left.mp (pack.2 a b ne) xa xb
  exact mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨ha,eq.symm ▸ hb⟩,xa⟩
end Cover3145
open Cover3145

lemma Cover3145.block_pair {n m : ℕ} (v : Values n m)
    (C T : Bundles n m) (t : Fin n → ℝ)
    (opt : optimalCover 2 v T t) (pack : packed 2 C T)
    (i l j : Fin n) (d e : Fin m) (ne : d ≠ e)
    (fd : ∀ a, d ∉ C a) (fe : ∀ a, e ∉ C a)
    (ad : attack 2 v C i j d) (ae : attack 2 v C l j e) :
    ∃ S : Finset (Fin n), j ∈ S ∧ i ∉ S ∧ l ∉ S ∧ 2 ≤ S.card ∧
      S.biUnion T = S.biUnion C ∧ (S.biUnion T).card = 2*S.card := by
  obtain ⟨A,ja,ia,subA⟩ := constrained opt pack fd ad
  obtain ⟨B,jb,lb,subB⟩ := constrained opt pack fe ae
  have eq : (A ∩ B).biUnion T = (A ∩ B).biUnion C := by
    refine Subset.antisymm ?_ (Cover3145.subset pack _)
    intro g hg
    obtain ⟨r,hr,gr⟩ := mem_biUnion.mp hg
    obtain ⟨ra,rb⟩ := mem_inter.mp hr
    have hA := mem_insert.mp (subA (mem_biUnion.mpr ⟨r,ra,gr⟩))
    have hB := mem_insert.mp (subB (mem_biUnion.mpr ⟨r,rb,gr⟩))
    rcases hA with rfl|hA
    · obtain ⟨a,_,ga⟩ := mem_biUnion.mp (hB.resolve_left ne)
      exact False.elim (fd a ga)
    rcases hB with rfl|hB
    · obtain ⟨a,_,ga⟩ := mem_biUnion.mp hA
      exact False.elim (fe a ga)
    exact meet pack A B (mem_inter.mpr ⟨hA,hB⟩)
  have size : ((A ∩ B).biUnion T).card = 2*(A ∩ B).card := by rw [eq,count pack]
  have hj := mem_inter.mpr (show j ∈ A ∧ j ∈ B from ⟨ja,jb⟩)
  refine ⟨A ∩ B,hj,fun h => ia (mem_inter.mp h).1,fun h => lb (mem_inter.mp h).2,?_,eq,size⟩
  have sub : T j ⊆ (A ∩ B).biUnion T := fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩
  have bound := card_le_card sub
  rw [size,(opt.1.1 j).1] at bound
  omega

namespace Cover3145
variable {n m : ℕ}

def ample (T : Bundles n m) :=
  (∀ i, (T i).card = 3) ∧ ∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion T).card

lemma enough (size : 3*n ≤ m) : ∃ T : Bundles n m, ample T := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n × Fin 3) (β := Fin m) (by simpa [Nat.mul_comm] using size)
  let T := fun i => univ.image (fun b => e (i,b))
  have sz (i) : (T i).card = 3 := by
    unfold T
    rw [card_image_of_injective]
    · simp
    exact fun x y h => (Prod.mk.inj (e.injective h)).2
  have dis (a b : Fin n) (ne : a ≠ b) : Disjoint (T a) (T b) := by
    refine disjoint_left.mpr fun g h k => ?_
    obtain ⟨r,_,eq⟩ := mem_image.mp h
    obtain ⟨s,_,eq'⟩ := mem_image.mp k
    exact ne (Prod.mk.inj (e.injective (eq.trans eq'.symm))).1
  refine ⟨T,sz,fun S => ?_⟩
  rw [card_biUnion (fun a _ b _ ne => dis a b ne)]
  simp only [sz,sum_const,smul_eq_mul]
  omega

lemma pack_exists {T : Bundles n m} (h : ample T) : ∃ C, packed 2 C T := by
  classical
  let W := fun p : Fin n × Fin 2 => T p.1
  have hall (S : Finset (Fin n × Fin 2)) : S.card ≤ (S.biUnion W).card := by
    have sub : S ⊆ (S.image Prod.fst) ×ˢ univ :=
      fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have sub' : (S.image Prod.fst).biUnion T ⊆ S.biUnion W := by
      intro x hx
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨y,hy,xi⟩
    have bound := card_le_card sub
    rw [card_product,card_univ,Fintype.card_fin] at bound
    exact bound.trans ((Nat.mul_comm _ _).le.trans ((h.2 _).trans (card_le_card sub')))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective W).mp hall
  let C := fun i => univ.image (fun b => f (i,b))
  refine ⟨C,fun i => ⟨?_,?_⟩,?_⟩
  · unfold C
    rw [card_image_of_injective]
    · simp
    exact fun x y eq => (Prod.mk.inj (inj eq)).2
  · intro g hg
    obtain ⟨b,_,rfl⟩ := mem_image.mp hg
    exact mem (i,b)
  intro i j ne
  refine disjoint_left.mpr fun g h k => ?_
  obtain ⟨r,_,eq⟩ := mem_image.mp h
  obtain ⟨s,_,eq'⟩ := mem_image.mp k
  exact ne (Prod.mk.inj (inj (eq.trans eq'.symm))).1

lemma optimal_exists (v : Values n m) (size : 3*n ≤ m) :
    ∃ T t, optimalCover 2 v T t := by
  classical
  have localMax (T : Bundles n m) (h : ample T) (i : Fin n) :
      ∃ b, floorBound 2 (v i) (T i) b ∧ ∀ a, floorBound 2 (v i) (T i) a → a ≤ b := by
    obtain ⟨X,hX,sx⟩ := exists_subset_card_eq (show 2 ≤ (T i).card by rw [h.1 i]; decide)
    obtain ⟨Y,hY,mn⟩ := exists_min_image ((T i).powersetCard 2) (v i)
      ⟨X,mem_powersetCard.mpr ⟨hX,sx⟩⟩
    obtain ⟨hy,sy⟩ := mem_powersetCard.mp hY
    exact ⟨v i Y,⟨h.1 i,fun Z sub sz => mn Z (mem_powersetCard.mpr ⟨sub,sz⟩)⟩,
      fun _ ha => ha.2 Y hy sy⟩
  let b := fun (T : Bundles n m) (i : Fin n) =>
    if h : ample T then (localMax T h i).choose else (0 : ℝ)
  have spec (T : Bundles n m) (h : ample T) (i : Fin n) :
      floorBound 2 (v i) (T i) (b T i) ∧
      ∀ a, floorBound 2 (v i) (T i) a → a ≤ b T i := by
    simpa only [b,dif_pos h] using (localMax T h i).choose_spec
  obtain ⟨U,hu⟩ := enough size
  obtain ⟨T,hT,mx⟩ := exists_max_image (univ.filter (ample (n := n) (m := m)))
    (fun T => ∑ i, b T i) ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have ht := (mem_filter.mp hT).2
  refine ⟨T,b T,⟨fun i => (spec T ht i).1,ht.2⟩,fun R a ha => ?_⟩
  have hr : ample R := ⟨fun i => (ha.1 i).1,ha.2⟩
  exact le_trans (sum_le_sum fun i _ => (spec R hr i).2 _ (ha.1 i))
    (mx R (mem_filter.mpr ⟨mem_univ _,hr⟩))
end Cover3145

theorem balanced_pair_tight_obstruction {n m : ℕ} (size : 3*n ≤ m) (v : Values n m) :
    ∃ (C T : Bundles n m) (t : Fin n → ℝ),
      optimalCover 2 v T t ∧ packed 2 C T ∧
      ∀ (i l j : Fin n) (d e : Fin m), d ≠ e → (∀ a, d ∉ C a) → (∀ a, e ∉ C a) →
      attack 2 v C i j d → attack 2 v C l j e →
      ∃ S : Finset (Fin n), j ∈ S ∧ i ∉ S ∧ l ∉ S ∧ 2 ≤ S.card ∧
        S.biUnion T = S.biUnion C ∧ (S.biUnion T).card = 2*S.card := by
  obtain ⟨T,t,h⟩ := optimal_exists v size
  obtain ⟨C,hc⟩ := pack_exists (T := T) ⟨fun i => (h.1.1 i).1,h.1.2⟩
  exact ⟨C,T,t,h,hc,block_pair v C T t h hc⟩
