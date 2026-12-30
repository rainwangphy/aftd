import AFTD.Prelude

/-!
# balanced_triple_min_high_obstruction

Topic: fair_division   Node: 6eb9eb864c3b

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. Experiment 93023. Refutation of minimizing the number of high triples before controlling unused extensions. See induction3445.md.

On 16 points there are disjoint predicates H,L on finite sets with no four disjoint triples satisfying either predicate throughout. Among matchings of four triples avoiding L the minimum number of rows in H is one. Every matching attaining that minimum has a row with two distinct unused points, each of which makes all triples in the extended four-set satisfy H. Some matching of four triples avoiding L has no such row.
-/

/-!
OP-3985, IN-3445. Experiment 93023. Minimizing the number of high
rows before testing unused extensions can exclude every solution.
The example has type counts 2, 3 and 11. The rank estimates count
intersections with the first two classes.
-/

open Finset
namespace MinHigh3445

abbrev Row := Finset (Fin 16)
abbrev Rows := Fin 4 → Row

def A : Row := {0,1}
def B : Row := {2,3,4}

def H (e : Row) : Prop :=
  (e ∩ A).card ≤ 1 ∧ 1 ≤ (e ∩ B).card ∧ (e ∩ B).card ≤ 2

def L (e : Row) : Prop :=
  2 ≤ (e ∩ A).card ∨ 3 ≤ (e ∩ B).card ∨
    (1 ≤ (e ∩ A).card ∧ (e ∩ B).card = 0)

instance : DecidablePred H := fun e => by unfold H; infer_instance
instance : DecidablePred L := fun e => by unfold L; infer_instance

lemma ca : A.card = 2 := by decide
lemma cb : B.card = 3 := by decide
lemma ab : Disjoint A B := by decide

def first : Rows := ![{2,5,6},{7,8,9},{10,11,12},{13,14,15}]
def second : Rows := ![{0,2,5},{1,3,6},{7,8,9},{10,11,12}]

variable {F : Rows}

lemma counts (sep : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (X : Row) :
    ∑ i, (F i ∩ X).card ≤ X.card := by
  have sub : univ.biUnion (fun i => F i ∩ X) ⊆ X :=
    biUnion_subset.mpr fun i _ => inter_subset_right
  have h := card_le_card sub
  rwa [card_biUnion (fun i _ j _ ne => (sep i j ne).mono inter_subset_left inter_subset_left)] at h

lemma ranks (sep : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    (∃ i, ¬ H (F i)) ∧ ∃ i, ¬ L (F i) := by
  have aa := counts sep A
  have bb := counts sep B
  rw [ca] at aa
  rw [cb] at bb
  constructor
  · by_contra! all
    have h : ∑ _i : Fin 4, 1 ≤ ∑ i, (F i ∩ B).card :=
      sum_le_sum (fun i _ => (all i).2.1)
    norm_num at h
    omega
  by_contra! all
  have h : ∑ _i : Fin 4, 3 ≤ ∑ i, (3*(F i ∩ A).card + (F i ∩ B).card) := by
    refine sum_le_sum ?_
    intro i _
    have l := all i
    unfold L at l
    omega
  rw [sum_add_distrib, ← mul_sum] at h
  norm_num at h
  omega

lemma neutral {e : Row} (lo : ¬ L e) (hi : ¬ H e) : Disjoint e (A ∪ B) := by
  unfold H at hi
  unfold L at lo
  apply disjoint_union_right.mpr
  constructor <;> rw [disjoint_iff_inter_eq_empty, ← card_eq_zero] <;> omega

lemma meet (tr : ∀ i, (F i).card = 3)
    (sep : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (ok : ∀ i, ¬ L (F i)) :
    ∃ i, H (F i) := by
  by_contra! none
  have sub : univ.biUnion F ⊆ (A ∪ B)ᶜ := by
    apply biUnion_subset.mpr
    exact fun i _ _ h => mem_compl.mpr (disjoint_left.mp (neutral (ok i) (none i)) h)
  have size := card_le_card sub
  rw [card_biUnion (fun i _ j _ => sep i j),card_compl,Fintype.card_fin,
    card_union_of_disjoint ab,ca,cb] at size
  simp [tr] at size

lemma hit {e : Row} {x : Fin 16} (ce : e.card = 3) (out : x ∉ e)
    (a : (insert x e ∩ A).card ≤ 1) (b : (insert x e ∩ B).card = 2) :
    ∀ T ⊆ insert x e, T.card = 3 → H T := by
  intro T sub ct
  have sa := (card_le_card (inter_subset_inter sub (Subset.refl A))).trans a
  have sb := card_le_card (inter_subset_inter sub (Subset.refl B))
  have sc := card_le_card (show T \ B ⊆ insert x e \ B from
    fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  have q := card_sdiff_add_card_inter (insert x e) B
  rw [card_insert_of_notMem out,ce] at q
  have r := card_sdiff_add_card_inter T B
  exact ⟨sa,by omega,by omega⟩

lemma extra {e X : Row} {x : Fin 16} (out : x ∉ e) :
    (insert x e ∩ X).card = (e ∩ X).card + if x ∈ X then 1 else 0 := by
  by_cases h : x ∈ X
  · rw [if_pos h,show insert x e ∩ X = insert x (e ∩ X) by ext y; simp; grind,
      card_insert_of_notMem (fun hx => out (mem_inter.mp hx).1)]
  rw [if_neg h,add_zero,show insert x e ∩ X = e ∩ X by ext y; simp; grind]

set_option maxHeartbeats 900000 in
lemma failure (tr : ∀ i, (F i).card = 3)
    (sep : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (ok : ∀ i, ¬ L (F i))
    (unique : ∀ i j, H (F i) → H (F j) → i = j) :
    ∃ i x y, x ≠ y ∧ (∀ j, x ∉ F j) ∧ (∀ j, y ∉ F j) ∧
      (∀ T ⊆ insert x (F i), T.card = 3 → H T) ∧
      ∀ T ⊆ insert y (F i), T.card = 3 → H T := by
  obtain ⟨i,hi⟩ := meet tr sep ok
  let U := (univ.biUnion F)ᶜ
  have free (x) (hx : x ∈ U) (j) : x ∉ F j :=
    fun h => mem_compl.mp hx (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  have cu : U.card = 4 := by
    unfold U
    rw [card_compl,Fintype.card_fin,card_biUnion (fun i _ j _ => sep i j)]
    simp [tr]
  have split (X : Row) (sub : X ⊆ A ∪ B) :
      (U ∩ X).card + (F i ∩ X).card = X.card := by
    have eq : X ∩ univ.biUnion F = F i ∩ X := by
      ext x
      constructor
      · intro h
        obtain ⟨hx,hx'⟩ := mem_inter.mp h
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx'
        have hg : H (F j) := by
          by_contra no
          exact disjoint_left.mp (neutral (ok j) no) hj (sub hx)
        obtain rfl := unique j i hg hi
        exact mem_inter.mpr ⟨hj,hx⟩
      · intro h
        obtain ⟨hx,hx'⟩ := mem_inter.mp h
        exact mem_inter.mpr ⟨hx',mem_biUnion.mpr ⟨i,mem_univ _,hx⟩⟩
    have q := card_sdiff_add_card_inter X (univ.biUnion F)
    rw [eq,show X \ univ.biUnion F = U ∩ X by ext x; simp [U,and_comm]] at q
    exact q
  have aa := split A subset_union_left
  have bb := split B subset_union_right
  rw [ca] at aa
  rw [cb] at bb
  obtain ⟨a,b,c⟩ := hi
  have pick : ∃ Y : Row, Y ⊆ U ∧ 1 < Y.card ∧
      ∀ x ∈ Y, (insert x (F i) ∩ A).card ≤ 1 ∧ (insert x (F i) ∩ B).card = 2 := by
    by_cases h : (F i ∩ B).card = 1
    · refine ⟨U ∩ B,inter_subset_left,by omega,?_⟩
      intro x hx
      obtain ⟨xu,xb⟩ := mem_inter.mp hx
      have xa := disjoint_right.mp ab xb
      rw [extra (free x xu i),extra (free x xu i),if_neg xa,if_pos xb]
      omega
    by_cases h' : (F i ∩ A).card = 0
    · refine ⟨U ∩ A,inter_subset_left,by omega,?_⟩
      intro x hx
      obtain ⟨xu,xa⟩ := mem_inter.mp hx
      have xb := disjoint_left.mp ab xa
      rw [extra (free x xu i),extra (free x xu i),if_pos xa,if_neg xb]
      omega
    refine ⟨U \ (A ∪ B),sdiff_subset,?_,?_⟩
    · have s := card_sdiff_add_card_inter U (A ∪ B)
      rw [inter_union_distrib_left] at s
      have u := card_union_add_card_inter (U ∩ A) (U ∩ B)
      omega
    intro x hx
    obtain ⟨xu,xout⟩ := mem_sdiff.mp hx
    have xa : x ∉ A := fun v => xout (mem_union_left _ v)
    have xb : x ∉ B := fun v => xout (mem_union_right _ v)
    rw [extra (free x xu i),extra (free x xu i),if_neg xa,if_neg xb]
    omega
  obtain ⟨Y,sub,many,h⟩ := pick
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
  have good (d) (hd : d ∈ Y) := hit (tr i) (free d (sub hd) i) (h d hd).1 (h d hd).2
  exact ⟨i,x,y,ne,free x (sub hx),free y (sub hy),good x hx,good y hy⟩

lemma needs_two {e : Row} {d : Fin 16} (ce : e.card = 3) (out : d ∉ e)
    (hit : ∀ T ⊆ insert d e, T.card = 3 → H T) : 2 ≤ (insert d e ∩ B).card := by
  by_contra! lt
  have count := card_sdiff_add_card_inter (insert d e) B
  rw [card_insert_of_notMem out,ce] at count
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (show 3 ≤ (insert d e \ B).card by omega)
  have high := (hit T (sub.trans sdiff_subset) ct).2.1
  have off : Disjoint T B := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2
  rw [disjoint_iff_inter_eq_empty.mp off,card_empty] at high
  omega

lemma safe (i : Fin 4) (x y : Fin 16) (fx : ∀ j, x ∉ second j) (fy : ∀ j, y ∉ second j)
    (a : ∀ T ⊆ insert x (second i), T.card = 3 → H T)
    (b : ∀ T ⊆ insert y (second i), T.card = 3 → H T) : x = y := by
  have card : ∀ j, (second j).card = 3 := by decide
  have bound : ∀ j, (second j ∩ B).card ≤ 1 := by decide
  have only : ∀ d ∈ B, (∀ j, d ∉ second j) → d = 4 := by decide
  have need (d : Fin 16) (fd : ∀ j, d ∉ second j)
      (hd : ∀ T ⊆ insert d (second i), T.card = 3 → H T) : d = 4 := by
    have h := needs_two (card i) (fd i) hd
    rw [extra (fd i)] at h
    exact only d (by by_contra no; rw [if_neg no] at h; have := bound i; omega) fd
  exact (need x fx a).trans (need y fy b).symm

end MinHigh3445

open MinHigh3445 in
set_option maxHeartbeats 1000000 in

theorem balanced_triple_min_high_obstruction :
    ∃ H L : Finset (Fin 16) → Prop,
      (∀ e, H e → ¬ L e) ∧
      (∀ F : Fin 4 → Finset (Fin 16), (∀ i, (F i).card = 3) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
        (∃ i, ¬ H (F i)) ∧ (∃ i, ¬ L (F i))) ∧
      (∃ F : Fin 4 → Finset (Fin 16), (∀ i, (F i).card = 3) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (∀ i, ¬ L (F i)) ∧
        ∃ i, H (F i) ∧ ∀ j, H (F j) → j = i) ∧
      (∀ F : Fin 4 → Finset (Fin 16), (∀ i, (F i).card = 3) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, ¬ L (F i)) →
        (∃ i, H (F i)) ∧ ((∀ i j, H (F i) → H (F j) → i = j) →
          ∃ i x y, x ≠ y ∧ (∀ j, x ∉ F j) ∧ (∀ j, y ∉ F j) ∧
            (∀ T ⊆ insert x (F i), T.card = 3 → H T) ∧
            ∀ T ⊆ insert y (F i), T.card = 3 → H T)) ∧
      ∃ F : Fin 4 → Finset (Fin 16), (∀ i, (F i).card = 3) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (∀ i, ¬ L (F i)) ∧
        ∀ i x y, (∀ j, x ∉ F j) → (∀ j, y ∉ F j) →
          (∀ T ⊆ insert x (F i), T.card = 3 → H T) →
          (∀ T ⊆ insert y (F i), T.card = 3 → H T) → x = y := by
  refine ⟨H,L,?_,fun _ _ sep => ranks sep,⟨first,?_,?_,?_,?_⟩,
    fun _ tr sep ok => ⟨meet tr sep ok,failure tr sep ok⟩,
    ⟨second,?_,?_,?_,safe⟩⟩
  · intro e h l
    unfold H at h
    unfold L at l
    omega
  all_goals decide
