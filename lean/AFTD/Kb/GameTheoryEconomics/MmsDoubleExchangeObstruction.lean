import AFTD.Prelude

/-!
# mms_double_exchange_obstruction

Topic: fair_division   Node: 3f415a68706e

Provenance: helper lemma. OP-4106, IN-3104. Limitation of a proposed exact-half price repair for subadditive_half_mms_double_benchmark, motivated by the different potential of arXiv:2612.31277 §3.2. The example concerns the proposed repair only.

There are four players and eight labels per player on a common finite ground set. Each player's classes are pairwise disjoint. On each class a nonempty family of pairwise intersecting subsets describes the deletions to hit. Choose one label per player and nonnegative individual prices of total at most one each, with disjoint positive supports. A player's nonnegative score must be at most the price of every listed deletion on its chosen label. All four can have positive scores. Nevertheless for any positive player weights some such choice with exactly one zero score has weighted sum strictly greater than that of every choice with all scores positive.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
namespace MmsExchange
open Finset
open scoped Classical
noncomputable section

abbrev I := Bool × Bool
abbrev B := Option Bool
abbrev J := Bool ⊕ Fin 6
-- Keep the grid cardinal abstract in carrier computations.
def width : ℕ := Classical.choose (show ∃ n : ℕ, n = 400 from ⟨400,rfl⟩)
lemma width_eq : width = 400 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 400 from ⟨400,rfl⟩)
abbrev H := Fin width
abbrev V := Option (Fin 6 × Fin 14)
abbrev G := (B × V) ⊕ (Fin 6 × H × H)

def board (b : B) : Finset G := univ.image (fun v : V => Sum.inl (b,v))
def tips (b : B) (a : Fin 6) : Finset G :=
  univ.image (fun j : Fin 14 => Sum.inl (b,some (a,j)))
def sheet (a : Fin 6) : Finset G :=
  univ.image (fun x : H × H => Sum.inr (a,x))
def cross (a : Fin 6) (k : H) :=
  (sheet a).filter fun g => match g with
    | .inl _ => False
    | .inr x => x.2.1 = k ∨ x.2.2 = k
def owner (i : I) (r : Bool) : B := if r then none else some i.1
def other (i : I) : B := some (!i.1)
def region (i : I) : J → Finset G
  | .inl r => board (owner i r)
  | .inr a => tips (other i) a ∪ sheet a
def danger (i : I) : J → Finset G → Prop
  | .inl r, D => D ⊆ board (owner i r) ∧ D.card = 43
  | .inr a, D => D = tips (other i) a ∨
      ∃ g ∈ tips (other i) a, ∃ k, D = insert g (cross a k)

def legal (l : I → J) (p : I → G → ℝ) (t : I → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ (∀ i g, 0 ≤ p i g) ∧ (∀ i, ∑ g, p i g ≤ 1) ∧
    (∀ i j, i ≠ j → ∀ g, p i g = 0 ∨ p j g = 0) ∧
    (∀ i D, danger i (l i) D → t i ≤ ∑ g ∈ D, p i g)

lemma board_card (b : B) : (board b).card = 85 := by
  rw [board,card_image_of_injective _ (by intro x y; simp),card_univ]
  simp [V,Fintype.card_option]
lemma tips_card (b : B) (a : Fin 6) : (tips b a).card = 14 := by
  rw [tips,card_image_of_injective _ (by intro x y; simp),card_univ,Fintype.card_fin]

lemma board_dis {b c : B} (e : b ≠ c) : Disjoint (board b) (board c) := by
  rw [disjoint_left]
  rintro g hg hh
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  simp [board,e.symm] at hh

lemma tips_dis {b c : B} {a z : Fin 6} (e : b ≠ c ∨ a ≠ z) :
    Disjoint (tips b a) (tips c z) := by
  rw [disjoint_left]
  rintro g hg hh
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  rcases e with e|e <;> simp [tips,e.symm] at hh

lemma tips_sub (b : B) (a : Fin 6) : tips b a ⊆ board b := by
  intro g h
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  simp [board]

lemma side_dis (b : B) (a : Fin 6) : Disjoint (board b) (sheet a) := by
  rw [disjoint_left]
  intro g hg h
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  simp [sheet] at h

lemma sep (i : I) : Pairwise fun j k => Disjoint (region i j) (region i k) := by
  have diff (r) : owner i r ≠ other i := by cases r <;> cases e : i.1 <;> simp [owner,other,e]
  have both (r) (a) : Disjoint (region i (.inl r)) (region i (.inr a)) :=
    disjoint_union_right.mpr ⟨(board_dis (diff r)).mono_right (tips_sub _ _),side_dis _ _⟩
  rintro (r|a) (s|z) e
  · apply board_dis
    cases r <;> cases s <;> simp_all [owner]
  · exact both _ _
  · exact (both _ _).symm
  · have az : a ≠ z := fun h => e (congrArg Sum.inr h)
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨tips_dis (.inr az),
      (side_dis _ _).mono_left (tips_sub _ _)⟩,disjoint_union_right.mpr
      ⟨((side_dis _ _).mono_left (tips_sub _ _)).symm, ?_⟩⟩
    rw [disjoint_left]
    intro g hg hh
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    simp [sheet,az.symm] at hh

lemma inside (i : I) (j : J) (D : Finset G) (h : danger i j D) : D ⊆ region i j := by
  cases j with
  | inl r => exact h.1
  | inr a =>
    rcases h with rfl|⟨g,hg,k,rfl⟩
    · exact subset_union_left
    · exact insert_subset (mem_union_left _ hg) ((filter_subset _ _).trans subset_union_right)

lemma meet (i : I) (j : J) (D E : Finset G) (d : danger i j D) (e : danger i j E) :
    (D ∩ E).Nonempty := by
  cases j with
  | inl r =>
    by_contra no
    have dis := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp no)
    have h := card_le_card (union_subset d.1 e.1)
    rw [card_union_of_disjoint dis, d.2,e.2,board_card] at h
    omega
  | inr a =>
    rcases d with rfl|⟨x,hx,k,rfl⟩ <;> rcases e with rfl|⟨y,hy,l,rfl⟩
    · rw [inter_self]; exact card_pos.mp (by rw [tips_card]; decide)
    · exact ⟨y,mem_inter.mpr ⟨hy,mem_insert_self _ _⟩⟩
    · exact ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,hx⟩⟩
    · refine ⟨Sum.inr (a,k,l),mem_inter.mpr ⟨mem_insert_of_mem ?_,mem_insert_of_mem ?_⟩⟩ <;>
        simp [cross,sheet]

lemma has (i : I) (j : J) : ∃ D, danger i j D := by
  cases j with
  | inr a => exact ⟨_,Or.inl rfl⟩
  | inl r =>
    obtain ⟨D,d,h⟩ := exists_subset_card_eq (s := board (owner i r))
      (n := 43) (by rw [board_card]; decide)
    exact ⟨D,d,h⟩

lemma sum_mask {X : Type} [Fintype X] [DecidableEq X] (s : Finset X) (f : X → ℝ) :
    (∑ x, if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

lemma small_cross (a : Fin 6) (p : G → ℝ) (p0 : ∀ g, 0 ≤ p g) (cap : ∑ g, p g ≤ 1) :
    ∃ k, ∑ g ∈ cross a k, p g ≤ 1/200 := by
  have one (g : G) : (∑ k : H, if g ∈ cross a k then p g else 0) ≤ 2 * p g := by
    rcases g with g|⟨b,u,v⟩
    · simpa [cross,sheet] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (p0 (.inl g))
    calc
      _ ≤ ∑ k : H, ((if u = k then p (.inr (b,u,v)) else 0) +
                    (if v = k then p (.inr (b,u,v)) else 0)) := by
        apply sum_le_sum
        intro k _
        by_cases uk : u = k <;> by_cases vk : v = k <;>
          simp only [cross,mem_filter,uk,vk] <;> split_ifs <;>
          first | linarith [p0 (.inr (b,u,v))] | simp_all
      _ = _ := by rw [sum_add_distrib]; simp [two_mul]
  have mass : (∑ k, ∑ g ∈ cross a k, p g) ≤ 2 := by
    have h := sum_le_sum (s := univ) fun g _ => one g
    rw [sum_comm, ← mul_sum] at h
    simpa only [sum_mask] using h.trans
      (show 2 * ∑ g, p g ≤ 2 by linarith)
  by_contra! h
  have sz : Fintype.card H = 400 := (Fintype.card_fin width).trans width_eq
  have ne : (univ : Finset H).Nonempty := card_pos.mp (by rw [card_univ,sz]; decide)
  have strict := sum_lt_sum_of_nonempty (s:=univ) ne fun k _ => h k
  rw [sum_const,nsmul_eq_mul,card_univ,sz] at strict
  norm_num at strict
  linarith
lemma average {G : Type} (U R : Finset G) (p : G → ℝ) (t : ℝ)
    (sub : R ⊆ U) (u : U.card = 85) (k : R.card ≤ 43)
    (zero : ∀ g ∈ R, p g = 0) (cap : ∑ g ∈ U, p g ≤ 1)
    (hit : ∀ D : Finset G, D ⊆ U → D.card = 43 → t ≤ ∑ g ∈ D, p g) :
    (85-(R.card:ℝ)) * t ≤ 43 - R.card := by
  let L := (U.powersetCard 43).filter fun D => R ⊆ D
  obtain ⟨A,rA,aU,a⟩ := exists_subsuperset_card_eq sub k (by omega)
  have ne : L.Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨aU,a⟩,rA⟩⟩
  obtain ⟨D,hD,best⟩ := exists_min_image L (fun S => ∑ g ∈ S, p g) ne
  obtain ⟨d,rD⟩ := mem_filter.mp hD
  obtain ⟨dU,sz⟩ := mem_powersetCard.mp d
  have lo := hit D dU sz
  have z : (∑ g ∈ R, p g) = 0 := sum_eq_zero zero
  have rem := sum_sdiff rD (f := p)
  rw [z, add_zero] at rem
  have point (y : G) (hy : y ∈ U \ D) : t ≤ (43 - (R.card : ℝ)) * p y := by
    obtain ⟨yU,ny⟩ := mem_sdiff.mp hy
    have ord (x : G) (hx : x ∈ D \ R) : p x ≤ p y := by
      obtain ⟨xD,nx⟩ := mem_sdiff.mp hx
      have out : y ∉ D.erase x := fun h => ny (mem_of_mem_erase h)
      have sm : insert y (D.erase x) ∈ L := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
        · exact insert_subset yU ((erase_subset x D).trans dU)
        · rw [card_insert_of_notMem out,card_erase_of_mem xD,sz]
        · intro g hg
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => nx (e ▸ hg),rD hg⟩)
      have h : (∑ g ∈ D, p g) ≤ ∑ g ∈ insert y (D.erase x), p g :=
        best _ sm
      rw [sum_insert out] at h
      linarith only [h, sum_erase_add D p xD]
    calc
      t ≤ ∑ x ∈ D \ R, p x := by rw [rem]; exact lo
      _ ≤ ∑ _x ∈ D \ R, p y := sum_le_sum ord
      _ = (43 - (R.card : ℝ)) * p y := by
        rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset rD,sz,Nat.cast_sub k]
        norm_num
  have tail : 42 * t ≤ (43 - (R.card : ℝ)) * ∑ y ∈ U \ D, p y := by
    have h : (∑ _y ∈ U \ D, t) ≤ ∑ y ∈ U \ D, (43 - (R.card : ℝ)) * p y :=
      sum_le_sum point
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset dU,u,sz,← mul_sum] at h
    norm_num at h
    exact h
  have upper : (∑ y ∈ U \ D, p y) ≤ 1 - t := by
    linarith only [lo,cap,sum_sdiff dU (f := p)]
  have nn : 0 ≤ 43 - (R.card : ℝ) := sub_nonneg.mpr (by exact_mod_cast k)
  linarith only [tail.trans (mul_le_mul_of_nonneg_left upper nn)]

lemma complete : ∃ l p t, legal l p t ∧ ∀ i, 0 < t i := by
  classical
  let tag (i : I) : Fin 6 := if i.2 then 1 else 0
  have sep : ∀ i j : I, i ≠ j → other i ≠ other j ∨ tag i ≠ tag j := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [other, tag]
  let T (i : I) := tips (other i) (tag i)
  let p (i : I) (g : G) : ℝ := if g ∈ T i then 1/14 else 0
  have hp (i : I) (g : G) : 0 ≤ p i g := by
    unfold p
    split <;> norm_num
  refine ⟨fun i => Sum.inr (tag i), p, fun _ => 1/14, ?_, fun _ => by norm_num⟩
  refine ⟨fun _ => by norm_num, hp, ?_, ?_, ?_⟩
  · intro i
    have hc : (T i).card = 14 := tips_card _ _
    unfold p
    rw [sum_mask (T i) (fun _ => 1/14), sum_const, nsmul_eq_mul, hc]
    norm_num
  · intro i j ne g
    by_cases h : g ∈ T i
    · have hd : Disjoint (T i) (T j) := tips_dis (sep i j ne)
      have hn : g ∉ T j := fun h' => Finset.disjoint_left.mp hd h h'
      exact Or.inr (by simp [p,hn])
    · exact Or.inl (by simp [p,h])
  · intro i D hd
    change D = T i ∨ ∃ g ∈ T i, ∃ k, D = insert g (cross (tag i) k) at hd
    have ex : ∃ g ∈ T i, g ∈ D := by
      rcases hd with h | ⟨g,hg,k,h⟩
      · have hc : (T i).card = 14 := tips_card _ _
        obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (T i).card by rw [hc]; decide)
        exact ⟨g,hg,h.symm ▸ hg⟩
      · exact ⟨g,hg,by rw [h]; exact mem_insert_self _ _⟩
    obtain ⟨g,hg,hD⟩ := ex
    calc
      (1/14 : ℝ) = p i g := by simp [p,hg]
      _ ≤ ∑ z ∈ D, p i z := single_le_sum (f := p i) (fun z _ => hp i z) hD

lemma miss (r : I) : ∃ l p, legal l p (fun i => if i = r then 0 else (43/85 : ℝ)) := by
  classical
  let pick (s i : I) : Bool := if i.1 = s.1 then false else i.2
  have sep : ∀ s i j : I, i ≠ s → j ≠ s → i ≠ j →
      owner i (pick s i) ≠ owner j (pick s j) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp [pick, owner]
  let T (i : I) := board (owner i (pick r i))
  let p (i : I) (g : G) : ℝ := if i = r then 0 else if g ∈ T i then 1/85 else 0
  have hp (i : I) (g : G) : 0 ≤ p i g := by
    unfold p
    split_ifs <;> norm_num
  refine ⟨fun i => Sum.inl (pick r i), p, ?_⟩
  refine ⟨?_, hp, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ (if i = r then 0 else (43/85 : ℝ))
    split <;> norm_num
  · intro i
    by_cases h : i = r
    · simp [p,h]
    · have hc : (T i).card = 85 := board_card _
      simp only [p,if_neg h]
      rw [sum_mask (T i) (fun _ => 1/85), sum_const, nsmul_eq_mul, hc]
      norm_num
  · intro i j ne g
    by_cases hi : i = r
    · exact Or.inl (by simp [p,hi])
    by_cases hj : j = r
    · exact Or.inr (by simp [p,hj])
    by_cases h : g ∈ T i
    · have hd : Disjoint (T i) (T j) := board_dis (sep r i j hi hj ne)
      have hn : g ∉ T j := fun h' => Finset.disjoint_left.mp hd h h'
      exact Or.inr (by simp [p,hj,hn])
    · exact Or.inl (by simp [p,hi,h])
  · intro i D hd
    change D ⊆ T i ∧ D.card = 43 at hd
    change (if i = r then 0 else (43/85 : ℝ)) ≤ ∑ g ∈ D, p i g
    by_cases h : i = r
    · rw [if_pos h]
      exact sum_nonneg fun g _ => hp i g
    · rw [if_neg h]
      apply le_of_eq
      calc
        (43/85 : ℝ) = ∑ _g ∈ D, (1/85 : ℝ) := by
          rw [sum_const,nsmul_eq_mul,hd.2]
          norm_num
        _ = ∑ g ∈ D, p i g := sum_congr rfl fun g hg => by simp [p,h,hd.1 hg]
lemma account (A : Finset I) (f : I → B) (t w : I → ℝ)
    (pos : ∀ i, 0 < w i) (all : ∀ i, t i ≤ 43/85)
    (inj : Set.InjOn f (↑(univ \ A) : Set I))
    (cheap : ∀ i ∈ A, t i ≤ 1/12)
    (puncture : ∀ i ∈ A, ∀ j ∉ A, f j = some (!i.1) → t i + t j < 43/85) :
    ∃ r, (∑ i, w i * t i) < ∑ i, w i * (if i = r then 0 else (43/85 : ℝ)) := by
  have pair : ∃ i j : I, i ≠ j ∧ t i + t j < 43/85 := by
    by_cases many : 1 < A.card
    · obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp many
      exact ⟨i, j, ne, by linarith only [cheap i hi, cheap j hj]⟩
    have hi4 : (univ : Finset I).card = 4 := by decide
    have hb3 : (univ : Finset B).card = 3 := by decide
    have count : ((univ \ A).image f).card + A.card = 4 := by
      rw [card_image_of_injOn inj, card_sdiff_add_card_eq_card (subset_univ A), hi4]
    have sub : (univ \ A).image f ⊆ univ := subset_univ _
    have bound := card_le_card sub
    have onto : (univ \ A).image f = univ :=
      eq_of_subset_of_card_le sub (by omega)
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have hit : some (!i.1) ∈ (univ \ A).image f := by
      rw [onto]
      exact mem_univ _
    obtain ⟨j, hj, hf⟩ := mem_image.mp hit
    have out : j ∉ A := (mem_sdiff.mp hj).2
    exact ⟨i, j, fun e => out (e ▸ hi), puncture i hi j out hf⟩
  obtain ⟨i, j, ne, low⟩ := pair
  obtain ⟨r, _, least⟩ := exists_min_image univ w univ_nonempty
  refine ⟨r, ?_⟩
  let d : I → ℝ := fun k => w k * ((43/85 : ℝ) - t k)
  have gain : w r * (43/85 : ℝ) < ∑ k, d k := by
    calc
      w r * (43/85 : ℝ) < w r * ((43/85 - t i) + (43/85 - t j)) :=
        mul_lt_mul_of_pos_left (by linarith only [low]) (pos r)
      _ ≤ d i + d j := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (least i (mem_univ i)) (sub_nonneg.mpr (all i)))
          (mul_le_mul_of_nonneg_right (least j (mem_univ j)) (sub_nonneg.mpr (all j)))
      _ = ∑ k ∈ ({i, j} : Finset I), d k := by
        rw [sum_insert (by simpa using ne : i ∉ ({j} : Finset I)), sum_singleton]
      _ ≤ ∑ k, d k := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun k _ _ => mul_nonneg (pos k).le (sub_nonneg.mpr (all k)))
  have save : (∑ k, w k * (if k = r then 0 else (43/85 : ℝ))) =
      (∑ k, w k * (43/85 : ℝ)) - w r * (43/85 : ℝ) := by
    calc
      _ = ∑ k, (w k * (43/85 : ℝ) - (if k = r then w k * (43/85 : ℝ) else 0)) := by
        apply sum_congr rfl
        intro k _
        by_cases h : k = r <;> simp [h]
      _ = _ := by rw [sum_sub_distrib]; simp
  rw [save]
  simp only [d, mul_sub, sum_sub_distrib] at gain
  linarith only [gain]

lemma worse (w : I → ℝ) (pos : ∀ i, 0 < w i) (l : I → J) (p : I → G → ℝ) (t : I → ℝ)
    (good : legal l p t) (live : ∀ i, 0 < t i) :
    ∃ r, (∑ i, w i * t i) < ∑ i, w i * (if i = r then 0 else (43/85 : ℝ)) := by
  obtain ⟨_,p0,cap,sepP,hit⟩ := good
  let A := univ.filter (fun i => ∃ a, l i = Sum.inr a)
  let f (i : I) := Sum.elim (owner i) (fun _ => none) (l i)
  have on (i) : i ∈ A ↔ ∃ a, l i = Sum.inr a := by simp [A]
  have off (i) (out : i ∉ A) (D) (s : D ⊆ board (f i)) (z : D.card = 43) :
      t i ≤ ∑ g ∈ D, p i g := by
    apply hit
    unfold f at s
    cases e : l i with
    | inl r => rw [e] at s; exact ⟨s,z⟩
    | inr a => exact (out ((on i).mpr ⟨a,e⟩)).elim
  have bound (i) (out : i ∉ A) (R : Finset G) (sub : R ⊆ board (f i)) (k : R.card ≤ 43)
      (zero : ∀ g ∈ R, p i g = 0) :
      (85-(R.card:ℝ)) * t i ≤ 43 - R.card :=
    average _ R _ _ sub (board_card _) k zero
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => p0 i g).trans (cap i))
      (off i out)
  have low (i) (hi : i ∈ A) : t i ≤ 1/12 := by
    obtain ⟨a,e⟩ := (on i).mp hi
    -- At every tip the price plus a common cheap cross is available.
    obtain ⟨k,hk⟩ := small_cross a (p i) (p0 i) (cap i)
    have ord (g) (hg : g ∈ tips (other i) a) :
        t i ≤ p i g + ∑ z ∈ cross a k, p i z := by
      have hh := hit i (insert g (cross a k)) (by rw [e]; exact .inr ⟨g,hg,k,rfl⟩)
      have out : g ∉ cross a k := fun u =>
        disjoint_left.mp (side_dis (other i) a) (tips_sub _ _ hg) (filter_subset _ _ u)
      rwa [sum_insert out] at hh
    have s := sum_le_sum ord
    rw [sum_const,nsmul_eq_mul,tips_card,sum_add_distrib,sum_const,nsmul_eq_mul,tips_card] at s
    have c := (sum_le_sum_of_subset_of_nonneg (subset_univ (tips (other i) a)) (fun g _ _ => p0 i g)).trans (cap i)
    norm_num at s
    linarith
  have top (i) : t i ≤ 43/85 := by
    by_cases m : i ∈ A
    · linarith [low i m]
    have h := bound i m ∅ (empty_subset _) (by simp) (by simp)
    norm_num at h
    linarith
  refine account A f t w pos top ?_ low ?_
  swap
  · intro i hi j hj eq
    have ne : i ≠ j := fun h => hj (h ▸ hi)
    obtain ⟨a,e⟩ := (on i).mp hi
    have sub : tips (other i) a ⊆ board (f j) := by rw [eq]; exact tips_sub _ _
    by_cases z : ∀ g ∈ tips (other i) a, p j g = 0
    · have h := bound j hj _ sub (by rw [tips_card]; decide) z
      rw [tips_card] at h
      norm_num at h
      linarith [low i hi]
    push Not at z
    obtain ⟨g,hg,nz⟩ := z
    have free := (sepP i j ne g).resolve_right nz
    have pay : ∃ y ∈ tips (other i) a, p i y ≠ 0 := by
      by_contra! zero
      have pay := hit i (tips (other i) a) (by rw [e]; exact .inl rfl)
      rw [sum_eq_zero zero] at pay
      exact (live i).not_ge pay
    obtain ⟨y,hy,py⟩ := pay
    have h := bound j hj {y} (singleton_subset_iff.mpr (sub hy))
      (by simp) (by simp [(sepP i j ne y).resolve_left py])
    norm_num at h
    obtain ⟨k,hk⟩ := small_cross a (p i) (p0 i) (cap i)
    have hh := hit i (insert g (cross a k)) (by rw [e]; exact .inr ⟨g,hg,k,rfl⟩)
    have hout : g ∉ cross a k := fun u =>
      disjoint_left.mp (side_dis (other i) a) (tips_sub _ _ hg) (filter_subset _ _ u)
    rw [sum_insert hout,free,zero_add] at hh
    linarith
  · intro i hi j hj same
    by_contra ne
    have mi := (mem_sdiff.mp hi).2
    have mj := (mem_sdiff.mp hj).2
    let U := (board (f i)).filter fun g => p i g = 0
    by_cases big : 43 ≤ U.card
    · obtain ⟨D,d,z⟩ := exists_subset_card_eq big
      have b := off i mi D (d.trans (filter_subset _ _)) z
      rw [sum_eq_zero (fun g hg => (mem_filter.mp (d hg)).2)] at b
      exact (live i).not_ge b
    have many : 43 ≤ (board (f i) \ U).card := by
      rw [card_sdiff_of_subset (show U ⊆ board (f i) from filter_subset _ _),board_card]; omega
    obtain ⟨D,d,z⟩ := exists_subset_card_eq many
    have b := off j mj D (by rw [← same]; exact d.trans sdiff_subset) z
    have zero (g) (m : g ∈ D) : p j g = 0 := by
      obtain ⟨u,v⟩ := mem_sdiff.mp (d m)
      exact (sepP i j ne g).resolve_left (fun h => v (mem_filter.mpr ⟨u,h⟩))
    rw [sum_eq_zero zero] at b
    exact (live j).not_ge b

end
end MmsExchange

open Finset in
open scoped Classical in
theorem mms_double_exchange_obstruction :
    ∃ (I J G : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype G) (_ : DecidableEq G)
      (C : I → J → Finset G) (D : I → J → Finset G → Prop),
      Fintype.card I = 4 ∧ Fintype.card J = 8 ∧
      (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) ∧
      (∀ i j, ∃ S, D i j S) ∧
      (∀ i j S, D i j S → S ⊆ C i j) ∧
      (∀ i j S T, D i j S → D i j T → (S ∩ T).Nonempty) ∧
      let P (l : I → J) (p : I → G → ℝ) (t : I → ℝ) : Prop :=
        (∀ i, 0 ≤ t i) ∧ (∀ i g, 0 ≤ p i g) ∧ (∀ i, ∑ g, p i g ≤ 1) ∧
        (∀ i j, i ≠ j → ∀ g, p i g = 0 ∨ p j g = 0) ∧
        (∀ i S, D i (l i) S → t i ≤ ∑ g ∈ S, p i g)
      (∃ l p t, P l p t ∧ ∀ i, 0 < t i) ∧
      ∀ w : I → ℝ, (∀ i, 0 < w i) →
        ∃ l p t, P l p t ∧ (∃! i, t i = 0) ∧
          ∀ l' p' t', P l' p' t' → (∀ i, 0 < t' i) →
            ∑ i, w i * t' i < ∑ i, w i * t i := by
  refine ⟨MmsExchange.I,MmsExchange.J,MmsExchange.G, inferInstance, inferInstance, inferInstance,
    inferInstance, MmsExchange.region, MmsExchange.danger, by decide, by decide, MmsExchange.sep,
    MmsExchange.has,MmsExchange.inside,MmsExchange.meet,MmsExchange.complete,?_⟩
  intro w pos
  obtain ⟨r,_,least⟩ := exists_min_image univ w univ_nonempty
  obtain ⟨l,p,good⟩ := MmsExchange.miss r
  refine ⟨l,p,_,good,⟨r, by simp, ?_⟩, ?_⟩
  · intro i eq
    by_contra ne
    norm_num [ne] at eq
  · intro l' p' t' ok live
    obtain ⟨s,lt⟩ := MmsExchange.worse w pos l' p' t' ok live
    have eq (u : MmsExchange.I) :
        (∑ i, w i * (if i = u then 0 else (43/85 : ℝ))) =
        (∑ i, w i * (43/85 : ℝ)) - w u * (43/85 : ℝ) := by
      rw [show w u * (43/85 : ℝ) = ∑ i, if i = u then w i * (43/85 : ℝ) else 0 by simp,
        ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by by_cases e : i = u <;> simp [e]
    refine lt.trans_le ?_
    rw [eq,eq]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (least s (mem_univ _)) (by norm_num)) _
