import AFTD.Prelude

/-!
# op1056_saturated_field_pair

Topic: combinatorics   Node: 16a8c4fa7a22

Provenance: original. Related work: OP-1056, https://arxiv.org/html/2611.03956 §5.2. Radius-one case of the stronger replacement-pair question op1056_liftable_pair_bottleneck. Uses a field sum, a weighted sum, and an insertion followed by maximal extension. The two-palette argument controls the coloring after extension.

Let n be a natural number and a : Fin n → ℕ with 2 ≤ a i for every i. Fix j : Fin n with a i ≤ a j for every i. Suppose a j ≤ ∑ i ∈ Finset.univ.erase j, (a i − 1). For a finite field K of cardinality a j, assume n ≤ a j. There exist two finite sets C and D of words in the product of the Fin (a i), with different cardinalities, each satisfying the following three conditions. Distinct words in the set have Hamming distance greater than one. Every word of the product has distance at most one from some member. There is a function from all words to Fin (1 + ∑ i, (a i − 1)) assigning different values to members at distance exactly two.
-/

namespace SaturatedPair
open Finset
variable {n : ℕ} {a : Fin n → ℕ}

abbrev Word (a : Fin n → ℕ) := ∀ i, Fin (a i)
def pack (C : Finset (Word a)) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 1 < hammingDist x y

theorem extend (S : Finset (Word a)) (hS : pack S) :
    ∃ D : Finset (Word a), S ⊆ D ∧ pack D ∧ ∀ x, ∃ y ∈ D, hammingDist x y ≤ 1 := by
  classical
  let L := univ.filter (fun D => S ⊆ D ∧ pack D)
  have hl : S ∈ L := mem_filter.mpr ⟨mem_univ _, Subset.rfl, hS⟩
  obtain ⟨D,hD,maxD⟩ := exists_max_image L card ⟨_,hl⟩
  obtain ⟨_,sd,pd⟩ := mem_filter.mp hD
  refine ⟨D,sd,pd,?_⟩
  intro x
  by_contra! hx
  have nx : x ∉ D := fun h => by simpa using hx x h
  have good : insert x D ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _, sd.trans (subset_insert _ _), ?_⟩
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|hyD <;> rcases mem_insert.mp hz with rfl|hzD
    · exact False.elim (ne rfl)
    · exact hx z hzD
    · rw [hammingDist_comm]; exact hx y hyD
    · exact pd _ hyD _ hzD ne
  have := maxD _ good
  rw [card_insert_of_notMem nx] at this
  omega

theorem at_most_one (x y : Word a) (i : Fin n) (h : ∀ t, t ≠ i → x t = y t) :
    hammingDist x y ≤ 1 := by
  have sub : univ.filter (fun t => x t ≠ y t) ⊆ {i} := by
    intro t ht
    exact mem_singleton.mpr (by by_contra hn; exact (mem_filter.mp ht).2 (h t hn))
  simpa [hammingDist] using card_le_card sub

theorem two (x y : Word a) (i j : Fin n) (hne : i ≠ j) (hi : x i ≠ y i) (hj : x j ≠ y j) :
    1 < hammingDist x y := by
  have sub : ({i,j} : Finset _) ⊆ univ.filter (fun t => x t ≠ y t) := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_filter.mpr ⟨mem_univ _,hi⟩
    · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨mem_univ _,hj⟩
  have hc := card_le_card sub
  rw [card_pair hne] at hc
  exact hc

variable {K : Type} [Fintype K]

def good (a : Fin n → ℕ) (C : Finset (Word a)) :=
  pack C ∧ (∀ x, ∃ y ∈ C, hammingDist x y ≤ 1) ∧
    ∃ f : Word a → Fin (1 + ∑ i, (a i - 1)),
      ∀ x ∈ C, ∀ y ∈ C, hammingDist x y = 2 → f x ≠ f y

theorem repair (C : Finset (Word a)) (j : Fin n) (o v : Word a)
    (color : Word a → K) (hb : Fintype.card K + Fintype.card K ≤ 1 + ∑ i, (a i - 1))
    (pc : pack C) (ho : o ∈ C)
    (full : ∀ x : Word a, ∃ y ∈ C, ∀ i, i ≠ j → x i = y i)
    (hc : ∀ x ∈ C, ∀ y ∈ C, hammingDist x y = 2 → color x ≠ color y)
    (block : ∀ x : Word a, (∀ i, i ≠ j → x i = o i) →
      ∃ y ∈ insert v (C.filter fun z => 1 < hammingDist v z), hammingDist x y ≤ 1 ∧ x ≠ y) :
    ∃ C D : Finset (Word a), C.card ≠ D.card ∧ good a C ∧ good a D := by
  classical
  let S := insert v (C.filter fun z => 1 < hammingDist v z)
  have ps : pack S := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact (ne rfl).elim
    · exact (mem_filter.mp hy).2
    · rw [hammingDist_comm]; exact (mem_filter.mp hx).2
    · exact pc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne
  obtain ⟨D,sd,pd,dom⟩ := extend S ps
  choose f hf he using full
  have inj : Set.InjOn f D := by
    intro x hx y hy e
    by_contra ne
    exact (pd x hx y hy ne).not_ge (at_most_one x y j fun i hi => by
      rw [he x i hi, he y i hi, e])
  have sm : D.card < C.card := by
    rw [← card_image_of_injOn inj]
    apply card_lt_card
    refine ⟨fun z hz => ?_, fun back => ?_⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact hf x
    · obtain ⟨x,hx,e⟩ := mem_image.mp (back ho)
      obtain ⟨y,hy,d,ne⟩ := block x fun i hi => by rw [he x i hi,e]
      exact (pd _ hx _ (sd hy) ne).not_ge d
  have size : Fintype.card (K ⊕ K) ≤ Fintype.card (Fin (1 + ∑ i, (a i - 1))) := by
    simpa using hb
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le size
  refine ⟨C,D,sm.ne',⟨pc,fun x => ⟨f x,hf x,at_most_one _ _ _ (he x)⟩,
    fun x => emb (Sum.inl (color x)),fun x hx y hy h e =>
      hc x hx y hy h (Sum.inl.inj (emb.injective e))⟩,pd,dom,?_⟩
  have removed (x) (hx : x ∈ D) (ex : x ∉ C) : hammingDist v (f x) ≤ 1 := by
    by_contra! h
    have hfd : f x ∈ D := sd (mem_insert_of_mem (mem_filter.mpr ⟨hf x,h⟩))
    exact (pd x hx _ hfd (fun e => ex (e.symm ▸ hf x))).not_ge (at_most_one _ _ _ (he x))
  refine ⟨fun x => emb (if x ∈ C then Sum.inl (color x) else Sum.inr (color (f x))), ?_⟩
  intro x hx y hy hxy heq
  have eq := emb.injective heq
  by_cases ex : x ∈ C <;> by_cases ey : y ∈ C <;> simp only [ex,ey,if_true,if_false] at eq
  · exact hc _ ex _ ey hxy (Sum.inl.inj eq)
  · contradiction
  · contradiction
  · have ne : f x ≠ f y := by
      intro e
      have h := inj hx hy e
      rw [h,hammingDist_self] at hxy
      contradiction
    have hl := pc _ (hf x) _ (hf y) ne
    have hu := (hammingDist_triangle_left (f x) (f y) v).trans
      (Nat.add_le_add (removed x hx ex) (removed y hy ey))
    exact hc _ (hf x) _ (hf y) (by omega) (Sum.inr.inj eq)

theorem extend_map {X : Type} [Fintype X] (hX : Fintype.card X ≤ Fintype.card K)
    (s : Finset X) (v : X → K) (hi : Set.InjOn v s) :
    ∃ f : X ↪ K, ∀ x ∈ s, f x = v x := by
  classical
  have h : (s.image v).card ≤ Fintype.card X := card_image_le.trans (card_le_univ s)
  obtain ⟨t,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) h
    (show Fintype.card X ≤ (univ : Finset K).card by simpa using hX)
  obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq hc.symm ht hi
  exact ⟨⟨fun x => (g x).val, fun _ _ e => g.injective (Subtype.ext e)⟩, hg⟩

variable [Field K]

theorem labels (j : Fin n) (o : Word a) (hmax : ∀ i, a i ≤ Fintype.card K)
    (hs : Fintype.card K ≤ ∑ i ∈ univ.erase j, (a i - 1)) :
    ∃ (b : ∀ i, Fin (a i) ↪ K) (p : Fin n) (t : Fin (a p)),
      (∀ i, b i (o i) = 0) ∧ p ≠ j ∧ t ≠ o p ∧
      ∀ c : K, c ≠ 0 → ∃ (i : Fin n) (x : Fin (a i)), i ≠ j ∧ b i x = c ∧
        (Sigma.mk i x : Σ i, Fin (a i)) ≠ ⟨p,t⟩ := by
  classical
  let T := Σ i : {i // i ≠ j}, {x : Fin (a i.1) // x ≠ o i.1}
  have hT : Fintype.card K ≤ Fintype.card T := by
    rw [sum_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp)] at hs
    dsimp [T]
    rw [Fintype.card_sigma]
    refine hs.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [Fintype.card_subtype_compl (fun x => x = o i.val)]
    simp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hT
  let drop : T → Σ i, Fin (a i) := fun w => ⟨w.1.val,w.2.val⟩
  have dinj : Function.Injective drop := by
    rintro ⟨⟨i,hi⟩,⟨x,hx⟩⟩ ⟨⟨k,hk⟩,⟨y,hy⟩⟩ eq
    have h : i = k := congrArg Sigma.fst eq
    subst k
    have h' : x = y := by simpa [drop] using eq
    subst y
    rfl
  let slot := fun c => drop (e c)
  have sinj : Function.Injective slot := dinj.comp e.injective
  let used (i) (x : Fin (a i)) (c : K) :=
    (c = 0 ∧ x = o i) ∨ (c ≠ 0 ∧ slot c = ⟨i,x⟩)
  have single (i x c d) (hc : used i x c) (hd : used i x d) : c = d := by
    have ne (u : K) : slot u ≠ ⟨i,o i⟩ := by
      have h : (slot u).2 ≠ o (slot u).1 := (e u).2.property
      intro eq
      rw [eq] at h
      exact h rfl
    rcases hc with ⟨rfl,rfl⟩|⟨_,hc⟩ <;> rcases hd with ⟨rfl,dx⟩|⟨_,hd⟩
    · rfl
    · exact (ne _ hd).elim
    · exact (ne _ (by rwa [dx] at hc)).elim
    · exact sinj (hc.trans hd.symm)
  have each (i : Fin n) : ∃ b : Fin (a i) ↪ K, ∀ x c, used i x c → b x = c := by
    let s := univ.filter (fun x => ∃ c, used i x c)
    let v := fun x => if h : ∃ c, used i x c then h.choose else (0 : K)
    have spec (x) (hx : x ∈ s) : used i x (v x) := by
      have h := (mem_filter.mp hx).2
      simpa [v,h] using h.choose_spec
    have inj : Set.InjOn v s := by
      intro x hx y hy eq
      have h := spec x hx
      rw [eq] at h
      rcases h with ⟨h,hx'⟩|⟨h,hx'⟩ <;> rcases spec y hy with ⟨g,hy'⟩|⟨g,hy'⟩
      · exact hx'.trans hy'.symm
      · contradiction
      · contradiction
      · simpa using hx'.symm.trans hy'
    obtain ⟨b,hb⟩ := extend_map (by simpa using hmax i) s v inj
    refine ⟨b, fun x c hx => ?_⟩
    have h : x ∈ s := mem_filter.mpr ⟨mem_univ _,c,hx⟩
    rw [hb x h]
    exact single i x _ _ (spec x h) hx
  choose b hb using each
  refine ⟨b,(slot 0).1,(slot 0).2,fun i => hb i _ _ (Or.inl ⟨rfl,rfl⟩),
    (e 0).1.property,(e 0).2.property,fun c hc =>
    ⟨(slot c).1,(slot c).2,(e c).1.property,hb _ _ _ (Or.inr ⟨hc,rfl⟩),
      fun eq => hc (sinj eq)⟩⟩

omit [Fintype K] in
theorem linear [DecidableEq K] (b : ∀ i, Fin (a i) ↪ K) (w : Fin n ↪ K) :
    let C := univ.filter fun x : Word a => (∑ i, b i (x i)) = 0
    let f := fun x : Word a => ∑ i, w i * b i (x i)
    pack C ∧ ∀ x ∈ C, ∀ y ∈ C, hammingDist x y = 2 → f x ≠ f y := by
  classical
  intro C f
  have diff (x y : Word a) (u : Fin n → K) (eq : ∑ i, u i * b i (x i) = ∑ i, u i * b i (y i)) :
      ∑ i ∈ univ.filter (fun i => x i ≠ y i), u i * (b i (x i) - b i (y i)) = 0 := by
    rw [sum_filter_of_ne]
    · simp only [mul_sub,sum_sub_distrib,eq,sub_self]
    · intro i _ h e
      simp [e] at h
  have zer (x) (hx : x ∈ C) (y) (hy : y ∈ C) :
      ∑ i ∈ univ.filter (fun i => x i ≠ y i), (b i (x i) - b i (y i)) = 0 := by
    simpa using diff x y (fun _ => 1) (by
      simpa only [one_mul] using (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  constructor
  · intro x hx y hy ne
    by_contra! low
    have pos : hammingDist x y ≠ 0 := ne ∘ eq_of_hammingDist_eq_zero
    have h : hammingDist x y = 1 := by omega
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    have di := (mem_filter.mp (hi.symm ▸ (mem_singleton_self i) :
      i ∈ univ.filter (fun t => x t ≠ y t))).2
    have e := zer x hx y hy
    rw [hi,sum_singleton] at e
    exact di ((b i).injective (sub_eq_zero.mp e))
  · intro x hx y hy h e
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp h
    have inj : i ∉ ({j} : Finset _) := by simpa using ne
    have di : x i ≠ y i := (mem_filter.mp (show i ∈ univ.filter (fun t => x t ≠ y t)
        by rw [eq]; simp)).2
    have e₁ := zer x hx y hy
    have e₂ := diff x y w e
    rw [eq,sum_insert inj,sum_singleton] at e₁ e₂
    have mul : (w i - w j) * (b i (x i) - b i (y i)) = 0 := by
      linear_combination e₂ - w j * e₁
    exact (mul_ne_zero (sub_ne_zero.mpr (w.injective.ne ne))
      (sub_ne_zero.mpr ((b i).injective.ne di))) mul

omit [Fintype K] in
theorem sum_new (b : ∀ i, Fin (a i) ↪ K) (x : Word a) (i : Fin n) (z : Fin (a i)) :
    ∑ k, b k (Function.update x i z k) =
      b i z + ∑ k ∈ univ.erase i, b k (x k) := by
  rw [← add_sum_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg _ (sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1])

end SaturatedPair

open SaturatedPair Finset

theorem op1056_saturated_field_pair
    (n : ℕ) (a : Fin n → ℕ) (j : Fin n) (ha : ∀ i, 2 ≤ a i) (hmax : ∀ i, a i ≤ a j)
    (hs : a j ≤ ∑ i ∈ Finset.univ.erase j, (a i - 1))
    (K : Type) [Field K] [Fintype K] (hq : Fintype.card K = a j) (hn : n ≤ a j) :
    let valid := fun C : Finset (∀ i, Fin (a i)) =>
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 1 < hammingDist x y) ∧
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ 1) ∧
      ∃ f : (∀ i, Fin (a i)) → Fin (1 + ∑ i, (a i - 1)),
        ∀ x ∈ C, ∀ y ∈ C, hammingDist x y = 2 → f x ≠ f y
    ∃ C D : Finset (∀ i, Fin (a i)), C.card ≠ D.card ∧ valid C ∧ valid D := by
  classical
  let o : Word a := fun i => ⟨0, by have := ha i; omega⟩
  obtain ⟨b,p,t,hb,hp,ht,avail⟩ := labels (K := K) j o (by simpa [hq] using hmax) (by rwa [hq])
  have onto : Function.Surjective (b j) :=
    ((Fintype.bijective_iff_injective_and_card (b j)).mpr
      ⟨(b j).injective,by simp [hq]⟩).2
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card K by simpa [hq] using hn)
  let C := univ.filter fun x : Word a => (∑ i, b i (x i)) = 0
  let f := fun x : Word a => ∑ i, w i * b i (x i)
  have hC : o ∈ C := mem_filter.mpr ⟨mem_univ _,by simp [hb]⟩
  have budget : Fintype.card K + Fintype.card K ≤ 1 + ∑ i, (a i - 1) := by
    have h := sum_erase_add univ (fun i => a i - 1) (mem_univ j)
    have := ha j
    omega
  have full (x : Word a) : ∃ y ∈ C, ∀ i, i ≠ j → x i = y i := by
    obtain ⟨z,hz⟩ := onto (-∑ k ∈ univ.erase j, b k (x k))
    refine ⟨Function.update x j z,mem_filter.mpr ⟨mem_univ _,?_⟩,fun i hi =>
      (Function.update_of_ne hi z x).symm⟩
    rw [sum_new,hz,neg_add_cancel]
  let v := Function.update o p t
  apply repair C j o v f budget (linear b w).1 hC full (linear b w).2
  intro x hx
  by_cases h : x j = o j
  · have e : x = o := funext fun i => if hi : i = j then by subst i; exact h else hx i hi
    subst x
    exact ⟨v,mem_insert_self _ _,at_most_one _ _ p fun i hi => (Function.update_of_ne hi t o).symm,
      fun eq => ht (by simpa [v] using congrFun eq.symm p)⟩
  have nz : -b j (x j) ≠ 0 := neg_ne_zero.mpr (by rw [← hb j]; exact (b j).injective.ne h)
  obtain ⟨i,z,hi,hz,hslot⟩ := avail _ nz
  have zo : z ≠ o i := fun e => nz (by rw [← hz,e,hb])
  let y := Function.update x i z
  have hy : y ∈ C := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp [y]
    rw [sum_new, hz, sum_eq_single j, neg_add_cancel]
    · intro k _ hk
      rw [hx k hk,hb]
    · exact fun hh => (hh (mem_erase.mpr ⟨hi.symm,mem_univ _⟩)).elim
  have sep : 1 < hammingDist v y := by
    apply two _ _ _ _ hi
    · dsimp [v,y]
      rw [Function.update_self]
      by_cases e : i = p
      · subst i
        rw [Function.update_self]
        intro eq
        exact hslot (by rw [eq])
      rw [Function.update_of_ne e]
      exact zo.symm
    · dsimp [v,y]
      rw [Function.update_of_ne hp.symm,Function.update_of_ne hi.symm]
      exact Ne.symm h
  refine ⟨y,mem_insert_of_mem (mem_filter.mpr ⟨hy,sep⟩),
    at_most_one _ _ i (fun k hk => (Function.update_of_ne hk z x).symm),?_⟩
  intro e
  exact zo (by simpa [y,hx i hi] using congrFun e.symm i)
