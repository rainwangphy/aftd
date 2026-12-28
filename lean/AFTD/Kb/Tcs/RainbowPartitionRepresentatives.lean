import AFTD.Prelude

/-!
# rainbow_partition_representatives

Topic: combinatorics   Node: 58eb71957df2

Provenance: helper lemma. AFTD OP-4569, rainbow_perfect_matching_partition_bound, proposed exact threshold motivated by Question 21 of https://arxiv.org/pdf/2610.06125#page=22 and the partition-free extremal problem in https://arxiv.org/pdf/1706.00215#page=2 . See state/techniques/2026-12-27-op-87.md and experiment 85383.

Given any n partitions of a finite set and a pivot point, either some partition can be assembled from blocks of distinct input rows, or distinct blocks avoiding the pivot can be selected one per row so that these blocks and their complements form a family of size 2n excluding the empty set, closed under complement and containing no two disjoint members together with their union. Rows may repeat and blocks may be singletons.
-/

namespace RainbowRows
open Finset
variable {m n : ℕ}

/-- Disjoint decomposition into previously selected representatives. -/
def Split (S : Finset (Finset (Fin m) × Fin n)) (b : Finset (Fin m)) : Prop :=
  ∃ T : Finset (Finset (Fin m) × Fin n), T ⊆ S ∧
    (T : Set (Finset (Fin m) × Fin n)).Pairwise (fun x y => Disjoint x.1 y.1) ∧ T.biUnion Prod.fst = b

/-- A family of distinct representatives of distinct rows, avoiding the pivot
and containing no disjoint pair together with its union. -/
structure Nice (P : Fin n → Finpartition (⊤ : Finset (Fin m))) (v : Fin m)
    (S : Finset (Finset (Fin m) × Fin n)) : Prop where
  valid : ∀ a i, (a,i) ∈ S → a ∈ (P i).parts ∧ v ∉ a ∧ a.Nonempty
  fst : Set.InjOn Prod.fst (S : Set (Finset (Fin m) × Fin n))
  snd : Set.InjOn Prod.snd (S : Set (Finset (Fin m) × Fin n))
  free : ∀ a ∈ S.image Prod.fst, ∀ b ∈ S.image Prod.fst, ∀ c ∈ S.image Prod.fst,
    Disjoint a b → a ∪ b = c → False

variable {S : Finset (Finset (Fin m) × Fin n)} {a b : Finset (Fin m)}
  {P : Fin n → Finpartition (⊤ : Finset (Fin m))} {v : Fin m}

lemma split_one (h : a ∈ S.image Prod.fst) : Split S a := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  refine ⟨{x},singleton_subset_iff.mpr hx,?_,?_⟩
  · rw [coe_singleton]
    exact Set.pairwise_singleton _ _
  rw [singleton_biUnion]

lemma split_two (ha : a ∈ S.image Prod.fst) (hb : b ∈ S.image Prod.fst)
    (d : Disjoint a b) : Split S (a ∪ b) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,?_⟩
  · rw [coe_insert,coe_singleton]
    exact Set.pairwise_pair.mpr (fun _ => ⟨d,d.symm⟩)
  rw [biUnion_insert,singleton_biUnion]

/-- When the new block has maximal size, a new forbidden triple could
only use it as the union. Such a block would already have a decomposition. -/
lemma extend_choice (h : Nice P v S) {i : Fin n}
    (part : a ∈ (P i).parts) (avoid : v ∉ a)
    (unused : ¬ ∃ b, (b,i) ∈ S) (new : ¬ Split S a)
    (bound : ∀ x ∈ S, x.1.card ≤ a.card) : Nice P v (insert (a,i) S) := by
  have fresh : (a,i) ∉ (S : Set (Finset (Fin m) × Fin n)) := fun e => unused ⟨a,e⟩
  have pos (u : Finset (Fin m)) (hu : u ∈ insert a (S.image Prod.fst)) :
      0 < u.card ∧ u.card ≤ a.card := by
    rcases mem_insert.mp hu with rfl|old
    · exact ⟨card_pos.mpr ((P i).nonempty_of_mem_parts part), le_rfl⟩
    obtain ⟨⟨w,j⟩,hw,rfl⟩ := mem_image.mp old
    exact ⟨card_pos.mpr (h.valid w j hw).2.2,bound _ hw⟩
  constructor
  · intro u j e
    rcases mem_insert.mp e with eq|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨part,avoid,(P _).nonempty_of_mem_parts part⟩
    exact h.valid _ _ old
  · rw [coe_insert, Set.injOn_insert fresh]
    refine ⟨h.fst,?_⟩
    rintro ⟨x,hx,e⟩
    exact new (split_one (mem_image.mpr ⟨x,hx,e⟩))
  · rw [coe_insert, Set.injOn_insert fresh]
    refine ⟨h.snd,?_⟩
    rintro ⟨⟨u,j⟩,hu,e⟩
    change j = i at e
    subst j
    exact unused ⟨u,hu⟩
  · simp only [image_insert]
    intro x hx y hy z hz d eq
    obtain ⟨px,_⟩ := pos x hx
    obtain ⟨py,_⟩ := pos y hy
    have lim := (pos z hz).2
    rw [← eq,card_union_of_disjoint d] at lim
    have ox := (mem_insert.mp hx).resolve_left (show x ≠ a by intro e; subst x; omega)
    have oy := (mem_insert.mp hy).resolve_left (show y ≠ a by intro e; subst y; omega)
    rcases mem_insert.mp hz with rfl|oz
    · exact new (eq ▸ split_two ox oy d)
    exact h.free x ox y oy z oz d eq

/-- Scan a finite collection of occurrences in increasing order of size. -/
lemma scan (P : Fin n → Finpartition (⊤ : Finset (Fin m))) (v : Fin m)
    (U : Finset (Finset (Fin m) × Fin n)) :
    ∃ S ⊆ U, Nice P v S ∧ ∀ z ∈ U, z.1 ∈ (P z.2).parts → v ∉ z.1 →
      (∃ b, (b,z.2) ∈ S) ∨ Split S z.1 := by
  classical
  induction U using Finset.induction_on_max_value
    (fun z : Finset (Fin m) × Fin n => z.1.card) with
  | empty =>
    refine ⟨∅,fun _ e => e,?_,by simp⟩
    constructor <;> simp
  | insert z U _ top ih =>
    obtain ⟨a,i⟩ := z
    obtain ⟨S,sub,h,prior⟩ := ih
    by_cases useIt : a ∈ (P i).parts ∧ v ∉ a ∧ (¬ ∃ b, (b,i) ∈ S) ∧ ¬ Split S a
    · obtain ⟨part,avoid,unused,new⟩ := useIt
      refine ⟨insert (a,i) S,insert_subset_insert _ sub,
        extend_choice h part avoid unused new (fun x hx => top x (sub hx)),?_⟩
      intro z hz hz' vz
      rcases mem_insert.mp hz with rfl|old
      · exact .inl ⟨a,mem_insert_self _ _⟩
      rcases prior z old hz' vz with ⟨b,hb⟩|⟨T,sT,dT,eT⟩
      · exact .inl ⟨b,mem_insert_of_mem hb⟩
      exact .inr ⟨T,fun _ e => mem_insert_of_mem (sT e),dT,eT⟩
    refine ⟨S,fun _ e => mem_insert_of_mem (sub e),h,?_⟩
    intro z hz hz' vz
    rcases mem_insert.mp hz with rfl|old
    · by_contra bad
      exact useIt ⟨hz',vz,fun used => bad (.inl used),fun spl => bad (.inr spl)⟩
    exact prior z old hz' vz

lemma select {m n : ℕ} (P : Fin n → Finpartition (⊤ : Finset (Fin m))) (v : Fin m) :
    ∃ S : Finset (Finset (Fin m) × Fin n), Nice P v S ∧ ∀ i,
      (¬ ∃ a, (a,i) ∈ S) → ∀ b ∈ (P i).parts, v ∉ b → Split S b := by
  obtain ⟨S,_,h,done⟩ := scan P v univ
  exact ⟨S,h,fun i missed b hb vb =>
    (done (b,i) (mem_univ _) hb vb).resolve_left missed⟩

end RainbowRows

namespace RainbowRows
open Finset

/-- Refine each block of a missed row separately. The block through the pivot
keeps that row as owner. Each other part inherits its representative's row. -/
lemma recover {m n : ℕ} (P : Fin n → Finpartition (⊤ : Finset (Fin m))) (v : Fin m)
    (S : Finset (Finset (Fin m) × Fin n)) (h : Nice P v S) (i : Fin n)
    (miss : ¬ ∃ a, (a,i) ∈ S)
    (split : ∀ b ∈ (P i).parts, v ∉ b → Split S b) :
    ∃ Q : Finpartition (⊤ : Finset (Fin m)),
      ∃ f : ↥Q.parts → Fin n, Function.Injective f ∧
        ∀ b : ↥Q.parts, b.val ∈ (P (f b)).parts := by
  classical
  have refineRow : ∀ b ∈ (P i).parts, ∃ R : Finpartition b,
      ∀ a ∈ R.parts, ∃ j : Fin n, a ∈ (P j).parts ∧
        ((j = i ∧ v ∈ a) ∨ (a,j) ∈ S) := by
    intro b hb
    by_cases hv : v ∈ b
    · refine ⟨Finpartition.indiscrete ((P i).ne_bot hb),?_⟩
      intro a ha
      have eq : a = b := mem_singleton.mp ha
      subst a
      exact ⟨i,hb,.inl ⟨rfl,hv⟩⟩
    obtain ⟨T,sub,dis,cov⟩ := split b hb hv
    have hd : (T.image Prod.fst).SupIndep id := by
      apply Finset.supIndep_iff_pairwiseDisjoint.mpr
      intro a ha c hc ne
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
      exact dis hp hq (fun e => ne (congrArg Prod.fst e))
    have hu : (T.image Prod.fst).sup id = b := by
      rw [Finset.sup_image, Finset.sup_eq_biUnion]
      exact cov
    refine ⟨Finpartition.ofErase (T.image Prod.fst) hd hu,?_⟩
    intro a ha
    change a ∈ (T.image Prod.fst).erase ⊥ at ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_erase.mp ha).2
    exact ⟨p.2,(h.valid p.1 p.2 (sub hp)).1,.inr (sub hp)⟩
  choose R hR using refineRow
  let Q := (P i).bind R
  have assign : ∀ a : ↥Q.parts, ∃ j : Fin n, a.val ∈ (P j).parts ∧
      ((j = i ∧ v ∈ a.val) ∨ (a.val,j) ∈ S) := by
    intro a
    obtain ⟨b,hb,ha⟩ := Finpartition.mem_bind.mp
      (show a.val ∈ ((P i).bind R).parts from a.property)
    exact hR b hb a.val ha
  choose f hf using assign
  refine ⟨Q,f,?_,fun a => (hf a).1⟩
  intro a b he
  apply Subtype.ext
  rcases (hf a).2 with ⟨hai,ha⟩ | ha <;> rcases (hf b).2 with ⟨hbi,hb⟩ | hb
  · exact Q.eq_of_mem_parts a.property b.property ha hb
  · rw [← he,hai] at hb
    exact (miss ⟨b.val,hb⟩).elim
  · rw [he,hbi] at ha
    exact (miss ⟨a.val,ha⟩).elim
  · exact congrArg Prod.fst (h.snd ha hb he)

end RainbowRows

namespace RainbowLayer
open Finset

/-- A complement-closed family containing no three members partitioning
the full ground set. The union formulation uses closure under complement. -/
structure Closed {m : ℕ} (H : Finset (Finset (Fin m))) : Prop where
  empty : ∅ ∉ H
  flip : ∀ A, A ∈ H ↔ Aᶜ ∈ H
  ban : ∀ A B, Disjoint A B → A ∈ H → B ∈ H → A ∪ B ∈ H → False

end RainbowLayer

namespace RainbowRows
open Finset RainbowLayer
variable {m n : ℕ}

lemma orient (v : Fin m) (F : Finset (Finset (Fin m)))
    (avoid : ∀ a ∈ F, v ∉ a ∧ a.Nonempty)
    (free : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, Disjoint a b → a ∪ b = c → False) :
    ∃ H : Finset (Finset (Fin m)), Closed H ∧ H.card = 2 * F.card ∧ F ⊆ H := by
  let H := F ∪ F.image (fun a => aᶜ)
  have mem (a : Finset (Fin m)) : a ∈ H ↔ a ∈ F ∨ aᶜ ∈ F := by
    unfold H
    rw [mem_union]
    apply or_congr Iff.rfl
    constructor
    · rintro e
      obtain ⟨b,hb,rfl⟩ := mem_image.mp e
      rwa [compl_compl]
    intro e
    exact mem_image.mpr ⟨_,e,compl_compl _⟩
  have rev (a : Finset (Fin m)) : a ∈ H ↔ aᶜ ∈ H := by
    rw [mem,mem,compl_compl,or_comm]
  have ground (a : Finset (Fin m)) (ha : a ∈ H) (w : v ∉ a) : a ∈ F :=
    ((mem a).mp ha).resolve_right fun e => (avoid _ e).1 (mem_compl.mpr w)
  have bad (a b : Finset (Fin m)) (d : Disjoint a b)
      (ha : a ∈ H) (hb : b ∈ H) (hc : a ∪ b ∈ H) (va : v ∈ a) : False := by
    have vb : v ∉ b := disjoint_left.mp d va
    have r := ground aᶜ ((rev a).mp ha) (by simpa using va)
    have t := ground (a ∪ b)ᶜ ((rev _).mp hc) (by simp [va])
    apply free b (ground b hb vb) _ t _ r
    · exact disjoint_left.mpr fun g w z => mem_compl.mp z (mem_union_right _ w)
    ext x
    simp only [mem_union,mem_compl]
    have no : x ∈ a → x ∉ b := fun w => disjoint_left.mp d w
    by_cases y : x ∈ b
    · exact iff_of_true (.inl y) (fun w => no w y)
    simp [y]
  refine ⟨H,⟨?_,rev,?_⟩,?_,fun _ w => mem_union_left _ w⟩
  · intro e
    exact (avoid _ (ground _ e (notMem_empty _))).2.ne_empty rfl
  · intro a b d ha hb hc
    by_cases x : v ∈ a
    · exact bad _ _ d ha hb hc x
    by_cases y : v ∈ b
    · exact bad _ _ d.symm hb ha (by rwa [union_comm]) y
    exact free _ (ground _ ha x) _ (ground _ hb y) _
      (ground _ hc (by simp [x,y])) d rfl
  have sep : Disjoint F (F.image (fun a => aᶜ)) := by
    refine disjoint_left.mpr ?_
    intro a ha e
    obtain ⟨b,hb,rfl⟩ := mem_image.mp e
    exact (avoid _ ha).1 (mem_compl.mpr (avoid b hb).1)
  unfold H
  rw [card_union_of_disjoint sep,card_image_of_injective _ compl_injective,two_mul]

end RainbowRows

open RainbowLayer in
theorem rainbow_partition_representatives {m n : ℕ}
    (P : Fin n → Finpartition (⊤ : Finset (Fin m))) (v : Fin m) :
    (∃ Q : Finpartition (⊤ : Finset (Fin m)),
      ∃ f : ↥Q.parts → Fin n, Function.Injective f ∧
        ∀ b : ↥Q.parts, b.val ∈ (P (f b)).parts) ∨
    ∃ H : Finset (Finset (Fin m)), Closed H ∧ H.card = 2 * n ∧
      ∃ g : Fin n → Finset (Fin m), Function.Injective g ∧
        ∀ i, g i ∈ (P i).parts ∧ v ∉ g i ∧ g i ∈ H := by
  classical
  obtain ⟨S,h,missed⟩ := RainbowRows.select P v
  by_cases full : ∀ i, ∃ a, (a,i) ∈ S
  · right
    choose g hg using full
    have inj : Function.Injective g := fun i j e => congrArg Prod.snd (h.fst (hg i) (hg j) e)
    have cover : S.image Prod.fst = Finset.univ.image g := by
      ext x
      constructor
      · intro e
        obtain ⟨⟨a,i⟩,ha,rfl⟩ := Finset.mem_image.mp e
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Prod.fst (h.snd (hg i) ha rfl)⟩
      intro e
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      exact Finset.mem_image.mpr ⟨_,hg i,rfl⟩
    have w : ∀ a ∈ S.image Prod.fst, v ∉ a ∧ a.Nonempty := by
      intro a e
      obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.mp e
      exact (h.valid _ _ hx).2
    obtain ⟨H,good,card,sub⟩ := RainbowRows.orient v _ w h.free
    rw [cover,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
    refine ⟨H,good,card,g,inj,?_⟩
    intro i
    exact ⟨(h.valid _ _ (hg i)).1,(h.valid _ _ (hg i)).2.1,sub (Finset.mem_image.mpr ⟨_,hg i,rfl⟩)⟩
  push Not at full
  obtain ⟨i,none⟩ := full
  have e : ¬ ∃ a, (a,i) ∈ S := not_exists.mpr none
  exact .inl (RainbowRows.recover P v S h i e (missed i e))
