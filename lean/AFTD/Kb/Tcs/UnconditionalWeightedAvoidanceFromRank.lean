import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport

/-!
# unconditional_weighted_avoidance_from_rank

Topic: combinatorics   Node: eb4a5056879b

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Weighted splitting of an interval using single-rank exchanges, for OP-4706.

In a d-dimensional unconditional lattice let F be a nonempty family of d-element interior chains in which every vertex on every chain can be replaced by another vertex to give a chain in F. Give the lattice a strictly increasing natural rank function r with values 0 and d+1 at the ends. Let x lie on one such chain and m=d+1−r(x). Given any d labels f(i) not below x, let W sum over y≥x the number of subsets I for which no f(i) with i in I is below y. Then 9^m 5^d ≤ 5^m 3^d W.
-/

open Finset
open scoped Classical

namespace UnconditionalAvoid

/-- A ranked family of flags with a replacement available at each interior position. -/
structure Flags {L : Type*} [Lattice L] [BoundedOrder L] (d : ℕ)
    (F : Finset (Finset L)) (r : L → ℕ) : Prop where
  pos : 1 ≤ d
  nonempty : F.Nonempty
  rb : r ⊥ = 0
  rt : r ⊤ = d + 1
  mono : StrictMono r
  valid : ∀ C ∈ F, C.card = d ∧ (∀ z ∈ C, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (C : Set L)
  swap : ∀ C ∈ F, ∀ x ∈ C, ∃ y, y ∉ C ∧ insert y (C.erase x) ∈ F

namespace Flags

variable {L : Type*} [Lattice L] [BoundedOrder L]
    {d : ℕ} {F : Finset (Finset L)} {r : L → ℕ}

lemma ranks (A : Flags d F r) {C : Finset L} (hc : C ∈ F) :
    Set.InjOn r (C : Set L) ∧ C.image r = Icc 1 d := by
  obtain ⟨sz,ins,chain⟩ := A.valid _ hc
  have inj : Set.InjOn r (C : Set L) := by
    intro x hx y hy e
    by_contra ne
    rcases chain hx hy ne with le | le
    · exact (A.mono (lt_of_le_of_ne le ne)).ne e
    · exact (A.mono (lt_of_le_of_ne le (Ne.symm ne))).ne e.symm
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    have lo := A.mono (ins _ hx).1
    have hi := A.mono (ins _ hx).2
    rw [A.rb] at lo
    rw [A.rt] at hi
    rw [mem_Icc]
    omega
  · rw [card_image_of_injOn inj, sz, Nat.card_Icc, Nat.add_sub_cancel]

lemma compare (A : Flags d F r) {C : Finset L} (hc : C ∈ F) {x y : L}
    (hx : x ∈ insert ⊤ C) (hy : y ∈ insert ⊤ C) (lt : r x < r y) : x < y := by
  have nexy : x ≠ y := fun e => lt.ne (congrArg r e)
  rcases mem_insert.mp hx with rfl | hx
  · exact False.elim (lt.not_ge (A.mono.monotone le_top))
  rcases mem_insert.mp hy with rfl | hy
  · exact (A.valid _ hc).2.1 _ hx |>.2
  rcases (A.valid _ hc).2.2 hx hy nexy with le | le
  · exact lt_of_le_of_ne le nexy
  · exact False.elim (lt.not_ge (A.mono.monotone le))

lemma next (A : Flags d F r) {C : Finset L} (hc : C ∈ F)
    {p q : L} (pq : p < q) : ∃ z ∈ insert ⊤ C, r z = r p + 1 := by
  have lt := A.mono pq
  have bound := A.mono.monotone (show q ≤ ⊤ from le_top)
  rw [A.rt] at bound
  by_cases he : r p + 1 = d + 1
  · exact ⟨⊤, mem_insert_self _ _, A.rt.trans he.symm⟩
  have mem : r p + 1 ∈ C.image r := by
    rw [(A.ranks hc).2,mem_Icc]
    omega
  obtain ⟨z,hz,rz⟩ := mem_image.mp mem
  exact ⟨z,mem_insert_of_mem hz,rz⟩

lemma exchange_rank (A : Flags d F r) {C : Finset L} (hc : C ∈ F)
    {z : L} (hz : z ∈ C) :
    ∃ (w : L) (D : Finset L), D ∈ F ∧ w ∈ insert ⊤ D ∧ w ≠ z ∧ r w = r z ∧
      ∀ t ∈ insert ⊤ C, t ≠ z → t ∈ insert ⊤ D := by
  obtain ⟨w,fresh,hd⟩ := A.swap _ hc _ hz
  let D := insert w (C.erase z)
  have hD : D ∈ F := hd
  refine ⟨w,D,hD,mem_insert_of_mem (mem_insert_self _ _),?_,?_,?_⟩
  · rintro rfl
    exact fresh hz
  · have jm : r z ∈ D.image r := by
      rw [(A.ranks hD).2,← (A.ranks hc).2]
      exact mem_image_of_mem r hz
    obtain ⟨t,ht,rt⟩ := mem_image.mp jm
    rcases mem_insert.mp ht with rfl | t'
    · exact rt
    · have old := mem_erase.mp t'
      exact False.elim (old.1 ((A.ranks hc).1 old.2 hz rt))
  · intro t ht ne
    rcases mem_insert.mp ht with rfl | ht
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,ht⟩))

variable [Fintype L]

/-- Among the flags through p and q there is one whose predecessor of q avoids
a specified element not below p. -/
lemma avoiding_predecessor (A : Flags d F r) {C : Finset L} (hc : C ∈ F)
    {p q a : L} (pc : p ∈ insert ⊤ C) (qc : q ∈ insert ⊤ C) (pq : p < q)
    (miss : ¬a ≤ p) :
    ∃ (y : L) (D : Finset L), D ∈ F ∧ p ∈ insert ⊤ D ∧ y ∈ insert ⊤ D ∧
      p ≤ y ∧ y < q ∧ r y + 1 = r q ∧ ¬a ≤ y := by
  let below := fun y => p ≤ y ∧ y < q ∧
    ∃ D ∈ F, p ∈ insert ⊤ D ∧ q ∈ insert ⊤ D ∧ y ∈ insert ⊤ D
  let choices := univ.filter fun y : L => below y ∧ ¬ a ≤ y
  have seed : p ∈ choices := mem_filter.mpr ⟨mem_univ _,
    ⟨le_rfl,pq,C,hc,pc,qc,pc⟩,miss⟩
  obtain ⟨y,chosen,maximal⟩ := choices.exists_max_image r ⟨p,seed⟩
  obtain ⟨⟨py,yq,D,hd,pd,qd,yd⟩,ay⟩ := (mem_filter.mp chosen).2
  refine ⟨y,D,hd,pd,yd,py,yq,?_,ay⟩
  have lt := A.mono yq
  by_contra gap
  obtain ⟨z,zd,rz⟩ := A.next hd yq
  have yz := A.compare hd yd zd (by omega)
  have zq := A.compare hd zd qd (by omega)
  have proper : z ∈ D := (mem_insert.mp zd).resolve_left zq.ne_top
  obtain ⟨w,E,he,we,diff,rw',keep⟩ := A.exchange_rank hd proper
  have pe := keep p pd (py.trans_lt yz).ne
  have qe := keep q qd zq.ne'
  have ye := keep y yd yz.ne
  have unique (B : Finset L) (hb : B ∈ F) (pb : p ∈ insert ⊤ B)
      (qb : q ∈ insert ⊤ B) (yb : y ∈ insert ⊤ B)
      (t : L) (tb : t ∈ insert ⊤ B) (rt : r t = r y + 1) :
      y ⊔ a = t := by
    have yt := A.compare hb yb tb (by omega)
    have tq := A.compare hb tb qb (by omega)
    have at' : a ≤ t := by
      by_contra no
      have member : t ∈ choices := mem_filter.mpr ⟨mem_univ _,
        ⟨py.trans yt.le,tq,B,hb,pb,qb,tb⟩,no⟩
      exact (A.mono yt).not_ge (maximal t member)
    have up : y < y ⊔ a :=
      lt_of_le_of_ne le_sup_left (fun eq => ay (sup_eq_left.mp eq.symm))
    refine (sup_le yt.le at').eq_or_lt.resolve_right ?_
    intro less
    have := A.mono up
    have := A.mono less
    omega
  exact diff ((unique E he pe qe ye w we (rw'.trans rz)).symm.trans
    (unique D hd pd qd yd z zd rz))

noncomputable def segment (p q : L) := univ.filter fun y : L => p ≤ y ∧ y ≤ q

lemma mem_segment {p q y : L} : y ∈ segment p q ↔ p ≤ y ∧ y ≤ q := by
  simp [segment]

/-- Split at a successor of p and a predecessor of q failing to contain that
successor. Both resulting intervals are shorter by exactly one rank. -/
lemma interval_count (A : Flags d F r) (k : ℕ) :
    ∀ {C : Finset L}, C ∈ F → ∀ {p q : L}, p ∈ insert ⊤ C → q ∈ insert ⊤ C →
      p ≤ q → r q - r p = k → 2 ^ k ≤ (segment p q).card := by
  induction k with
  | zero =>
    intro C hc p q pc qc pq eq
    rw [pow_zero]
    exact card_pos.mpr ⟨p,mem_segment.mpr ⟨le_rfl,pq⟩⟩
  | succ k ih =>
    intro C hc p q pc qc pq eq
    have lt : p < q := lt_of_le_of_ne pq (by rintro rfl; omega)
    obtain ⟨u,uc,ru⟩ := A.next hc lt
    have pu := A.compare hc pc uc (by omega)
    have uq : u ≤ q := by
      by_contra no
      have ne : u ≠ q := fun e => no (le_of_eq e)
      have cmp : u ≤ q ∨ q ≤ u := by
        rcases mem_insert.mp uc with rfl | uc'
        · exact Or.inr le_top
        rcases mem_insert.mp qc with rfl | qc'
        · exact Or.inl le_top
        exact (A.valid _ hc).2.2 uc' qc' ne
      have qu := lt_of_le_of_ne (cmp.resolve_left no) ne.symm
      have := A.mono qu
      omega
    obtain ⟨v,D,hd,pd,vd,pv,vq,rv,miss⟩ :=
      A.avoiding_predecessor hc pc qc lt pu.not_ge
    have one := ih hc uc qc uq (by omega)
    have two := ih hd pd vd pv (by omega)
    have dis : Disjoint (segment u q) (segment p v) := by
      refine disjoint_left.mpr ?_
      intro y h1 h2
      exact miss ((mem_segment.mp h1).1.trans (mem_segment.mp h2).2)
    have sub : segment u q ∪ segment p v ⊆ segment p q := by
      intro y hy
      rw [mem_segment]
      rcases mem_union.mp hy with h1|h2
      · obtain ⟨uy,yq⟩ := mem_segment.mp h1
        exact ⟨pu.le.trans uy,yq⟩
      · obtain ⟨py,yv⟩ := mem_segment.mp h2
        exact ⟨py,yv.trans vq.le⟩
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis] at bound
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add one two).trans bound

noncomputable def avoiding {α : Type*} (p q : L) (I : Finset α) (f : α → L) :=
  univ.filter fun y : L => p ≤ y ∧ y ≤ q ∧ ∀ i ∈ I, ¬ f i ≤ y

lemma mem_avoiding {α : Type*} {p q y : L} {I : Finset α} {f : α → L} :
    y ∈ avoiding p q I f ↔ p ≤ y ∧ y ≤ q ∧ ∀ i ∈ I, ¬ f i ≤ y := by
  simp [avoiding]

lemma avoid_count (A : Flags d F r) {α : Type*} (f : α → L) (p : L) (I : Finset α) :
    (∀ i ∈ I, ¬ f i ≤ p) →
    ∀ {C : Finset L}, C ∈ F → ∀ {q : L}, p ∈ insert ⊤ C → q ∈ insert ⊤ C →
      p ≤ q → 2 ^ (r q - r p - I.card) ≤ (avoiding p q I f).card := by
  induction I using Finset.induction_on with
  | empty =>
    intro hf C hc q pc qc pq
    simpa [avoiding,segment] using A.interval_count _ hc pc qc pq rfl
  | @insert i I ni ih =>
    intro hf C hc q pc qc pq
    rcases pq.eq_or_lt with e|lt
    · subst q
      rw [Nat.sub_self,Nat.zero_sub,pow_zero]
      exact card_pos.mpr ⟨p,mem_avoiding.mpr ⟨le_rfl,le_rfl,hf⟩⟩
    obtain ⟨v,D,hd,pd,vd,pv,vq,rv,miss⟩ :=
      A.avoiding_predecessor hc pc qc lt (hf i (mem_insert_self _ _))
    have rec' := ih (fun j hj => hf j (mem_insert_of_mem hj)) hd pd vd pv
    have sub : avoiding p v I f ⊆ avoiding p q (insert i I) f := by
      intro y hy
      obtain ⟨py,yv,avoid⟩ := mem_avoiding.mp hy
      refine mem_avoiding.mpr ⟨py,yv.trans vq.le,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact fun le => miss (le.trans yv)
      · exact avoid _ mem
    have eq : r q - r p - (insert i I).card = r v - r p - I.card := by
      rw [card_insert_of_notMem ni]
      omega
    rw [eq]
    exact rec'.trans (card_le_card sub)

end Flags
end UnconditionalAvoid

open Finset
open scoped Classical

namespace UnconditionalAvoid.Flags

lemma tangent (k : ℕ) : 9 * 5 ^ k ≤ 5 * 3 ^ k * (1 + 2 ^ k) := by
  cases k with
  | zero => decide
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih =>
      have pos : 0 < (2 : ℕ)^k := by positivity
      have lo : 2 ≤ (2 : ℕ)^(k+1) := by rw [pow_succ]; omega
      calc
        9 * 5 ^ (k+1+1) = 9 * 5 ^ (k+1) * 5 := by rw [pow_succ 5 (k+1),mul_assoc]
        _ ≤ 5 * 3 ^ (k+1) * (1 + 2 ^ (k+1)) * 5 := Nat.mul_le_mul_right _ ih
        _ = 5 * 3 ^ (k+1) * ((1 + 2 ^ (k+1)) * 5) := by ring
        _ ≤ 5 * 3 ^ (k+1) * (3 * (1 + 2 ^ (k+1) * 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = 5 * 3 ^ (k+1+1) * (1 + 2 ^ (k+1+1)) := by
          rw [pow_succ 3 (k+1),pow_succ 2 (k+1)]
          ring

lemma combine {m k t U V W : ℕ}
    (hu : 9 ^ m * 5 ^ t ≤ 5 ^ m * 3 ^ t * U)
    (hv : 9 ^ m * 5 ^ t ≤ 5 ^ m * 3 ^ t * V)
    (hw : U + 2 ^ k * V ≤ W) :
    9 ^ (m+1) * 5 ^ (k+t) ≤ 5 ^ (m+1) * 3 ^ (k+t) * W := by
  calc
    _ = (9 * 5 ^ k) * (9 ^ m * 5 ^ t) := by rw [pow_succ,pow_add]; ring
    _ ≤ (5 * 3 ^ k * (1 + 2 ^ k)) * (9 ^ m * 5 ^ t) :=
      Nat.mul_le_mul_right _ (tangent k)
    _ = 5 * 3 ^ k * (9 ^ m * 5 ^ t + 2 ^ k * (9 ^ m * 5 ^ t)) := by ring
    _ ≤ 5 * 3 ^ k * (5 ^ m * 3 ^ t * U + 2 ^ k * (5 ^ m * 3 ^ t * V)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hu (Nat.mul_le_mul_left _ hv))
    _ = 5 ^ (m+1) * 3 ^ (k+t) * (U + 2 ^ k * V) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} {F : Finset (Finset L)} {r : L → ℕ}

noncomputable def weight (f : Fin d → L) (I : Finset (Fin d)) (y : L) :=
  (2 : ℕ) ^ (I.filter fun i => ¬ f i ≤ y).card

/-- Each forbidden label first met at u necessarily stays absent below v. -/
lemma weighted_count (A : Flags d F r) (f : Fin d → L) (m : ℕ) :
    ∀ {C : Finset L}, C ∈ F → ∀ {p q : L}, p ∈ insert ⊤ C → q ∈ insert ⊤ C →
    p ≤ q → r q - r p = m → ∀ I : Finset (Fin d), (∀ i ∈ I, ¬ f i ≤ p) →
      9 ^ m * 5 ^ I.card ≤ 5 ^ m * 3 ^ I.card * ∑ y ∈ segment p q, weight f I y := by
  induction m with
  | zero =>
    intro C hc p q pc qc pq eq I hf
    have mem : p ∈ segment p q := mem_segment.mpr ⟨le_rfl,pq⟩
    have point : weight f I p = 2 ^ I.card := by
      unfold weight
      rw [filter_eq_self.mpr hf]
    rw [pow_zero,pow_zero,one_mul,one_mul]
    calc
      _ ≤ (3 * 2 : ℕ) ^ I.card := Nat.pow_le_pow_left (by decide) _
      _ = 3 ^ I.card * weight f I p := by rw [point,mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (single_le_sum (f := weight f I) (fun _ _ => Nat.zero_le _) mem)
  | succ m ih =>
    intro C hc p q pc qc pq eq I hf
    have lt : p < q := lt_of_le_of_ne pq (by rintro rfl; omega)
    obtain ⟨u,uc,ru⟩ := A.next hc lt
    have pu := A.compare hc pc uc (by omega)
    have uq : u ≤ q := by
      by_contra no
      have ne : u ≠ q := fun e => no (le_of_eq e)
      have cmp : u ≤ q ∨ q ≤ u := by
        rcases mem_insert.mp uc with rfl | uc'
        · exact Or.inr le_top
        rcases mem_insert.mp qc with rfl | qc'
        · exact Or.inl le_top
        exact (A.valid _ hc).2.2 uc' qc' ne
      have qu := lt_of_le_of_ne (cmp.resolve_left no) ne.symm
      have := A.mono qu
      omega
    obtain ⟨v,D,hd,pd,vd,pv,vq,rv,miss⟩ := A.avoiding_predecessor hc pc qc lt pu.not_ge
    let T := I.filter fun i => f i ≤ u
    let J := I.filter fun i => ¬ f i ≤ u
    have card : I.card = T.card + J.card :=
      (card_filter_add_card_filter_not (s := I) (fun i => f i ≤ u)).symm
    have split : I = T ∪ J := by
      ext i
      simp only [T,J,mem_union,mem_filter]
      tauto
    have dis : Disjoint T J := by
      refine disjoint_left.mpr ?_
      intro i hit hij
      exact (mem_filter.mp hij).2 (mem_filter.mp hit).2
    have upper := ih hc uc qc uq (by omega) J (fun i hi => (mem_filter.mp hi).2)
    have lower := ih hd pd vd pv (by omega) J (fun i hi => hf i (mem_filter.mp hi).1)
    have absent (i : Fin d) (hi : i ∈ T) : ¬ f i ≤ v := by
      intro le
      obtain ⟨ii,iu⟩ := mem_filter.mp hi
      have up : p < p ⊔ f i :=
        lt_of_le_of_ne le_sup_left (fun e => hf _ ii (sup_eq_left.mp e.symm))
      have same : p ⊔ f i = u := by
        refine (sup_le pu.le iu).eq_or_lt.resolve_right ?_
        intro less
        have := A.mono up
        have := A.mono less
        omega
      exact miss (same ▸ sup_le pv le)
    have lu : ∑ y ∈ segment u q, weight f J y = ∑ y ∈ segment u q, weight f I y := by
      apply sum_congr rfl
      intro y hy
      have uy := (mem_segment.mp hy).1
      have same : (J.filter fun i => ¬ f i ≤ y) = I.filter fun i => ¬ f i ≤ y := by
        ext i
        simp only [J,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun l => h.2 (l.trans uy)⟩,h.2⟩⟩
      unfold weight
      rw [same]
    have lv : 2 ^ T.card * (∑ y ∈ segment p v, weight f J y) =
        ∑ y ∈ segment p v, weight f I y := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      have yv := (mem_segment.mp hy).2
      have all : (T.filter fun i => ¬ f i ≤ y) = T :=
        filter_eq_self.mpr (fun i hi le => absent _ hi (le.trans yv))
      have same : (I.filter fun i => ¬ f i ≤ y) = T ∪ (J.filter fun i => ¬ f i ≤ y) := by
        conv_lhs => rw [split,filter_union,all]
      unfold weight
      rw [same,card_union_of_disjoint (dis.mono_right (filter_subset _ _)),pow_add]
    have pair : Disjoint (segment u q) (segment p v) := by
      refine disjoint_left.mpr ?_
      intro y h1 h2
      exact miss ((mem_segment.mp h1).1.trans (mem_segment.mp h2).2)
    have sub : segment u q ∪ segment p v ⊆ segment p q := by
      intro y hy
      rw [mem_segment]
      rcases mem_union.mp hy with h1|h2
      · obtain ⟨uy,yq⟩ := mem_segment.mp h1
        exact ⟨pu.le.trans uy,yq⟩
      · obtain ⟨py,yv⟩ := mem_segment.mp h2
        exact ⟨py,yv.trans vq.le⟩
    rw [card]
    refine combine upper lower ?_
    rw [lu,lv,← sum_union pair]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

end UnconditionalAvoid.Flags

theorem unconditional_weighted_avoidance_from_rank {d : ℕ} {L : Type*}
    [Fintype L] [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L}
    (h : is_unconditional_lattice s) (hd : 1 ≤ d)
    (F : Finset (Finset L)) (ne : F.Nonempty)
    (valid : ∀ C ∈ F, C.card = d ∧ (∀ z ∈ C, ⊥ < z ∧ z < ⊤) ∧ IsChain (· ≤ ·) (C : Set L))
    (swap : ∀ C ∈ F, ∀ x ∈ C, ∃ y, y ∉ C ∧ insert y (C.erase x) ∈ F)
    (x : L) (hx : ∃ C ∈ F, x ∈ C)
    (r : L → ℕ) (rb : r ⊥ = 0) (rt : r ⊤ = d + 1) (mono : StrictMono r)
    (f : Fin d → L) (hf : ∀ i, ¬ f i ≤ x) :
    let m := d + 1 - r x
    (9 : ℕ) ^ m * 5 ^ d ≤ 5 ^ m * 3 ^ d *
      ∑ y : L, if x ≤ y then
        (Finset.univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ f i ≤ y).card else 0 := by
  clear h
  let A : UnconditionalAvoid.Flags d F r := ⟨hd,ne,rb,rt,mono,valid,swap⟩
  obtain ⟨C,hc,xc⟩ := hx
  have bound := A.weighted_count f _ hc (mem_insert_of_mem xc)
    (mem_insert_self (⊤ : L) C) le_top rfl univ (fun i _ => hf i)
  have eq (y : L) :
      (Finset.univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ f i ≤ y).card =
        UnconditionalAvoid.Flags.weight f univ y := by
    let S := univ.filter fun i => ¬ f i ≤ y
    have e : (Finset.univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ f i ≤ y) = S.powerset := by
      ext I
      rw [mem_filter,mem_powerset]
      simp only [mem_univ,true_and]
      exact ⟨fun h i hi => mem_filter.mpr ⟨mem_univ i,h i hi⟩,
        fun h i hi => (mem_filter.mp (h hi)).2⟩
    rw [e,card_powerset]
    rfl
  simp only [eq]
  simpa only [rt,card_univ,Fintype.card_fin,UnconditionalAvoid.Flags.segment,
    le_top,and_true,sum_filter] using bound
