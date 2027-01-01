import AFTD.Prelude

/-!
# ulam_block_selection

Topic: combinatorics   Node: f9d400cbf613

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Finite selection lemma for Section 3 of the OP-4544 local argument. Application of the spread lemma, compare arXiv:2209.11347 Theorem 1.2. For assignments to rank blocks, the two permutations shift the block index one step in each direction.

Let two nonempty indexed lists of sets of vertices have size less than 2^r per set. On each side at most a (512r)^(−m) fraction of the list contains any m prescribed vertices, with the condition written multiplicatively for r=0. Given two permutations p and q of the vertices, there are a left set and a right set such that every vertex of the left set and both of its images under p and q avoid the right set.
-/

namespace USelect
open Finset
open scoped Classical
variable {V β ι : Type} [Fintype V] [DecidableEq V] [Fintype β]

noncomputable def sites (f : V → β) (B : Finset β) : Finset V :=
  univ.filter fun v => f v ∈ B

def Good (I : Finset ι) (X : ι → Finset V) (P A : Finset V) (m : ℕ) : Prop :=
  ∃ D ⊆ A, D.card ≤ m ∧ ∃ j ∈ I, X j ⊆ P ∪ D

omit [Fintype β] in
lemma site_mem (f : V → β) (B : Finset β) (v : V) :
    v ∈ sites f B ↔ f v ∈ B := by
  simp [sites]

omit [Fintype β] in
lemma fragment (I : Finset ι) (X : ι → Finset V) (B : Finset β) (c : β)
    (hc : c ∉ B) (m l : ℕ) :
    ∃ read : (V → β) → Finset V, (∀ g, (read g).card ≤ m) ∧
      ∀ (f : V → β) (A : Finset V), Good I X (sites f B) A m →
        ¬ Good I X (sites f (insert c B)) A l →
        ∃ T ⊆ A, l < T.card ∧ ∃ g : V → β, T ⊆ read g ∧ ∀ v ∉ T, f v = g v := by
  classical
  have pick (g : V → β) : ∃ D : Finset V, D.card ≤ m ∧
      (Good I X (sites g B) (sites g {c}) m →
        D ⊆ sites g {c} ∧ ∃ j ∈ I, X j ⊆ sites g B ∪ D) := by
    by_cases ok : Good I X (sites g B) (sites g {c}) m
    · obtain ⟨D,ds,dm,j,ji,cov⟩ := ok
      exact ⟨D,dm,fun _ => ⟨ds,j,ji,cov⟩⟩
    exact ⟨∅,by simp,fun yes => (ok yes).elim⟩
  choose read spec using pick
  refine ⟨read,fun g => (spec g).1,?_⟩
  intro f A good bad
  let K := (A \ sites f (insert c B)).powerset.filter fun T =>
    Good I X (sites f B) (sites f {c} ∪ T) m
  have ne : K.Nonempty := by
    obtain ⟨D,da,dm,j,ji,cov⟩ := good
    refine ⟨D \ sites f (insert c B),mem_filter.mpr ⟨mem_powerset.mpr ?_,
      D \ sites f B,?_,(card_le_card sdiff_subset).trans dm,j,ji,?_⟩⟩
    · intro v hv
      obtain ⟨vd,vn⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨da vd,vn⟩
    · intro v hv
      obtain ⟨vd,vn⟩ := mem_sdiff.mp hv
      by_cases vc : f v = c
      · exact mem_union_left _ ((site_mem f {c} v).mpr (mem_singleton.mpr vc))
      refine mem_union_right _ (mem_sdiff.mpr ⟨vd,?_⟩)
      intro h
      have hit := (site_mem f (insert c B) v).mp h
      exact vn ((site_mem f B v).mpr ((mem_insert.mp hit).resolve_left vc))
    · intro v hv
      by_cases vb : v ∈ sites f B
      · exact mem_union_left _ vb
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp (cov hv)).resolve_left vb,vb⟩)
  obtain ⟨T,tm,least⟩ := K.exists_min_image Finset.card ne
  obtain ⟨sub,ok⟩ := mem_filter.mp tm
  have ts := mem_powerset.mp sub
  have ta : T ⊆ A := ts.trans sdiff_subset
  have big : l < T.card := by
    by_contra! small
    apply bad
    obtain ⟨D,ds,_,j,ji,cov⟩ := ok
    refine ⟨T,ta,small,j,ji,?_⟩
    intro v hv
    rcases mem_union.mp (cov hv) with vb|vd
    · exact mem_union_left _ ((site_mem f (insert c B) v).mpr
        (mem_insert_of_mem ((site_mem f B v).mp vb)))
    rcases mem_union.mp (ds vd) with vc|vt
    · exact mem_union_left _ ((site_mem f (insert c B) v).mpr
        (mem_insert.mpr (Or.inl (mem_singleton.mp ((site_mem f {c} v).mp vc)))))
    exact mem_union_right _ vt
  let g (v : V) := if v ∈ T then c else f v
  have same (v : V) (hv : v ∉ T) : f v = g v := by simp [g,hv]
  have gb : sites g B = sites f B := by
    ext v
    rw [site_mem,site_mem]
    by_cases vt : v ∈ T
    · have vn := (mem_sdiff.mp (ts vt)).2
      rw [site_mem,mem_insert] at vn
      have vb : f v ∉ B := fun h => vn (Or.inr h)
      simp [g,vt,hc,vb]
    rw [same v vt]
  have gc : sites g {c} = sites f {c} ∪ T := by
    ext v
    by_cases vt : v ∈ T <;> simp [sites,g,vt]
  have ready : Good I X (sites g B) (sites g {c}) m := by
    rw [gb,gc]
    exact ok
  obtain ⟨rs,j,ji,cov⟩ := (spec g).2 ready
  rw [gc] at rs
  rw [gb] at cov
  -- Every successful reading must contain the entire minimal recolored set.
  have cut : T ∩ read g ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans ts),
      read g,?_,(spec g).1,j,ji,cov⟩
    intro v hv
    rcases mem_union.mp (rs hv) with vc|vt
    · exact mem_union_left _ vc
    exact mem_union_right _ (mem_inter.mpr ⟨vt,hv⟩)
  have eq : T ∩ read g = T := eq_of_subset_of_card_le inter_subset_left (least _ cut)
  refine ⟨T,ta,big,g,?_,same⟩
  exact (show T ⊆ T ∩ read g from eq.ge).trans inter_subset_right

end USelect

namespace USelect
open Finset
open scoped Classical
variable {V β ι : Type} [Fintype V] [DecidableEq V] [Fintype β]

lemma expense (I : Finset ι) (X : ι → Finset V) (m l : ℕ) (step : m ≤ 2*l+1)
    (spread : ∀ T : Finset V,
      (64*Fintype.card β)^T.card * (I.filter fun j => T ⊆ X j).card ≤ I.card)
    (D : Finset V) (small : D.card ≤ m) (g : V → β) :
    2^(l+3) * ((univ ×ˢ I).filter fun p : (V → β) × ι =>
      ∃ T ⊆ X p.2, l < T.card ∧ T ⊆ D ∧ ∀ v ∉ T, p.1 v = g v).card ≤ I.card := by
  let E := (univ ×ˢ I).filter fun p : (V → β) × ι =>
    ∃ T ⊆ X p.2, l < T.card ∧ T ⊆ D ∧ ∀ v ∉ T, p.1 v = g v
  let P := D.powerset.filter fun T => l < T.card
  let A (T : Finset V) := (univ : Finset (V → β)).filter fun f => ∀ v ∉ T, f v = g v
  let B (T : Finset V) := I.filter fun j => T ⊆ X j
  let U (T : Finset V) := A T ×ˢ B T
  have sub : E ⊆ P.biUnion U := by
    intro p hp
    obtain ⟨pi, T, tx, big, td, agree⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powerset.mpr td, big⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, agree⟩,
        mem_filter.mpr ⟨(mem_product.mp pi).2, tx⟩⟩⟩
  have choices (T : Finset V) : (A T).card ≤ (Fintype.card β)^T.card := by
    let key (f : V → β) (x : ↥T) := f x.val
    have inj : Set.InjOn key (A T : Set (V → β)) := by
      intro f hf h hh eq
      funext v
      by_cases vt : v ∈ T
      · exact congrFun eq ⟨v, vt⟩
      exact ((mem_filter.mp hf).2 v vt).trans ((mem_filter.mp hh).2 v vt).symm
    rw [← card_image_of_injOn inj]
    simpa only [Fintype.card_fun, Fintype.card_coe] using card_le_univ ((A T).image key)
  have price (T : Finset V) (ht : T ∈ P) :
      (2^m * 2^(l+3)) * (U T).card ≤ I.card := by
    have big : l < T.card := (mem_filter.mp ht).2
    have scale : 2^m * 2^(l+3) ≤ (64:ℕ)^T.card := by
      calc
        _ = 2^(m+(l+3)) := (pow_add _ _ _).symm
        _ ≤ 2^(6*T.card) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _ := by rw [pow_mul, show (2:ℕ)^6 = 64 by decide]
    unfold U
    rw [card_product]
    calc
      _ ≤ 64^T.card * ((Fintype.card β)^T.card * (B T).card) :=
        Nat.mul_le_mul scale (Nat.mul_le_mul_right _ (choices T))
      _ = (64*Fintype.card β)^T.card * (B T).card := by rw [mul_pow, mul_assoc]
      _ ≤ I.card := spread T
  have bound : P.card ≤ 2^m := by
    refine (card_le_card (show P ⊆ D.powerset from filter_subset _ _)).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) small
  change 2^(l+3) * E.card ≤ I.card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  calc
    _ = (2^m * 2^(l+3)) * E.card := (mul_assoc _ _ _).symm
    _ ≤ (2^m * 2^(l+3)) * ∑ T ∈ P, (U T).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ T ∈ P, (2^m * 2^(l+3)) * (U T).card := mul_sum _ _ _
    _ ≤ ∑ _T ∈ P, I.card := sum_le_sum price
    _ = P.card * I.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ bound

end USelect

namespace USelect
open Finset
open scoped Classical
variable {V β ι : Type} [Fintype V] [DecidableEq V] [Fintype β]

noncomputable def fails (I : Finset ι) (X : ι → Finset V) (B : Finset β) (m : ℕ) :
    Finset ((V → β) × ι) :=
  (univ ×ˢ I).filter fun p => ¬Good I X (sites p.1 B) (X p.2) m

lemma next_loss (I : Finset ι) (X : ι → Finset V) (B : Finset β) (c : β)
    (hc : c ∉ B) (m l : ℕ) (step : m ≤ 2*l+1)
    (spread : ∀ T : Finset V, (64*Fintype.card β)^T.card *
      (I.filter fun j => T ⊆ X j).card ≤ I.card) :
    2^(l+3) * (fails I X (insert c B) l \ fails I X B m).card ≤
      Fintype.card (V → β)*I.card := by
  obtain ⟨read,small,go⟩ := fragment I X B c hc m l
  let R (g : V → β) := (univ ×ˢ I).filter fun p : (V → β) × ι =>
    ∃ T ⊆ X p.2, l < T.card ∧ T ⊆ read g ∧ ∀ v ∉ T, p.1 v = g v
  have sub : fails I X (insert c B) l \ fails I X B m ⊆ univ.biUnion R := by
    rintro ⟨f,i⟩ h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨base,no⟩ := mem_filter.mp a
    have first : Good I X (sites f B) (X i) m := of_not_not fun u => b (mem_filter.mpr ⟨base,u⟩)
    obtain ⟨T,sub,big,g,r,eq⟩ := go f (X i) first no
    exact mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨base,T,sub,big,r,eq⟩⟩
  calc
    _ ≤ 2^(l+3) * ∑ g, (R g).card := Nat.mul_le_mul_left _
      ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ g, 2^(l+3) * (R g).card := mul_sum _ _ _
    _ ≤ ∑ _g : V → β, I.card := sum_le_sum fun g _ => expense I X m l step spread _ (small g) g
    _ = _ := by simp

lemma fails_bound (I : Finset ι) (X : ι → Finset V) (B : Finset β) (a : ℕ)
    (width : ∀ j ∈ I, (X j).card < 2^(B.card+a))
    (spread : ∀ T : Finset V, (64*Fintype.card β)^T.card *
      (I.filter fun j => T ⊆ X j).card ≤ I.card) :
    2^(a+2) * (fails I X B (2^a-1)).card ≤ Fintype.card (V → β)*I.card := by
  induction B using Finset.induction_on generalizing a with
  | empty =>
    have e : fails I X (∅ : Finset β) (2^a-1) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨f,i⟩ h
      obtain ⟨base,no⟩ := mem_filter.mp h
      have hi := (mem_product.mp base).2
      have hc : (X i).card < 2^a := by simpa using width i hi
      exact no ⟨X i,Subset.rfl,by omega,i,hi,subset_union_right⟩
    simp [e]
  | @insert c B hc ih =>
    rw [card_insert_of_notMem hc,add_right_comm B.card 1] at width
    have old := ih (a+1) width
    have pos : 0 < 2^a := by positivity
    have room : 2^(a+1)-1 ≤ 2*(2^a-1)+1 := by rw [pow_succ]; omega
    have new := next_loss I X B c hc _ _ room spread
    have lo : a ≤ 2^a-1 := by have := Nat.lt_two_pow_self (n := a); omega
    have rise : 2^(a+3) ≤ 2^(2^a-1+3) := Nat.pow_le_pow_right (by decide) (by omega)
    have new' := (Nat.mul_le_mul_right _ rise).trans new
    let Z := fails I X (insert c B) (2^a-1)
    let Y := fails I X B (2^(a+1)-1)
    have card : Z.card ≤ (Z \ Y).card + Y.card := by
      have eq := card_sdiff_add_card_inter Z Y
      have le := card_le_card (show Z ∩ Y ⊆ Y from inter_subset_right)
      omega
    have z : 2^(a+3) * Z.card ≤ Fintype.card (V → β)*I.card + Fintype.card (V → β)*I.card :=
      (Nat.mul_le_mul_left (2^(a+3)) card).trans (by rw [mul_add]; exact Nat.add_le_add new' old)
    rw [show 2^(a+3) = 2^(a+2)+2^(a+2) by rw [pow_succ, mul_two], add_mul] at z
    change 2^(a+2)*Z.card ≤ _
    omega

lemma select_many (I : Finset ι) (X : ι → Finset V) (ne : I.Nonempty)
    (B : Finset β) (width : ∀ j ∈ I, (X j).card < 2^B.card)
    (spread : ∀ T : Finset V, (64*Fintype.card β)^T.card *
      (I.filter fun j => T ⊆ X j).card ≤ I.card) :
    4 * (univ.filter fun f : V → β => ¬ ∃ j ∈ I, X j ⊆ sites f B).card ≤
      Fintype.card (V → β) := by
  let D := univ.filter fun f : V → β => ¬ ∃ j ∈ I, X j ⊆ sites f B
  have sub : D ×ˢ I ⊆ fails I X B 0 := by
    rintro ⟨f,i⟩ h
    obtain ⟨hf,hi⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hi⟩,?_⟩
    rintro ⟨T,_,sz,j,hj,s⟩
    have te : T = ∅ := card_eq_zero.mp (by omega)
    exact (mem_filter.mp hf).2 ⟨j,hj,by simpa [te] using s⟩
  have h := fails_bound I X B 0 width spread
  have u := (Nat.mul_le_mul_left 4 (card_le_card sub)).trans h
  rw [card_product, ← mul_assoc] at u
  exact Nat.le_of_mul_le_mul_right u (card_pos.mpr ne)

end USelect

open Finset USelect
open scoped Classical

theorem ulam_block_selection {V ι κ : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (p q : Equiv.Perm V) (I : Finset ι) (J : Finset κ)
    (X : ι → Finset V) (Y : κ → Finset V) (ni : I.Nonempty) (nj : J.Nonempty)
    (wx : ∀ i ∈ I, (X i).card < 2^r) (wy : ∀ j ∈ J, (Y j).card < 2^r)
    (sx : ∀ T : Finset V, (512*r)^T.card * (I.filter fun i => T ⊆ X i).card ≤ I.card)
    (sy : ∀ T : Finset V, (512*r)^T.card * (J.filter fun j => T ⊆ Y j).card ≤ J.card) :
    ∃ i ∈ I, ∃ j ∈ J, ∀ v ∈ X i, v ∉ Y j ∧ p v ∉ Y j ∧ q v ∉ Y j := by
  classical
  by_cases hr : r = 0
  · obtain ⟨i, hi⟩ := ni
    obtain ⟨j, hj⟩ := nj
    have empty : X i = ∅ := card_eq_zero.mp (by
      have w := wx i hi
      rw [hr, pow_zero] at w
      omega)
    exact ⟨i, hi, j, hj, by simp [empty]⟩
  let C := Bool × Bool × Bool × Fin r
  let e : Fin r ↪ C := ⟨fun i => (false, false, false, i),
    fun _ _ h => congrArg (fun z : C => z.2.2.2) h⟩
  let B := univ.map e
  have bc : B.card = r := by unfold B; rw [card_map, card_univ, Fintype.card_fin]
  have cc : 64 * Fintype.card C = 512*r := by
    simp only [C, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  have bits (z : C) (hz : z ∈ B) : z.1 = false ∧ z.2.1 = false ∧ z.2.2.1 = false := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact ⟨rfl, rfl, rfl⟩
  -- Complement the three bits across the three matchings separately.
  let g (f : V → C) (v : V) : C :=
    (Bool.not (f v).1, Bool.not (f (p.symm v)).2.1, Bool.not (f (q.symm v)).2.2.1,
      (f v).2.2.2)
  have inj : Function.Injective g := by
    let back (f : V → C) (v : V) : C :=
      (Bool.not (f v).1, Bool.not (f (p v)).2.1, Bool.not (f (q v)).2.2.1,
        (f v).2.2.2)
    have inv : Function.LeftInverse back g := by
      intro f
      funext v
      simp [back, g]
    exact inv.injective
  let D := univ.filter fun f : V → C => ¬ ∃ i ∈ I, X i ⊆ sites f B
  let E := univ.filter fun f : V → C => ¬ ∃ j ∈ J, Y j ⊆ sites f B
  have dx : 4*D.card ≤ Fintype.card (V → C) :=
    select_many I X ni B (by rw [bc]; exact wx) (by rw [cc]; exact sx)
  have ey : 4*E.card ≤ Fintype.card (V → C) :=
    select_many J Y nj B (by rw [bc]; exact wy) (by rw [cc]; exact sy)
  let H := univ.filter fun f : V → C => g f ∈ E
  have hc : H.card ≤ E.card := by
    rw [← card_image_of_injective H inj]
    exact card_le_card (image_subset_iff.mpr fun f hf => (mem_filter.mp hf).2)
  have witness : ∃ f : V → C, f ∉ D ∧ g f ∉ E := by
    by_contra bad
    have sub : univ ⊆ D ∪ H := by
      intro f hf
      by_cases fd : f ∈ D
      · exact mem_union_left _ fd
      exact mem_union_right _ (mem_filter.mpr ⟨hf, Classical.byContradiction fun no => bad ⟨f, fd, no⟩⟩)
    have bound := (card_le_card sub).trans (card_union_le D H)
    rw [card_univ] at bound
    have pos : 0 < Fintype.card (V → C) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => e ⟨0, Nat.pos_of_ne_zero hr⟩⟩
    omega
  obtain ⟨f, fd, ge⟩ := witness
  have left : ∃ i ∈ I, X i ⊆ sites f B := by
    by_contra no
    exact fd (mem_filter.mpr ⟨mem_univ _, no⟩)
  have right : ∃ j ∈ J, Y j ⊆ sites (g f) B := by
    by_contra no
    exact ge (mem_filter.mpr ⟨mem_univ _, no⟩)
  obtain ⟨i, hi, xi⟩ := left
  obtain ⟨j, hj, yj⟩ := right
  refine ⟨i, hi, j, hj, ?_⟩
  intro v hv
  obtain ⟨bit₁, bit₂, bit₃⟩ := bits (f v) ((site_mem f B v).mp (xi hv))
  have other (u : V) (hu : u ∈ Y j) := bits (g f u) ((site_mem (g f) B u).mp (yj hu))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (other v h).1
    simp [g, bit₁] at this
  · have := (other (p v) h).2.1
    simp [g, bit₂] at this
  · have := (other (q v) h).2.2
    simp [g, bit₃] at this
