import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedBitPair

/-!
# balanced_bit_two_choices

Topic: fair_division   Node: 02ab27e82c28

Provenance: helper lemma. OP-3985, IN-3145. Balanced Fair Division, arXiv:2612.29275, Theorems 2–3 and §7. Toward balanced_ef_one_one_arbitrary_valuations_exists. The paper covers identical preferences and prime-power populations. A one-reservation argument with two unrestricted observers via paths of exchanges and one shared predicate.

For every n at least two, m items, one arbitrary predicate and one arbitrary real-valued function on subsets, there is a complete balanced partition into n slots with the following properties. By deleting zero or one item separately from each slot one can make all predicate outcomes equal. Two distinct slots can each weakly beat every slot under the real function, with independent deletions of up to one item on each side for every comparison.
-/

open Finset BDel

namespace BitWalk

def Step {n m : ℕ} (I : Finset (Fin n)) (σ τ : Fin m → Fin n) : Prop :=
  balanced σ ∧ balanced τ ∧
    (∀ i, i ∉ I → bundle_of τ i = bundle_of σ i) ∧
    ∀ i, ∃ C, near (bundle_of σ i) C ∧ near (bundle_of τ i) C

lemma swapped {n m : ℕ} (σ : Fin m → Fin n) (a b i : Fin n) :
    bundle_of (fun x => (Equiv.swap a b).symm (σ x)) i =
      bundle_of σ (Equiv.swap a b i) :=
  bundle_of_permute_agents σ (Equiv.swap a b) i

private lemma on_other {n m : ℕ} {ρ τ : Fin m → Fin n} {a b : Fin n}
    (off : ∀ i, i ≠ a → i ≠ b → bundle_of τ i = bundle_of ρ i)
    {x : Fin m} (hx : x ∈ bundle_of ρ a) (hn : x ∉ bundle_of τ a) :
    x ∈ bundle_of τ b := by
  apply bmem.mpr
  by_contra ne
  have na : τ x ≠ a := fun h => hn (bmem.mpr h)
  have h : x ∈ bundle_of ρ (τ x) := by
    rw [← off _ na ne]
    exact bmem.mpr rfl
  exact na ((bmem.mp h).symm.trans (bmem.mp hx))

private lemma short_near {m : ℕ} {A C : Finset (Fin m)} (h : C ⊆ A)
    (hs : A.card ≤ C.card + 1) : near A C := by
  have := card_sdiff_add_card_eq_card h
  exact ⟨h, by omega⟩

private lemma erased_common {m : ℕ} {A B : Finset (Fin m)} {x : Fin m}
    (hx : x ∈ A) (hs : A.erase x ⊆ B) (eq : B.card = A.card) :
    ∃ C, near A C ∧ near B C := by
  have h := card_erase_of_mem hx
  exact ⟨A.erase x, short_near (erase_subset _ _) (by omega), short_near hs (by omega)⟩

private lemma comparable_common {m : ℕ} {A B : Finset (Fin m)}
    (sub : A ⊆ B ∨ B ⊆ A) (ab : A.card ≤ B.card + 1) (ba : B.card ≤ A.card + 1) :
    ∃ C, near A C ∧ near B C := by
  rcases sub with h | h
  · exact ⟨A, self_near A, short_near h ba⟩
  · exact ⟨B, short_near h ab, self_near B⟩

set_option maxHeartbeats 1200000 in
lemma walk_pair {n m : ℕ} {I : Finset (Fin n)} {σ τ : Fin m → Fin n}
    (bal : balanced σ) (bt : balanced τ) {a b : Fin n} (ha : a ∈ I) (hb : b ∈ I)
    (ab : a ≠ b) (base : ∀ i, i ≠ a → i ≠ b → bundle_of τ i = bundle_of σ i)
    (left : (bundle_of σ a).card ≤ (bundle_of τ a).card + 1 ∧
      (bundle_of τ a).card ≤ (bundle_of σ a).card + 1)
    (right : (bundle_of σ b).card ≤ (bundle_of τ b).card + 1 ∧
      (bundle_of τ b).card ≤ (bundle_of σ b).card + 1) :
    Relation.ReflTransGen (Step I) σ τ := by
  classical
  let W : Finset (Fin m → Fin n) := univ.filter fun ρ =>
    Relation.ReflTransGen (Step I) σ ρ ∧
    (∀ i, i ≠ a → i ≠ b → bundle_of τ i = bundle_of ρ i) ∧
    ∀ i, (bundle_of ρ i).card = (bundle_of σ i).card
  have hw : σ ∈ W := mem_filter.mpr ⟨mem_univ _, .refl, base, fun _ => rfl⟩
  obtain ⟨ρ, hr, best⟩ := exists_min_image W
    (fun ρ => (bundle_of ρ a \ bundle_of τ a).card) ⟨σ, hw⟩
  obtain ⟨path, off, sz⟩ := (mem_filter.mp hr).2
  have br : balanced ρ := by
    intro i j
    rw [sz, sz]
    exact bal _ _
  have cmp : bundle_of ρ a ⊆ bundle_of τ a ∨ bundle_of τ a ⊆ bundle_of ρ a := by
    by_contra h
    obtain ⟨x, xr, xt⟩ := not_subset.mp (not_or.mp h).1
    obtain ⟨y, yt, yr⟩ := not_subset.mp (not_or.mp h).2
    have yb : y ∈ bundle_of ρ b :=
      on_other (a := a) (b := b) (fun i ia ib => (off i ia ib).symm) yt yr
    let X := insert y ((bundle_of ρ a).erase x)
    have sub : X ⊆ bundle_of ρ a ∪ bundle_of ρ b :=
      insert_subset (mem_union_right _ yb) ((erase_subset _ _).trans subset_union_left)
    have eq : X.card = (bundle_of ρ a).card := by
      have ny : y ∉ (bundle_of ρ a).erase x := fun hh => yr (mem_erase.mp hh).2
      have xp : 0 < (bundle_of ρ a).card := card_pos.mpr ⟨x, xr⟩
      unfold X
      rw [card_insert_of_notMem ny, card_erase_of_mem xr]
      omega
    obtain ⟨η, at_a, stay, size⟩ := rearrange ρ ab X sub eq
    have be : balanced η := by
      intro i j
      rw [size, size]
      exact br _ _
    have st : Step I ρ η := by
      refine ⟨br, be, ?_, ?_⟩
      · intro i hi
        exact stay i (fun h => hi (h.symm ▸ ha)) (fun h => hi (h.symm ▸ hb))
      intro i
      by_cases ia : i = a
      · subst i
        rw [at_a]
        exact erased_common xr (subset_insert _ _) eq
      by_cases ib : i = b
      · subst i
        refine erased_common yb ?_ (size b)
        intro z hz
        obtain ⟨zy, zb⟩ := mem_erase.mp hz
        by_contra nb
        have h := on_other (a := b) (b := a) (fun i ib ia => stay i ia ib) zb nb
        rw [at_a] at h
        have za := (mem_erase.mp ((mem_insert.mp h).resolve_left zy)).2
        exact ab ((bmem.mp za).symm.trans (bmem.mp zb))
      rw [stay i ia ib]
      exact ⟨_, self_near _, self_near _⟩
    have he : η ∈ W := mem_filter.mpr ⟨mem_univ _, path.tail st,
      fun i ia ib => (off i ia ib).trans (stay i ia ib).symm,
      fun i => (size i).trans (sz i)⟩
    have worse := best η he
    change (bundle_of ρ a \ bundle_of τ a).card ≤ (bundle_of η a \ bundle_of τ a).card at worse
    rw [at_a] at worse
    apply (not_lt_of_ge worse)
    apply card_lt_card
    constructor
    · intro z hz
      obtain ⟨hz, zt⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hz with h | h
      · exact False.elim (zt (h.symm ▸ yt))
      exact mem_sdiff.mpr ⟨(mem_erase.mp h).2, zt⟩
    · intro bad
      have xx := (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨xr, xt⟩))).1
      rcases mem_insert.mp xx with h | h
      · exact xt (h.symm ▸ yt)
      exact (notMem_erase _ _) h
  have cmpb : bundle_of ρ b ⊆ bundle_of τ b ∨ bundle_of τ b ⊆ bundle_of ρ b := by
    rcases cmp with h | h
    · right
      intro x hx
      by_contra hn
      have xa : x ∈ bundle_of ρ a :=
        on_other (a := b) (b := a) (fun i ib ia => (off i ia ib).symm) hx hn
      exact ab ((bmem.mp (h xa)).symm.trans (bmem.mp hx))
    · left
      intro x hx
      by_contra hn
      have xa : x ∈ bundle_of τ a :=
        on_other (a := b) (b := a) (fun i ib ia => off i ia ib) hx hn
      exact ab ((bmem.mp (h xa)).symm.trans (bmem.mp hx))
  refine path.tail ⟨br, bt, ?_, ?_⟩
  · intro i hi
    exact off i (fun h => hi (h.symm ▸ ha)) (fun h => hi (h.symm ▸ hb))
  intro i
  by_cases ia : i = a
  · subst i
    exact comparable_common cmp (by rw [sz]; exact left.1) (by rw [sz]; exact left.2)
  by_cases ib : i = b
  · subst i
    exact comparable_common cmpb (by rw [sz]; exact right.1) (by rw [sz]; exact right.2)
  rw [off i ia ib]
  exact ⟨_, self_near _, self_near _⟩

theorem walk_to {n m : ℕ} {I : Finset (Fin n)} {σ : Fin m → Fin n}
    (bal : balanced σ) {a b : Fin n} (ha : a ∈ I) (hb : b ∈ I) (ne : a ≠ b)
    (X : Finset (Fin m)) (sub : X ⊆ bundle_of σ a ∪ bundle_of σ b)
    (sz : X.card = (bundle_of σ a).card) :
    ∃ τ, Relation.ReflTransGen (Step I) σ τ ∧ bundle_of τ a = X ∧
      bundle_of τ b = (bundle_of σ a ∪ bundle_of σ b) \ X := by
  obtain ⟨τ, ta, off, size⟩ := rearrange σ ne X sub sz
  have bt : balanced τ := by
    intro i j
    rw [size, size]
    exact bal _ _
  refine ⟨τ, walk_pair bal bt ha hb ne off (by rw [size]; omega)
    (by rw [size]; omega), ta, ?_⟩
  ext x
  rw [mem_sdiff, ← ta]
  constructor
  · intro xb
    have xa : x ∉ bundle_of τ a := fun z => ne ((bmem.mp z).symm.trans (bmem.mp xb))
    refine ⟨?_, xa⟩
    by_cases xold : x ∈ bundle_of σ b
    · exact mem_union_right _ xold
    exact mem_union_left _ (on_other (a := b) (b := a)
      (fun i ib ia => (off i ia ib).symm) xb xold)
  · rintro ⟨h, na⟩
    rcases mem_union.mp h with xa | xb
    · exact on_other off xa na
    by_contra nb
    exact na (on_other (a := b) (b := a) (fun i ib ia => off i ia ib) xb nb)

theorem swap_path {n m : ℕ} {I : Finset (Fin n)} {σ : Fin m → Fin n}
    (bal : balanced σ) {a b : Fin n} (ha : a ∈ I) (hb : b ∈ I) :
    Relation.ReflTransGen (Step I) σ (fun x => (Equiv.swap a b).symm (σ x)) := by
  classical
  by_cases ab : a = b
  · subst b
    simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (Step I) σ σ)
  let τ : Fin m → Fin n := fun x => (Equiv.swap a b).symm (σ x)
  have te (i) : bundle_of τ i = bundle_of σ (Equiv.swap a b i) := swapped σ a b i
  have ta : bundle_of τ a = bundle_of σ b := by rw [te, Equiv.swap_apply_left]
  have tb : bundle_of τ b = bundle_of σ a := by rw [te, Equiv.swap_apply_right]
  have bt : balanced τ := by
    intro i j
    rw [te, te]
    exact bal _ _
  change Relation.ReflTransGen (Step I) σ τ
  refine walk_pair bal bt ha hb ab ?_ ?_ ?_
  · intro i ia ib
    rw [te, Equiv.swap_apply_of_ne_of_ne ia ib]
  · rw [ta]
    exact ⟨bal a b, bal b a⟩
  · rw [tb]
    exact ⟨bal b a, bal a b⟩

end BitWalk
set_option maxHeartbeats 1300000
open Finset BDel Relation
namespace BitWalk
variable {m n : ℕ}
abbrev Cell (m : ℕ) := Finset (Fin m)
abbrev Menu (n m : ℕ) := Fin m → Fin n
abbrev Walk (I : Finset (Fin n)) (σ τ : Menu n m) := ReflTransGen (Step I) σ τ

variable {I J : Finset (Fin n)} {σ τ π : Menu n m} {a b i j : Fin n}
lemma walk_bal (u : Walk I σ τ) (bal : balanced σ) : balanced τ := by
  rcases u.cases_tail with rfl|⟨_,_,h⟩
  · exact bal
  exact h.2.1
lemma back (u : Walk I σ τ) : Walk I τ σ := by
  induction u with
  | refl => exact .refl
  | tail _ s ih =>
    refine ReflTransGen.head ⟨s.2.1,s.1,fun i h => (s.2.2.1 i h).symm,fun i => ?_⟩ ih
    obtain ⟨C,h,g⟩ := s.2.2.2 i
    exact ⟨C,g,h⟩
lemma extend (u : Walk J σ τ) (sub : J ⊆ I) : Walk I σ τ := by
  induction u with
  | refl => exact .refl
  | tail _ s ih =>
    exact ih.tail ⟨s.1,s.2.1,fun i h => s.2.2.1 i (fun k => h (sub k)),s.2.2.2⟩
lemma still (u : Walk J σ τ) (h : i ∉ J) : bundle_of τ i = bundle_of σ i := by
  induction u with
  | refl => exact rfl
  | tail _ s ih => exact (s.2.2.1 _ h).trans ih
lemma third (big : 3 ≤ I.card) (i j : Fin n) : ∃ k ∈ I, k ≠ i ∧ k ≠ j := by
  have small : ({i,j} : Finset (Fin n)).card < I.card := by
    have h := card_insert_le i ({j} : Finset (Fin n))
    rw [card_singleton] at h
    omega
  obtain ⟨k,hk,h⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨k,hk,by simpa using h⟩

variable (p : Cell m → Prop) (v : Cell m → ℝ)
def Seen (X : Cell m) (c : Prop) := ∃ C, near X C ∧ (p C ↔ c)
def Pure (X : Cell m) (c : Prop) := ∀ C, near X C → (p C ↔ c)
def Mixed (X : Cell m) := ∀ c : Prop, Seen p X c
def Common (I : Finset (Fin n)) (σ : Menu n m) (c : Prop) :=
  ∀ i ∈ I, Seen p (bundle_of σ i) c
def Dual (I : Finset (Fin n)) (σ : Menu n m) (i : Fin n) :=
  i ∈ I ∧ Mixed p (bundle_of σ i) ∧ ∃ j ∈ I, j ≠ i ∧ Mixed p (bundle_of σ j)
def Wins (I : Finset (Fin n)) (σ : Menu n m) (a : Fin n) :=
  ∀ j ∈ I, ∃ X Y, near (bundle_of σ a) X ∧ near (bundle_of σ j) Y ∧ v Y ≤ v X
def Good (I : Finset (Fin n)) (σ : Menu n m) :=
  (∃ c, Common p I σ c) ∧ ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ Wins v I σ a ∧ Wins v I σ b

lemma floorExists (X : Cell m) : ∃ C, near X C ∧ ∀ Y, near X Y → v C ≤ v Y := by
  classical
  obtain ⟨C,h,mn⟩ := exists_min_image (X.powerset.filter (near X)) v
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),self_near X⟩⟩
  exact ⟨C,(mem_filter.mp h).2,fun Y hy => mn _ (mem_filter.mpr ⟨mem_powerset.mpr hy.1,hy⟩)⟩
noncomputable def floorV (X : Cell m) := v (Classical.choose (floorExists v X))
lemma floorWitness (X : Cell m) : ∃ C, near X C ∧ v C = floorV v X :=
  ⟨_,(Classical.choose_spec (floorExists v X)).1,rfl⟩
lemma floorLe {X C : Cell m} (h : near X C) : floorV v X ≤ v C :=
  (Classical.choose_spec (floorExists v X)).2 C h
lemma wins_of_max (a : Fin n) (all : ∀ j ∈ I, floorV v (bundle_of σ j) ≤ floorV v (bundle_of σ a)) :
    Wins v I σ a := by
  intro j hj
  obtain ⟨Y,hy,ey⟩ := floorWitness v (bundle_of σ j)
  exact ⟨_,Y,self_near _,hy,ey.le.trans ((all j hj).trans (floorLe v (self_near _)))⟩
lemma unique_win (bad : ¬Good p v I σ) {c} (ok : Common p I σ c)
    (hi : i ∈ I) (hj : j ∈ I) (wi : Wins v I σ i) (wj : Wins v I σ j) : i = j :=
  Classical.byContradiction fun h => bad ⟨⟨_,ok⟩,i,hi,j,hj,h,wi,wj⟩
lemma strict_win (bad : ¬Good p v I σ) {c} (ok : Common p I σ c)
    (hi : i ∈ I) (wi : Wins v I σ i) (hj : j ∈ I) (ne : j ≠ i) :
    floorV v (bundle_of σ j) < floorV v (bundle_of σ i) := by
  obtain ⟨a,ha,mx⟩ := exists_max_image I (fun i => floorV v (bundle_of σ i)) ⟨i,hi⟩
  have e := unique_win p v bad ok ha hi (wins_of_max v a mx) wi
  subst a
  by_contra! fail
  exact ne (unique_win p v bad ok hj hi (wins_of_max v j fun b hb => (mx b hb).trans fail) wi)
lemma persist (hi : i ∈ I) (h : Step J σ τ) (bad : ¬Good p v I σ) {c}
    (ok : Common p I σ c) (wi : Wins v I σ i) : Wins v I τ i := by
  obtain ⟨a,ha,mx⟩ := exists_max_image I (fun i => floorV v (bundle_of τ i)) ⟨i,hi⟩
  by_cases e : a = i
  · exact e ▸ wins_of_max v a mx
  rcases le_total (floorV v (bundle_of τ a)) (floorV v (bundle_of σ i)) with le|le
  · intro j hj
    obtain ⟨C,hc,gt⟩ := h.2.2.2 i
    obtain ⟨Y,hy,ey⟩ := floorWitness v (bundle_of τ j)
    exact ⟨C,Y,gt,hy,ey.le.trans ((mx j hj).trans (le.trans (floorLe v hc)))⟩
  exfalso
  refine e (unique_win p v bad ok ha hi ?_ wi)
  intro j hj
  obtain ⟨C,hc,gt⟩ := h.2.2.2 a
  obtain ⟨Y,hy,ey⟩ := floorWitness v (bundle_of σ j)
  have t : floorV v (bundle_of σ j) ≤ floorV v (bundle_of σ i) := by
    by_cases ji : j = i
    · rw [ji]
    exact (strict_win p v bad ok hi wi hj ji).le
  exact ⟨C,Y,hc,hy,ey.le.trans (t.trans (le.trans (floorLe v gt)))⟩
lemma flip_wins (hi : i ∈ I) (hj : j ∈ I) (wi : Wins v I σ i) :
    Wins v I (fun x => (Equiv.swap i j).symm (σ x)) j := by
  intro k hk
  rw [swapped,swapped,Equiv.swap_apply_right]
  apply wi
  by_cases ki : k = i
  · simpa [ki] using hj
  by_cases kj : k = j
  · simpa [kj] using hi
  simpa [Equiv.swap_apply_of_ne_of_ne ki kj] using hk
lemma not_mixed {X : Cell m} {c : Prop} (h : ¬Mixed p X) (yes : Seen p X c) : Pure p X c := by
  intro C hc
  by_contra miss
  apply h
  intro b
  by_cases e : c ↔ b
  · obtain ⟨D,hd,eq⟩ := yes
    exact ⟨D,hd,eq.trans e⟩
  exact ⟨C,hc,by tauto⟩
lemma pure_seen {X : Cell m} {c : Prop} (h : Pure p X c) : Seen p X c :=
  ⟨X,self_near _,h _ (self_near _)⟩
lemma pure_agree {X : Cell m} {c b : Prop} (h : Pure p X c) (k : Seen p X b) : c = b := by
  obtain ⟨C,hc,t⟩ := k
  exact propext ((h C hc).symm.trans t)
lemma adjacent {c : Prop} (h : Step J σ τ) (i : Fin n) (yes : Pure p (bundle_of σ i) c) :
    Seen p (bundle_of τ i) c := by
  obtain ⟨C,u,w⟩ := h.2.2.2 i
  exact ⟨C,w,yes C u⟩

lemma pale {X : Cell m} {c : Prop} (h : ¬Seen p X c) : Pure p X (¬c) := by
  intro C hc
  have ne : ¬ (p C ↔ c) := fun e => h ⟨C,hc,e⟩
  tauto
lemma only {X : Cell m} {c : Prop} (h : Pure p X c) : ¬Seen p X (¬c) := by
  intro h'
  have e := pure_agree p h h'
  have : c ↔ ¬c := Iff.of_eq e
  tauto

lemma pair_good (bal : balanced σ) (eq : I.card = 2) :
    ∃ τ, Walk I σ τ ∧ Good p v I τ := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp eq
  have ha : a ∈ ({a,b} : Finset (Fin n)) := by simp
  have hb : b ∈ ({a,b} : Finset (Fin n)) := by simp
  have dis : Disjoint (bundle_of σ a) (bundle_of σ b) := by
    exact disjoint_left.mpr fun x h g => ne ((bmem.mp h).symm.trans (bmem.mp g))
  obtain ⟨X,hx,sz,⟨C,D,c,d,e⟩,w,z⟩ := balanced_bit_pair _ _ dis (bal a b) (bal b a) p v
  obtain ⟨τ,path,A,B⟩ := walk_to bal ha hb ne X hx sz
  refine ⟨τ,path,⟨p C,?_⟩,a,ha,b,hb,ne,?_,?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [A]
      exact ⟨C,c,Iff.rfl⟩
    rw [B]
    exact ⟨D,d,e.symm⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨_,_,self_near _,self_near _,le_rfl⟩
    rw [A,B]
    exact w
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · rw [B,A]
    obtain ⟨L,R,l,r,lr⟩ := z
    exact ⟨R,L,r,l,lr⟩
  exact ⟨_,_,self_near _,self_near _,le_rfl⟩

lemma lift_win (j : Fin n) (hj : j ∈ I.erase i)
    (le : floorV v (bundle_of σ i) ≤ floorV v (bundle_of σ j))
    (w : Wins v (I.erase i) σ a) : Wins v I σ a := by
  intro x hx
  by_cases e : x = i
  · subst x
    obtain ⟨C,D,g,h,t⟩ := w j hj
    obtain ⟨Y,hy,ey⟩ := floorWitness v (bundle_of σ i)
    exact ⟨C,Y,g,hy,ey.le.trans (le.trans ((floorLe v h).trans t))⟩
  exact w x (mem_erase.mpr ⟨e,hx⟩)

lemma dual_good (bal : balanced σ)
    (bad : ∀ τ, Walk I σ τ → ¬ Good p v I τ)
    (ih : ∀ π : Menu n m, balanced π → ∀ i ∈ I, ∃ τ, Walk (I.erase i) π τ ∧ Good p v (I.erase i) τ)
    (dual : ∃ π, Walk I σ π ∧ ∃ i, Dual p I π i) : False := by
  classical
  let S := (univ : Finset (Menu n m × Fin n)).filter fun z => Walk I σ z.1 ∧ Dual p I z.1 z.2
  have hS : S.Nonempty := by
    obtain ⟨π,w,i,h⟩ := dual
    exact ⟨(π,i),mem_filter.mpr ⟨mem_univ _,w,h⟩⟩
  obtain ⟨⟨π,i⟩,hw,mn⟩ := exists_min_image S (fun z => floorV v (bundle_of z.1 z.2)) hS
  have hw' : Walk I σ π ∧ Dual p I π i := (mem_filter.mp hw).2
  obtain ⟨w,hi,mi,j,hj,ji,mj⟩ := hw'
  let J := I.erase i
  have sub : J ⊆ I := erase_subset _ _
  have no : i ∉ J := notMem_erase _ _
  have neg (ρ : Menu n m) (u : Walk J π ρ) : ¬ Good p v I ρ := bad ρ (w.trans (extend u sub))
  have fixed (ρ : Menu n m) (u : Walk J π ρ) : Mixed p (bundle_of ρ i) := by
    rw [still u no]
    exact mi
  have low (ρ : Menu n m) (u : Walk J π ρ) (k) (hk : k ∈ J) (mk : Mixed p (bundle_of ρ k)) :
      floorV v (bundle_of ρ i) ≤ floorV v (bundle_of ρ k) := by
    have d : Dual p I ρ k := ⟨sub hk,mk,i,hi,(mem_erase.mp hk).1.symm,fixed ρ u⟩
    rw [still u no]
    exact mn (ρ,k) (mem_filter.mpr ⟨mem_univ _,w.trans (extend u sub),d⟩)
  obtain ⟨τ,path,⟨c,ok⟩,a,ha,b,hb,ab,wa,wb⟩ := ih π (walk_bal w bal) i hi
  have full : Common p I τ c := by
    intro k hk
    by_cases e : k = i
    · subst k
      exact fixed τ path c
    exact ok k (mem_erase.mpr ⟨e,hk⟩)
  have wi : Wins v I τ i := by
    apply wins_of_max
    intro k hk
    by_contra! lt
    have ki : k ≠ i := by rintro rfl; exact lt_irrefl _ lt
    have hk' : k ∈ I.erase i := mem_erase.mpr ⟨ki,hk⟩
    exact neg τ path ⟨⟨c,full⟩,a,sub ha,b,sub hb,ab,lift_win v k hk' lt.le wa,lift_win v k hk' lt.le wb⟩
  have low_pure (ρ : Menu n m) (u : Walk J π ρ) (co : Common p I ρ c)
      (win : Wins v I ρ i) (k) (hk : k ∈ J) : Pure p (bundle_of ρ k) c := by
    apply not_mixed p _ (co k (sub hk))
    intro mk
    exact (strict_win p v (neg ρ u) co hi win (sub hk) (mem_erase.mp hk).1).not_ge (low ρ u k hk mk)
  have carry (ρ : Menu n m) (u : Walk J τ ρ) : Common p I ρ c ∧ Wins v I ρ i := by
    induction u with
    | refl => exact ⟨full,wi⟩
    | tail u st ih =>
      obtain ⟨co,win⟩ := ih
      have r := path.trans u
      refine ⟨?_,persist p v hi st (neg _ r) co win⟩
      intro k hk
      by_cases e : k = i
      · subst k
        exact fixed _ (r.tail st) c
      exact adjacent p st k (low_pure _ r co win k (mem_erase.mpr ⟨e,hk⟩))
  obtain ⟨co,win⟩ := carry π (back path)
  exact only p (low_pure π .refl co win j (mem_erase.mpr ⟨ji,hj⟩)) (mj _)


lemma uniform (bal : balanced σ) (ne : I.Nonempty)
    (none : ∀ ρ, Walk I σ ρ → ∀ i ∈ I, ¬ Mixed p (bundle_of ρ i)) :
    ∃ c, ∀ i ∈ I, Pure p (bundle_of σ i) c := by
  obtain ⟨a,ha⟩ := ne
  let c := p (bundle_of σ a)
  have keep (ρ : Menu n m) (u : Walk I σ ρ) : Pure p (bundle_of ρ a) c := by
    induction u with
    | refl => exact not_mixed p (none σ .refl a ha) ⟨_,self_near _,Iff.rfl⟩
    | tail h st ih => exact not_mixed p (none _ (h.tail st) a ha) (adjacent p st a ih)
  refine ⟨c,fun i hi => ?_⟩
  have h := keep _ (swap_path bal ha hi)
  rwa [swapped,Equiv.swap_apply_left] at h

def Almost (I : Finset (Fin n)) (σ : Menu n m) (c : Prop) :=
  ∃ i ∈ I, ∀ j ∈ I, j ≠ i → Pure p (bundle_of σ j) c

lemma majority (bal : balanced σ) (big : 3 ≤ I.card)
    (one : ¬ ∃ π, Walk I σ π ∧ ∃ i, Dual p I π i) :
    ∃ c, ∀ π, Walk I σ π → Almost p I π c := by
  classical
  have mixed_rest (π) (u : Walk I σ π) (i) (hi : i ∈ I) (mi : Mixed p (bundle_of π i)) :
      ∃ c, ∀ j ∈ I, j ≠ i → Pure p (bundle_of π j) c := by
    have ne : (I.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    have no (ρ : Menu n m) (h : Walk (I.erase i) π ρ) (j) (hj : j ∈ I.erase i)
        (mj : Mixed p (bundle_of ρ j)) : False := by
      obtain ⟨ji,hj⟩ := mem_erase.mp hj
      refine one ⟨ρ,u.trans (extend h (erase_subset _ _)),i,hi,?_,j,hj,ji,mj⟩
      rw [still h (notMem_erase _ _)]
      exact mi
    obtain ⟨c,ok⟩ := uniform p (walk_bal u bal) ne no
    exact ⟨c,fun j hj ji => ok j (mem_erase.mpr ⟨ji,hj⟩)⟩
  have seed : ∃ π, Walk I σ π ∧ ∃ c, Almost p I π c := by
    by_cases found : ∃ π, Walk I σ π ∧ ∃ i ∈ I, Mixed p (bundle_of π i)
    · obtain ⟨π,u,i,hi,mi⟩ := found
      obtain ⟨c,hc⟩ := mixed_rest π u i hi mi
      exact ⟨π,u,c,i,hi,hc⟩
    have ne : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨c,hc⟩ := uniform p bal ne (fun π u i hi mi => found ⟨π,u,i,hi,mi⟩)
    obtain ⟨i,hi⟩ := ne
    exact ⟨σ,.refl,c,i,hi,fun j hj _ => hc j hj⟩
  obtain ⟨π,u,c,ok⟩ := seed
  have step {ρ η : Menu n m} (h : Walk I π ρ) (st : Step I ρ η)
      (old : Almost p I ρ c) : Almost p I η c := by
    obtain ⟨i,hi,rest⟩ := old
    by_cases mixed : ∃ j ∈ I, Mixed p (bundle_of η j)
    · obtain ⟨j,hj,mj⟩ := mixed
      obtain ⟨b,all⟩ := mixed_rest η (u.trans (h.tail st)) j hj mj
      obtain ⟨k,hk,ki,kj⟩ := third big i j
      have eq := pure_agree p (all k hk kj) (adjacent p st k (rest k hk ki))
      exact ⟨j,hj,eq ▸ all⟩
    exact ⟨i,hi,fun j hj ji => not_mixed p (fun mj => mixed ⟨j,hj,mj⟩) (adjacent p st j (rest j hj ji))⟩
  have carry (ρ) (h : Walk I π ρ) : Almost p I ρ c := by
    induction h with
    | refl => exact ok
    | tail u st ih => exact step u st ih
  exact ⟨c,fun ρ h => carry ρ ((back u).trans h)⟩

lemma others {c} (a : Almost p I σ c) (hi : i ∈ I)
    (hit : Seen p (bundle_of σ i) (¬c)) (hj : j ∈ I) (ji : j ≠ i) : Pure p (bundle_of σ j) c := by
  obtain ⟨k,hk,rest⟩ := a
  have ik : i = k := by
    by_contra ne
    exact only p (rest i hi ne) hit
  exact rest j hj (by rwa [← ik])


def Mark (I : Finset (Fin n)) (σ : Menu n m) (c : Prop) (i : Fin n) :=
  i ∈ I ∧ (¬ Seen p (bundle_of σ i) c ∨ (Common p I σ c ∧ Wins v I σ i))

lemma mark_exists (ne : I.Nonempty) (σ : Menu n m) (c : Prop) : ∃ i, Mark p v I σ c i := by
  by_cases common : Common p I σ c
  · obtain ⟨i,hi,mx⟩ := exists_max_image I (fun i => floorV v (bundle_of σ i)) ne
    exact ⟨i,hi,.inr ⟨common,wins_of_max v i mx⟩⟩
  unfold Common at common
  push Not at common
  obtain ⟨i,hi,h⟩ := common
  exact ⟨i,hi,.inl h⟩

lemma hit_mark {c} (bal : balanced σ) (big : 3 ≤ I.card)
    (bad : ∀ τ, Walk I σ τ → ¬ Good p v I τ)
    (maj : ∀ τ, Walk I σ τ → Almost p I τ c)
    (u : Walk I σ π) (hi : i ∈ I)
    (hit : Seen p (bundle_of π i) (¬c)) (mk : Mark p v I π c j) : j = i := by
  by_contra ji
  obtain ⟨hj,hj'⟩ := mk
  obtain ⟨ok,win⟩ := hj'.resolve_left (fun h => h (pure_seen p (others p (maj _ u) hi hit hj ji)))
  obtain ⟨k,hk,ki,kj⟩ := third big i j
  let J := I.erase i
  have all (ρ : Menu n m) (w : Walk J π ρ) : Common p I ρ c := by
    have e := still w (show i ∉ J from notMem_erase _ _)
    intro b hb
    by_cases bi : b = i
    · rw [bi,e]
      exact ok i hi
    have newHit : Seen p (bundle_of ρ i) (¬c) := by rwa [e]
    exact pure_seen p (others p (maj _ (u.trans (extend w (erase_subset _ _)))) hi newHit hb bi)
  have carry (ρ : Menu n m) (w : Walk J π ρ) : Wins v I ρ j := by
    induction w with
    | refl => exact win
    | tail w st ih =>
      exact persist p v hj st (bad _ (u.trans (extend w (erase_subset _ _)))) (all _ w) ih
  have w := swap_path (I := J) (σ := π) (by
    exact walk_bal u bal) (mem_erase.mpr ⟨ji,hj⟩) (mem_erase.mpr ⟨ki,hk⟩)
  exact kj (unique_win p v (bad _ (u.trans (extend w (erase_subset _ _)))) (all _ w) hk hj
    (flip_wins v hj hk win) (carry _ w))

lemma mark_flip {c} (mk : Mark p v I σ c i) (hj : j ∈ I) :
    Mark p v I (fun x => (Equiv.swap i j).symm (σ x)) c j := by
  obtain ⟨hi,h⟩ := mk
  refine ⟨hj,?_⟩
  rcases h with h | ⟨co,win⟩
  · left
    rwa [swapped,Equiv.swap_apply_right]
  right
  refine ⟨?_,flip_wins v hi hj win⟩
  intro k hk
  rw [swapped]
  apply co
  by_cases ki : k = i
  · simpa [ki] using hj
  by_cases kj : k = j
  · simpa [kj] using hi
  simpa [Equiv.swap_apply_of_ne_of_ne ki kj] using hk

lemma single_good (bal : balanced σ) (big : 3 ≤ I.card)
    (bad : ∀ τ, Walk I σ τ → ¬ Good p v I τ)
    (one : ¬ ∃ π, Walk I σ π ∧ ∃ i, Dual p I π i) : False := by
  obtain ⟨c,maj⟩ := majority p bal big one
  have ne : I.Nonempty := card_pos.mp (by omega)
  have equal {ρ : Menu n m} {a b : Fin n} (u : Walk I σ ρ)
      (ma : Mark p v I ρ c a) (mb : Mark p v I ρ c b) : a = b := by
    rcases ma.2 with h|⟨co,wa⟩
    · exact (hit_mark p v bal big bad maj u ma.1 (pure_seen p (pale p h)) mb).symm
    exact unique_win p v (bad _ u) co ma.1 mb.1 wa (mb.2.resolve_left (not_not.mpr (co b mb.1))).2
  have step {ρ η : Menu n m} {a b : Fin n} (u : Walk I σ ρ) (st : Step I ρ η)
      (ma : Mark p v I ρ c a) (mb : Mark p v I η c b) : a = b := by
    rcases ma.2 with h|⟨co,wa⟩
    · exact (hit_mark p v bal big bad maj (u.tail st) ma.1 (adjacent p st a (pale p h)) mb).symm
    rcases mb.2 with h|⟨co',wb⟩
    · obtain ⟨C,hC,g⟩ := st.2.2.2 b
      exact hit_mark p v bal big bad maj u mb.1 ⟨C,hC,pale p h C g⟩ ma
    exact unique_win p v (bad _ (u.tail st)) co' ma.1 mb.1 (persist p v ma.1 st (bad _ u) co wa) wb
  obtain ⟨i,mi⟩ := mark_exists p v ne σ c
  have carry (ρ) (u : Walk I σ ρ) : Mark p v I ρ c i := by
    induction u with
    | refl => exact mi
    | tail u st ih =>
      obtain ⟨k,mk⟩ := mark_exists p v ne _ c
      exact (step u st ih mk).symm ▸ mk
  obtain ⟨j,hj,ji,_⟩ := third big i i
  have path := swap_path bal mi.1 hj
  exact ji (equal path (mark_flip p v mi hj) (carry _ path))


theorem walk_good (bal : balanced σ) (size : 2 ≤ I.card) :
    ∃ τ, Walk I σ τ ∧ Good p v I τ := by
  classical
  induction I using Finset.strongInductionOn generalizing σ with
  | _ I ih =>
    by_cases eq : I.card = 2
    · exact pair_good p v bal eq
    have big : 3 ≤ I.card := by omega
    by_contra h
    have bad (τ) (w : Walk I σ τ) (g : Good p v I τ) : False := h ⟨τ,w,g⟩
    apply single_good p v bal big bad
    apply dual_good p v bal bad
    intro π b i hi
    exact ih (I.erase i) (erase_ssubset hi) b (by rw [card_erase_of_mem hi]; omega)

end BitWalk

open BitWalk

theorem balanced_bit_two_choices {n m : ℕ} (hn : 2 ≤ n)
    (p : Finset (Fin m) → Prop) (v : Finset (Fin m) → ℝ) :
    ∃ σ : Fin m → Fin n, balanced σ ∧
      (∃ c : Prop, ∀ i, ∃ C, near (bundle_of σ i) C ∧ (p C ↔ c)) ∧
      ∃ a b : Fin n, a ≠ b ∧
        (∀ j, ∃ X Y, near (bundle_of σ a) X ∧ near (bundle_of σ j) Y ∧ v Y ≤ v X) ∧
        (∀ j, ∃ X Y, near (bundle_of σ b) X ∧ near (bundle_of σ j) Y ∧ v Y ≤ v X) := by
  obtain ⟨σ,hs⟩ := start (show 0 < n by omega) m
  obtain ⟨τ,path,⟨c,co⟩,a,_,b,_,ab,wa,wb⟩ :=
    walk_good p v (I := univ) hs (by simpa using hn)
  exact ⟨τ,walk_bal path hs,⟨c,fun i => co i (mem_univ _)⟩,a,b,ab,
    fun i => wa i (mem_univ _),fun i => wb i (mem_univ _)⟩
