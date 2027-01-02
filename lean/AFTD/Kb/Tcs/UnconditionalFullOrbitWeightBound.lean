import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem

/-!
# unconditional_full_orbit_weight_bound

Topic: combinatorics   Node: 741d8784c634

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Weighted orbit count for the ambient homology problem. Uses the stabilizer condition in Definition 1.3.

For a full-support element x in an unconditional lattice there are 2^d full-support elements A, each obtained from x by an order automorphism commuting with all coordinate involutions. At y, each a in A below y scores one point per coordinate subset I such that no i in I moves a to another element below y. The total score is at most 2^d.
-/

open Finset
open scoped Classical

namespace CmOrbit

variable {d : ℕ} {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L]
    {s : Fin d → L ≃o L}

def turn (s : Fin d → L ≃o L) : List (Fin d) → L ≃o L
  | [] => OrderIso.refl L
  | i :: l => (turn s l).trans (s i)

omit [Fintype L] [BoundedOrder L] in
lemma turn_eq (l : List (Fin d)) (a : L) :
    turn s l a = l.foldr (fun i y => s i y) a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change s i (turn s l a) = _
    rw [ih]
    rfl

lemma commute (h : is_unconditional_lattice s) (i : Fin d) (l : List (Fin d)) (a : L) :
    turn s l (s i a) = s i (turn s l a) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change s j (turn s l (s i a)) = s i (s j (turn s l a))
    rw [ih,h.2.1 j i]

lemma square (h : is_unconditional_lattice s) (l : List (Fin d)) :
    Function.Involutive (turn s l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro a
    change s i (turn s l (s i (turn s l a))) = a
    rw [commute h,ih,h.1 i]

lemma fixed (h : is_unconditional_lattice s) {l : List (Fin d)} (nd : l.Nodup)
    {a : L} (eq : turn s l a = a) {i : Fin d} (il : i ∈ l) : s i a = a :=
  (h.2.2.1 l nd a).mp ((turn_eq l a).symm.trans eq) i il

/-- Construct the orbit under a chosen set of generators, retaining both
    closure and duplicate-free paths between its members. -/
lemma build (h : is_unconditional_lattice s) (x : L)
    (hx : lattice_involution_support s x = univ) (T : Finset (Fin d)) :
    ∃ A : Finset L, x ∈ A ∧ A.card = 2 ^ T.card ∧
      (∀ a ∈ A, lattice_involution_support s a = univ) ∧
      (∀ i ∈ T, ∀ a ∈ A, s i a ∈ A) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∃ l : List (Fin d),
        l.Nodup ∧ (∀ i ∈ l, i ∈ T) ∧ turn s l a = b := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{x},by simp,by simp,by simpa using hx,by simp,?_⟩
    intro a ha b hb
    rw [mem_singleton] at ha hb
    exact ⟨[],List.nodup_nil,by simp,ha.trans hb.symm⟩
  | @insert i T hi ih =>
    obtain ⟨A,base,count,supp,closed,path⟩ := ih
    have fresh (l : List (Fin d)) (nd : l.Nodup) (ll : ∀ j ∈ l, j ∈ T) :
        (i :: l).Nodup := List.nodup_cons.mpr ⟨fun il => hi (ll i il), nd⟩
    have dis : Disjoint A (A.image (s i)) := by
      refine disjoint_left.mpr ?_
      intro a ha ha'
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha'
      obtain ⟨l,nd,ll,eq⟩ := path _ ha b hb
      have fix : turn s (i :: l) (s i b) = s i b := congrArg (s i) eq
      have moved : i ∈ lattice_involution_support s (s i b) := by
        rw [supp _ ha]
        exact mem_univ _
      exact (lattice_involution_support_mem _ _ _).mp moved
        (fixed h (fresh l nd ll) fix (List.mem_cons_self ..))
    let C := A ∪ A.image (s i)
    have left {a} (ha : a ∈ A) : a ∈ C := mem_union.mpr (Or.inl ha)
    have right {a} (ha : a ∈ A) : s i a ∈ C :=
      mem_union.mpr (Or.inr (mem_image_of_mem _ ha))
    have rep (u : L) (hu : u ∈ C) : ∃ a ∈ A, u = a ∨ u = s i a := by
      rcases mem_union.mp hu with ha|ha
      · exact ⟨u,ha,Or.inl rfl⟩
      · obtain ⟨a,haa,e⟩ := mem_image.mp ha
        exact ⟨a,haa,Or.inr e.symm⟩
    refine ⟨C,left base,?_,?_,?_,?_⟩
    · unfold C
      rw [card_union_of_disjoint dis,card_image_of_injective _ (s i).injective,
        count,card_insert_of_notMem hi,pow_succ,Nat.mul_two]
    · intro a ha
      obtain ⟨b,hb,rfl|rfl⟩ := rep _ ha
      · exact supp _ hb
      rw [← supp b hb]
      ext j
      rw [lattice_involution_support_mem,lattice_involution_support_mem,h.2.1 j i b,
        (s i).injective.ne_iff]
    · intro j hj a ha
      obtain ⟨b,hb,e⟩ := rep _ ha
      rcases mem_insert.mp hj with rfl|jt
      · rcases e with rfl|rfl
        · exact right hb
        · rw [h.1 _]
          exact left hb
      rcases e with rfl|rfl
      · exact left (closed j jt _ hb)
      rw [h.2.1 j i b]
      exact right (closed j jt b hb)
    · intro u hu v hv
      obtain ⟨a,ha,ua⟩ := rep _ hu
      obtain ⟨b,hb,vb⟩ := rep _ hv
      obtain ⟨l,nd,ll,eq⟩ := path _ ha _ hb
      have inc : ∀ j ∈ l, j ∈ insert i T := fun j hj => mem_insert_of_mem (ll j hj)
      have inc' : ∀ j ∈ i :: l, j ∈ insert i T := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | jl
        · exact mem_insert_self _ _
        · exact inc _ jl
      rcases ua with e|e <;> rcases vb with f|f <;> rw [e,f]
      · exact ⟨l,nd,inc,eq⟩
      · exact ⟨i :: l,fresh _ nd ll,inc',congrArg (s i) eq⟩
      · refine ⟨i :: l,fresh _ nd ll,inc',?_⟩
        change s i (turn s l (s i a)) = b
        rw [commute h,eq,h.1 i]
      · exact ⟨l,nd,inc,(commute h i l a).trans (congrArg (s i) eq)⟩

/-- A turn between two elements below y can use only coordinates whose
    individual flips at the starting point stay below y. -/
lemma allowed (h : is_unconditional_lattice s) {a b y : L} (ay : a ≤ y) (by' : b ≤ y)
    {l : List (Fin d)} (nd : l.Nodup) (ab : turn s l a = b) :
    ∀ i ∈ l, s i a ≤ y := by
  have ba : turn s l b = a := by rw [← ab,square h]
  have fix : turn s l (a ⊔ b) = a ⊔ b := by rw [map_sup,ab,ba,sup_comm]
  intro i il
  calc
    s i a ≤ s i (a ⊔ b) := (s i).monotone le_sup_left
    _ = a ⊔ b := fixed h nd fix il
    _ ≤ y := sup_le ay by'

omit [Fintype L] [BoundedOrder L] in
lemma stays {T : Finset (Fin d)} {A : Finset L}
    (closed : ∀ i ∈ T, ∀ a ∈ A, s i a ∈ A)
    {a : L} (ha : a ∈ A) (l : List (Fin d)) (inc : ∀ i ∈ l, i ∈ T) :
    turn s l a ∈ A := by
  induction l with
  | nil => exact ha
  | cons i l ih =>
    exact closed i (inc i (List.mem_cons_self ..)) _
      (ih fun j hj => inc j (List.mem_cons_of_mem _ hj))

lemma weight (h : is_unconditional_lattice s) (A : Finset L)
    (supp : ∀ a ∈ A, lattice_involution_support s a = univ)
    (path : ∀ a ∈ A, ∀ b ∈ A, ∃ l : List (Fin d), l.Nodup ∧ turn s l a = b)
    (y : L) :
    (∑ a ∈ A, if a ≤ y then
      (univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ s i a ≤ y).card else 0) ≤ 2^d := by
  let B := A.filter (· ≤ y)
  let w (a : L) := (univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ s i a ≤ y).card
  have term (a : L) (ha : a ∈ B) : w a * B.card ≤ 2^d := by
    let T := univ.filter (fun i => s i a ≤ y)
    obtain ⟨aA,ay⟩ := mem_filter.mp ha
    obtain ⟨C,base,cnt,_,closed,_⟩ := build h a (supp a aA) T
    have sub : B ⊆ C := by
      intro b hb
      obtain ⟨bA,by'⟩ := mem_filter.mp hb
      obtain ⟨l,nd,eq⟩ := path _ aA _ bA
      rw [← eq]
      exact stays closed base l (fun i il => mem_filter.mpr
        ⟨mem_univ _,allowed h ay by' nd eq i il⟩)
    have power : w a = 2^(Tᶜ.card) := by
      have eq : (univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ s i a ≤ y) =
          Tᶜ.powerset := by
        ext I
        simp only [mem_filter,mem_univ,true_and,mem_powerset]
        constructor
        · intro no i hi
          exact mem_compl.mpr (fun it => no i hi (mem_filter.mp it).2)
        · intro sub i hi le
          exact mem_compl.mp (sub hi) (mem_filter.mpr ⟨mem_univ _,le⟩)
      unfold w
      rw [eq,card_powerset]
    calc
      w a * B.card ≤ w a * C.card := Nat.mul_le_mul_left _ (card_le_card sub)
      _ = 2^d := by
        rw [power,cnt,← pow_add,add_comm,card_add_card_compl,Fintype.card_fin]
  rw [← sum_filter]
  change ∑ a ∈ B, w a ≤ 2^d
  rcases B.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  rw [sum_mul]
  calc
    _ ≤ ∑ _a ∈ B, 2^d := sum_le_sum term
    _ = 2^d * B.card := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

end CmOrbit

theorem unconditional_full_orbit_weight_bound {d : ℕ} {L : Type*} [Fintype L]
    [Lattice L] [BoundedOrder L] {s : Fin d → L ≃o L} (h : is_unconditional_lattice s)
    (x : L) (hx : lattice_involution_support s x = univ) :
    ∃ A : Finset L, A.card = 2^d ∧
      (∀ a ∈ A, lattice_involution_support s a = univ) ∧
      (∀ a ∈ A, ∃ e : L ≃o L, e x = a ∧ ∀ i z, e (s i z) = s i (e z)) ∧
      ∀ y : L, (∑ a ∈ A, if a ≤ y then
        (univ.filter fun I : Finset (Fin d) => ∀ i ∈ I, ¬ s i a ≤ y).card else 0) ≤ 2^d := by
  obtain ⟨A,base,count,supp,_,path⟩ := CmOrbit.build h x hx univ
  refine ⟨A,by simpa using count,supp,?_,CmOrbit.weight h A supp ?_⟩
  · intro a ha
    obtain ⟨l,_,_,eq⟩ := path x base a ha
    exact ⟨CmOrbit.turn s l,eq,fun i z => CmOrbit.commute h i l z⟩
  · intro a ha b hb
    obtain ⟨l,nd,_,eq⟩ := path a ha b hb
    exact ⟨l,nd,eq⟩
