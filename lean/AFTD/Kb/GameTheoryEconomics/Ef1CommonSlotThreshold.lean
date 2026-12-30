import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_common_slot_threshold

Topic: fair_division   Node: 13688de1ffb9

Provenance: original. Related work: For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For n observers with arbitrary real set scores on m items, write Center v if there is an allocation of all items to n+1 slots in which some slot is acceptable to every observer by the one-deletion EF1 test against every slot. Empty slots are permitted. Write WithSeats v if there is such an allocation with slot zero acceptable to all and with each observer i also accepting slot i+1 against every slot. Three assertions hold together. For all natural n and m with m at most n, every such v has Center v. For each n at least four some v on n+1 items has no Center v. Finally, some profile v of three observers on four items satisfies Center v but fails WithSeats v.
-/

namespace EfCenter
open Finset EfVacant
variable {m n : ℕ}

def piece (a : Fin m → Fin (n+1)) (j : Fin (n+1)) := univ.filter fun x => a x = j

lemma mem (a : Fin m → Fin (n+1)) (j x) : x ∈ piece a j ↔ a x = j := by simp [piece]

def Center (v : Fin n → Bag m → ℝ) :=
  ∃ (a : Fin m → Fin (n+1)) (s : Fin (n+1)), ∀ i j, Test (v i) (piece a s) (piece a j)

def WithSeats (v : Fin n → Bag m → ℝ) :=
  ∃ a : Fin m → Fin (n+1), ∀ i j,
    Test (v i) (piece a 0) (piece a j) ∧ Test (v i) (piece a i.succ) (piece a j)

lemma small (hm : m ≤ n) (v : Fin n → Bag m → ℝ) : Center v := by
  let a := fun x : Fin m => (x.castLE hm).succ
  have zero : piece a 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    Fin.succ_ne_zero _ ((mem _ _ _).mp hx)
  refine ⟨a,0,fun i j => ?_⟩
  rw [zero]
  by_cases h : (piece a j).Nonempty
  · obtain ⟨x,hx⟩ := h
    have e : piece a j = {x} := by
      ext y
      rw [mem, mem_singleton, ← (mem _ _ _).mp hx]
      simp [a]
    rw [e]
    exact .inr ⟨x,by simp,by simp⟩
  rw [not_nonempty_iff_eq_empty.mp h]
  exact .inl le_rfl

/-- A cost for total size in the last row. All other rows dislike only
their own singletons and give every larger slot the high value. -/
noncomputable def ranks (i : Fin n) (X : Bag (n+1)) : ℝ :=
  if i.val + 1 = n then -(X.card : ℝ)
  else if X = ∅ then 0
  else if X.card = 1 ∧ ∃ x ∈ X, x.val / 2 = i.val then -1 else 1

lemma high (i : Fin n) (hi : i.val + 1 ≠ n) (X : Bag (n+1)) (hne : X.Nonempty)
    (h : 2 ≤ X.card ∨ ∀ t ∈ X, t.val / 2 ≠ i.val) : ranks i X = 1 := by
  have no : ¬ (X.card = 1 ∧ ∃ x ∈ X, x.val / 2 = i.val) := by
    rintro ⟨e,x,hx,eq⟩
    rcases h with h|h
    · omega
    exact h x hx eq
  rw [ranks,if_neg hi,if_neg hne.ne_empty,if_neg no]

lemma blocked (i : Fin n) (hi : i.val + 1 ≠ n) (X : Bag (n+1))
    (sz : 2 ≤ X.card) (h : 3 ≤ X.card ∨ ∀ t ∈ X, t.val / 2 ≠ i.val)
    (Z : Bag (n+1)) (hz : Z = ∅ ∨ ∃ x, Z = {x} ∧ x.val / 2 = i.val) :
    ¬ Test (ranks i) Z X := by
  have low (T : Bag (n+1)) (sub : T ⊆ Z) : ranks i T ≤ 0 := by
    by_cases e : T = ∅
    · simp [e,ranks,hi]
    rcases hz with rfl|⟨x,rfl,hx⟩
    · exact (e (subset_empty.mp sub)).elim
    have t := (subset_singleton_iff.mp sub).resolve_left e
    subst T
    simp [ranks,hi,hx]
  have best (T : Bag (n+1)) (sh : Short T X) : ranks i T = 1 := by
    rcases sh with rfl|⟨g,hg,rfl⟩
    · exact high i hi _ (card_pos.mp (by omega)) (.inl sz)
    have c := card_erase_of_mem hg
    apply high i hi _ (card_pos.mp (by omega))
    rcases h with h|h
    · exact .inl (by omega)
    exact .inr fun t ht => h _ (mem_of_mem_erase ht)
  rintro (p|⟨g,_,p⟩)
  · rw [best _ (.inl rfl)] at p
    exact (not_lt_of_ge (p.trans (low _ (Subset.refl _)))) zero_lt_one
  have sh : Short (X.erase g) X := by
    by_cases e : g ∈ X
    · exact .inr ⟨g,e,rfl⟩
    exact .inl (erase_eq_of_notMem e)
  rw [best _ sh] at p
  exact (not_lt_of_ge (p.trans (low _ (erase_subset _ _)))) zero_lt_one


lemma noCenter (n : ℕ) (hn : 4 ≤ n) : ¬ Center (ranks (n := n)) := by
  rintro ⟨a,s,pass⟩
  let Z := piece a s
  have one : Z.card ≤ 1 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
    have ni : ¬ Function.Injective a := fun f => ne (f (((mem a s x).mp hx).trans
      ((mem a s y).mp hy).symm))
    have ns := mt (Finite.injective_iff_surjective (f := a)).mpr ni
    unfold Function.Surjective at ns
    push Not at ns
    obtain ⟨j,hj⟩ := ns
    have e : piece a j = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
      hj t ((mem _ _ _).mp ht)
    let d : Fin n := ⟨n-1,by omega⟩
    have hd : d.val + 1 = n := by dsimp [d]; omega
    have neg (T : Bag (n+1)) (p : T.Nonempty) : ranks d T < ranks d ∅ := by
      simp [ranks,hd,p.card_pos]
    have q : Test (ranks d) Z ∅ := e ▸ pass d j
    rcases q with p|⟨t,ht,p⟩
    · exact (neg _ ⟨x,hx⟩).not_ge p
    rw [erase_empty] at p
    apply (neg (Z.erase t) ?_).not_ge p
    apply card_pos.mp
    rw [card_erase_of_mem (show t ∈ Z by simpa using ht)]
    omega
  have nz : Z.Nonempty := by
    by_contra hh
    have z := not_nonempty_iff_eq_empty.mp hh
    have ns : ¬ Function.Surjective a := by
      intro f
      obtain ⟨x,hx⟩ := f s
      exact hh ⟨x,(mem _ _ _).mpr hx⟩
    have ni := mt (Finite.injective_iff_surjective (f := a)).mp ns
    unfold Function.Injective at ni
    push Not at ni
    obtain ⟨x,y,exy,ne⟩ := ni
    let X := piece a (a y)
    have c : 2 ≤ X.card := one_lt_card.mpr
      ⟨x,(mem _ _ _).mpr exy,y,(mem _ _ _).mpr rfl,ne⟩
    obtain ⟨i,hi,r⟩ : ∃ i : Fin n, i.val + 1 ≠ n ∧
        (3 ≤ X.card ∨ ∀ t ∈ X, t.val / 2 ≠ i.val) := by
      by_cases b : 3 ≤ X.card
      · exact ⟨⟨0,by omega⟩,show 0+1 ≠ n by omega,.inl b⟩
      obtain ⟨p,q,_,eq⟩ := card_eq_two.mp (show X.card = 2 by omega)
      obtain ⟨k,lt,kp,kq⟩ : ∃ k : ℕ, k < 3 ∧ p.val / 2 ≠ k ∧ q.val / 2 ≠ k := by
        by_contra! h
        have a0 := h 0 (by decide)
        have a1 := h 1 (by decide)
        have a2 := h 2 (by decide)
        omega
      refine ⟨⟨k,by omega⟩,show k+1 ≠ n by omega,.inr ?_⟩
      rw [eq]
      simp [kp,kq]
    exact blocked i hi X c r Z (.inl z) (pass _ _)
  obtain ⟨x,ex⟩ := card_eq_one.mp (show Z.card = 1 by have := nz.card_pos; omega)
  let i : Fin n := ⟨x.val / 2,by omega⟩
  have hi : i.val + 1 ≠ n := by dsimp [i]; omega
  have t (j) : ¬ (2 ≤ (piece a j).card ∧ (3 ≤ (piece a j).card ∨
      ∀ t ∈ piece a j, t.val / 2 ≠ i.val)) :=
    fun h => blocked i hi _ h.1 h.2 Z (.inr ⟨x,ex,rfl⟩) (pass i j)
  have sz (j) : (piece a j).card ≤ 2 := by
    by_contra! e
    exact t j ⟨by omega,.inl e⟩
  let T := univ.filter fun y : Fin (n+1) => y.val / 2 = i.val
  have two : T.card ≤ 2 := by
    let f := fun y : Fin (n+1) => y.val % 2
    have inj : Set.InjOn f ↑T := by
      intro u hu v hv e
      have a1 := (mem_filter.mp hu).2
      have a2 := (mem_filter.mp hv).2
      apply Fin.ext
      dsimp [f] at e
      omega
    have sub : T.image f ⊆ {0,1} := by
      intro r hr
      obtain ⟨y,_,rfl⟩ := mem_image.mp hr
      simp [f]
      omega
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans (by decide)
  have cover : univ ⊆ (T.image a).biUnion (piece a) := by
    intro y _
    have memy := (mem a (a y) y).mpr rfl
    have existsT : ∃ b ∈ piece a (a y), b.val / 2 = i.val := by
      by_contra! e
      have c : (piece a (a y)).card < 2 := lt_of_not_ge fun b => t _ ⟨b,.inr e⟩
      have o := card_pos.mpr (show (piece a (a y)).Nonempty from ⟨y,memy⟩)
      obtain ⟨b,hb⟩ := card_eq_one.mp (show (piece a (a y)).card = 1 by omega)
      have q := pass i (a y)
      have z : ranks i Z = -1 := by simp [ex,ranks,hi,i]
      have u : ranks i {b} = 1 := high i hi _ (singleton_nonempty _)
        (.inr (by simpa [hb] using e))
      have d : ranks i ∅ = 0 := by simp [ranks,hi]
      change Test (ranks i) Z (piece a (a y)) at q
      have bx : b ≠ x := by
        intro e'
        exact e b (by simp [hb]) (by rw [e'])
      have dis : Disjoint Z {b} := disjoint_singleton_right.mpr (by simp [ex,bx])
      rw [hb,test_iff dis] at q
      rcases q with ⟨_,p,f⟩|⟨_,p,f⟩
      · rw [z] at f
        rcases p with rfl|⟨g,hg,rfl⟩
        · rw [u] at f; norm_num at f
        obtain rfl := mem_singleton.mp hg
        norm_num [d] at f
      rw [u] at f
      rcases p with rfl|⟨g,hg,rfl⟩
      · rw [z] at f; norm_num at f
      have k : g = x := by simpa [ex] using hg
      norm_num [ex,k,d] at f
    obtain ⟨b,hb,h⟩ := existsT
    exact mem_biUnion.mpr ⟨a y,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,
      (mem _ _ _).mp hb⟩,memy⟩
  have bound : (univ : Finset (Fin (n+1))).card ≤ 4 := calc
    _ ≤ ((T.image a).biUnion (piece a)).card := card_le_card cover
    _ ≤ ∑ j ∈ T.image a, (piece a j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ T.image a, 2 := sum_le_sum (fun j _ => sz j)
    _ = (T.image a).card * 2 := by simp
    _ ≤ 4 := Nat.mul_le_mul_right 2 (card_image_le.trans two)
  rw [card_univ,Fintype.card_fin] at bound
  omega


def value (i : Fin 3) (X : Bag 4) : ℕ :=
  let j := (if 0 ∈ X then 1 else 0) + (if 1 ∈ X then 2 else 0) +
    (if 2 ∈ X then 4 else 0) + (if 3 ∈ X then 8 else 0)
  let rows : List (List ℕ) :=
    [[1,0,2,12,3,13,15,14,11,8,10,4,9,5,6,7],
     [10,13,14,11,9,0,15,1,7,8,12,2,6,3,4,5],
     [10,14,9,0,12,15,7,1,13,11,8,2,3,4,5,6]]
  ((rows[i.val]?).getD [])[j]?.getD 0

def check (i : Fin 3) (X Y : Bag 4) : Bool :=
  decide (value i Y ≤ value i X ∨ ∃ t : Fin 4, value i (Y.erase t) ≤ value i (X.erase t))

def fits (a : Fin 4 → Fin 4) : Bool := decide (∀ i : Fin 3, ∀ j : Fin 4,
  check i (piece a 0) (piece a j) = true ∧ check i (piece a i.succ) (piece a j) = true)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma none : ∀ x y z t : Fin 4, fits ![x,y,z,t] = false := by
  decide +kernel

lemma testCheck {i : Fin 3} {X Y : Bag 4}
    (t : Test (fun A => (value i A : ℝ)) X Y) : check i X Y = true := by
  apply decide_eq_true
  rcases t with h|⟨g,_,h⟩
  · exact .inl (Nat.cast_le.mp h)
  exact .inr ⟨g,Nat.cast_le.mp h⟩

lemma three : ∃ v : Fin 3 → Bag 4 → ℝ, Center v ∧ ¬ WithSeats v := by
  let v := fun i X => (value i X : ℝ)
  refine ⟨v,?_,?_⟩
  · let a : Fin 4 → Fin 4 := ![0,0,1,1]
    have key : ∀ i : Fin 3, ∀ j : Fin 4, value i (piece a j) ≤ value i (piece a 0) ∨
        ∃ g ∈ piece a 0 ∪ piece a j,
          value i ((piece a j).erase g) ≤ value i ((piece a 0).erase g) := by
      unfold a
      decide +kernel
    refine ⟨a,0,fun i j => ?_⟩
    rcases key i j with p|⟨g,hg,p⟩
    · exact .inl (Nat.cast_le.mpr p)
    exact .inr ⟨g,hg,Nat.cast_le.mpr p⟩
  rintro ⟨a,h⟩
  have b : fits a = true := decide_eq_true fun i j =>
    ⟨testCheck (h i j).1,testCheck (h i j).2⟩
  have eq : ![a 0,a 1,a 2,a 3] = a := by funext x; fin_cases x <;> rfl
  have bad := none (a 0) (a 1) (a 2) (a 3)
  rw [eq,b] at bad
  contradiction

end EfCenter

open EfCenter EfVacant in
theorem ef1_common_slot_threshold :
    (∀ n m : ℕ, m ≤ n → ∀ v : Fin n → Bag m → ℝ, Center v) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ v : Fin n → Bag (n+1) → ℝ, ¬ Center v) ∧
    (∃ v : Fin 3 → Bag 4 → ℝ, Center v ∧ ¬ WithSeats v) := by
  exact ⟨fun _ _ le => small le,fun n h => ⟨ranks,noCenter n h⟩,three⟩
