import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# subsidy_two_short_majority

Topic: fair_division   Node: 778087423e5c

Provenance: original. Related work: OP-4525, IN-2974. Adjusted deletion criterion with a common anchor and one exceptional row per rival. Generalizes the one-exceptional-row construction in the campaign anchor note.

Let n be an implicit natural number, with rows Fin (n+1), goods Fin (2*(n+1)) and a real score w(i,S) on every row and every finite subset of the goods. Assume w(i,{a,b}) ≤ w(i,{a}) for all i and distinct a,b. Fix a good x. For every good g and rows i,k, if both rows give singleton g strictly more than singleton x, assume i=k. There is a bijection e from the disjoint sum of Option (Fin n) and Fin n onto the goods other than x. The left none slot gives a singleton y and left some k and right k form pair k. For every pair index j and every bijection π from Option (Fin n) to the rows, another such bijection ρ exists. The larger of the singleton scores for x and y on row π(none), plus the sum over k of the pair k scores on row π(some k), is at most the singleton x score on row ρ(none) plus the singleton y score on row ρ(some j) plus the sum over k other than j of pair k scores on row ρ(some k).
-/

set_option maxHeartbeats 1800000

namespace SubsidyMajority

open Finset

-- The anchor is separate. Among the other goods, the left extra position
-- holds the movable singleton, and the two copies of Fin n index the pairs.
abbrev Place (n : ℕ) := Option (Fin n) ⊕ Fin n
abbrev Layout (n : ℕ) (V : Type) := Place n ≃ V
abbrev Assignment (n : ℕ) := Option (Fin n) ≃ Fin (n+1)

variable {n : ℕ} {V : Type}

def hole (n : ℕ) : Place n := .inl none
def slot (j : Fin n) (b : Bool) : Place n :=
  if b then .inl (some j) else .inr j

lemma separate {j k : Fin n} (h : j ≠ k) (a b : Bool) : slot j a ≠ slot k b := by
  cases a <;> cases b <;> simp [slot,h]

def turn (e : Layout n V) (j : Fin n) (b : Bool) : Layout n V :=
  (Equiv.swap (hole n) (slot j b)).trans e

@[simp] lemma turn_hole (e : Layout n V) (j : Fin n) (b : Bool) :
    turn e j b (hole n) = e (slot j b) := by
  simp [turn]

@[simp] lemma turn_slot (e : Layout n V) (j : Fin n) (b : Bool) :
    turn e j b (slot j b) = e (hole n) := by
  simp [turn]

lemma turn_other (e : Layout n V) (j : Fin n) {a b : Bool} (h : a ≠ b) :
    turn e j b (slot j a) = e (slot j a) := by
  have h₀ : slot j a ≠ hole n := by cases a <;> simp [slot,hole]
  have h₁ : slot j a ≠ slot j b := by cases a <;> cases b <;> simp_all [slot]
  unfold turn
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₀ h₁]

lemma turn_keep (e : Layout n V) {j k : Fin n} (h : k ≠ j) (a b : Bool) :
    turn e j b (slot k a) = e (slot k a) := by
  have h₀ : slot k a ≠ hole n := by cases a <;> simp [slot,hole]
  unfold turn
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₀ (separate h a b)]

lemma distinct (e : Layout n V) (j : Fin n) :
    e (slot j true) ≠ e (slot j false) :=
  e.injective.ne (by simp [slot])

-- Pair scores, movable-singleton scores and anchor scores are independent
-- inputs. The only comparison imposed on a pair is with its own endpoints.
def EdgeBound (s : Fin (n+1) → V → ℝ) (p : Fin (n+1) → V → V → ℝ) : Prop :=
  ∀ i a b, a ≠ b → p i a b ≤ s i a ∧ p i a b ≤ s i b

def Exclusive (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ) : Prop :=
  ∀ g i k, x i < s i g → x k < s k g → i = k

def Closed (C : Layout n V → Prop) : Prop :=
  ∀ e, C e → ∀ j, ∃ b, C (turn e j b)

def TwoRows (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (p : Fin (n+1) → V → V → ℝ) (C : Layout n V → Prop) : Prop :=
  ∀ e, C e → ∀ j i k, i ≠ k →
    s i (e (hole n)) + p k (e (slot j true)) (e (slot j false)) ≤
      max (x i + s k (e (hole n))) (x k + s i (e (hole n)))

-- Each assignment gives a row to the singleton slot and to each pair.
-- After deletion of pair j, the two singleton slots are none and some j.
def Pass (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (p : Fin (n+1) → V → V → ℝ) (e : Layout n V) : Prop :=
  ∀ j : Fin n, ∀ π : Assignment n, ∃ ρ : Assignment n,
    max (x (π none)) (s (π none) (e (hole n))) +
      (∑ k, p (π (some k)) (e (slot k true)) (e (slot k false))) ≤
    x (ρ none) + s (ρ (some j)) (e (hole n)) +
      (∑ k ∈ univ.erase j, p (ρ (some k)) (e (slot k true)) (e (slot k false)))

theorem minimize [Fintype V] (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (p : Fin (n+1) → V → V → ℝ) (hp : EdgeBound s p)
    (C : Layout n V → Prop) (start : ∃ e, C e) (move : Closed C)
    (rows : TwoRows x s p C) : ∃ e, C e ∧ Pass x s p e := by
  classical
  let cost (e : Layout n V) (π : Assignment n) (k : Fin n) :=
    p (π (some k)) (e (slot k true)) (e (slot k false))
  let F (e : Layout n V) (π : Assignment n) := x (π none) + ∑ k, cost e π k
  let init : Assignment n := Fintype.equivOfCardEq (by simp)
  choose best _mem top using fun e =>
    exists_max_image univ (F e) ⟨init,mem_univ _⟩
  obtain ⟨e₀,he₀⟩ := start
  obtain ⟨e,hmem,low⟩ := exists_min_image (univ.filter C) (fun e => F e (best e))
    ⟨e₀,mem_filter.mpr ⟨mem_univ _, he₀⟩⟩
  have he := (mem_filter.mp hmem).2
  refine ⟨e,he,?_⟩
  intro j π
  let D (ρ : Assignment n) := x (ρ none) + s (ρ (some j)) (e (hole n)) +
    ∑ k ∈ univ.erase j, cost e ρ k
  change ∃ ρ, max (x (π none)) (s (π none) (e (hole n))) +
    (∑ k, cost e π k) ≤ D ρ
  rcases le_total (s (π none) (e (hole n))) (x (π none)) with h|h
  · rw [max_eq_left h]
    obtain ⟨b,hb⟩ := move e he j
    let e' := turn e j b
    let ρ := best e'
    have le : F e π ≤ F e' ρ :=
      (top e π (mem_univ _)).trans (low e' (mem_filter.mpr ⟨mem_univ _,hb⟩))
    have same : (∑ k ∈ univ.erase j, cost e' ρ k) =
        ∑ k ∈ univ.erase j, cost e ρ k := by
      refine sum_congr rfl fun k hk => ?_
      have ne := (mem_erase.mp hk).1
      simp only [cost,e',turn_keep e ne]
    have small : cost e' ρ j ≤ s (ρ (some j)) (e (hole n)) := by
      have t := hp (ρ (some j)) _ _ (distinct e' j)
      cases b
      · simpa only [cost,e',turn_slot] using t.2
      · simpa only [cost,e',turn_slot] using t.1
    refine ⟨ρ,le.trans ?_⟩
    unfold F D
    rw [← sum_erase_add _ (cost e' ρ) (mem_univ j),same]
    linarith only [small]
  · rw [max_eq_right h]
    have bound := rows e he j (π none) (π (some j)) (π.injective.ne (by simp))
    change s (π none) (e (hole n)) + cost e π j ≤ _ at bound
    rw [← sum_erase_add _ (cost e π) (mem_univ j)]
    rcases le_max_iff.mp bound with h1|h2
    · refine ⟨π,?_⟩
      unfold D
      linarith only [h1]
    · let ρ : Assignment n := (Equiv.swap none (some j)).trans π
      have same : (∑ k ∈ univ.erase j, cost e ρ k) =
          ∑ k ∈ univ.erase j, cost e π k := by
        refine sum_congr rfl fun k hk => ?_
        have ne := (mem_erase.mp hk).1
        have fixed : ρ (some k) = π (some k) := by
          have nk : some k ≠ none := by simp
          have jk : some k ≠ some j := by simp [ne]
          unfold ρ
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne nk jk]
        simp only [cost,fixed]
      refine ⟨ρ,?_⟩
      have a : ρ none = π (some j) := by simp [ρ]
      have b : ρ (some j) = π none := by simp [ρ]
      unfold D
      rw [same,a,b]
      linarith only [h2]

-- Small exceptional groups. Minimize the number of pairs with a common
-- exception. An offending group then contains the hole and meets every pair.
def Clean (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (e : Layout n V) (j : Fin n) : Prop :=
  ∀ i, s i (e (slot j true)) ≤ x i ∨ s i (e (slot j false)) ≤ x i

lemma cross (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (hx : Exclusive x s) {a b : V} {i : Fin (n+1)}
    (ha : x i < s i a) (hb : s i b ≤ x i) :
    ∀ k, s k a ≤ x k ∨ s k b ≤ x k := by
  intro k
  by_cases hk : s k a ≤ x k
  · exact Or.inl hk
  have ki := hx a k i (lt_of_not_ge hk) ha
  exact Or.inr (by rw [ki]; exact hb)

lemma clean_closed (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (hx : Exclusive x s) : Closed (fun e => ∀ j, Clean x s e j) := by
  intro e he j
  have merge (a b : V) (hab : ∀ i, s i a ≤ x i ∨ s i b ≤ x i) :
      (∀ i, s i (e (hole n)) ≤ x i ∨ s i b ≤ x i) ∨
      (∀ i, s i a ≤ x i ∨ s i (e (hole n)) ≤ x i) := by
    by_cases h : ∀ i, s i (e (hole n)) ≤ x i ∨ s i b ≤ x i
    · exact Or.inl h
    push Not at h
    obtain ⟨i,hi,hb⟩ := h
    have ha := (hab i).resolve_right hb.not_ge
    exact Or.inr (fun k => (cross x s hx hi ha k).symm)
  have alt := merge (e (slot j true)) (e (slot j false)) (he j)
  have kept (b : Bool) (k : Fin n) (ne : k ≠ j) : Clean x s (turn e j b) k := by
    simpa only [Clean,turn_keep e ne] using he k
  rcases alt with h|h
  · refine ⟨true,fun k => ?_⟩
    by_cases eq : k = j
    · subst k
      simpa only [Clean,turn_slot,turn_other e j (show false ≠ true by decide)] using h
    exact kept _ _ eq
  · refine ⟨false,fun k => ?_⟩
    by_cases eq : k = j
    · subst k
      simpa only [Clean,turn_slot,turn_other e j (show true ≠ false by decide)] using h
    exact kept _ _ eq

lemma clean_start [Fintype V] (hV : Fintype.card V = 2*n+1)
    (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (hx : Exclusive x s)
    (small : ∀ i, (univ.filter fun g => x i < s i g).card ≤ n) :
    ∃ e : Layout n V, ∀ j, Clean x s e j := by
  classical
  let B (e : Layout n V) := univ.filter fun j => ¬ Clean x s e j
  let init : Layout n V := Fintype.equivOfCardEq (by
    simp only [Place,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,hV]
    omega)
  obtain ⟨e,_,least⟩ := exists_min_image univ (fun e => (B e).card) ⟨init,mem_univ _⟩
  let Min (d : Layout n V) := ∀ f : Layout n V, (B d).card ≤ (B f).card
  have mine : Min e := fun f => least f (mem_univ _)
  have drop (d : Layout n V) (j : Fin n) (h : Clean x s (turn d j true) j) :
      B (turn d j true) ⊆ (B d).erase j := by
    intro k hk
    have bad := (mem_filter.mp hk).2
    have ne : k ≠ j := by rintro rfl; exact bad h
    refine mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa only [Clean,turn_keep d ne] using bad
  have forced (d : Layout n V) (hd : Min d) (j : Fin n) (i : Fin (n+1))
      (ha : x i < s i (d (slot j true))) (hb : x i < s i (d (slot j false))) :
      x i < s i (d (hole n)) := by
    by_contra! hlo
    have hg : Clean x s (turn d j true) j := by
      simp only [Clean,turn_slot,turn_other d j (show false ≠ true by decide)]
      exact fun k => (cross x s hx hb hlo k).symm
    have bad : j ∈ B d := mem_filter.mpr ⟨mem_univ _, fun h =>
      (h i).elim ha.not_ge hb.not_ge⟩
    exact (card_erase_lt_of_mem bad).not_ge ((hd _).trans (card_le_card (drop d j hg)))
  refine ⟨e,?_⟩
  intro j
  by_contra h
  unfold Clean at h
  push Not at h
  obtain ⟨i,ha,hb⟩ := h
  have hh := forced e mine j i ha hb
  have hits (k : Fin n) : ∃ b, x i < s i (e (slot k b)) := by
    by_cases ne : k = j
    · subst k
      exact ⟨true,ha⟩
    by_contra! no
    have good : Clean x s (turn e k true) k := by
      simp only [Clean,turn_slot,turn_other e k (show false ≠ true by decide)]
      exact cross x s hx hh (no false)
    have hd : Min (turn e k true) := fun f =>
      ((card_le_card (drop e k good)).trans (card_le_card (erase_subset _ _))).trans (mine f)
    have u := forced _ hd j i (by simpa only [turn_keep e (Ne.symm ne)] using ha)
      (by simpa only [turn_keep e (Ne.symm ne)] using hb)
    rw [turn_hole] at u
    exact u.not_ge (no true)
  choose b hit using hits
  let f : Option (Fin n) → Place n := fun q => q.elim (hole n) fun k => slot k (b k)
  have inj : Function.Injective f := by
    intro a c h
    cases a with
    | none =>
      cases c with
      | none => rfl
      | some k => cases hbk : b k <;> simp [f,slot,hole,hbk] at h
    | some j =>
      cases c with
      | none => cases hbj : b j <;> simp [f,slot,hole,hbj] at h
      | some k =>
        by_contra ne
        have jk : j ≠ k := fun h => ne (congrArg some h)
        exact separate jk (b j) (b k) h
  have bound : (univ : Finset (Option (Fin n))).card ≤
      (univ.filter fun g => x i < s i g).card := by
    refine card_le_card_of_injOn (fun q => e (f q)) ?_ ?_
    · intro q _
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      cases q with
      | none => exact hh
      | some k => exact hit k
    · exact fun _ _ _ _ h => inj (e.injective h)
  simp only [card_univ,Fintype.card_option,Fintype.card_fin] at bound
  exact (Nat.not_succ_le_self n) (bound.trans (small i))


-- If one row has a large exceptional group, choose the highest n+1
-- elements of that group. Every member beats every outside element.
lemma highest [Fintype V] (f : V → ℝ) (t : ℝ)
    (many : n+1 ≤ (univ.filter fun v => t < f v).card) :
    ∃ H : Finset V, H.card = n+1 ∧ (∀ a ∈ H, t < f a) ∧
      ∀ a ∈ H, ∀ b ∉ H, f b ≤ f a := by
  classical
  let A := univ.filter fun v => t < f v
  obtain ⟨H₀,u,c⟩ := exists_subset_card_eq many
  obtain ⟨H,hH,top⟩ := exists_max_image (A.powerset.filter fun L => L.card = n+1)
    (fun L => ∑ g ∈ L, f g) ⟨H₀,mem_filter.mpr ⟨mem_powerset.mpr u,c⟩⟩
  obtain ⟨hsub,hcard⟩ := mem_filter.mp hH
  have sub : H ⊆ A := mem_powerset.mp hsub
  have high (a) (ha : a ∈ H) : t < f a := (mem_filter.mp (sub ha)).2
  refine ⟨H,hcard,high,?_⟩
  intro a ha b hb
  by_contra! hgt
  have hba : b ∈ A := mem_filter.mpr ⟨mem_univ _, (high a ha).trans hgt⟩
  have out : b ∉ H.erase a := fun h => hb (mem_of_mem_erase h)
  have le := top (insert b (H.erase a)) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hba ((erase_subset _ _).trans sub)),by
      rw [card_insert_of_notMem out,card_erase_of_mem ha,hcard]
      omega⟩)
  rw [sum_insert out] at le
  linarith only [le,sum_erase_add H f ha,hgt]

-- With the high half fixed, turn only its endpoint of a pair.
lemma large_case [Fintype V] (hV : Fintype.card V = 2*n+1)
    (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (p : Fin (n+1) → V → V → ℝ) (hp : EdgeBound s p) (hx : Exclusive x s)
    (r : Fin (n+1)) (many : n+1 ≤ (univ.filter fun g => x r < s r g).card) :
    ∃ e : Layout n V, Pass x s p e := by
  classical
  obtain ⟨H,hcard,high,top⟩ := highest (n := n) (s r) (x r) many
  let C (e : Layout n V) := e (hole n) ∈ H ∧
    ∀ j, e (slot j true) ∈ H ∧ e (slot j false) ∉ H
  have start : ∃ e, C e := by
    have size : Fintype.card {a : V // a ∈ H} = n+1 :=
      (Fintype.card_of_subtype H (fun _ => Iff.rfl)).trans hcard
    let f : Option (Fin n) ≃ {a : V // a ∈ H} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_fin,size])
    let g : Fin n ≃ {a : V // a ∉ H} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin,Fintype.card_subtype_compl (fun a : V => a ∈ H),size,hV]
        omega)
    let e := (Equiv.sumCongr f g).trans (Equiv.sumCompl fun a : V => a ∈ H)
    exact ⟨e,(f none).property,fun j => ⟨(f (some j)).property,(g j).property⟩⟩
  have move : Closed C := by
    intro e he j
    refine ⟨true,?_,?_⟩
    · rw [turn_hole]
      exact (he.2 j).1
    · intro k
      by_cases hk : k = j
      · subst k
        rw [turn_slot,turn_other e j (show false ≠ true by decide)]
        exact ⟨he.1,(he.2 j).2⟩
      simpa only [turn_keep e hk] using he.2 k
  have rows : TwoRows x s p C := by
    intro e he j i k ik
    have low (a : Fin (n+1)) (ne : a ≠ r) {g : V} (hg : g ∈ H) : s a g ≤ x a :=
      le_of_not_gt fun h => ne (hx g a r h (high g hg))
    have pair := hp k _ _ (distinct e j)
    by_cases h : k = r
    · subst k
      exact le_max_of_le_left (add_le_add (low i ik he.1)
        (pair.2.trans (top _ he.1 _ (he.2 j).2)))
    · apply le_max_of_le_right
      have hle := pair.1.trans (low k h (he.2 j).1)
      linarith only [hle]
  obtain ⟨e,_,pass⟩ := minimize x s p hp C start move rows
  exact ⟨e,pass⟩

theorem layout [Fintype V] (hV : Fintype.card V = 2*n+1)
    (x : Fin (n+1) → ℝ) (s : Fin (n+1) → V → ℝ)
    (p : Fin (n+1) → V → V → ℝ) (hp : EdgeBound s p) (hx : Exclusive x s) :
    ∃ e : Layout n V, Pass x s p e := by
  classical
  by_cases h : ∀ i, (univ.filter fun g => x i < s i g).card ≤ n
  · let C := fun e => ∀ j, Clean x s e j
    have rows : TwoRows x s p C := by
      intro e he j i k _
      apply le_max_of_le_right
      have pair := hp k _ _ (distinct e j)
      have le : p k (e (slot j true)) (e (slot j false)) ≤ x k :=
        (he j k).elim pair.1.trans pair.2.trans
      linarith only [le]
    obtain ⟨e,_,pass⟩ := minimize x s p hp C (clean_start hV x s hx h)
      (clean_closed x s hx) rows
    exact ⟨e,pass⟩
  · push Not at h
    obtain ⟨r,hr⟩ := h
    exact large_case hV x s p hp hx r hr

end SubsidyMajority

open Finset SubsidyMajority

-- There are n+1 rows. The layout uses all nonanchor goods exactly once.
-- At each pair deletion its maximizing comparison may use a different assignment.

theorem subsidy_two_short_majority {n : ℕ}
    (w : Fin (n+1) → Finset (Fin (2*(n+1))) → ℝ)
    (hw : ∀ i a b, a ≠ b → w i {a,b} ≤ w i {a})
    (x : Fin (2*(n+1)))
    (hx : ∀ g i k, w i {x} < w i {g} → w k {x} < w k {g} → i = k) :
    ∃ e : (Option (Fin n) ⊕ Fin n) ≃ ↥(univ.erase x),
      ∀ j : Fin n, ∀ π : Option (Fin n) ≃ Fin (n+1),
        ∃ ρ : Option (Fin n) ≃ Fin (n+1),
        max (w (π none) {x}) (w (π none) {(e (.inl none)).val}) +
          (∑ k, w (π (some k)) {(e (.inl (some k))).val,(e (.inr k)).val}) ≤
        w (ρ none) {x} + w (ρ (some j)) {(e (.inl none)).val} +
          (∑ k ∈ univ.erase j, w (ρ (some k)) {(e (.inl (some k))).val,(e (.inr k)).val}) := by
  classical
  let V := ↥(univ.erase x)
  have size : Fintype.card V = 2*n+1 := by
    unfold V
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
    omega
  let s (i : Fin (n+1)) (a : V) := w i {a.val}
  let p (i : Fin (n+1)) (a b : V) := w i {a.val,b.val}
  have bound : EdgeBound s p := by
    intro i a b h
    have ne : a.val ≠ b.val := fun e => h (Subtype.ext e)
    refine ⟨hw i _ _ ne,?_⟩
    unfold p s
    rw [pair_comm]
    exact hw i _ _ ne.symm
  exact SubsidyMajority.layout (n := n) size (fun i => w i {x}) s p bound (fun g => hx g.val)
