import AFTD.Prelude

/-!
# not_bipartite_rectangle_three_step

Topic: graphs   Node: 3ac5c2c2a6de

Provenance: helper lemma. Candidate first step toward OP-3897, arXiv:2612.27174 section 6. A diagonal matching covers every true cell. The proposed repair rule is specific to this campaign. A neutral move alone need not give eventual descent.

The following universal assertion is false. For any positive dimensions and Boolean matrix with half-true rows and columns, take an involution P on true cells pairing opposite corners of alternating rectangles. One matched pair uses the two cross corners. The load of a cell counts such uses, equivalently the number of true cells whose row and partner column yield that cell. Holes are unused false cells. If there is a hole, some valid involution Q differs on at most six true cells, has no more holes and strictly reduces the load of at least one cell whose load was at least two.
-/

namespace ThreeFlipTrap

open Finset

def splice {α : Type} [DecidableEq α] (P : α → α) (a b c x : α) : α :=
  if x = a then b else if x = b then a else
  if x = P a then c else if x = c then P a else
  if x = P b then P c else if x = P c then P b else P x

set_option maxHeartbeats 1500000 in
theorem identify {α : Type} [Fintype α] [DecidableEq α]
    (P Q : α → α)
    (pp : ∀ t, P (P t) = t) (pn : ∀ t, P t ≠ t)
    (qq : ∀ t, Q (Q t) = t) (qn : ∀ t, Q t ≠ t)
    (few : (univ.filter fun t => P t ≠ Q t).card ≤ 6)
    (a b c : α) (ab : Q a = b) (ac : Q (P a) = c)
    (move : P a ≠ b) :
    Q = splice P a b c := by
  let D := univ.filter fun t => P t ≠ Q t
  have ma : P a ≠ Q a := by rw [ab]; exact move
  have mP (t : α) (mt : P t ≠ Q t) : P (P t) ≠ Q (P t) := by
    intro he
    rw [pp] at he
    exact mt ((qq _).symm.trans (congrArg Q he.symm))
  have mQ (t : α) (mt : P t ≠ Q t) : P (Q t) ≠ Q (Q t) := by
    intro he
    rw [qq] at he
    exact mt ((congrArg P he.symm).trans (pp _))
  have mb := mQ a ma
  rw [ab] at mb
  have mc := mQ _ (mP a ma)
  rw [ac] at mc
  have ba : Q b = a := by rw [← ab, qq]
  have ca : Q c = P a := by rw [← ac, qq]
  have nab := qn a
  have naa := pn a
  have nbb := pn b
  have nc := qn (P a)
  have paa := pp a
  have pbb := pp b
  have six (x : α) (mx : P x ≠ Q x) (x1 : x ≠ a) (x2 : x ≠ P a)
      (x3 : x ≠ b) (x4 : x ≠ P b) :
      ∀ y, P y ≠ Q y → y = a ∨ y = P a ∨ y = b ∨ y = P b ∨ y = x ∨ y = P x := by
    let E : Finset α := {a, P a, b, P b, x, P x}
    have pxx := pp x
    have nxx := pn x
    have e1 : a ∉ ({P a, b, P b, x, P x} : Finset α) := by simp only [mem_insert, mem_singleton]; grind
    have e2 : P a ∉ ({b, P b, x, P x} : Finset α) := by simp only [mem_insert, mem_singleton]; grind
    have e3 : b ∉ ({P b, x, P x} : Finset α) := by simp only [mem_insert, mem_singleton]; grind
    have e4 : P b ∉ ({x, P x} : Finset α) := by simp only [mem_insert, mem_singleton]; grind
    have e5 : x ∉ ({P x} : Finset α) := by simp only [mem_singleton]; grind
    have sz : E.card = 6 := by
      unfold E
      rw [card_insert_of_notMem e1, card_insert_of_notMem e2,
        card_insert_of_notMem e3, card_insert_of_notMem e4, card_insert_of_notMem e5,
        card_singleton]
    have sub : E ⊆ D := by
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [E, mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ma
      · exact mP _ ma
      · exact mb
      · exact mP _ mb
      · exact mx
      · exact mP _ mx
    have eq : E = D := eq_of_subset_of_card_le sub (by rw [sz]; exact few)
    intro y my
    have hy : y ∈ E := eq.symm ▸ (show y ∈ D from mem_filter.mpr ⟨mem_univ _,my⟩)
    simpa only [E, mem_insert, mem_singleton] using hy
  have tail (h : c ≠ P b) : Q (P b) = P c := by
    have he := six c mc (by grind) (by grind) (by grind) h _ (mQ _ (mP b mb))
    have hq := qq (P b)
    have hn := qn (P b)
    grind
  have rev (h : c ≠ P b) : Q (P c) = P b := by rw [← tail h, qq]
  funext x
  unfold splice
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [h1, ab]
  · rw [h2, ba]
  · rw [h3, ac]
  · rw [h4, ca]
  · rw [h5, tail (by grind)]
  · rw [h6, rev (by grind)]
  · by_contra h
    have mx := Ne.symm h
    have cover := six x mx h1 h3 h2 h5
    have u := cover c mc
    have v := cover (Q x) (mQ x mx)
    have pxx := pp x
    have qxx := qq x
    have nxx := qn x
    grind

def A : Fin 6 → Fin 8 → Bool :=
  ![![false,true,false,false,true,true,false,true],
    ![false,false,true,false,true,false,true,true],
    ![true,true,false,true,true,false,false,false],
    ![false,true,false,true,false,false,true,true],
    ![true,false,true,true,false,true,false,false],
    ![true,false,true,false,false,true,true,false]]

abbrev Cell := Fin 6 × Fin 8
abbrev T := {x : Cell // A x.1 x.2 = true}

def raw : Fin 6 → Fin 8 → Cell :=
  ![![(0,1),(1,6),(0,1),(0,1),(5,6),(1,2),(0,1),(4,3)],
    ![(0,1),(0,1),(0,5),(0,1),(4,0),(0,1),(0,1),(2,3)],
    ![(3,6),(4,5),(0,1),(1,7),(4,2),(0,1),(0,1),(0,1)],
    ![(0,1),(5,5),(0,1),(5,2),(0,1),(0,1),(2,0),(5,0)],
    ![(1,4),(0,1),(2,4),(0,7),(0,1),(2,1),(0,1),(0,1)],
    ![(3,7),(0,1),(3,3),(0,1),(0,1),(3,1),(0,4),(0,1)]]

theorem good : ∀ i j, A (raw i j).1 (raw i j).2 = true := by decide +kernel

def P (x : T) : T := ⟨raw x.val.1 x.val.2, good _ _⟩

def target (a b : T) : Cell := (a.val.1, b.val.2)

def load (Q : T → T) (z : Cell) := (univ.filter fun a : T => target a (Q a) = z).card

def holes (Q : T → T) :=
  (univ.filter fun z : Cell => A z.1 z.2 = false ∧ load Q z = 0).card

def ok (a b : T) : Bool := !A a.val.1 b.val.2 && !A b.val.1 a.val.2

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem paired : ∀ a : T, P (P a) = a ∧ A a.val.1 (P a).val.2 = false :=
  by decide +kernel

theorem missed : holes P = 3 := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3300000 in
theorem test : ∀ a : T, 2 ≤ load P (target a (P a)) →
    ∀ b : T, P a ≠ b → ok a b = true →
    ∀ c : T, c ≠ a → c ≠ b → ok (P a) c = true →
    (c = P b ∨ ok (P b) (P c) = true) →
    holes (splice P a b c) ≤ 3 →
    load P (target a (P a)) ≤ load (splice P a b c) (target a (P a)) := by
  decide +kernel

theorem impossible (Q : T → T)
    (hQ : ∀ a, Q (Q a) = a ∧ A a.val.1 (Q a).val.2 = false)
    (few : (univ.filter fun a : T => P a ≠ Q a).card ≤ 6)
    (bound : holes Q ≤ holes P)
    (z : Cell) (high : 2 ≤ load P z) (low : load Q z < load P z) : False := by
  obtain ⟨a, ha, ha'⟩ : ∃ a, target a (P a) = z ∧ P a ≠ Q a := by
    by_contra! h
    apply Nat.not_le.mpr low
    apply card_le_card
    intro a ha
    obtain ⟨_, he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _, (congrArg (target a) (h a he)).symm.trans he⟩
  subst z
  have qq := fun t => (hQ t).1
  have pp := fun t => (paired t).1
  have pn (t : T) : P t ≠ t := by
    intro eq
    have h := (paired t).2
    rw [eq, t.property] at h
    contradiction
  have qn (t : T) : Q t ≠ t := by
    intro eq
    have h := (hQ t).2
    rw [eq, t.property] at h
    contradiction
  have allow (t : T) : ok t (Q t) = true := by
    have e := (hQ (Q t)).2
    rw [qq] at e
    simp [ok, (hQ t).2, e]
  have eq := identify P Q pp pn qq qn few a (Q a) (Q (P a)) rfl rfl ha'
  have ca : Q (P a) ≠ a := by
    intro h
    exact ha' ((qq _).symm.trans (congrArg Q h))
  have cb : Q (P a) ≠ Q a := by
    intro h
    exact pn a ((qq _).symm.trans ((congrArg Q h).trans (qq _)))
  have tail : Q (P a) = P (Q a) ∨ ok (P (Q a)) (P (Q (P a))) = true := by
    by_cases h : Q (P a) = P (Q a)
    · exact Or.inl h
    right
    have ne : P (Q a) ≠ a := by
      intro e
      exact ha' ((congrArg P e.symm).trans (pp _))
    have ne' : P (Q a) ≠ P a := by
      intro e
      exact qn a ((pp _).symm.trans ((congrArg P e).trans (pp _)))
    have out : Q (P (Q a)) = P (Q (P a)) := by
      have h0 := congrFun eq (P (Q a))
      simpa only [splice, if_neg ne, if_neg (pn (Q a)), if_neg ne', if_neg (Ne.symm h),
        if_true] using h0
    rw [← out]
    exact allow _
  have htest := test a high (Q a) ha' (allow a) (Q (P a)) ca cb (allow _) tail
  rw [← eq] at htest
  exact (Nat.not_le.mpr low) (htest (by rwa [missed] at bound))

end ThreeFlipTrap

theorem not_bipartite_rectangle_three_step :
    ¬ (∀ (m n : ℕ), 0 < m → 0 < n → ∀ A : Fin m → Fin n → Bool,
    (∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = n) →
    (∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = m) →
    let T := {x : Fin m × Fin n // A x.1 x.2 = true}
    let valid := fun P : T → T =>
      ∀ a, P (P a) = a ∧ A a.val.1 (P a).val.2 = false
    let load := fun (P : T → T) (z : Fin m × Fin n) =>
      (Finset.univ.filter (fun a : T => (a.val.1, (P a).val.2) = z)).card
    let holes := fun P : T → T =>
      (Finset.univ.filter (fun z : Fin m × Fin n => A z.1 z.2 = false ∧ load P z = 0)).card
    ∀ P : T → T, valid P → 0 < holes P →
    ∃ Q : T → T, valid Q ∧
      (Finset.univ.filter (fun a : T => P a ≠ Q a)).card ≤ 6 ∧
      holes Q ≤ holes P ∧ ∃ z, 2 ≤ load P z ∧ load Q z < load P z) := by
  intro claim
  have ex := claim 6 8 (by decide) (by decide) ThreeFlipTrap.A
    (by decide +kernel) (by decide +kernel) ThreeFlipTrap.P ThreeFlipTrap.paired
    (show 0 < ThreeFlipTrap.holes ThreeFlipTrap.P by rw [ThreeFlipTrap.missed]; decide)
  obtain ⟨Q,hQ,few,bound,z,high,low⟩ := ex
  exact ThreeFlipTrap.impossible Q hQ few bound z high low
