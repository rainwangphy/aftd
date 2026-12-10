import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F

/-!
# matroid_hidden_anchored_balanced_randomized_linear

Topic: algorithms   Node: d12f026b7366

Provenance: helper lemma. Intermediate question for the hidden-class restriction of OP-1998 (arXiv:2611.23624), with a supplied named transversal and a bounded positive multiplicity ratio.

For any fixed multiplicity ratio R, there is a uniform constant C and a finite uniform distribution over deterministic raw-oracle trees of depth at most C(k+t), accepting with probability at least two thirds every fully colored t-row assignment for which each class contains at most R times the average number t/k of rows, and rejecting with probability one every assignment containing a hole. Fully colored assignments outside this balance promise are unrestricted. A raw query tests whether at most one entire anchored color class is contained in it.
-/

namespace HiddenAnchoredBalanced
open ColoopLogLog ColoopLogLog.Prog

/-- the raw oracle of an assignment -/
def raw {k t : ℕ} (g : Fin t → Option (Fin k)) (Q : Finset (Fin k ⊕ Fin t)) : Bool :=
  decide ((Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
    ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1)

theorem raw_spec {k t : ℕ} (g : Fin t → Option (Fin k)) (Q : Finset (Fin k ⊕ Fin t)) :
    raw g Q = true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1 := by
  simp [raw]

theorem raw_eq {k t : ℕ} (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (ho : ∀ Q, o Q = true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1) : o = raw g := by
  funext Q
  rw [Bool.eq_iff_iff, ho Q, raw_spec]

theorem hole_invisible {k t : ℕ}
    (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (ho : ∀ Q, o Q = true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ i : Fin t, g i = some a → Sum.inr i ∈ Q).card ≤ 1)
    (i : Fin t) (hi : g i = none) (Q : Finset (Fin k ⊕ Fin t)) :
    o (insert (Sum.inr i) Q) = o Q := by
  have key : (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ insert (Sum.inr i) Q ∧
      ∀ j : Fin t, g j = some a → Sum.inr j ∈ insert (Sum.inr i) Q) =
      (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
      ∀ j : Fin t, g j = some a → Sum.inr j ∈ Q) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      reduceCtorEq, false_or, Sum.inr.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      rcases h2 j hj with h | h
      · rw [h, hi] at hj; exact absurd hj (by simp)
      · exact h
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj => Or.inr (h2 j hj)⟩
  have h1 := ho (insert (Sum.inr i) Q)
  have h2 := ho Q
  rw [key] at h1
  exact Bool.eq_iff_iff.2 (h1.trans h2.symm)

/-- anchors `A`, tested rows `S`: the query holding the anchors of `A` and every row outside `S`.
Its honest answer is true iff `S` meets all colours of `A` but at most one. -/
def Qr {k t : ℕ} (A : Finset (Fin k)) (S : Finset (Fin t)) : Finset (Fin k ⊕ Fin t) :=
  A.image Sum.inl ∪ (Finset.univ \ S).image Sum.inr

theorem Qr_erase {k t : ℕ} (A : Finset (Fin k)) (S : Finset (Fin t)) (r : Fin t) (hr : r ∈ S) :
    Qr A (S.erase r) = insert (Sum.inr r) (Qr A S) := by
  ext z
  cases z with
  | inl a => simp [Qr]
  | inr j =>
    simp only [Qr, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Sum.inr.injEq,
      exists_eq_right, false_or, Finset.mem_insert]
    by_cases h : j = r
    · subst h; simp
    · simp [h]

def toTree {α : Type} : Prog α Bool → MatroidIndepQueryTree α
  | .ret b => .leaf b
  | .ask T f => .query T (toTree (f false)) (toTree (f true))

theorem eval_toTree {α : Type} (o : Finset α → Bool) (p : Prog α Bool) :
    (toTree p).eval o = p.val o := by
  induction p with
  | ret b => rfl
  | ask T f ih =>
    simp only [toTree, MatroidIndepQueryTree.eval, val]
    cases h : o T <;> simp [ih]

theorem depth_toTree_trunc {α : Type} :
    ∀ (b : ℕ) (p : Prog α Bool), (toTree (trunc b p)).depth ≤ b := by
  intro b
  induction b with
  | zero =>
    intro p; cases p with
    | ret x => simp [trunc, toTree, MatroidIndepQueryTree.depth]
    | ask T f => simp [trunc, toTree, MatroidIndepQueryTree.depth]
  | succ b ih =>
    intro p; cases p with
    | ret x => simp [trunc, toTree, MatroidIndepQueryTree.depth]
    | ask T f =>
      simp only [trunc, toTree, MatroidIndepQueryTree.depth]
      have := ih (f false); have := ih (f true); omega

theorem val_trunc_true {α : Type} (σ : Finset α → Bool) :
    ∀ (b : ℕ) (p : Prog α Bool), (trunc b p).val σ = true → p.val σ = true := by
  intro b
  induction b with
  | zero =>
    intro p hp
    cases p with
    | ret x => exact hp
    | ask T f => simp [trunc, val] at hp
  | succ b ih =>
    intro p hp
    cases p with
    | ret x => exact hp
    | ask T f =>
      simp only [trunc, val] at hp ⊢
      exact ih _ hp

/-- the verification phase: for every row `r` of the list, ask the two queries of its
claimed certificate `(A, S)` and insist on the answers true (on `S`) and false (on `S \ {r}`). -/
def verify {k t : ℕ} (c : Fin t → Finset (Fin k) × Finset (Fin t)) :
    List (Fin t) → Prog (Fin k ⊕ Fin t) Bool
  | [] => .ret true
  | r :: rs => .ask (Qr (c r).1 (c r).2) fun b1 =>
      .ask (Qr (c r).1 ((c r).2.erase r)) fun b2 =>
        if b1 = true ∧ b2 = false then verify c rs else .ret false

theorem verify_val {k t : ℕ} (c : Fin t → Finset (Fin k) × Finset (Fin t))
    (o : Finset (Fin k ⊕ Fin t) → Bool) (l : List (Fin t)) :
    (verify c l).val o = true ↔ ∀ r ∈ l, o (Qr (c r).1 (c r).2) = true ∧
      o (Qr (c r).1 ((c r).2.erase r)) = false := by
  induction l with
  | nil => simp [verify, val]
  | cons r rs ih =>
    simp only [verify, val, List.mem_cons, forall_eq_or_imp]
    cases h1 : o (Qr (c r).1 (c r).2) <;> cases h2 : o (Qr (c r).1 ((c r).2.erase r)) <;>
      simp [ih, val]

theorem verify_cost {k t : ℕ} (c : Fin t → Finset (Fin k) × Finset (Fin t))
    (o : Finset (Fin k ⊕ Fin t) → Bool) (l : List (Fin t)) :
    (verify c l).cost o ≤ 2 * l.length := by
  induction l with
  | nil => simp [verify, cost]
  | cons r rs ih =>
    simp only [verify, cost, List.length_cons]
    split
    · omega
    · simp only [cost]; omega

theorem verify_sound {k t : ℕ} (g : Fin t → Option (Fin k))
    (c : Fin t → Finset (Fin k) × Finset (Fin t))
    (h : (verify c (List.finRange t)).val (raw g) = true) : ∀ r, g r ≠ none := by
  intro r hr
  rw [verify_val] at h
  obtain ⟨h1, h2⟩ := h r (List.mem_finRange r)
  by_cases hmem : r ∈ (c r).2
  · rw [Qr_erase _ _ _ hmem, hole_invisible g (raw g) (raw_spec g) r hr, h1] at h2
    exact absurd h2 (by simp)
  · rw [Finset.erase_eq_of_notMem hmem, h1] at h2
    exact absurd h2 (by simp)

/-- What is left to prove after the reduction: on the honest oracle of a balanced fully coloured
assignment, two thirds of the seeds give a search that stays within `C (k+t)` queries and
returns, for every row, a certificate `(A, S)` with honest answers true on `S`, false on
`S \ {r}`. Holes and adversarial oracles no longer appear. -/
def SearchExists (R C : ℕ) : Prop :=
  ∀ k t : ℕ, 2 ≤ k → ∃ (N : ℕ) (_ : 0 < N)
    (srch : Fin N → Prog (Fin k ⊕ Fin t) (Fin t → Finset (Fin k) × Finset (Fin t))),
    ∀ g : Fin t → Option (Fin k), (∀ i, g i ≠ none) →
      (∀ a, k * (Finset.univ.filter fun i => g i = some a).card ≤ R * t) →
      2 * N ≤ 3 * (Finset.univ.filter fun s : Fin N =>
        (srch s).cost (raw g) ≤ C * (k + t) ∧
        ∀ r, raw g (Qr ((srch s).val (raw g) r).1 ((srch s).val (raw g) r).2) = true ∧
          raw g (Qr ((srch s).val (raw g) r).1 (((srch s).val (raw g) r).2.erase r)) = false).card

theorem reduction (R C : ℕ) (H : SearchExists R C) :
    ∀ (k t : ℕ), 2 ≤ k →
      ∃ (N : ℕ) (hN : 0 < N) (T : Fin N → MatroidIndepQueryTree (Fin k ⊕ Fin t)),
        (∀ i, (T i).depth ≤ (C + 2)*(k+t)) ∧
        ∀ (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool),
          (∀ Q, o Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
            ∀ i : Fin t, g i=some a → Sum.inr i ∈ Q).card ≤ 1) →
          (((∀ i, g i ≠ none) ∧
            (∀ a, k*(Finset.univ.filter fun i => g i=some a).card ≤ R*t)) →
            2*N ≤ 3*(Finset.univ.filter fun i : Fin N => (T i).eval o=true).card) ∧
          ((∃ i, g i=none) → ∀ i, (T i).eval o=false) := by
  intro k t hk
  obtain ⟨N, hN, srch, hs⟩ := H k t hk
  refine ⟨N, hN, fun s => toTree (trunc ((C + 2) * (k + t))
    ((srch s).bind fun c => verify c (List.finRange t))), fun i => depth_toTree_trunc _ _, ?_⟩
  intro g o ho
  have ho' := raw_eq g o ho
  subst ho'
  constructor
  · rintro ⟨hcol, hbal⟩
    refine le_trans (hs g hcol hbal) (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_))
    intro s hsm
    rw [Finset.mem_filter] at hsm ⊢
    obtain ⟨-, hcost, hcert⟩ := hsm
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [eval_toTree, val_trunc, val_bind, verify_val]
    · exact fun r _ => hcert r
    · rw [cost_bind]
      have := verify_cost ((srch s).val (raw g)) (raw g) (List.finRange t)
      rw [List.length_finRange] at this
      nlinarith
  · rintro ⟨i, hi⟩ s
    by_contra hne
    rw [Bool.not_eq_false, eval_toTree] at hne
    have h1 := val_trunc_true _ _ _ hne
    rw [val_bind] at h1
    exact verify_sound g _ h1 i hi

end HiddenAnchoredBalanced

namespace HiddenAnchoredBalanced
open ColoopLogLog ColoopLogLog.Prog
open Classical

variable {k t : ℕ}

theorem mem_Qr_inl (A : Finset (Fin k)) (S : Finset (Fin t)) (a : Fin k) :
    Sum.inl a ∈ Qr A S ↔ a ∈ A := by simp [Qr]

theorem mem_Qr_inr (A : Finset (Fin k)) (S : Finset (Fin t)) (i : Fin t) :
    Sum.inr i ∈ Qr A S ↔ i ∉ S := by simp [Qr]

/-- honest oracle of a full colouring -/
def rawc (col : Fin t → Fin k) : Finset (Fin k ⊕ Fin t) → Bool := raw (fun i => some (col i))

theorem rawc_Qr (col : Fin t → Fin k) (A : Finset (Fin k)) (S : Finset (Fin t)) :
    rawc col (Qr A S) = true ↔ (A \ S.image col).card ≤ 1 := by
  rw [rawc, raw_spec]
  have h : ∀ F : Finset (Fin k), F = A \ S.image col →
      (F.card ≤ 1 ↔ (A \ S.image col).card ≤ 1) := by rintro _ rfl; rfl
  apply h
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Qr_inl, mem_Qr_inr,
    Option.some.injEq, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨ha, h⟩; exact ⟨ha, fun ⟨i, hi, hc⟩ => h i hc hi⟩
  · rintro ⟨ha, h⟩; exact ⟨ha, fun i hc hi => h ⟨i, hi, hc⟩⟩

theorem label_test (col : Fin t → Fin k) (x a : Fin k) (S : Finset (Fin t))
    (hx : x ∉ S.image col) (hax : a ≠ x) :
    rawc col (Qr {a, x} S) = true ↔ a ∈ S.image col := by
  rw [rawc_Qr]
  constructor
  · intro h
    by_contra hna
    have : ({a, x} : Finset (Fin k)) \ S.image col = {a, x} := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro b hb
      rw [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb <;> rw [hb] <;> assumption
    rw [this, Finset.card_pair hax] at h
    omega
  · intro ha
    refine le_trans (Finset.card_le_card (t := {x}) ?_) (by simp)
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hb
    obtain ⟨hb1 | hb1, hb2⟩ := hb
    · rw [hb1] at hb2; exact absurd ha hb2
    · rw [hb1]; exact Finset.mem_singleton_self _

theorem pivot_test (col : Fin t → Fin k) (x : Fin k) (S : Finset (Fin t)) (r : Fin t)
    (hr : r ∈ S) (hx : x ∉ S.image col) :
    rawc col (Qr (insert x (S.image col)) (S.erase r)) = true ↔
      col r ∈ (S.erase r).image col := by
  rw [rawc_Qr]
  constructor
  · intro h
    by_contra hn
    have hsub : ({x, col r} : Finset (Fin k)) ⊆
        insert x (S.image col) \ (S.erase r).image col := by
      intro b hb
      rw [Finset.mem_insert, Finset.mem_singleton] at hb
      rw [Finset.mem_sdiff]
      rcases hb with hb | hb
      · rw [hb]
        exact ⟨Finset.mem_insert_self _ _,
          fun hb' => hx (Finset.image_subset_image (Finset.erase_subset _ _) hb')⟩
      · rw [hb]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem col hr), hn⟩
    have hne : x ≠ col r := fun e => hx (e ▸ Finset.mem_image_of_mem col hr)
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    omega
  · intro hc
    refine le_trans (Finset.card_le_card (t := {x}) ?_) (by simp)
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_insert] at hb
    obtain ⟨hb1 | hb1, hb2⟩ := hb
    · rw [hb1]; exact Finset.mem_singleton_self _
    · exfalso
      rw [Finset.mem_image] at hb1
      obtain ⟨r2, hr2, hr2c⟩ := hb1
      by_cases e : r2 = r
      · rw [← hr2c, e] at hb2; exact hb2 hc
      · exact hb2 (hr2c ▸ Finset.mem_image_of_mem col (Finset.mem_erase.2 ⟨e, hr2⟩))

theorem base_true (col : Fin t → Fin k) (x : Fin k) (S : Finset (Fin t)) :
    rawc col (Qr (insert x (S.image col)) S) = true := by
  rw [rawc_Qr]
  refine le_trans (Finset.card_le_card (t := {x}) ?_) (by simp)
  intro b hb
  rw [Finset.mem_sdiff, Finset.mem_insert] at hb
  obtain ⟨hb1 | hb1, hb2⟩ := hb
  · rw [hb1]; exact Finset.mem_singleton_self _
  · exact absurd hb1 hb2

def Valid (col : Fin t → Fin k) (r : Fin t) (c : Finset (Fin k) × Finset (Fin t)) : Prop :=
  rawc col (Qr c.1 c.2) = true ∧ rawc col (Qr c.1 (c.2.erase r)) = false

theorem valid_of_unique (col : Fin t → Fin k) (x : Fin k) (S : Finset (Fin t)) (r : Fin t)
    (hr : r ∈ S) (hx : x ∉ S.image col) (hn : col r ∉ (S.erase r).image col) :
    Valid col r (insert x (S.image col), S) :=
  ⟨base_true col x S, Bool.eq_false_iff.2 (fun h => hn ((pivot_test col x S r hr hx).1 h))⟩

def filterP {α β : Type} (q : β → Finset α) : List β → Prog α (List β)
  | [] => .ret []
  | b :: bs => .ask (q b) fun ans =>
      (filterP q bs).bind fun l => .ret (if ans = true then b :: l else l)

theorem filterP_val {α β : Type} (o : Finset α → Bool) (q : β → Finset α) (l : List β) :
    (filterP q l).val o = l.filter (fun b => o (q b)) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [filterP, val, val_bind, ih]
    cases h : o (q b) <;> simp [h]

theorem filterP_cost {α β : Type} (o : Finset α → Bool) (q : β → Finset α) (l : List β) :
    (filterP q l).cost o = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [filterP, cost, cost_bind, ih, List.length_cons]
    omega

noncomputable def process (x : Fin k) (sp : ℕ → Fin t → Bool) :
    ℕ → ℕ → Finset (Fin t) → Finset (Fin k) →
      Prog (Fin k ⊕ Fin t) (Fin t → Finset (Fin k) × Finset (Fin t))
  | 0, _, _, _ => .ret fun _ => (∅, ∅)
  | f + 1, j, S, L =>
    if S = ∅ then .ret fun _ => (∅, ∅) else
    (filterP (fun a => Qr {a, x} S) L.toList).bind fun ls =>
    (filterP (fun r => Qr (insert x ls.toFinset) (S.erase r)) S.toList).bind fun rest =>
    (process x sp f (j + 1) (rest.toFinset.filter fun r => sp j r = true) ls.toFinset).bind
      fun c1 =>
    (process x sp f (j + 1) (rest.toFinset.filter fun r => sp j r = false) ls.toFinset).bind
      fun c0 =>
    .ret fun r => if r ∈ rest.toFinset then (if sp j r = true then c1 r else c0 r)
      else (insert x ls.toFinset, S)

noncomputable def restS (col : Fin t → Fin k) (S : Finset (Fin t)) : Finset (Fin t) :=
  S.filter fun r => col r ∈ (S.erase r).image col

noncomputable def XX (col : Fin t → Fin k) (sp : ℕ → Fin t → Bool) :
    ℕ → ℕ → Finset (Fin t) → ℕ
  | 0, _, _ => 0
  | f + 1, j, S => (restS col S).card +
      XX col sp f (j + 1) ((restS col S).filter fun r => sp j r = true) +
      XX col sp f (j + 1) ((restS col S).filter fun r => sp j r = false)

def PP (col : Fin t → Fin k) (sp : ℕ → Fin t → Bool) : ℕ → ℕ → Fin t → Finset (Fin t) → Prop
  | 0, _, _, _ => True
  | f + 1, j, r, S => ∃ r' ∈ S, r' ≠ r ∧ col r' = col r ∧
      ∀ l, j ≤ l → l < j + f → sp l r' = sp l r

theorem PP_step (col : Fin t → Fin k) (sp : ℕ → Fin t → Bool) (f j : ℕ) (r : Fin t)
    (S S' : Finset (Fin t)) (hrest : r ∈ restS col S) (hsub : S' ⊆ S)
    (hcoh : ∀ r' ∈ S', sp j r' = sp j r) (h : PP col sp f (j + 1) r S') :
    PP col sp (f + 1) j r S := by
  cases f with
  | zero =>
    rw [restS, Finset.mem_filter, Finset.mem_image] at hrest
    obtain ⟨-, r', hr', hc⟩ := hrest
    rw [Finset.mem_erase] at hr'
    exact ⟨r', hr'.2, hr'.1, hc, fun l h1 h2 => by have h3 : l < j := h2; omega⟩
  | succ f =>
    obtain ⟨r', hr', hne, hc, hl⟩ := h
    refine ⟨r', hsub hr', hne, hc, fun l h1 h2 => ?_⟩
    by_cases e : l = j
    · rw [e]; exact hcoh r' hr'
    · exact hl l (by omega) (by omega)

theorem process_spec (col : Fin t → Fin k) (x : Fin k) (sp : ℕ → Fin t → Bool) :
    ∀ (f j : ℕ) (S : Finset (Fin t)) (L : Finset (Fin k)), x ∉ L → S.image col ⊆ L →
      (process x sp f j S L).cost (rawc col) ≤ L.card + 3 * S.card + 5 * XX col sp f j S ∧
      ∀ r ∈ S, Valid col r ((process x sp f j S L).val (rawc col) r) ∨ PP col sp f j r S := by
  intro f
  induction f with
  | zero =>
    intro j S L _ _
    exact ⟨by simp [process, cost], fun r _ => Or.inr trivial⟩
  | succ f ih =>
    intro j S L hxL hSL
    by_cases hS : S = ∅
    · subst hS
      simp [process, cost]
    · have hx : x ∉ S.image col := fun h => hxL (hSL h)
      have e1 : ((filterP (fun a => Qr {a, x} S) L.toList).val (rawc col)).toFinset =
          S.image col := by
        rw [filterP_val]
        ext a
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList]
        constructor
        · rintro ⟨haL, h⟩
          exact (label_test col x a S hx (fun e => hxL (e ▸ haL))).1 h
        · intro ha
          exact ⟨hSL ha, (label_test col x a S hx (fun e => hx (e ▸ ha))).2 ha⟩
      have e2 : ((filterP (fun r => Qr (insert x (S.image col)) (S.erase r)) S.toList).val
          (rawc col)).toFinset = restS col S := by
        rw [filterP_val]
        ext r
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, restS,
          Finset.mem_filter]
        constructor
        · rintro ⟨hr, h⟩; exact ⟨hr, (pivot_test col x S r hr hx).1 h⟩
        · rintro ⟨hr, h⟩; exact ⟨hr, (pivot_test col x S r hr hx).2 h⟩
      simp only [process, if_neg hS, val_bind, cost_bind, val, cost, filterP_cost,
        Finset.length_toList, e1, e2]
      have hsub1 : ((restS col S).filter fun r => sp j r = true) ⊆ S :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hsub0 : ((restS col S).filter fun r => sp j r = false) ⊆ S :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      obtain ⟨c1, v1⟩ := ih (j + 1) ((restS col S).filter fun r => sp j r = true) (S.image col)
        hx (Finset.image_subset_image hsub1)
      obtain ⟨c0, v0⟩ := ih (j + 1) ((restS col S).filter fun r => sp j r = false) (S.image col)
        hx (Finset.image_subset_image hsub0)
      constructor
      · have hI : (S.image col).card ≤ S.card := Finset.card_image_le
        have hd : Disjoint ((restS col S).filter fun r => sp j r = true)
            ((restS col S).filter fun r => sp j r = false) := by
          rw [Finset.disjoint_left]
          intro r h1 h0
          rw [Finset.mem_filter] at h1 h0
          rw [h1.2] at h0
          exact absurd h0.2 (by simp)
        have hu := Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset (fun r => sp j r = true) (restS col S))
          (Finset.filter_subset (fun r => sp j r = false) (restS col S)))
        rw [Finset.card_union_of_disjoint hd] at hu
        have hXX : XX col sp (f + 1) j S = (restS col S).card +
            XX col sp f (j + 1) ((restS col S).filter fun r => sp j r = true) +
            XX col sp f (j + 1) ((restS col S).filter fun r => sp j r = false) := rfl
        omega
      · intro r hr
        by_cases hrr : r ∈ restS col S
        · rw [if_pos hrr]
          cases hb : sp j r
          · simp only [Bool.false_eq_true, if_false]
            rcases v0 r (Finset.mem_filter.2 ⟨hrr, hb⟩) with h | h
            · exact Or.inl h
            · refine Or.inr (PP_step col sp f j r S _ hrr hsub0 (fun r' hr' => ?_) h)
              rw [hb]; exact (Finset.mem_filter.1 hr').2
          · simp only [if_true]
            rcases v1 r (Finset.mem_filter.2 ⟨hrr, hb⟩) with h | h
            · exact Or.inl h
            · refine Or.inr (PP_step col sp f j r S _ hrr hsub1 (fun r' hr' => ?_) h)
              rw [hb]; exact (Finset.mem_filter.1 hr').2
        · rw [if_neg hrr]
          exact Or.inl (valid_of_unique col x S r hr hx
            (fun h => hrr (Finset.mem_filter.2 ⟨hr, h⟩)))

end HiddenAnchoredBalanced

namespace HiddenAnchoredBalanced
open ColoopLogLog ColoopLogLog.Prog
open Classical

variable {k t : ℕ}

theorem PP_one (col : Fin t → Fin k) (sp : ℕ → Fin t → Bool) (j : ℕ) (r : Fin t)
    (S : Finset (Fin t)) (hrest : r ∈ restS col S) : PP col sp 1 j r S := by
  rw [restS, Finset.mem_filter, Finset.mem_image] at hrest
  obtain ⟨-, r', hr', hc⟩ := hrest
  rw [Finset.mem_erase] at hr'
  exact ⟨r', hr'.2, hr'.1, hc, fun l h1 h2 => by have h3 : l < j := h2; omega⟩

theorem XX_le (col : Fin t → Fin k) (sp : ℕ → Fin t → Bool) :
    ∀ (f j : ℕ) (S : Finset (Fin t)), XX col sp f j S ≤
      ∑ i ∈ Finset.range f, (S.filter fun r => PP col sp (i + 1) j r S).card := by
  intro f
  induction f with
  | zero => intro j S; simp [XX]
  | succ f ih =>
    intro j S
    rw [Finset.sum_range_succ']
    have h1 := ih (j + 1) ((restS col S).filter fun r => sp j r = true)
    have h0 := ih (j + 1) ((restS col S).filter fun r => sp j r = false)
    have hr : (restS col S).card ≤ (S.filter fun r => PP col sp (0 + 1) j r S).card :=
      Finset.card_le_card (fun r hr =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1, PP_one col sp j r S hr⟩)
    have hstep : ∀ i,
        (((restS col S).filter fun r => sp j r = true).filter fun r =>
          PP col sp (i + 1) (j + 1) r ((restS col S).filter fun r => sp j r = true)).card +
        (((restS col S).filter fun r => sp j r = false).filter fun r =>
          PP col sp (i + 1) (j + 1) r ((restS col S).filter fun r => sp j r = false)).card ≤
        (S.filter fun r => PP col sp (i + 1 + 1) j r S).card := by
      intro i
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro r hr
        rw [Finset.mem_union] at hr
        rcases hr with hr | hr
        · obtain ⟨hrS, hP⟩ := Finset.mem_filter.1 hr
          obtain ⟨hrr, hb⟩ := Finset.mem_filter.1 hrS
          refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hrr).1,
            PP_step col sp (i + 1) j r S _ hrr
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
              (fun r' hr' => ?_) hP⟩
          rw [hb]; exact (Finset.mem_filter.1 hr').2
        · obtain ⟨hrS, hP⟩ := Finset.mem_filter.1 hr
          obtain ⟨hrr, hb⟩ := Finset.mem_filter.1 hrS
          refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hrr).1,
            PP_step col sp (i + 1) j r S _ hrr
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
              (fun r' hr' => ?_) hP⟩
          rw [hb]; exact (Finset.mem_filter.1 hr').2
      · rw [Finset.disjoint_left]
        intro r ha hb
        have ha' := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
        have hb' := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2
        rw [ha'] at hb'
        exact absurd hb' (by simp)
    have hs := Finset.sum_le_sum (s := Finset.range f) (fun i _ => hstep i)
    rw [Finset.sum_add_distrib] at hs
    have hXX : XX col sp (f + 1) j S = (restS col S).card +
        XX col sp f (j + 1) ((restS col S).filter fun r => sp j r = true) +
        XX col sp f (j + 1) ((restS col S).filter fun r => sp j r = false) := rfl
    omega

/-- rows whose colour is neither of the two sacrificed colours -/
noncomputable def Wc (col : Fin t → Fin k) (x y : Fin k) : Finset (Fin t) :=
  Finset.univ.filter fun r => ¬ (col r = x ∨ col r = y)

noncomputable def L0 (x y : Fin k) : Finset (Fin k) := (Finset.univ.erase x).erase y

noncomputable def rootP (x y : Fin k) (sp : ℕ → Fin t → Bool) (D : ℕ) (W : Finset (Fin t))
    {M : ℕ} (h0 : Fin t → Fin M) :
    List (Fin M) → Prog (Fin k ⊕ Fin t) (Fin t → Finset (Fin k) × Finset (Fin t))
  | [] => .ret fun r => ({x, y}, {r})
  | m :: ms => (process x sp D 0 (W.filter fun r => h0 r = m) (L0 x y)).bind fun c =>
      (rootP x y sp D W h0 ms).bind fun c' =>
        .ret fun r => if r ∈ W ∧ h0 r = m then c r else c' r

noncomputable def searchP (x y : Fin k) (sp : ℕ → Fin t → Bool) (D : ℕ)
    {M : ℕ} (h0 : Fin t → Fin M) :
    Prog (Fin k ⊕ Fin t) (Fin t → Finset (Fin k) × Finset (Fin t)) :=
  (filterP (fun r : Fin t => Qr ({x, y} : Finset (Fin k)) ({r} : Finset (Fin t)))
    (List.finRange t)).bind fun pl =>
    rootP x y sp D (Finset.univ.filter fun r => r ∉ pl.toFinset) h0 (List.finRange M)

theorem root_spec (col : Fin t → Fin k) (x y : Fin k) (sp : ℕ → Fin t → Bool) (D : ℕ)
    {M : ℕ} (h0 : Fin t → Fin M) :
    ∀ ms : List (Fin M),
      (rootP x y sp D (Wc col x y) h0 ms).cost (rawc col) ≤
        (ms.map fun m => k + 3 * ((Wc col x y).filter fun r => h0 r = m).card +
          5 * XX col sp D 0 ((Wc col x y).filter fun r => h0 r = m)).sum ∧
      ∀ r, (r ∈ Wc col x y ∧ h0 r ∈ ms →
          Valid col r ((rootP x y sp D (Wc col x y) h0 ms).val (rawc col) r) ∨
            PP col sp D 0 r ((Wc col x y).filter fun r' => h0 r' = h0 r)) ∧
        (¬ (r ∈ Wc col x y ∧ h0 r ∈ ms) →
          (rootP x y sp D (Wc col x y) h0 ms).val (rawc col) r = ({x, y}, {r})) := by
  intro ms
  induction ms with
  | nil => simp [rootP, cost, val]
  | cons m ms ih =>
    have hxL : x ∉ L0 x y := by simp [L0]
    have hSL : ((Wc col x y).filter fun r => h0 r = m).image col ⊆ L0 x y := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
      have hw := (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
      rw [not_or] at hw
      simp [L0, hw.1, hw.2]
    obtain ⟨pc, pv⟩ := process_spec col x sp D 0 ((Wc col x y).filter fun r => h0 r = m)
      (L0 x y) hxL hSL
    have hL : (L0 x y).card ≤ k := by
      have := Finset.card_le_univ (L0 x y)
      rwa [Fintype.card_fin] at this
    simp only [rootP, val_bind, cost_bind, val, cost, List.map_cons, List.sum_cons]
    refine ⟨by omega, fun r => ?_⟩
    by_cases hm : r ∈ Wc col x y ∧ h0 r = m
    · rw [if_pos hm]
      refine ⟨fun _ => ?_, fun hneg => absurd ⟨hm.1, hm.2 ▸ List.mem_cons_self⟩ hneg⟩
      have := pv r (Finset.mem_filter.2 hm)
      rw [hm.2]
      exact this
    · rw [if_neg hm]
      refine ⟨fun hW => (ih.2 r).1 ⟨hW.1, ?_⟩,
        fun hneg => (ih.2 r).2 (fun hW => hneg ⟨hW.1, List.mem_cons_of_mem _ hW.2⟩)⟩
      rcases List.mem_cons.1 hW.2 with h | h
      · exact absurd ⟨hW.1, h⟩ hm
      · exact h

theorem p_test (col : Fin t → Fin k) (x y : Fin k) (hxy : x ≠ y) (r : Fin t) :
    rawc col (Qr ({x, y} : Finset (Fin k)) ({r} : Finset (Fin t))) = true ↔
      (col r = x ∨ col r = y) := by
  rw [rawc_Qr, Finset.image_singleton]
  constructor
  · intro h
    by_contra hn
    rw [not_or] at hn
    have : ({x, y} : Finset (Fin k)) \ {col r} = {x, y} := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_singleton_right,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [this, Finset.card_pair hxy] at h
    omega
  · intro h
    have hsub : ({x, y} : Finset (Fin k)) \ {col r} ⊆ ({x, y} : Finset (Fin k)).erase (col r) := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
      exact Finset.mem_erase.2 ⟨hb.2, hb.1⟩
    have hc := Finset.card_le_card hsub
    have hmem : col r ∈ ({x, y} : Finset (Fin k)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; exact h
    rw [Finset.card_erase_of_mem hmem, Finset.card_pair hxy] at hc
    omega

theorem search_spec (col : Fin t → Fin k) (x y : Fin k) (hxy : x ≠ y) (sp : ℕ → Fin t → Bool)
    (D : ℕ) {M : ℕ} (h0 : Fin t → Fin M) :
    (searchP x y sp D h0).cost (rawc col) ≤ t +
      ∑ m : Fin M, (k + 3 * ((Wc col x y).filter fun r => h0 r = m).card +
          5 * XX col sp D 0 ((Wc col x y).filter fun r => h0 r = m)) ∧
    ∀ r, Valid col r ((searchP x y sp D h0).val (rawc col) r) ∨
      (r ∈ Wc col x y ∧ PP col sp D 0 r ((Wc col x y).filter fun r' => h0 r' = h0 r)) := by
  have eW : (Finset.univ.filter fun r : Fin t => r ∉
      ((filterP (fun r : Fin t => Qr ({x, y} : Finset (Fin k)) ({r} : Finset (Fin t)))
        (List.finRange t)).val (rawc col)).toFinset) = Wc col x y := by
    rw [filterP_val, Wc]
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, p_test col x y hxy r]
  obtain ⟨rc, rv⟩ := root_spec col x y sp D h0 (List.finRange M)
  simp only [searchP, val_bind, cost_bind, filterP_cost, List.length_finRange, eW]
  refine ⟨?_, fun r => ?_⟩
  · rw [Fin.sum_univ_def]
    omega
  · by_cases hr : r ∈ Wc col x y
    · rcases (rv r).1 ⟨hr, List.mem_finRange _⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hr, h⟩
    · left
      rw [(rv r).2 (fun h => hr h.1)]
      have hcr : col r = x ∨ col r = y := by
        by_contra hn
        exact hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)
      refine ⟨(p_test col x y hxy r).2 hcr, Bool.eq_false_iff.2 (fun h => ?_)⟩
      rw [rawc_Qr] at h
      simp only [Finset.erase_singleton, Finset.image_empty, Finset.sdiff_empty] at h
      rw [Finset.card_pair hxy] at h
      omega

/-- the collision count of a seed -/
noncomputable def Ysum (col : Fin t → Fin k) (x y : Fin k) (sp : ℕ → Fin t → Bool) (D : ℕ)
    {M : ℕ} (h0 : Fin t → Fin M) : ℕ :=
  ∑ m : Fin M, ∑ i ∈ Finset.range D,
    (((Wc col x y).filter fun r => h0 r = m).filter fun r =>
      PP col sp (i + 1) 0 r ((Wc col x y).filter fun r => h0 r = m)).card

theorem PP_mono (col : Fin t → Fin k) (sp : ℕ → Fin t → Bool) (f i j : ℕ) (r : Fin t)
    (S : Finset (Fin t)) (hi : i ≤ f) (h : PP col sp (f + 1) j r S) : PP col sp (i + 1) j r S := by
  obtain ⟨r', hr', hne, hc, hl⟩ := h
  exact ⟨r', hr', hne, hc, fun l h1 h2 => hl l h1 (by omega)⟩

theorem good_seed (col : Fin t → Fin k) (x y : Fin k) (hxy : x ≠ y) (sp : ℕ → Fin t → Bool)
    {M : ℕ} (h0 : Fin t → Fin M)
    (hY : Ysum col x y sp (6 * t + 1) h0 ≤ 6 * t) :
    (searchP x y sp (6 * t + 1) h0).cost (rawc col) ≤ 34 * t + M * k ∧
    ∀ r, Valid col r ((searchP x y sp (6 * t + 1) h0).val (rawc col) r) := by
  obtain ⟨sc, sv⟩ := search_spec col x y hxy sp (6 * t + 1) h0
  constructor
  · have h1 : ∑ m : Fin M, XX col sp (6 * t + 1) 0 ((Wc col x y).filter fun r => h0 r = m) ≤
        Ysum col x y sp (6 * t + 1) h0 :=
      Finset.sum_le_sum fun m _ => XX_le col sp (6 * t + 1) 0 _
    have h2 : ∑ m : Fin M, ((Wc col x y).filter fun r => h0 r = m).card = (Wc col x y).card :=
      (Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (h0 r))).symm
    have h3 : (Wc col x y).card ≤ t := by
      have := Finset.card_le_univ (Wc col x y)
      rwa [Fintype.card_fin] at this
    have h4 : ∑ m : Fin M, (k + 3 * ((Wc col x y).filter fun r => h0 r = m).card +
          5 * XX col sp (6 * t + 1) 0 ((Wc col x y).filter fun r => h0 r = m)) =
        M * k + 3 * ∑ m : Fin M, ((Wc col x y).filter fun r => h0 r = m).card +
          5 * ∑ m : Fin M, XX col sp (6 * t + 1) 0 ((Wc col x y).filter fun r => h0 r = m) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · intro r
    rcases sv r with h | ⟨hr, h⟩
    · exact h
    · exfalso
      have hmem : ∀ i ∈ Finset.range (6 * t + 1), 1 ≤
          (((Wc col x y).filter fun r' => h0 r' = h0 r).filter fun r' =>
            PP col sp (i + 1) 0 r' ((Wc col x y).filter fun r' => h0 r' = h0 r)).card := by
        intro i hi
        apply Finset.card_pos.2
        exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hr, rfl⟩,
          PP_mono col sp (6 * t) i 0 r _ (by have := Finset.mem_range.1 hi; omega) h⟩⟩
      have h5 := Finset.sum_le_sum hmem
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h5
      have h6 : (∑ i ∈ Finset.range (6 * t + 1),
          (((Wc col x y).filter fun r' => h0 r' = h0 r).filter fun r' =>
            PP col sp (i + 1) 0 r' ((Wc col x y).filter fun r' => h0 r' = h0 r)).card) ≤
          Ysum col x y sp (6 * t + 1) h0 :=
        Finset.single_le_sum (f := fun m : Fin M => ∑ i ∈ Finset.range (6 * t + 1),
          (((Wc col x y).filter fun r => h0 r = m).filter fun r =>
            PP col sp (i + 1) 0 r ((Wc col x y).filter fun r => h0 r = m)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (h0 r))
      omega

end HiddenAnchoredBalanced

namespace HiddenAnchoredBalanced
open ColoopLogLog ColoopLogLog.Prog
open Classical

variable {k t : ℕ}

abbrev Seed (t M D : ℕ) := (Fin t → Fin M) × (Fin D → Fin t → Bool)

def spOf {t D : ℕ} (b : Fin D → Fin t → Bool) : ℕ → Fin t → Bool :=
  fun l r => if h : l < D then b ⟨l, h⟩ r else false

def agree {t M D : ℕ} (i : ℕ) (r r' : Fin t) (ω : Seed t M D) : Prop :=
  ω.1 r' = ω.1 r ∧ ∀ l : Fin D, l.val < i → ω.2 l r' = ω.2 l r

noncomputable def mates (col : Fin t → Fin k) (r : Fin t) : Finset (Fin t) :=
  Finset.univ.filter fun r' => r' ≠ r ∧ col r' = col r

theorem geo (a : ℕ → ℕ) : ∀ D : ℕ, (∀ i, i + 1 < D → 2 * a (i + 1) ≤ a i) →
    ∑ i ∈ Finset.range D, a i ≤ 2 * a 0 := by
  have key : ∀ D : ℕ, (∀ i, i + 1 < D + 1 → 2 * a (i + 1) ≤ a i) →
      ∑ i ∈ Finset.range (D + 1), a i + a D ≤ 2 * a 0 := by
    intro D
    induction D with
    | zero =>
      intro _
      simp only [zero_add, Finset.sum_range_one]
      omega
    | succ D ih =>
      intro h
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := h D (by omega)
      rw [Finset.sum_range_succ]
      omega
  intro D h
  cases D with
  | zero => simp
  | succ D => have := key D h; omega

theorem cnt0 {t M D : ℕ} (r r' : Fin t) (hne : r' ≠ r) :
    M * (Finset.univ.filter fun ω : Seed t M D => agree 0 r r' ω).card ≤
      Fintype.card (Seed t M D) := by
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ.filter fun ω : Seed t M D => agree 0 r r' ω) ×ˢ
      (Finset.univ : Finset (Fin M)))
    (t := (Finset.univ : Finset (Seed t M D)))
    (fun p => (Function.update p.1.1 r' p.2, p.1.2))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    rw [mul_comm]
    exact h
  · rintro ⟨ω1, s1⟩ h1 ⟨ω2, s2⟩ h2 heq
    have a1 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 h1)).1).2.1
    have a2 := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 h2)).1).2.1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hu, hb⟩ := heq
    have hs : s1 = s2 := by
      have := congrFun hu r'
      simpa using this
    have h01 : ω1.1 = ω2.1 := by
      funext z
      by_cases hz : z = r'
      · have := congrFun hu r
        rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm] at this
        rw [hz, a1, a2, this]
      · have := congrFun hu z
        rwa [Function.update_of_ne hz, Function.update_of_ne hz] at this
    exact Prod.ext (Prod.ext h01 hb) hs

theorem cntS {t M D : ℕ} (r r' : Fin t) (hne : r' ≠ r) (i : ℕ) (hi : i < D) :
    2 * (Finset.univ.filter fun ω : Seed t M D => agree (i + 1) r r' ω).card ≤
      (Finset.univ.filter fun ω : Seed t M D => agree i r r' ω).card := by
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ.filter fun ω : Seed t M D => agree (i + 1) r r' ω) ×ˢ
      (Finset.univ : Finset Bool))
    (t := (Finset.univ.filter fun ω : Seed t M D => agree i r r' ω))
    (fun p => (p.1.1, Function.update p.1.2 ⟨i, hi⟩
      (Function.update (p.1.2 ⟨i, hi⟩) r' (xor p.2 (p.1.2 ⟨i, hi⟩ r))))) ?_ ?_
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h
    omega
  · rintro ⟨ω, c⟩ hp
    have hω := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).1).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hω.1, fun l hl => ?_⟩)
    have hl' : l ≠ ⟨i, hi⟩ := by
      intro e
      rw [e] at hl
      exact absurd hl (lt_irrefl i)
    simp only [Function.update_of_ne hl']
    exact hω.2 l (by omega)
  · rintro ⟨ω1, c1⟩ h1 ⟨ω2, c2⟩ h2 heq
    have a1 := ((Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 h1)).1).2).2
      ⟨i, hi⟩ (Nat.lt_succ_self i)
    have a2 := ((Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 h2)).1).2).2
      ⟨i, hi⟩ (Nat.lt_succ_self i)
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h01, hu⟩ := heq
    have hI := congrFun hu ⟨i, hi⟩
    simp only [Function.update_self] at hI
    have hr := congrFun hI r
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm] at hr
    have hx := congrFun hI r'
    simp only [Function.update_self] at hx
    rw [hr] at hx
    have hc : c1 = c2 := by
      generalize ω2.2 ⟨i, hi⟩ r = v at hx
      cases c1 <;> cases c2 <;> cases v <;> simp_all
    have h2eq : ω1.2 = ω2.2 := by
      funext l z
      by_cases hl : l = ⟨i, hi⟩
      · subst hl
        by_cases hz : z = r'
        · rw [hz, a1, a2, hr]
        · have := congrFun hI z
          rwa [Function.update_of_ne hz, Function.update_of_ne hz] at this
      · have := congrFun (congrFun hu l) z
        rwa [Function.update_of_ne hl, Function.update_of_ne hl] at this
    exact Prod.ext (Prod.ext h01 h2eq) hc

theorem ysum_le_T (col : Fin t → Fin k) (x y : Fin k) {M D : ℕ} (ω : Seed t M D) :
    Ysum col x y (spOf ω.2) D ω.1 ≤ ∑ i ∈ Finset.range D, ∑ r : Fin t,
      ∑ r' ∈ mates col r, if agree i r r' ω then 1 else 0 := by
  unfold Ysum
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  have hiD := Finset.mem_range.1 hi
  have e : ∑ m : Fin M, (((Wc col x y).filter fun r => ω.1 r = m).filter fun r =>
      PP col (spOf ω.2) (i + 1) 0 r ((Wc col x y).filter fun r => ω.1 r = m)).card =
      ((Wc col x y).filter fun r => PP col (spOf ω.2) (i + 1) 0 r
        ((Wc col x y).filter fun r' => ω.1 r' = ω.1 r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ω.1) (t := Finset.univ)
      (fun r _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hW, hm⟩, hP⟩
      exact ⟨⟨hW, by rw [hm]; exact hP⟩, hm⟩
    · rintro ⟨⟨hW, hP⟩, hm⟩
      exact ⟨⟨hW, hm⟩, by rw [hm] at hP; exact hP⟩
  rw [e, Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum (g := fun r => ∑ r' ∈ mates col r,
    if agree i r r' ω then 1 else 0) (fun r hr => ?_))
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  obtain ⟨hW, r', hr', hne, hc, hl⟩ := Finset.mem_filter.1 hr
  have hag : agree i r r' ω := by
    refine ⟨(Finset.mem_filter.1 hr').2, fun l hl' => ?_⟩
    have := hl l.val (Nat.zero_le _) (by omega)
    simpa [spOf, l.2] using this
  have hm : r' ∈ mates col r := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hc⟩
  calc 1 = (if agree i r r' ω then 1 else 0) := by rw [if_pos hag]
    _ ≤ ∑ r' ∈ mates col r, if agree i r r' ω then 1 else 0 :=
      Finset.single_le_sum (f := fun r' => if agree i r r' ω then 1 else 0)
        (fun _ _ => Nat.zero_le _) hm

noncomputable def Acnt (col : Fin t → Fin k) (M D : ℕ) (i : ℕ) : ℕ :=
  ∑ r : Fin t, ∑ r' ∈ mates col r,
    (Finset.univ.filter fun ω : Seed t M D => agree i r r' ω).card

theorem sum_ysum (col : Fin t → Fin k) (x y : Fin k) (M D : ℕ) (hM : 0 < M)
    (hcls : ∀ r, (mates col r).card ≤ M) :
    ∑ ω : Seed t M D, Ysum col x y (spOf ω.2) D ω.1 ≤ 2 * t * Fintype.card (Seed t M D) := by
  have h1 : ∑ ω : Seed t M D, Ysum col x y (spOf ω.2) D ω.1 ≤
      ∑ i ∈ Finset.range D, Acnt col M D i := by
    refine le_trans (Finset.sum_le_sum fun ω _ => ysum_le_T col x y ω) ?_
    rw [Finset.sum_comm]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    unfold Acnt
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r' _
    rw [Finset.card_filter]
  have h2 : ∀ i, i + 1 < D → 2 * Acnt col M D (i + 1) ≤ Acnt col M D i := by
    intro i hi
    unfold Acnt
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' hr' =>
      cntS r r' (Finset.mem_filter.1 hr').2.1 i (by omega)
  have h3 : M * Acnt col M D 0 ≤ M * (t * Fintype.card (Seed t M D)) := by
    unfold Acnt
    simp only [Finset.mul_sum]
    calc ∑ r : Fin t, ∑ r' ∈ mates col r,
          M * (Finset.univ.filter fun ω : Seed t M D => agree 0 r r' ω).card
        ≤ ∑ r : Fin t, ∑ r' ∈ mates col r, Fintype.card (Seed t M D) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' hr' =>
            cnt0 r r' (Finset.mem_filter.1 hr').2.1
      _ = ∑ r : Fin t, (mates col r).card * Fintype.card (Seed t M D) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r : Fin t, M * Fintype.card (Seed t M D) :=
          Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (hcls r)
      _ = M * (t * Fintype.card (Seed t M D)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have h4 := geo (Acnt col M D) D h2
  have h5 : Acnt col M D 0 ≤ t * Fintype.card (Seed t M D) := Nat.le_of_mul_le_mul_left h3 hM
  calc ∑ ω : Seed t M D, Ysum col x y (spOf ω.2) D ω.1
      ≤ ∑ i ∈ Finset.range D, Acnt col M D i := h1
    _ ≤ 2 * Acnt col M D 0 := h4
    _ ≤ 2 * (t * Fintype.card (Seed t M D)) := Nat.mul_le_mul_left 2 h5
    _ = 2 * t * Fintype.card (Seed t M D) := by ring

theorem markov (N t : ℕ) (Y : Fin N → ℕ) (h : ∑ s, Y s ≤ 2 * t * N) :
    2 * N ≤ 3 * (Finset.univ.filter fun s => Y s ≤ 6 * t).card := by
  have hsplit : (Finset.univ.filter fun s => Y s ≤ 6 * t).card +
      (Finset.univ.filter fun s => ¬ Y s ≤ 6 * t).card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun s => Y s ≤ 6 * t)
    simpa using this
  have hbad : (6 * t + 1) * (Finset.univ.filter fun s => ¬ Y s ≤ 6 * t).card ≤ ∑ s, Y s := by
    calc (6 * t + 1) * (Finset.univ.filter fun s => ¬ Y s ≤ 6 * t).card
        = ∑ s ∈ (Finset.univ.filter fun s => ¬ Y s ≤ 6 * t), (6 * t + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ (Finset.univ.filter fun s => ¬ Y s ≤ 6 * t), Y s :=
          Finset.sum_le_sum fun s hs => by
            have := (Finset.mem_filter.1 hs).2
            omega
      _ ≤ ∑ s, Y s := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hb2 := le_trans hbad h
  generalize (Finset.univ.filter fun s => ¬ Y s ≤ 6 * t).card = B at hsplit hb2
  generalize (Finset.univ.filter fun s => Y s ≤ 6 * t).card = Gd at hsplit ⊢
  have hB : 3 * B ≤ N := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp at hb2
      omega
    · have h6 : 6 * t * B ≤ 2 * t * N := le_trans (Nat.mul_le_mul_right B (by omega)) hb2
      have h7 : t * (3 * B) ≤ t * N := by nlinarith
      exact Nat.le_of_mul_le_mul_left h7 ht
  omega

theorem search_exists (R : ℕ) : SearchExists R (R + 34) := by
  intro k t hk
  have hk0 : 0 < k := by omega
  let e := (Fintype.equivFin (Seed t (R * t / k + 1) (6 * t + 1))).symm
  refine ⟨Fintype.card (Seed t (R * t / k + 1) (6 * t + 1)),
    Fintype.card_pos_iff.2 ⟨(fun _ => ⟨0, Nat.succ_pos _⟩, fun _ _ => false)⟩,
    fun s => searchP (⟨0, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin k) (spOf (e s).2) (6 * t + 1)
      (e s).1, ?_⟩
  intro g hg hb
  choose col hcol using fun i => Option.ne_none_iff_exists'.1 (hg i)
  obtain rfl : g = fun i => some (col i) := funext hcol
  have hxy : (⟨0, by omega⟩ : Fin k) ≠ (⟨1, by omega⟩ : Fin k) := by
    intro h; simp [Fin.ext_iff] at h
  have hcls : ∀ r, (mates col r).card ≤ R * t / k + 1 := by
    intro r
    have h1 := hb (col r)
    rw [mul_comm] at h1
    have h3 := (Nat.le_div_iff_mul_le hk0).2 h1
    refine le_trans (Finset.card_le_card ?_) (le_trans h3 (Nat.le_succ _))
    intro r' hr'
    rw [mates, Finset.mem_filter] at hr'
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg some hr'.2.2⟩
  have hsum := sum_ysum col (⟨0, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin k)
    (R * t / k + 1) (6 * t + 1) (Nat.succ_pos _) hcls
  have hsum' : ∑ s : Fin (Fintype.card (Seed t (R * t / k + 1) (6 * t + 1))),
      Ysum col (⟨0, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin k) (spOf (e s).2) (6 * t + 1)
        (e s).1 ≤ 2 * t * Fintype.card (Seed t (R * t / k + 1) (6 * t + 1)) := by
    rw [Equiv.sum_comp e (fun ω => Ysum col (⟨0, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin k)
      (spOf ω.2) (6 * t + 1) ω.1)]
    exact hsum
  refine le_trans (markov _ t _ hsum') (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_))
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  obtain ⟨gc, gv⟩ := good_seed col _ _ hxy (spOf (e s).2) (e s).1 hs.2
  refine ⟨Finset.mem_univ _, ?_, fun r => gv r⟩
  have hMk : (R * t / k + 1) * k ≤ R * t + k := by
    have := Nat.div_mul_le_self (R * t) k
    nlinarith
  calc _ ≤ 34 * t + (R * t / k + 1) * k := gc
    _ ≤ (R + 34) * (k + t) := by nlinarith

end HiddenAnchoredBalanced

theorem matroid_hidden_anchored_balanced_randomized_linear :
    ∀ R : ℕ, ∃ C : ℕ, ∀ (k t : ℕ), 2 ≤ k →
      ∃ (N : ℕ) (hN : 0 < N) (T : Fin N → MatroidIndepQueryTree (Fin k ⊕ Fin t)),
        (∀ i, (T i).depth ≤ C*(k+t)) ∧
        ∀ (g : Fin t → Option (Fin k)) (o : Finset (Fin k ⊕ Fin t) → Bool),
          (∀ Q, o Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
            ∀ i : Fin t, g i=some a → Sum.inr i ∈ Q).card ≤ 1) →
          (((∀ i, g i ≠ none) ∧
            (∀ a, k*(Finset.univ.filter fun i => g i=some a).card ≤ R*t)) →
            2*N ≤ 3*(Finset.univ.filter fun i : Fin N => (T i).eval o=true).card) ∧
          ((∃ i, g i=none) → ∀ i, (T i).eval o=false) := by
  intro R
  exact ⟨R + 34 + 2, HiddenAnchoredBalanced.reduction R (R + 34) (HiddenAnchoredBalanced.search_exists R)⟩
