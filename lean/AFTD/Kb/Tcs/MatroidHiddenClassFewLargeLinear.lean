import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matroid_hidden_class_few_large_linear

Topic: algorithms   Node: 2f5fbea69945

Provenance: helper lemma. Hidden-class coverage restriction of OP-1998 (arXiv:2611.23624), with bounded positive class sizes.

There is a universal C such that, for each D, H and n, a deterministic raw-query tree of depth at most C(D+H+1)n accepts every fully colored instance with k≥2 nonempty hidden classes in which at most H classes have size greater than D, and rejects all inputs with holes, regardless of their class sizes. The tree does not know k.
-/

namespace In1394
open Finset ColoopLogLog

variable {n : ℕ}

/-- crit Q x: Q dependent and Q \ {x} independent (two queries; `toTree` asks complements). -/
def critP (Q : Finset (Fin n)) (x : Fin n) : Prog (Fin n) Bool :=
  .ask Qᶜ fun a => .ask (Q.erase x)ᶜ fun b => .ret (!a && b)

def foldP {σ ι : Type} (f : σ → ι → Prog (Fin n) σ) : List ι → σ → Prog (Fin n) σ
  | [], s => .ret s
  | i :: L, s => (f s i).bind (foldP f L)

theorem val_foldP {σ ι : Type} (o : Finset (Fin n) → Bool) (f : σ → ι → Prog (Fin n) σ) :
    ∀ (L : List ι) (s : σ), (foldP f L s).val o = L.foldl (fun s i => (f s i).val o) s := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons i L ih => intro s; simp only [foldP, Prog.val_bind, ih, List.foldl_cons]

theorem cost_foldP {σ ι : Type} (o : Finset (Fin n) → Bool) (f : σ → ι → Prog (Fin n) σ) (c : ℕ)
    (hc : ∀ s i, (f s i).cost o ≤ c) :
    ∀ (L : List ι) (s : σ), (foldP f L s).cost o ≤ c * L.length := by
  intro L
  induction L with
  | nil => intro s; simp [foldP, Prog.cost]
  | cons i L ih =>
    intro s
    simp only [foldP, Prog.cost_bind, List.length_cons]
    have a := hc s i
    have b := ih ((f s i).val o)
    have e : c * (L.length + 1) = c * L.length + c := by ring
    omega

theorem inv_foldP {σ ι : Type} (o : Finset (Fin n) → Bool) (f : σ → ι → Prog (Fin n) σ)
    (P : σ → Prop) (hP : ∀ s i, P s → P ((f s i).val o)) :
    ∀ (L : List ι) (s : σ), P s → P ((foldP f L s).val o) := by
  intro L
  induction L with
  | nil => intro s h; exact h
  | cons i L ih => intro s h; simp only [foldP, Prog.val_bind]; exact ih _ (hP s i h)

structure S (n : ℕ) where
  cert : Finset (Fin n)
  A : Finset (Fin n)
  S0 : Finset (Fin n)
  Rem : Finset (Fin n)
  Z : Finset (Fin n)
  B : Finset (Fin n)

def init (n : ℕ) : S n := ⟨∅, univ, ∅, ∅, ∅, ∅⟩

/-- circuit pass: keep x iff it is critical for the dependence of A. -/
def p1step (s : S n) (x : Fin n) : Prog (Fin n) (S n) :=
  (critP s.A x).bind fun t =>
    .ret (if t then { s with cert := insert x s.cert } else { s with A := s.A.erase x })

noncomputable def sentinel (s : S n) : S n :=
  { s with S0 := if h : s.A.Nonempty then s.A.erase (s.A.min' h) else ∅, Rem := univ \ s.A, Z := ∅ }

/-- transversal pass: B shrinks to one row of each live class; kept rows are certified. -/
def tstep (s : S n) (x : Fin n) : Prog (Fin n) (S n) :=
  (critP (s.S0 ∪ s.Z ∪ (s.Rem \ s.B) ∪ {x}) x).bind fun t =>
    .ret (if x ∈ s.Rem then
      (if t then { s with cert := insert x s.cert } else { s with B := s.B.erase x }) else s)

def tpass (s : S n) : Prog (Fin n) (S n) :=
  foldP tstep (List.finRange n) { s with B := s.Rem }

/-- Z grows by the transversal rows whose class is not exhausted. -/
def zstep (s : S n) (x : Fin n) : Prog (Fin n) (S n) :=
  .ask (s.S0 ∪ s.Z ∪ {x})ᶜ fun a => .ret (if x ∈ s.B ∧ a = true then { s with Z := insert x s.Z } else s)

def round (s : S n) : Prog (Fin n) (S n) :=
  (tpass s).bind fun s => (foldP zstep (List.finRange n) s).bind fun s =>
    .ret { s with Rem := s.Rem \ s.B }

def rounds : ℕ → S n → Prog (Fin n) (S n)
  | 0, s => .ret s
  | D + 1, s => (round s).bind (rounds D)

def fstep (b : Fin n) (s : S n) (x : Fin n) : Prog (Fin n) (S n) :=
  (critP (s.S0 ∪ s.Z ∪ (s.Rem \ (s.B.erase b))) x).bind fun t =>
    .ret (if t = true ∧ x ∈ s.Rem then { s with cert := insert x s.cert } else s)

def final (H : ℕ) (s : S n) : Prog (Fin n) (S n) :=
  foldP (fun s b => foldP (fstep b) (List.finRange n) s) ((s.B.sort (· ≤ ·)).take H) s

noncomputable def algP (n D H : ℕ) : Prog (Fin n) Bool :=
  (foldP p1step (List.finRange n) (init n)).bind fun s =>
    (rounds D (sentinel s)).bind fun s => (tpass s).bind fun s => (final H s).bind fun s =>
      .ret (decide (s.cert = univ))

/-! ### cost -/

theorem cost_critP (o : Finset (Fin n) → Bool) (Q : Finset (Fin n)) (x : Fin n) :
    (critP Q x).cost o = 2 := rfl

theorem val_critP (o : Finset (Fin n) → Bool) (Q : Finset (Fin n)) (x : Fin n) :
    (critP Q x).val o = (!o Qᶜ && o (Q.erase x)ᶜ) := rfl

theorem cost_tpass (o : Finset (Fin n) → Bool) (s : S n) : (tpass s).cost o ≤ 2 * n := by
  have := cost_foldP o tstep 2 (fun s i => by simp [tstep, Prog.cost_bind, cost_critP, Prog.cost])
    (List.finRange n) { s with B := s.Rem }
  simpa [tpass] using this

theorem cost_round (o : Finset (Fin n) → Bool) (s : S n) : (round s).cost o ≤ 3 * n := by
  simp only [round, Prog.cost_bind, Prog.cost]
  have a := cost_tpass o s
  have b := cost_foldP o zstep 1 (fun s i => by simp [zstep, Prog.cost]) (List.finRange n)
    ((tpass s).val o)
  simp only [List.length_finRange] at b
  omega

theorem cost_rounds (o : Finset (Fin n) → Bool) : ∀ (D : ℕ) (s : S n),
    (rounds D s).cost o ≤ D * (3 * n) := by
  intro D
  induction D with
  | zero => intro s; simp [rounds, Prog.cost]
  | succ D ih =>
    intro s
    simp only [rounds, Prog.cost_bind]
    have a := cost_round o s
    have b := ih ((round s).val o)
    have e : (D + 1) * (3 * n) = D * (3 * n) + 3 * n := by ring
    omega

theorem cost_final (o : Finset (Fin n) → Bool) (H : ℕ) (s : S n) :
    (final H s).cost o ≤ H * (2 * n) := by
  have a := cost_foldP o (fun s b => foldP (fstep b) (List.finRange n) s) (2 * n) (fun s b => by
    have := cost_foldP o (fstep b) 2
      (fun s i => by simp [fstep, Prog.cost_bind, cost_critP, Prog.cost]) (List.finRange n) s
    simpa using this) ((s.B.sort (· ≤ ·)).take H) s
  have l : ((s.B.sort (· ≤ ·)).take H).length ≤ H := by simp
  have := Nat.mul_le_mul_left (2 * n) l
  simp only [final]
  linarith

theorem cost_algP (o : Finset (Fin n) → Bool) (D H : ℕ) :
    (algP n D H).cost o ≤ 4 * (D + H + 1) * n := by
  simp only [algP, Prog.cost_bind, Prog.cost]
  have a := cost_foldP o p1step 2
    (fun s i => by simp [p1step, Prog.cost_bind, cost_critP, Prog.cost]) (List.finRange n) (init n)
  simp only [List.length_finRange] at a
  have b := cost_rounds o D (sentinel ((foldP p1step (List.finRange n) (init n)).val o))
  have c := cost_tpass o ((rounds D (sentinel ((foldP p1step (List.finRange n) (init n)).val o))).val o)
  have d := cost_final o H ((tpass ((rounds D (sentinel ((foldP p1step (List.finRange n)
    (init n)).val o))).val o)).val o)
  nlinarith

/-! ### soundness: certified rows carry a witness pair -/

def Wit (o : Finset (Fin n) → Bool) (s : S n) : Prop :=
  ∀ x ∈ s.cert, ∃ Q : Finset (Fin n), o Qᶜ = false ∧ o (Q.erase x)ᶜ = true

theorem wit_insert (o : Finset (Fin n) → Bool) (s s' : S n) (x : Fin n) (Q : Finset (Fin n))
    (h : Wit o s) (t : (!o Qᶜ && o (Q.erase x)ᶜ) = true) (e : s'.cert = insert x s.cert) :
    Wit o s' := by
  intro y hy
  rw [e, mem_insert] at hy
  rcases hy with rfl | hy
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
    exact ⟨Q, t.1, t.2⟩
  · exact h y hy

theorem wit_ite (o : Finset (Fin n) → Bool) (c : Prop) [Decidable c] (a b : S n)
    (ha : c → Wit o a) (hb : ¬c → Wit o b) : Wit o (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem wit_p1step (o : Finset (Fin n) → Bool) (s : S n) (x : Fin n) (h : Wit o s) :
    Wit o ((p1step s x).val o) := by
  simp only [p1step, Prog.val_bind, val_critP, Prog.val]
  exact wit_ite o _ _ _ (fun t => wit_insert o s _ x _ h t rfl) (fun _ => h)

theorem wit_tstep (o : Finset (Fin n) → Bool) (s : S n) (x : Fin n) (h : Wit o s) :
    Wit o ((tstep s x).val o) := by
  simp only [tstep, Prog.val_bind, val_critP, Prog.val]
  exact wit_ite o _ _ _
    (fun _ => wit_ite o _ _ _ (fun t => wit_insert o s _ x _ h t rfl) (fun _ => h)) (fun _ => h)

theorem wit_zstep (o : Finset (Fin n) → Bool) (s : S n) (x : Fin n) (h : Wit o s) :
    Wit o ((zstep s x).val o) := by
  simp only [zstep, Prog.val]
  exact wit_ite o _ _ _ (fun _ => h) (fun _ => h)

theorem wit_fstep (o : Finset (Fin n) → Bool) (b : Fin n) (s : S n) (x : Fin n) (h : Wit o s) :
    Wit o ((fstep b s x).val o) := by
  simp only [fstep, Prog.val_bind, val_critP, Prog.val]
  exact wit_ite o _ _ _ (fun t => wit_insert o s _ x _ h t.1 rfl) (fun _ => h)

theorem wit_tpass (o : Finset (Fin n) → Bool) (s : S n) (h : Wit o s) : Wit o ((tpass s).val o) :=
  inv_foldP o tstep (Wit o) (wit_tstep o) _ _ h

theorem wit_round (o : Finset (Fin n) → Bool) (s : S n) (h : Wit o s) : Wit o ((round s).val o) := by
  simp only [round, Prog.val_bind, Prog.val]
  exact inv_foldP o zstep (Wit o) (wit_zstep o) _ _ (wit_tpass o s h)

theorem wit_rounds (o : Finset (Fin n) → Bool) : ∀ (D : ℕ) (s : S n), Wit o s →
    Wit o ((rounds D s).val o) := by
  intro D
  induction D with
  | zero => intro s h; exact h
  | succ D ih => intro s h; simp only [rounds, Prog.val_bind]; exact ih _ (wit_round o s h)

theorem wit_final (o : Finset (Fin n) → Bool) (H : ℕ) (s : S n) (h : Wit o s) :
    Wit o ((final H s).val o) :=
  inv_foldP o _ (Wit o) (fun s b hs => inv_foldP o (fstep b) (Wit o) (wit_fstep o b) _ _ hs) _ _ h

theorem sound (o : Finset (Fin n) → Bool) (D H : ℕ) (h : (algP n D H).val o = true) :
    ∀ x : Fin n, ∃ Q : Finset (Fin n), o Qᶜ = false ∧ o (Q.erase x)ᶜ = true := by
  simp only [algP, Prog.val_bind, Prog.val, decide_eq_true_eq] at h
  have w : Wit o (init n) := fun x hx => by simp [init] at hx
  have w1 := inv_foldP o p1step (Wit o) (wit_p1step o) (List.finRange n) _ w
  have w2 := wit_rounds o D (sentinel _) (show Wit o (sentinel _) from w1)
  have w3 := wit_tpass o _ w2
  have w4 := wit_final o H _ w3
  intro x
  exact w4 x (by rw [h]; exact mem_univ x)


/-! ### semantics on fully coloured instances -/

section sem
variable {k : ℕ} (col : Fin n → Fin k)

def comp (Q : Finset (Fin n)) : Finset (Fin k) := univ.filter fun c => ∀ x, col x = c → x ∈ Q

theorem mem_comp {Q : Finset (Fin n)} {c : Fin k} : c ∈ comp col Q ↔ ∀ x, col x = c → x ∈ Q := by
  simp [comp]

theorem comp_erase (Q : Finset (Fin n)) (x : Fin n) :
    comp col (Q.erase x) = (comp col Q).erase (col x) := by
  ext c
  simp only [mem_comp, mem_erase]
  constructor
  · intro h
    refine ⟨?_, fun y hy => (h y hy).2⟩
    intro e
    exact (h x e.symm).1 rfl
  · rintro ⟨hc, h⟩ y hy
    refine ⟨?_, h y hy⟩
    intro e
    rw [e] at hy
    exact hc hy.symm

theorem cr_iff (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    (Q : Finset (Fin n)) (x : Fin n) :
    (!σ Qᶜ && σ (Q.erase x)ᶜ) = true ↔ col x ∈ comp col Q ∧ (comp col Q).card = 2 := by
  have h1 := hσ Q
  have h2 := hσ (Q.erase x)
  rw [comp_erase] at h2
  have e : (!σ Qᶜ && σ (Q.erase x)ᶜ) = true ↔
      ¬ (comp col Q).card ≤ 1 ∧ ((comp col Q).erase (col x)).card ≤ 1 := by
    rw [← h1, ← h2]
    cases σ Qᶜ <;> cases σ (Q.erase x)ᶜ <;> simp
  rw [e]
  by_cases m : col x ∈ comp col Q
  · rw [card_erase_of_mem m]
    constructor
    · intro h; exact ⟨m, by omega⟩
    · intro h; omega
  · rw [erase_eq_of_notMem m]
    constructor
    · intro h; omega
    · intro h; exact absurd h.1 m

theorem foldl_inv {τ ι : Type} [DecidableEq ι] (f : τ → ι → τ) (P : τ → Finset ι → Prop)
    (step : ∀ s T i, P s T → P (f s i) (insert i T)) :
    ∀ (L : List ι) (s : τ) (T : Finset ι), P s T → P (L.foldl f s) (T ∪ L.toFinset) := by
  intro L
  induction L with
  | nil => intro s T h; simpa using h
  | cons i L ih =>
    intro s T h
    have := ih (f s i) (insert i T) (step s T i h)
    have e : T ∪ (i :: L).toFinset = insert i T ∪ L.toFinset := by
      ext y
      simp only [mem_union, List.toFinset_cons, mem_insert]
      tauto
    rw [e]
    exact this

theorem fold_fin {τ : Type} (o : Finset (Fin n) → Bool) (f : τ → Fin n → Prog (Fin n) τ)
    (P : τ → Finset (Fin n) → Prop)
    (step : ∀ s T i, P s T → P ((f s i).val o) (insert i T)) (s : τ) (h : P s ∅) :
    P ((foldP f (List.finRange n) s).val o) univ := by
  have := foldl_inv (fun s i => (f s i).val o) P step (List.finRange n) s ∅ h
  rw [val_foldP]
  simpa using this

def compO (A Y : Finset (Fin n)) : Finset (Fin k) :=
  univ.filter fun c => c ∉ comp col A ∧ ∀ y, col y = c → y ∈ Y

theorem mem_compO {A Y : Finset (Fin n)} {c : Fin k} :
    c ∈ compO col A Y ↔ c ∉ comp col A ∧ ∀ y, col y = c → y ∈ Y := by
  simp [compO]

structure Ctx (A S0 : Finset (Fin n)) (b0 : Fin k) : Prop where
  memA : ∀ x, x ∈ A ↔ col x ∈ comp col A
  base : ∀ Y : Finset (Fin n), Disjoint Y A → comp col (S0 ∪ Y) = insert b0 (compO col A Y)
  b0A : b0 ∈ comp col A

theorem Ctx.crO {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    (Y : Finset (Fin n)) (hY : Disjoint Y A) (x : Fin n) (hx : x ∉ A) :
    (!σ (S0 ∪ Y)ᶜ && σ ((S0 ∪ Y).erase x)ᶜ) = true ↔
      col x ∈ compO col A Y ∧ (compO col A Y).card = 1 := by
  rw [cr_iff col σ hσ, C.base Y hY]
  have nb : b0 ∉ compO col A Y := fun h => (mem_compO col).mp h |>.1 C.b0A
  have ne : col x ≠ b0 := fun e => hx ((C.memA x).mpr (e ▸ C.b0A))
  rw [card_insert_of_notMem nb, mem_insert]
  constructor
  · rintro ⟨h | h, c⟩
    · exact absurd h ne
    · exact ⟨h, by omega⟩
  · rintro ⟨h, c⟩
    exact ⟨Or.inr h, by omega⟩

theorem Ctx.indO {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    (Y : Finset (Fin n)) (hY : Disjoint Y A) :
    σ (S0 ∪ Y)ᶜ = true ↔ compO col A Y = ∅ := by
  rw [hσ, C.base Y hY]
  have nb : b0 ∉ compO col A Y := fun h => (mem_compO col).mp h |>.1 C.b0A
  rw [card_insert_of_notMem nb, ← card_eq_zero]
  omega

/-- invariant between rounds -/
structure J (A S0 : Finset (Fin n)) (j : ℕ) (s : S n) : Prop where
  eS0 : s.S0 = S0
  dRA : Disjoint s.Rem A
  dZA : Disjoint s.Z A
  dZR : Disjoint s.Z s.Rem
  certA : A ⊆ s.cert
  certR : ∀ x, x ∉ A → x ∉ s.Rem → x ∈ s.cert
  live : ∀ x y, x ∈ s.Rem → col y = col x → y ∉ s.Rem → y ∈ s.Z
  dead : ∀ c, c ∉ comp col A → (∀ y, col y = c → y ∉ s.Rem) → ∃ y, col y = c ∧ y ∉ s.Z
  prog : ∀ x, x ∈ s.Rem → j ≤ ((univ.filter fun y => col y = col x) \ s.Rem).card

/-- outcome of a transversal pass started from `s` -/
structure TP (s s' : S n) : Prop where
  eRem : s'.Rem = s.Rem
  eZ : s'.Z = s.Z
  eS0 : s'.S0 = s.S0
  cert : s.cert ⊆ s'.cert
  sub : s'.B ⊆ s.Rem
  hit : ∀ x ∈ s.Rem, ∃ y ∈ s'.B, col y = col x


theorem pite {α : Type} {c : Prop} [inst : Decidable c] (P : α → Prop) (a b : α)
    (ha : c → P a) (hb : ¬c → P b) : P (@ite α c inst a b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

def TI (s s' : S n) (T : Finset (Fin n)) : Prop :=
  TP col s s' ∧ ∀ y ∈ T, y ∈ s'.B → y ∈ s'.cert ∧ ∀ y' ∈ s'.B, col y' = col y → y' = y

theorem tpass_spec {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    {j : ℕ} (s : S n) (hJ : J col A S0 j s) : TI col s ((tpass s).val σ) univ := by
  have step : ∀ (s' : S n) (T : Finset (Fin n)) (x : Fin n), TI col s s' T →
      TI col s ((tstep s' x).val σ) (insert x T) := by
    intro s' T x h
    obtain ⟨tp, hT⟩ := h
    simp only [tstep, Prog.val_bind, val_critP, Prog.val]
    by_cases xr : x ∈ s'.Rem
    · rw [if_pos xr]
      have xr' : x ∈ s.Rem := by rw [← tp.eRem]; exact xr
      have xA : x ∉ A := fun h => disjoint_left.mp hJ.dRA xr' h
      have eQ : s'.S0 ∪ s'.Z ∪ (s'.Rem \ s'.B) ∪ {x} = S0 ∪ (s.Z ∪ (s.Rem \ s'.B ∪ {x})) := by
        rw [tp.eS0, tp.eZ, tp.eRem, hJ.eS0]
        simp only [union_assoc]
      have dY : Disjoint (s.Z ∪ (s.Rem \ s'.B ∪ {x})) A := by
        rw [disjoint_union_left, disjoint_union_left]
        exact ⟨hJ.dZA, hJ.dRA.mono_left sdiff_subset, disjoint_singleton_left.mpr xA⟩
      have memY : ∀ y, y ∈ s.Z ∪ (s.Rem \ s'.B ∪ {x}) ↔ y ∈ s.Z ∨ (y ∈ s.Rem ∧ y ∉ s'.B) ∨ y = x := by
        intro y
        simp only [mem_union, mem_sdiff, mem_singleton]
      have crit := C.crO col σ hσ _ dY x xA
      refine pite (fun u => TI col s u (insert x T)) _ _ (fun t => ?_) (fun t => ?_)
      · rw [eQ] at t
        have c := crit.mp t
        have cx := ((mem_compO col).mp c.1).2
        refine ⟨⟨tp.eRem, tp.eZ, tp.eS0, tp.cert.trans (subset_insert _ _), tp.sub, tp.hit⟩, ?_⟩
        intro y hy hyB
        rcases mem_insert.mp hy with e | hy
        · rw [e]
          refine ⟨mem_insert_self _ _, fun y' hy' e' => ?_⟩
          rcases (memY y').mp (cx y' e') with h | h | h
          · exact absurd (tp.sub hy') (disjoint_left.mp hJ.dZR h)
          · exact absurd hy' h.2
          · exact h
        · obtain ⟨a, b⟩ := hT y hy hyB
          exact ⟨mem_insert_of_mem a, b⟩
      · rw [eQ] at t
        have hitx : ∃ y'' ∈ s'.B, col y'' = col x ∧ y'' ≠ x := by
          by_contra no
          push Not at no
          apply t
          apply crit.mpr
          have m1 : col x ∈ compO col A (s.Z ∪ (s.Rem \ s'.B ∪ {x})) := by
            refine (mem_compO col).mpr ⟨fun h => xA ((C.memA x).mpr h), fun y e => (memY y).mpr ?_⟩
            by_cases yr : y ∈ s.Rem
            · by_cases yb : y ∈ s'.B
              · exact Or.inr (Or.inr (no y yb e))
              · exact Or.inr (Or.inl ⟨yr, yb⟩)
            · exact Or.inl (hJ.live x y xr' e yr)
          refine ⟨m1, card_eq_one.mpr ⟨col x, eq_singleton_iff_unique_mem.mpr ⟨m1, fun c hc => ?_⟩⟩⟩
          by_contra ne
          obtain ⟨cA, cY⟩ := (mem_compO col).mp hc
          by_cases lv : ∃ y0, col y0 = c ∧ y0 ∈ s.Rem
          · obtain ⟨y0, e0, r0⟩ := lv
            obtain ⟨yb, ybB, eb⟩ := tp.hit y0 r0
            rcases (memY yb).mp (cY yb (eb.trans e0)) with h | h | h
            · exact disjoint_left.mp hJ.dZR h (tp.sub ybB)
            · exact h.2 ybB
            · exact ne (by rw [← e0, ← eb, h])
          · push Not at lv
            obtain ⟨y, e, yz⟩ := hJ.dead c cA lv
            rcases (memY y).mp (cY y e) with h | h | h
            · exact yz h
            · exact lv y e h.1
            · exact lv y e (by rw [h]; exact xr')
        refine ⟨⟨tp.eRem, tp.eZ, tp.eS0, tp.cert, (erase_subset _ _).trans tp.sub, ?_⟩, ?_⟩
        · intro x0 hx0
          obtain ⟨y, yB, e⟩ := tp.hit x0 hx0
          by_cases yx : y = x
          · obtain ⟨y'', h1, h2, h3⟩ := hitx
            exact ⟨y'', mem_erase.mpr ⟨h3, h1⟩, h2.trans (by rw [← yx]; exact e)⟩
          · exact ⟨y, mem_erase.mpr ⟨yx, yB⟩, e⟩
        · intro y hy hyB
          have hyB' : y ∈ s'.B := mem_of_mem_erase hyB
          have yx : y ≠ x := (mem_erase.mp hyB).1
          rcases mem_insert.mp hy with e | hy
          · exact absurd e yx
          · obtain ⟨a, b⟩ := hT y hy hyB'
            exact ⟨a, fun y' hy' e => b y' (mem_of_mem_erase hy') e⟩
    · rw [if_neg xr]
      refine ⟨tp, fun y hy hyB => ?_⟩
      rcases mem_insert.mp hy with e | hy
      · exact absurd (by rw [tp.eRem, ← e]; exact tp.sub hyB) xr
      · exact hT y hy hyB
  have init : TI col s { s with B := s.Rem } ∅ :=
    ⟨⟨rfl, rfl, rfl, Subset.refl _, Subset.refl _, fun x hx => ⟨x, hx, rfl⟩⟩,
      fun y hy => absurd hy (notMem_empty y)⟩
  exact fold_fin σ tstep (TI col s) step _ init


def ZI (s s1 s' : S n) (T : Finset (Fin n)) : Prop :=
  s'.Rem = s.Rem ∧ s'.S0 = s.S0 ∧ s'.B = s1.B ∧ s'.cert = s1.cert ∧ s.Z ⊆ s'.Z ∧
  s'.Z ⊆ s.Z ∪ s1.B ∧
  (∀ y ∈ s'.Z, y ∈ s1.B → ∃ y' ∈ s.Rem, col y' = col y ∧ y' ≠ y) ∧
  (∀ y ∈ T, y ∈ s1.B → (∃ y' ∈ s.Rem, col y' = col y ∧ y' ≠ y) → y ∈ s'.Z)

theorem zpass_spec {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    {j : ℕ} (s s1 : S n) (hJ : J col A S0 j s) (tp : TP col s s1)
    (uniq : ∀ y ∈ s1.B, ∀ y' ∈ s1.B, col y' = col y → y' = y) :
    ZI col s s1 ((foldP zstep (List.finRange n) s1).val σ) univ := by
  have step : ∀ (s' : S n) (T : Finset (Fin n)) (x : Fin n), ZI col s s1 s' T →
      ZI col s s1 ((zstep s' x).val σ) (insert x T) := by
    intro s' T x h
    obtain ⟨e1, e2, e3, e4, z1, z2, z3, z4⟩ := h
    simp only [zstep, Prog.val]
    have eQ : s'.S0 ∪ s'.Z ∪ {x} = S0 ∪ (s'.Z ∪ {x}) := by
      rw [e2, hJ.eS0, union_assoc]
    have dZ : Disjoint s'.Z A :=
      Disjoint.mono_left z2 (disjoint_union_left.mpr ⟨hJ.dZA, hJ.dRA.mono_left tp.sub⟩)
    have inB : ∀ y, y ∈ s.Rem → y ∈ s'.Z → y ∈ s1.B := fun y yr yz => by
      rcases mem_union.mp (z2 yz) with h | h
      · exact absurd yr (disjoint_left.mp hJ.dZR h)
      · exact h
    refine pite (fun u => ZI col s s1 u (insert x T)) _ _ (fun t => ?_) (fun t => ?_)
    · have xB : x ∈ s1.B := by rw [← e3]; exact t.1
      have xr : x ∈ s.Rem := tp.sub xB
      have xA : x ∉ A := fun h => disjoint_left.mp hJ.dRA xr h
      have dY : Disjoint (s'.Z ∪ {x}) A :=
        disjoint_union_left.mpr ⟨dZ, disjoint_singleton_left.mpr xA⟩
      have a := t.2
      rw [eQ] at a
      have ind := (C.indO col σ hσ _ dY).mp a
      have nonex : ∃ y' ∈ s.Rem, col y' = col x ∧ y' ≠ x := by
        by_contra no
        push Not at no
        have m : col x ∈ compO col A (s'.Z ∪ {x}) := by
          refine (mem_compO col).mpr ⟨fun h => xA ((C.memA x).mpr h), fun y e => ?_⟩
          by_cases yr : y ∈ s.Rem
          · exact mem_union_right _ (mem_singleton.mpr (no y yr e))
          · exact mem_union_left _ (z1 (hJ.live x y xr e yr))
        rw [ind] at m
        exact absurd m (notMem_empty _)
      refine ⟨e1, e2, e3, e4, z1.trans (subset_insert _ _), ?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with e | hy
        · rw [e]; exact mem_union_right _ xB
        · exact z2 hy
      · intro y hy hyB
        rcases mem_insert.mp hy with e | hy
        · rw [e]; exact nonex
        · exact z3 y hy hyB
      · intro y hy hyB ne
        rcases mem_insert.mp hy with e | hy
        · rw [e]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (z4 y hy hyB ne)
    · refine ⟨e1, e2, e3, e4, z1, z2, z3, ?_⟩
      intro y hy hyB ne
      rcases mem_insert.mp hy with e | hy
      · rw [e] at hyB ne ⊢
        by_contra nz
        have xr : x ∈ s.Rem := tp.sub hyB
        have xA : x ∉ A := fun h => disjoint_left.mp hJ.dRA xr h
        have dY : Disjoint (s'.Z ∪ {x}) A :=
          disjoint_union_left.mpr ⟨dZ, disjoint_singleton_left.mpr xA⟩
        have xb' : x ∈ s'.B := by rw [e3]; exact hyB
        have a : ¬ σ (S0 ∪ (s'.Z ∪ {x}))ᶜ = true := fun h => t ⟨xb', by rw [eQ]; exact h⟩
        have ne0 : compO col A (s'.Z ∪ {x}) ≠ ∅ := fun h => a ((C.indO col σ hσ _ dY).mpr h)
        obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr ne0
        obtain ⟨cA, cY⟩ := (mem_compO col).mp hc
        by_cases lv : ∃ y0, col y0 = c ∧ y0 ∈ s.Rem
        · obtain ⟨y0, e0, r0⟩ := lv
          by_cases cx : c = col x
          · obtain ⟨y', yr', ey', ny'⟩ := ne
            rcases mem_union.mp (cY y' (ey'.trans cx.symm)) with h | h
            · exact ny' (uniq x hyB y' (inB y' yr' h) ey')
            · exact ny' (mem_singleton.mp h)
          · obtain ⟨yb, ybB, eb⟩ := tp.hit y0 r0
            have ebc : col yb = c := eb.trans e0
            have ybx : yb ≠ x := fun h => cx (by rw [← ebc, h])
            rcases mem_union.mp (cY yb ebc) with h | h
            · obtain ⟨y'', yr'', e'', n''⟩ := z3 yb h ybB
              rcases mem_union.mp (cY y'' (e''.trans ebc)) with h2 | h2
              · exact n'' (uniq yb ybB y'' (inB y'' yr'' h2) e'')
              · exact cx (by rw [← ebc, ← e'', mem_singleton.mp h2])
            · exact ybx (mem_singleton.mp h)
        · push Not at lv
          obtain ⟨y, e', yz⟩ := hJ.dead c cA lv
          rcases mem_union.mp (cY y e') with h | h
          · rcases mem_union.mp (z2 h) with h2 | h2
            · exact yz h2
            · exact lv y e' (tp.sub h2)
          · exact lv y e' (by rw [mem_singleton.mp h]; exact xr)
      · exact z4 y hy hyB ne
  have init : ZI col s s1 s1 ∅ :=
    ⟨tp.eRem, tp.eS0, rfl, rfl, by rw [tp.eZ], by rw [tp.eZ]; exact subset_union_left,
      fun y hy hyB => absurd (tp.sub hyB) (disjoint_left.mp hJ.dZR (by rw [← tp.eZ]; exact hy)),
      fun y hy => absurd hy (notMem_empty y)⟩
  exact fold_fin σ zstep (ZI col s s1) step _ init

theorem round_spec {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    {j : ℕ} (s : S n) (hJ : J col A S0 j s) : J col A S0 (j+1) ((round s).val σ) := by
  simp only [round, Prog.val_bind, Prog.val]
  obtain ⟨tp, tu⟩ := tpass_spec col C σ hσ s hJ
  generalize (tpass s).val σ = s1 at tp tu ⊢
  have uniq : ∀ y ∈ s1.B, ∀ y' ∈ s1.B, col y' = col y → y' = y :=
    fun y hy y' hy' e => (tu y (mem_univ y) hy).2 y' hy' e
  have zi := zpass_spec col C σ hσ s s1 hJ tp uniq
  generalize (foldP zstep (List.finRange n) s1).val σ = s2 at zi ⊢
  obtain ⟨e1, e2, e3, e4, z1, z2, z3, z4⟩ := zi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e2.trans hJ.eS0
  · show Disjoint (s2.Rem \ s2.B) A
    rw [e1]
    exact hJ.dRA.mono_left sdiff_subset
  · exact Disjoint.mono_left z2 (disjoint_union_left.mpr ⟨hJ.dZA, hJ.dRA.mono_left tp.sub⟩)
  · show Disjoint s2.Z (s2.Rem \ s2.B)
    rw [e1, e3]
    refine disjoint_left.mpr fun y hy hy' => ?_
    rcases mem_union.mp (z2 hy) with h | h
    · exact disjoint_left.mp hJ.dZR h (mem_sdiff.mp hy').1
    · exact (mem_sdiff.mp hy').2 h
  · show A ⊆ s2.cert
    rw [e4]
    exact hJ.certA.trans tp.cert
  · intro x xA xr
    show x ∈ s2.cert
    rw [e4]
    have xr2 : x ∉ s.Rem \ s1.B := by rw [← e1, ← e3]; exact xr
    by_cases h : x ∈ s.Rem
    · have xB : x ∈ s1.B := by
        by_contra nb
        exact xr2 (mem_sdiff.mpr ⟨h, nb⟩)
      exact (tu x (mem_univ x) xB).1
    · exact tp.cert (hJ.certR x xA h)
  · intro x y xr e yr
    show y ∈ s2.Z
    have xr2 : x ∈ s.Rem \ s1.B := by rw [← e1, ← e3]; exact xr
    have yr2 : y ∉ s.Rem \ s1.B := by rw [← e1, ← e3]; exact yr
    obtain ⟨xr3, xnb⟩ := mem_sdiff.mp xr2
    by_cases h : y ∈ s.Rem
    · have yB : y ∈ s1.B := by
        by_contra nb
        exact yr2 (mem_sdiff.mpr ⟨h, nb⟩)
      exact z4 y (mem_univ y) yB ⟨x, xr3, e.symm, fun exy => xnb (by rw [exy]; exact yB)⟩
    · exact z1 (hJ.live x y xr3 e h)
  · intro c cA hc
    show ∃ y, col y = c ∧ y ∉ s2.Z
    have hc2 : ∀ y, col y = c → y ∉ s.Rem \ s1.B := fun y e => by
      rw [← e1, ← e3]; exact hc y e
    by_cases lv : ∃ y0, col y0 = c ∧ y0 ∈ s.Rem
    · obtain ⟨y0, e0, r0⟩ := lv
      obtain ⟨yb, ybB, eb⟩ := tp.hit y0 r0
      have ebc : col yb = c := eb.trans e0
      refine ⟨yb, ebc, fun h => ?_⟩
      obtain ⟨y', yr', e', n'⟩ := z3 yb h ybB
      have y'B : y' ∈ s1.B := by
        by_contra nb
        exact hc2 y' (e'.trans ebc) (mem_sdiff.mpr ⟨yr', nb⟩)
      exact n' (uniq yb ybB y' y'B e')
    · push Not at lv
      obtain ⟨y, e, yz⟩ := hJ.dead c cA lv
      refine ⟨y, e, fun h => ?_⟩
      rcases mem_union.mp (z2 h) with h2 | h2
      · exact yz h2
      · exact lv y e (tp.sub h2)
  · intro x xr
    show j + 1 ≤ ((univ.filter fun y => col y = col x) \ (s2.Rem \ s2.B)).card
    rw [e1, e3]
    have xr2 : x ∈ s.Rem \ s1.B := by rw [← e1, ← e3]; exact xr
    obtain ⟨xr3, xnb⟩ := mem_sdiff.mp xr2
    obtain ⟨yb, ybB, eb⟩ := tp.hit x xr3
    have sub : insert yb ((univ.filter fun y => col y = col x) \ s.Rem) ⊆
        (univ.filter fun y => col y = col x) \ (s.Rem \ s1.B) := by
      intro y hy
      rcases mem_insert.mp hy with e | hy
      · rw [e]
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, eb⟩, fun h => (mem_sdiff.mp h).2 ybB⟩
      · obtain ⟨a, b⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨a, fun h => b (mem_sdiff.mp h).1⟩
    have nm : yb ∉ (univ.filter fun y => col y = col x) \ s.Rem :=
      fun h => (mem_sdiff.mp h).2 (tp.sub ybB)
    have c1 := card_le_card sub
    rw [card_insert_of_notMem nm] at c1
    have c2 := hJ.prog x xr3
    omega

theorem rounds_spec {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1) :
    ∀ (D j : ℕ) (s : S n), J col A S0 j s → J col A S0 (j + D) ((rounds D s).val σ) := by
  intro D
  induction D with
  | zero => intro j s h; exact h
  | succ D ih =>
    intro j s h
    simp only [rounds, Prog.val_bind]
    have := ih (j + 1) _ (round_spec col C σ hσ s h)
    rwa [show j + 1 + D = j + (D + 1) by omega] at this


def P1I (s : S n) (T : Finset (Fin n)) : Prop :=
  2 ≤ (comp col s.A).card ∧
    ∀ x ∈ T, x ∈ s.A → col x ∈ comp col s.A ∧ (comp col s.A).card = 2 ∧ x ∈ s.cert

theorem p1_fold (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    (hk : 2 ≤ k) : P1I col ((foldP p1step (List.finRange n) (init n)).val σ) univ := by
  have step : ∀ (s : S n) (T : Finset (Fin n)) (x : Fin n), P1I col s T →
      P1I col ((p1step s x).val σ) (insert x T) := by
    intro s T x h
    obtain ⟨h2, hT⟩ := h
    simp only [p1step, Prog.val_bind, val_critP, Prog.val]
    refine pite (fun u => P1I col u (insert x T)) _ _ (fun t => ?_) (fun t => ?_)
    · have c := (cr_iff col σ hσ _ _).mp t
      refine ⟨h2, fun y hy hyA => ?_⟩
      rcases mem_insert.mp hy with e | hy
      · rw [e]; exact ⟨c.1, c.2, mem_insert_self _ _⟩
      · obtain ⟨a, b, c'⟩ := hT y hy hyA
        exact ⟨a, b, mem_insert_of_mem c'⟩
    · have c : ¬ (col x ∈ comp col s.A ∧ (comp col s.A).card = 2) :=
        fun h => t ((cr_iff col σ hσ _ _).mpr h)
      show 2 ≤ (comp col (s.A.erase x)).card ∧ ∀ y ∈ insert x T, y ∈ s.A.erase x →
        col y ∈ comp col (s.A.erase x) ∧ (comp col (s.A.erase x)).card = 2 ∧ y ∈ s.cert
      rw [comp_erase]
      by_cases m : col x ∈ comp col s.A
      · have n2 : (comp col s.A).card ≠ 2 := fun e => c ⟨m, e⟩
        refine ⟨by rw [card_erase_of_mem m]; omega, fun y hy hyA => ?_⟩
        rcases mem_insert.mp hy with e | hy
        · exact absurd e (mem_erase.mp hyA).1
        · exact absurd (hT y hy (mem_of_mem_erase hyA)).2.1 n2
      · rw [erase_eq_of_notMem m]
        refine ⟨h2, fun y hy hyA => ?_⟩
        rcases mem_insert.mp hy with e | hy
        · exact absurd e (mem_erase.mp hyA).1
        · exact hT y hy (mem_of_mem_erase hyA)
  have cu : comp col (univ : Finset (Fin n)) = univ := by
    ext c
    simp [mem_comp]
  have init0 : P1I col (init n) ∅ := by
    refine ⟨?_, fun y hy => absurd hy (notMem_empty y)⟩
    show 2 ≤ (comp col (univ : Finset (Fin n))).card
    rw [cu]
    simpa using hk
  exact fold_fin σ p1step (P1I col) step _ init0

def Ext (s s' : S n) : Prop :=
  s'.S0 = s.S0 ∧ s'.Rem = s.Rem ∧ s'.Z = s.Z ∧ s'.B = s.B ∧ s.cert ⊆ s'.cert

def FI (b : Fin n) (s s3 u0 u : S n) (T : Finset (Fin n)) : Prop :=
  Ext s3 u ∧ u0.cert ⊆ u.cert ∧ ∀ x ∈ T, x ∈ s.Rem → col x = col b → x ∈ u.cert

theorem finner {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    {j : ℕ} (s s3 : S n) (hJ : J col A S0 j s) (tp : TP col s s3)
    (uniq : ∀ y ∈ s3.B, ∀ y' ∈ s3.B, col y' = col y → y' = y)
    (b : Fin n) (hb : b ∈ s3.B) (u0 : S n) (hu : Ext s3 u0) :
    FI col b s s3 u0 ((foldP (fstep b) (List.finRange n) u0).val σ) univ := by
  have step : ∀ (u : S n) (T : Finset (Fin n)) (x : Fin n), FI col b s s3 u0 u T →
      FI col b s s3 u0 ((fstep b u x).val σ) (insert x T) := by
    intro u T x h
    obtain ⟨ex, mono, hT⟩ := h
    simp only [fstep, Prog.val_bind, val_critP, Prog.val]
    refine pite (fun w => FI col b s s3 u0 w (insert x T)) _ _ (fun t => ?_) (fun t => ?_)
    · refine ⟨⟨ex.1, ex.2.1, ex.2.2.1, ex.2.2.2.1, ex.2.2.2.2.trans (subset_insert _ _)⟩,
        mono.trans (subset_insert _ _), fun y hy yr e => ?_⟩
      rcases mem_insert.mp hy with e' | hy
      · rw [e']; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hT y hy yr e)
    · refine ⟨ex, mono, fun y hy yr e => ?_⟩
      rcases mem_insert.mp hy with e' | hy
      · exfalso
        rw [e'] at yr e
        apply t
        have xA : x ∉ A := fun h => disjoint_left.mp hJ.dRA yr h
        have eQ : u.S0 ∪ u.Z ∪ (u.Rem \ u.B.erase b) = S0 ∪ (s.Z ∪ (s.Rem \ s3.B.erase b)) := by
          rw [ex.1, ex.2.1, ex.2.2.1, ex.2.2.2.1, tp.eS0, tp.eZ, tp.eRem, hJ.eS0, union_assoc]
        have dY : Disjoint (s.Z ∪ (s.Rem \ s3.B.erase b)) A :=
          disjoint_union_left.mpr ⟨hJ.dZA, hJ.dRA.mono_left sdiff_subset⟩
        refine ⟨?_, by rw [ex.2.1, tp.eRem]; exact yr⟩
        rw [eQ]
        apply (C.crO col σ hσ _ dY x xA).mpr
        have m1 : col x ∈ compO col A (s.Z ∪ (s.Rem \ s3.B.erase b)) := by
          refine (mem_compO col).mpr ⟨fun h => xA ((C.memA x).mpr h), fun y' e' => ?_⟩
          by_cases yr' : y' ∈ s.Rem
          · refine mem_union_right _ (mem_sdiff.mpr ⟨yr', fun h => ?_⟩)
            obtain ⟨nb, yB⟩ := mem_erase.mp h
            exact nb (uniq b hb y' yB (e'.trans e))
          · exact mem_union_left _ (hJ.live x y' yr e' yr')
        refine ⟨m1, card_eq_one.mpr ⟨col x, eq_singleton_iff_unique_mem.mpr ⟨m1, fun c hc => ?_⟩⟩⟩
        by_contra ne
        obtain ⟨cA, cY⟩ := (mem_compO col).mp hc
        by_cases lv : ∃ y0, col y0 = c ∧ y0 ∈ s.Rem
        · obtain ⟨y0, e0, r0⟩ := lv
          obtain ⟨yb, ybB, eb⟩ := tp.hit y0 r0
          rcases mem_union.mp (cY yb (eb.trans e0)) with h | h
          · exact disjoint_left.mp hJ.dZR h (tp.sub ybB)
          · have yb_eq : yb = b := by
              by_contra nb
              exact (mem_sdiff.mp h).2 (mem_erase.mpr ⟨nb, ybB⟩)
            exact ne (by rw [← e0, ← eb, yb_eq, e])
        · push Not at lv
          obtain ⟨y', e', yz⟩ := hJ.dead c cA lv
          rcases mem_union.mp (cY y' e') with h | h
          · exact yz h
          · exact lv y' e' (mem_sdiff.mp h).1
      · exact hT y hy yr e
  have init0 : FI col b s s3 u0 u0 ∅ :=
    ⟨hu, Subset.refl _, fun y hy => absurd hy (notMem_empty y)⟩
  exact fold_fin σ (fstep b) (FI col b s s3 u0) step _ init0

theorem final_spec {A S0 : Finset (Fin n)} {b0 : Fin k} (C : Ctx col A S0 b0)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1)
    {j : ℕ} (s s3 : S n) (hJ : J col A S0 j s) (tp : TP col s s3)
    (uniq : ∀ y ∈ s3.B, ∀ y' ∈ s3.B, col y' = col y → y' = y) :
    ∀ (L : List (Fin n)) (u : S n), (∀ b ∈ L, b ∈ s3.B) → Ext s3 u →
      u.cert ⊆ ((foldP (fun s b => foldP (fstep b) (List.finRange n) s) L u).val σ).cert ∧
      ∀ b ∈ L, ∀ x ∈ s.Rem, col x = col b →
        x ∈ ((foldP (fun s b => foldP (fstep b) (List.finRange n) s) L u).val σ).cert := by
  intro L
  induction L with
  | nil =>
    intro u _ _
    exact ⟨Subset.refl _, fun b hb => absurd hb (List.not_mem_nil)⟩
  | cons b L ih =>
    intro u hL hu
    simp only [foldP, Prog.val_bind]
    obtain ⟨ex1, mono1, h1⟩ := finner col C σ hσ s s3 hJ tp uniq b (hL b List.mem_cons_self) u hu
    generalize (foldP (fstep b) (List.finRange n) u).val σ = u1 at ex1 mono1 h1 ⊢
    obtain ⟨mono2, h2⟩ := ih u1 (fun b' hb' => hL b' (List.mem_cons_of_mem _ hb')) ex1
    refine ⟨mono1.trans mono2, fun b' hb' x xr e => ?_⟩
    rcases List.mem_cons.mp hb' with e' | hb'
    · rw [e'] at e
      exact mono2 (h1 x (mem_univ x) xr e)
    · exact h2 b' hb' x xr e

theorem complete (surj : Function.Surjective col) (hk : 2 ≤ k)
    (σ : Finset (Fin n) → Bool) (hσ : ∀ Q, σ Qᶜ = true ↔ (comp col Q).card ≤ 1) (D H : ℕ)
    (hH : (univ.filter fun c : Fin k => D < (univ.filter fun x => col x = c).card).card ≤ H) :
    (algP n D H).val σ = true := by
  simp only [algP, Prog.val_bind, Prog.val, decide_eq_true_eq]
  obtain ⟨h2, hT⟩ := p1_fold col σ hσ hk
  generalize (foldP p1step (List.finRange n) (init n)).val σ = s at h2 hT ⊢
  obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (comp col s.A).card)
  obtain ⟨x0, hx0⟩ := surj c0
  have x0A : x0 ∈ s.A := (mem_comp col).mp hc0 x0 hx0
  have card2 : (comp col s.A).card = 2 := (hT x0 (mem_univ _) x0A).2.1
  have memA : ∀ x, x ∈ s.A ↔ col x ∈ comp col s.A :=
    fun x => ⟨fun h => (hT x (mem_univ _) h).1, fun h => (mem_comp col).mp h x rfl⟩
  have certA : s.A ⊆ s.cert := fun x h => (hT x (mem_univ _) h).2.2
  have hne : s.A.Nonempty := ⟨x0, x0A⟩
  obtain ⟨z, hz⟩ : ∃ z, z = s.A.min' hne := ⟨_, rfl⟩
  have zA : z ∈ s.A := by rw [hz]; exact s.A.min'_mem hne
  have eS0 : (sentinel s).S0 = s.A.erase z := by
    show (if h : s.A.Nonempty then s.A.erase (s.A.min' h) else ∅) = s.A.erase z
    rw [dif_pos hne, hz]
  have c1 : ((comp col s.A).erase (col z)).card = 1 := by
    rw [card_erase_of_mem ((memA z).mp zA), card2]
  obtain ⟨b0, hb0⟩ := card_eq_one.mp c1
  have b0m : b0 ∈ (comp col s.A).erase (col z) := by rw [hb0]; exact mem_singleton_self _
  obtain ⟨b0z, b0A⟩ := mem_erase.mp b0m
  have two : ∀ c ∈ comp col s.A, c = col z ∨ c = b0 := fun c hc => by
    by_cases e : c = col z
    · exact Or.inl e
    · have : c ∈ (comp col s.A).erase (col z) := mem_erase.mpr ⟨e, hc⟩
      rw [hb0] at this
      exact Or.inr (mem_singleton.mp this)
  have base : ∀ Y : Finset (Fin n), Disjoint Y s.A →
      comp col (s.A.erase z ∪ Y) = insert b0 (compO col s.A Y) := by
    intro Y dY
    ext c
    rw [mem_comp, mem_insert, mem_compO]
    constructor
    · intro h
      by_cases cA : c ∈ comp col s.A
      · rcases two c cA with e | e
        · exfalso
          rcases mem_union.mp (h z e.symm) with q | q
          · exact (mem_erase.mp q).1 rfl
          · exact disjoint_left.mp dY q zA
        · exact Or.inl e
      · refine Or.inr ⟨cA, fun y e => ?_⟩
        rcases mem_union.mp (h y e) with q | q
        · exact absurd ((memA y).mp (mem_of_mem_erase q)) (by rw [e]; exact cA)
        · exact q
    · rintro (e | ⟨cA, hY⟩) y ey
      · refine mem_union_left _ (mem_erase.mpr
          ⟨fun yz => b0z ?_, (mem_comp col).mp b0A y (ey.trans e)⟩)
        rw [← e, ← ey, yz]
      · exact mem_union_right _ (hY y ey)
  have C : Ctx col s.A (s.A.erase z) b0 := ⟨memA, base, b0A⟩
  have J0 : J col s.A (s.A.erase z) 0 (sentinel s) := by
    refine ⟨eS0, ?_, ?_, ?_, certA, ?_, ?_, ?_, ?_⟩
    · show Disjoint (univ \ s.A) s.A
      exact sdiff_disjoint
    · show Disjoint (∅ : Finset (Fin n)) s.A
      exact disjoint_empty_left _
    · show Disjoint (∅ : Finset (Fin n)) (univ \ s.A)
      exact disjoint_empty_left _
    · intro x xA xr
      exact absurd (mem_sdiff.mpr ⟨mem_univ x, xA⟩) xr
    · intro x y xr e yr
      exfalso
      have xA : x ∉ s.A := (mem_sdiff.mp xr).2
      have yA : y ∈ s.A := by
        by_contra h
        exact yr (mem_sdiff.mpr ⟨mem_univ y, h⟩)
      exact xA ((memA x).mpr (by rw [← e]; exact (memA y).mp yA))
    · intro c cA hc
      exfalso
      obtain ⟨y, ey⟩ := surj c
      have yA : y ∈ s.A := by
        by_contra h
        exact hc y ey (mem_sdiff.mpr ⟨mem_univ y, h⟩)
      exact cA (by rw [← ey]; exact (memA y).mp yA)
    · intro x xr
      exact Nat.zero_le _
  have JD := rounds_spec col C σ hσ D 0 _ J0
  generalize (rounds D (sentinel s)).val σ = sD at JD ⊢
  obtain ⟨tp, tu⟩ := tpass_spec col C σ hσ sD JD
  generalize (tpass sD).val σ = s3 at tp tu ⊢
  have uniq : ∀ y ∈ s3.B, ∀ y' ∈ s3.B, col y' = col y → y' = y :=
    fun y hy y' hy' e => (tu y (mem_univ y) hy).2 y' hy' e
  have cardB : s3.B.card ≤ H := by
    have inj : Set.InjOn col (s3.B : Set (Fin n)) :=
      fun y hy y' hy' e => uniq y' (mem_coe.mp hy') y (mem_coe.mp hy) e
    have sub : s3.B.image col ⊆
        univ.filter fun c : Fin k => D < (univ.filter fun x => col x = c).card := by
      intro c hc
      obtain ⟨y, yB, ey⟩ := mem_image.mp hc
      rw [← ey]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have yr := tp.sub yB
      have pr := JD.prog y yr
      have sub2 : insert y ((univ.filter fun x => col x = col y) \ sD.Rem) ⊆
          univ.filter fun x => col x = col y := by
        intro w hw
        rcases mem_insert.mp hw with e | hw
        · rw [e]; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · exact (mem_sdiff.mp hw).1
      have nm : y ∉ (univ.filter fun x => col x = col y) \ sD.Rem :=
        fun h => (mem_sdiff.mp h).2 yr
      have c1 := card_le_card sub2
      rw [card_insert_of_notMem nm] at c1
      omega
    calc s3.B.card = (s3.B.image col).card := (card_image_of_injOn inj).symm
      _ ≤ _ := card_le_card sub
      _ ≤ H := hH
  have eL : (s3.B.sort (· ≤ ·)).take H = s3.B.sort (· ≤ ·) :=
    List.take_of_length_le (by rw [length_sort]; exact cardB)
  simp only [final]
  rw [eL]
  obtain ⟨mono, hf⟩ := final_spec col C σ hσ sD s3 JD tp uniq (s3.B.sort (· ≤ ·))
    s3 (fun b hb => (mem_sort _).mp hb) ⟨rfl, rfl, rfl, rfl, Subset.refl _⟩
  generalize (foldP (fun s b => foldP (fstep b) (List.finRange n) s)
    (s3.B.sort (· ≤ ·)) s3).val σ = s4 at mono hf ⊢
  apply eq_univ_iff_forall.mpr
  intro x
  by_cases xA : x ∈ s.A
  · exact mono (tp.cert (JD.certA xA))
  · by_cases xr : x ∈ sD.Rem
    · obtain ⟨yb, ybB, eb⟩ := tp.hit x xr
      exact hf yb ((mem_sort _).mpr ybB) x xr eb.symm
    · exact mono (tp.cert (JD.certR x xA xr))

end sem

end In1394

theorem matroid_hidden_class_few_large_linear :
    ∃ C : ℕ, ∀ D H n : ℕ,
      ∃ T : MatroidIndepQueryTree (Fin n), T.depth ≤ C*(D+H+1)*n ∧
        ∀ (k : ℕ), 2 ≤ k → ∀ (g : Fin n → Option (Fin k)) (o : Finset (Fin n) → Bool),
          (∀ c, ∃ x, g x=some c) →
          (∀ Q, o Q=true ↔ Set.Subsingleton {c : Fin k | ∀ x, g x=some c → x ∈ Q}) →
          (((∀ x, g x ≠ none) ∧
            (Finset.univ.filter fun c : Fin k => D < (Finset.univ.filter fun x => g x=some c).card).card ≤ H) → T.eval o=true) ∧
          ((∃ x, g x=none) → T.eval o=false) := by
  refine ⟨4, fun D H n => ⟨ColoopLogLog.Prog.toTree
    (ColoopLogLog.Prog.trunc (4*(D+H+1)*n) (In1394.algP n D H)),
    ColoopLogLog.Prog.depth_toTree_trunc _ _, ?_⟩⟩
  intro k hk g o surj ho
  have ev : (ColoopLogLog.Prog.toTree (ColoopLogLog.Prog.trunc (4*(D+H+1)*n)
      (In1394.algP n D H))).eval o = (In1394.algP n D H).val (fun T => o (Finset.univ \ T)) := by
    rw [ColoopLogLog.Prog.eval_toTree,
      ColoopLogLog.Prog.val_trunc _ _ _ (In1394.cost_algP _ D H)]
  rw [ev]
  have hc : ∀ Q : Finset (Fin n), Finset.univ \ Qᶜ = Q := by
    intro Q
    simp
  constructor
  · rintro ⟨full, few⟩
    have hsome : ∀ x, ∃ c, g x = some c := fun x => Option.ne_none_iff_exists'.mp (full x)
    choose col hcol using hsome
    have hsurj : Function.Surjective col := fun c => by
      obtain ⟨x, hx⟩ := surj c
      have e := hcol x
      rw [hx] at e
      exact ⟨x, (Option.some.inj e).symm⟩
    refine In1394.complete col hsurj hk _ (fun Q => ?_) D H ?_
    · show o (Finset.univ \ Qᶜ) = true ↔ _
      rw [hc, ho, Finset.card_le_one]
      constructor
      · intro h a ha b hb
        refine h (fun x gx => (In1394.mem_comp col).mp ha x ?_)
          (fun x gx => (In1394.mem_comp col).mp hb x ?_)
        · have e := hcol x
          rw [gx] at e
          exact (Option.some.inj e).symm
        · have e := hcol x
          rw [gx] at e
          exact (Option.some.inj e).symm
      · intro h a ha b hb
        exact h a ((In1394.mem_comp col).mpr fun x e => ha x (by rw [hcol x, e]))
          b ((In1394.mem_comp col).mpr fun x e => hb x (by rw [hcol x, e]))
    · have e : ∀ c : Fin k, (Finset.univ.filter fun x => col x = c) =
          (Finset.univ.filter fun x => g x = some c) := by
        intro c
        ext x
        simp [hcol x]
      simp only [e]
      exact few
  · rintro ⟨x, hx⟩
    by_contra hne
    have hv : (In1394.algP n D H).val (fun T => o (Finset.univ \ T)) = true := by
      cases h : (In1394.algP n D H).val (fun T => o (Finset.univ \ T))
      · exact absurd h hne
      · rfl
    obtain ⟨Q, q1, q2⟩ := In1394.sound _ D H hv x
    simp only [hc] at q1 q2
    have s2 := (ho (Q.erase x)).mp q2
    have s1 : ¬ Set.Subsingleton {c : Fin k | ∀ y, g y = some c → y ∈ Q} := fun h => by
      rw [(ho Q).mpr h] at q1
      exact Bool.noConfusion q1
    apply s1
    intro a ha b hb
    exact s2
      (fun y gy => Finset.mem_erase.mpr ⟨fun e => (by have g2 := gy; rw [e, hx] at g2; cases g2), ha y gy⟩)
      (fun y gy => Finset.mem_erase.mpr ⟨fun e => (by have g2 := gy; rw [e, hx] at g2; cases g2), hb y gy⟩)
