import AFTD.Prelude
import AFTD.Kb.Tcs.NondeterministicPolyTimeBounded
import AFTD.Kb.Tcs.TimeBounded
import AFTD.Kb.Tcs.PairEncode
import AFTD.Kb.Tcs.Op75Tm2InhabitedComp

/-!
# ks2_local_of_np

Topic: np_completeness   Node: 74d928606414

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

Every language in verifier NP has finite input alphabet and admits a finite local machine, a polynomial p and a constant C. A word x belongs exactly if there is a certificate of length at most p(|x|) such that after C times p(|x|+1+p(|x|)) local updates on the paired input the state and first cell pass the acceptance test.
-/

structure KSLocal (A : Type) where
  Q : Type
  B : Type
  [qFin : Fintype Q]
  [bFin : Fintype B]
  start : Q
  blank : B
  symbol : A → B
  accept : Q → B → Prop
  next : Q → B → Q
  write : Q → Option B → B → B → B
  stable : ∀ q, write q (some blank) blank blank = blank

attribute [instance] KSLocal.qFin KSLocal.bFin

def KSLocal.init {A : Type} (m : KSLocal A) (x : List A) : m.Q × (ℕ → m.B) :=
  (m.start, fun i => (x[i]?).elim m.blank m.symbol)

def KSLocal.tick {A : Type} (m : KSLocal A) (s : m.Q × (ℕ → m.B)) : m.Q × (ℕ → m.B) :=
  (m.next s.1 (s.2 0), fun i =>
    m.write s.1 (if i=0 then none else some (s.2 (i-1))) (s.2 i) (s.2 (i+1)))

abbrev KsvCmd (M : Turing.FinTM2) := Turing.TM2.Stmt M.Γ M.Λ M.σ

noncomputable def ksvPrograms (M : Turing.FinTM2) : Finset (Option (KsvCmd M)) :=
  Turing.TM2.stmts M.m (@Finset.univ M.Λ M.ΛFin)

abbrev KsvControl (M : Turing.FinTM2) := ↥(ksvPrograms M) × M.σ
abbrev KsvToken (M : Turing.FinTM2) := M.Γ M.k₀ ⊕ KsvControl M
abbrev KsvCell (M : Turing.FinTM2) := M.K → Option (KsvToken M)
abbrev KsvRow (M : Turing.FinTM2) := KsvControl M × (ℕ → KsvCell M)
abbrev KsvStacks (M : Turing.FinTM2) := (k : M.K) → List (M.Γ k)

theorem ksvProgramLabel (M : Turing.FinTM2) (l : Option M.Λ) :
    l.map M.m ∈ ksvPrograms M := by
  classical
  cases l with
  | none => simp [ksvPrograms, Turing.TM2.stmts]
  | some i =>
    apply Finset.some_mem_insertNone.mpr
    exact Finset.mem_biUnion.mpr ⟨i, @Finset.mem_univ _ M.ΛFin _, Turing.TM2.stmts₁_self⟩

def ksvPC (M : Turing.FinTM2) (v : M.σ) : Option (KsvCmd M) → Option (KsvCmd M)
  | some (.push _ _ a) => some a
  | some (.pop _ _ a) => some a
  | some (.peek _ _ a) => some a
  | some (.load _ a) => some a
  | some (.branch f a b) => if f v then some a else some b
  | some (.goto f) => some (M.m (f v))
  | some .halt => none
  | none => none

theorem ksvPC_closed (M : Turing.FinTM2) (v : M.σ) (p : Option (KsvCmd M))
    (hp : p ∈ ksvPrograms M) : ksvPC M v p ∈ ksvPrograms M := by
  classical
  cases p with
  | none => exact hp
  | some c =>
    cases c with
    | push k f a | pop k f a | peek k f a =>
      exact Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁,Turing.TM2.stmts₁_self]) hp
    | load f a =>
      exact Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁,Turing.TM2.stmts₁_self]) hp
    | branch f a b =>
      cases h : f v <;> simp only [ksvPC, h, Bool.false_eq_true, if_false, if_true]
      · exact Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁,Turing.TM2.stmts₁_self]) hp
      · exact Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁,Turing.TM2.stmts₁_self]) hp
    | goto f => exact ksvProgramLabel M (some (f v))
    | halt => exact ksvProgramLabel M none

def ksvRead (M : Turing.FinTM2) (k : M.K) : Option (KsvToken M) → Option (M.Γ k)
  | none => none
  | some (.inl a) => if h : M.k₀ = k then some (h ▸ a) else none
  | some (.inr q) =>
    match q.1.val with
    | some (.push j f _) => if h : j = k then some (h ▸ f q.2) else none
    | _ => none

def ksvRegister (M : Turing.FinTM2) (v : M.σ) (top : (k : M.K) → Option (M.Γ k)) :
    Option (KsvCmd M) → M.σ
  | some (.pop k f _) => f v (top k)
  | some (.peek k f _) => f v (top k)
  | some (.load f _) => f v
  | _ => v

def ksvNext (M : Turing.FinTM2) (q : KsvControl M) (x : KsvCell M) : KsvControl M :=
  (⟨ksvPC M q.2 q.1.val, ksvPC_closed M q.2 q.1.val q.1.property⟩,
    ksvRegister M q.2 (fun k => ksvRead M k (x k)) q.1.val)

def ksvWrite (M : Turing.FinTM2) (q : KsvControl M) (l : Option (KsvCell M))
    (x r : KsvCell M) : KsvCell M :=
  match q.1.val with
  | some (.push k _ _) => Function.update x k (l.elim (some (.inr q)) (fun b => b k))
  | some (.pop k _ _) => Function.update x k (r k)
  | _ => x

def ksvBlank (M : Turing.FinTM2) : KsvCell M := fun _ => none

theorem ksvStable (M : Turing.FinTM2) (q : KsvControl M) :
    ksvWrite M q (some (ksvBlank M)) (ksvBlank M) (ksvBlank M) = ksvBlank M := by
  unfold ksvWrite
  cases q.1.val with
  | none => rfl
  | some c =>
    cases c <;> try rfl
    all_goals
      funext i
      simp [ksvBlank, Function.update]

def ksvTick (M : Turing.FinTM2) (s : KsvRow M) : KsvRow M :=
  (ksvNext M s.1 (s.2 0), fun i =>
    ksvWrite M s.1 (if i=0 then none else some (s.2 (i-1))) (s.2 i) (s.2 (i+1)))

def ksvModels (M : Turing.FinTM2) (s : KsvRow M) (p : Option (KsvCmd M))
    (v : M.σ) (S : KsvStacks M) : Prop :=
  s.1.1.val = p ∧ s.1.2 = v ∧ ∀ i k, ksvRead M k (s.2 i k) = (S k)[i]?

def ksvBefore (M : Turing.FinTM2) (s : KsvRow M) (c : M.Cfg) : Prop :=
  ksvModels M s (c.l.map M.m) c.var c.stk

def ksvStacksAfter (M : Turing.FinTM2) (v : M.σ) (S : KsvStacks M) :
    KsvCmd M → KsvStacks M
  | .push k f _ => Function.update S k (f v :: S k)
  | .pop k _ _ => Function.update S k (S k).tail
  | _ => S

theorem ksvStepModels (M : Turing.FinTM2) (s : KsvRow M) (q : KsvCmd M)
    (v : M.σ) (S : KsvStacks M) (h : ksvModels M s (some q) v S) :
    ksvModels M (ksvTick M s) (ksvPC M v (some q))
      (ksvRegister M v (fun k => (S k).head?) (some q)) (ksvStacksAfter M v S q) := by
  obtain ⟨hp,hv,hs⟩ := h
  have ht : (fun k => ksvRead M k (s.2 0 k)) = fun k => (S k).head? := by
    funext k
    rw [hs, List.head?_eq_getElem?]
  refine ⟨?_,?_,?_⟩
  · change ksvPC M s.1.2 s.1.1.val = _
    rw [hp,hv]
  · change ksvRegister M s.1.2 (fun k => ksvRead M k (s.2 0 k)) s.1.1.val = _
    rw [ht,hp,hv]
  · intro i j
    simp only [ksvTick, ksvWrite, hp]
    cases q with
    | push k f a =>
      by_cases he : j = k
      · subst j
        simp only [ksvStacksAfter, Function.update_self]
        cases i with
        | zero => simp [ksvRead,hp,hv]
        | succ i => simpa using hs i k
      · simpa [ksvStacksAfter,Function.update_of_ne he] using hs i j
    | pop k f a =>
      by_cases he : j = k
      · subst j
        simp only [ksvStacksAfter, Function.update_self]
        rw [hs]
        cases S k <;> simp
      · simpa [ksvStacksAfter,Function.update_of_ne he] using hs i j
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => exact hs i j

def ksvDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ a => ksvDepth a + 1
  | .pop _ _ a => ksvDepth a + 1
  | .peek _ _ a => ksvDepth a + 1
  | .load _ a => ksvDepth a + 1
  | .branch _ a b => max (ksvDepth a) (ksvDepth b) + 1
  | .goto _ => 1
  | .halt => 1

theorem ksvAuxSim (M : Turing.FinTM2) (q : KsvCmd M) (s : KsvRow M)
    (v : M.σ) (S : KsvStacks M) (h : ksvModels M s (some q) v S) :
    ∃ n ≤ ksvDepth q, ksvBefore M ((ksvTick M)^[n] s) (Turing.TM2.stepAux q v S) := by
  induction q generalizing s v S with
  | push k f a ih | pop k f a ih | peek k f a ih | load f a ih =>
    obtain ⟨n,hn,hh⟩ := ih (ksvTick M s) _ _ (ksvStepModels _ _ _ _ _ h)
    exact ⟨n+1,Nat.succ_le_succ hn,hh⟩
  | branch f a b ia ib =>
    have H := ksvStepModels _ _ _ _ _ h
    cases hv : f v with
    | false =>
      simp only [ksvPC,hv,Bool.false_eq_true,if_false] at H
      obtain ⟨n,hn,hh⟩ := ib (ksvTick M s) v S H
      rw [Turing.TM2.stepAux,hv]
      exact ⟨n+1,Nat.succ_le_succ (hn.trans (le_max_right _ _)),hh⟩
    | true =>
      simp only [ksvPC,hv,if_true] at H
      obtain ⟨n,hn,hh⟩ := ia (ksvTick M s) v S H
      rw [Turing.TM2.stepAux,hv]
      exact ⟨n+1,Nat.succ_le_succ (hn.trans (le_max_left _ _)),hh⟩
  | goto f | halt => exact ⟨1,le_rfl,ksvStepModels _ _ _ _ _ h⟩

def ksvBudget (M : Turing.FinTM2) : ℕ :=
  (@Finset.univ M.Λ M.ΛFin).sup fun i => ksvDepth (M.m i)

theorem ksvOne (M : Turing.FinTM2) (s : KsvRow M) (c d : M.Cfg) (h : ksvBefore M s c)
    (hr : M.step c = some d) : ∃ n ≤ ksvBudget M, ksvBefore M ((ksvTick M)^[n] s) d := by
  rcases c with ⟨l,v,S⟩
  cases l with
  | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hr
  | some i =>
    change some (Turing.TM2.stepAux (M.m i) v S) = some d at hr
    have eq := Option.some.inj hr
    subst d
    obtain ⟨n,hn,H⟩ := ksvAuxSim M (M.m i) s v S h
    exact ⟨n,hn.trans (Finset.le_sup (f := fun j => ksvDepth (M.m j))
      (@Finset.mem_univ _ M.ΛFin i)),H⟩

theorem ksvMany (M : Turing.FinTM2) (s : KsvRow M) (c d : M.Cfg) (h : ksvBefore M s c)
    (n : ℕ) (hr : (fun o : Option M.Cfg => o.bind M.step)^[n] (some c) = some d) :
    ∃ j ≤ ksvBudget M * n, ksvBefore M ((ksvTick M)^[j] s) d := by
  induction n generalizing d with
  | zero =>
    change some c = some d at hr
    cases Option.some.inj hr
    exact ⟨0,Nat.zero_le _,h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hr
    change ((fun o : Option M.Cfg => o.bind M.step)^[n] (some c)).bind M.step = some d at hr
    cases he : (fun o : Option M.Cfg => o.bind M.step)^[n] (some c) with
    | none => rw [he] at hr; cases hr
    | some mid =>
      obtain ⟨j,hj,hm⟩ := ih mid he
      rw [he] at hr
      obtain ⟨k,hk,hd⟩ := ksvOne M _ mid d hm hr
      refine ⟨k+j,?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_comm k]
        exact Nat.add_le_add hj hk
      · rw [Function.iterate_add_apply]
        exact hd

theorem ksvFrozen (M : Turing.FinTM2) (s : KsvRow M) (hp : s.1.1.val = none) :
    ksvTick M s = s := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      change ksvPC M s.1.2 s.1.1.val = s.1.1.val
      rw [hp]
      rfl
    · change ksvRegister M s.1.2 _ s.1.1.val = s.1.2
      rw [hp]
      rfl
  · funext i
    simp only [ksvTick,ksvWrite,hp]

def ksvLetter (M : Turing.FinTM2) (a : M.Γ M.k₀) : KsvCell M :=
  Function.update (ksvBlank M) M.k₀ (some (.inl a))

noncomputable def ksvTable {A : Type} (M : Turing.FinTM2) (u : M.Γ M.k₀ ≃ A)
    (y : M.Γ M.k₁ ≃ Bool) : KSLocal A := by
  classical
  letI : Fintype M.K := M.kFin
  letI : Fintype M.σ := M.σFin
  letI : Fintype (M.Γ M.k₀) := M.Γk₀Fin
  exact {
    Q := KsvControl M
    B := KsvCell M
    start := (⟨some (M.m M.main),ksvProgramLabel M (some M.main)⟩,M.initialState)
    blank := ksvBlank M
    symbol := fun a => ksvLetter M (u.symm a)
    accept := fun _ b => ksvRead M M.k₁ (b M.k₁) = some (y.symm true)
    next := ksvNext M
    write := ksvWrite M
    stable := ksvStable M }

theorem ksvInitial {A : Type} (M : Turing.FinTM2) (u : M.Γ M.k₀ ≃ A)
    (y : M.Γ M.k₁ ≃ Bool) (x : List A) :
    ksvBefore M ((ksvTable M u y).init x) (Turing.initList M (x.map u.invFun)) := by
  refine ⟨rfl,rfl,?_⟩
  intro i k
  change ksvRead M k (((x[i]?).elim (ksvBlank M) (fun a => ksvLetter M (u.symm a))) k) = _
  by_cases hk : k = M.k₀
  · subst k
    have hin : (Turing.initList M (x.map u.invFun)).stk M.k₀ = x.map u.invFun := by
      simp [Turing.initList]
    rw [hin,List.getElem?_map]
    cases x[i]? <;> simp [ksvBlank,ksvLetter,ksvRead]
  · simp only [Turing.initList,dif_neg hk,List.getElem?_nil]
    cases x[i]? <;> simp [ksvBlank,ksvLetter,ksvRead,Function.update_of_ne hk]

theorem ksvTableCorrect {A : Type} (M : Turing.FinTM2) (u : M.Γ M.k₀ ≃ A)
    (y : M.Γ M.k₁ ≃ Bool) (x : List A) (b : Bool) (n t : ℕ)
    (h : Turing.TM2OutputsInTime M (x.map u.invFun) (some ([b].map y.invFun)) n)
    (ht : ksvBudget M * n ≤ t) :
    b = true ↔ (let m := ksvTable M u y; let r := m.tick^[t] (m.init x); m.accept r.1 (r.2 0)) := by
  let s : KsvRow M := (ksvTable M u y).init x
  let d := Turing.haltList M ([b].map y.invFun)
  obtain ⟨j,hj,hd⟩ := ksvMany M s _ d (ksvInitial M u y x) h.steps h.evals_in_steps
  have hjt := hj.trans ((Nat.mul_le_mul_left (ksvBudget M) h.steps_le_m).trans ht)
  have hf : ksvTick M ((ksvTick M)^[j] s) = (ksvTick M)^[j] s := ksvFrozen M _ hd.1
  have he : (ksvTick M)^[t] s = (ksvTick M)^[j] s := by
    rw [← Nat.sub_add_cancel hjt,Function.iterate_add_apply,Function.iterate_fixed hf]
  change b = true ↔ ksvRead M M.k₁ (((ksvTick M)^[t] s).2 0 M.k₁) = some (y.symm true)
  rw [he,hd.2.2 0 M.k₁]
  have ho : d.stk M.k₁ = [y.symm b] := by simp [d,Turing.haltList]
  rw [ho]
  exact (show b = true ↔ some (y.symm b) = some (y.symm true) by simp)

theorem ks2_local_of_time_bounded {A : Type} {V : Language A} {T : ℕ → ℕ} (h : TimeBounded A T V) :
    Finite A ∧ ∃ (m : KSLocal A) (C : ℕ), ∀ (x : List A) (t : ℕ),
      C * T x.length ≤ t → (x ∈ V ↔ let s := m.tick^[t] (m.init x); m.accept s.1 (s.2 0)) := by
  obtain ⟨f,⟨m,hm⟩,hf⟩ := h
  letI : Fintype (m.tm.Γ m.tm.k₀) := m.tm.Γk₀Fin
  refine ⟨Finite.of_equiv _ m.inputAlphabet, ksvTable m.tm m.inputAlphabet m.outputAlphabet,
    ksvBudget m.tm,?_⟩
  intro x t ht
  rw [hf x]
  exact ksvTableCorrect m.tm m.inputAlphabet m.outputAlphabet x (f x) (m.time x.length) t
    (m.outputsFun x) ((Nat.mul_le_mul_left _ (hm x.length)).trans ht)

theorem ks2_local_of_np {Γ : Type} {L : Language Γ} (h : NondeterministicPolyTimeBounded Γ L) :
    Finite Γ ∧ ∃ (p : Polynomial ℕ) (m : KSLocal (Γ ⊕ Unit)) (C : ℕ), ∀ x : List Γ,
      x ∈ L ↔ ∃ c : List Γ, c.length ≤ p.eval x.length ∧
        (let s := m.tick^[C * p.eval (x.length + 1 + p.eval x.length)] (m.init (pairEncode x c));
          m.accept s.1 (s.2 0)) := by
  obtain ⟨p,V,hV,hL⟩ := h
  obtain ⟨hfin,m,C,hM⟩ := ks2_local_of_time_bounded hV
  letI : Finite (Γ ⊕ Unit) := hfin
  refine ⟨Finite.of_injective (Sum.inl : Γ → Γ ⊕ Unit) Sum.inl_injective,p,m,C,?_⟩
  intro x
  rw [hL x]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  apply hM
  apply Nat.mul_le_mul_left
  apply Op75GeneralComposition.poly_eval_mono
  simp only [pairEncode,List.length_append,List.length_map,List.length_cons,List.length_nil]
  exact Nat.add_le_add_left hc _
