import AFTD.Prelude
import AFTD.Kb.Tcs.StructuredStackProgramPolytime

/-!
# stack_reverse_copy_steps

Topic: np_completeness   Node: 8f1143411b5e

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740 Section 4. Formal polynomial time reduction in the binary input model.

On three distinct stacks a,b,f with f initially empty, the reverse-copy routine preserves a, prepends its reversal to b and clears f, in exactly ten times the length of a plus two steps.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def kstackMax : KStackCode ℕ → ℕ
  | .nop => 0
  | .push k _ | .pop k => k
  | .seq p q => max (kstackMax p) (kstackMax q)
  | .test k e f t => max k (max (kstackMax e) (max (kstackMax f) (kstackMax t)))
  | .loop k p => max k (kstackMax p)

def kstackRename {K J : Type} (g : K → J) : KStackCode K → KStackCode J
  | .nop => .nop
  | .push k b => .push (g k) b
  | .pop k => .pop (g k)
  | .seq p q => .seq (kstackRename g p) (kstackRename g q)
  | .test k e f t => .test (g k) (kstackRename g e) (kstackRename g f) (kstackRename g t)
  | .loop k p => .loop (g k) (kstackRename g p)

def kstackMod (N : ℕ) (k : ℕ) : Fin (N+1) := ⟨k%(N+1),Nat.mod_lt _ (by omega)⟩

theorem kstackRestrictPut (s : KStacks ℕ) (N k : ℕ) (v : List Bool) (h : k ≤ N) :
    (kstackPut s k v) ∘ Fin.val = kstackPut (s ∘ Fin.val) (kstackMod N k) v := by
  funext i
  have hh : (kstackMod N k).val = k := Nat.mod_eq_of_lt (by omega)
  by_cases E : i = kstackMod N k
  · subst i; simp [kstackPut,Function.comp_def,hh]
  · have H : i.val ≠ k := fun he => E (Fin.ext (he.trans hh.symm))
    simp [kstackPut,Function.comp_def,E,H]

theorem kstackRestrictRun {p : KStackCode ℕ} {s t n} (h : KStackRun p s t n) (N : ℕ)
    (hb : kstackMax p ≤ N) :
    KStackRun (kstackRename (kstackMod N) p) (s ∘ Fin.val) (t ∘ Fin.val) n := by
  induction h with
  | nop => exact .nop _
  | push s k b =>
    have hh : k ≤ N := hb
    rw [kstackRestrictPut _ _ _ _ hh]
    simpa only [kstackRename,Function.comp_apply,kstackMod,Nat.mod_eq_of_lt (show k < N+1 by omega)]
      using KStackRun.push (s ∘ Fin.val) (kstackMod N k) b
  | pop s k =>
    have hh : k ≤ N := hb
    rw [kstackRestrictPut _ _ _ _ hh]
    simpa only [kstackRename,Function.comp_apply,kstackMod,Nat.mod_eq_of_lt (show k < N+1 by omega)]
      using KStackRun.pop (s ∘ Fin.val) (kstackMod N k)
  | seq _ _ P Q =>
    simp only [kstackMax,max_le_iff] at hb
    exact .seq (P hb.1) (Q hb.2)
  | @test k e f a s t i _ I =>
    simp only [kstackMax,max_le_iff] at hb
    have hh : (kstackMod N k).val = k := Nat.mod_eq_of_lt (by omega)
    apply KStackRun.test
    simp only [Function.comp_apply,hh]
    cases E : (s k).head? with
    | none => simp only [E,kstackBranch] at I ⊢; exact I hb.2.1
    | some b => cases b <;> simp only [E,kstackBranch] at I ⊢
                · exact I hb.2.2.1
                · exact I hb.2.2.2
  | @done k p s E =>
    simp only [kstackMax,max_le_iff] at hb
    exact .done (by simpa [kstackMod,Nat.mod_eq_of_lt (show k<N+1 by omega)] using E)
  | @more k p s t u i j ne _ _ P Q =>
    have H := hb
    simp only [kstackMax,max_le_iff] at H
    exact .more (by simpa [kstackMod,Nat.mod_eq_of_lt (show k<N+1 by omega)] using ne) (P H.2) (Q hb)

theorem kstackNat_polytime (input output : ℕ) (p : KStackCode ℕ) (f : List Bool → List Bool)
    (P : Polynomial ℕ) (h : ∀ x, ∃ n ≤ P.eval x.length, KStackRun p (kstackOnly input x) (kstackOnly output (f x)) n) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) := by
  let N := max (kstackMax p) (max input output)
  apply structured_stack_program_polytime (kstackMod N input) (kstackMod N output) (kstackRename (kstackMod N) p) f P
  intro x
  obtain ⟨n,hn,hr⟩ := h x
  have key := kstackRestrictRun hr N (by simp [N])
  unfold kstackOnly at key ⊢
  rw [kstackRestrictPut _ _ _ _ (show input ≤ N by simp [N]),
    kstackRestrictPut _ _ _ _ (show output ≤ N by simp [N])] at key
  exact ⟨n,hn,key⟩

def KStackBound {K : Type} [DecidableEq K] (p : KStackCode K) (s t : KStacks K) (B : ℕ) : Prop :=
  ∃ n ≤ B, KStackRun p s t n

theorem kstackBoundMono {K : Type} [DecidableEq K] {p : KStackCode K} {s t i j}
    (h : KStackBound p s t i) (ij : i ≤ j) : KStackBound p s t j := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,hn.trans ij,h⟩

theorem kstackBoundSeq {K : Type} [DecidableEq K] {p q : KStackCode K} {s t u i j}
    (P : KStackBound p s t i) (Q : KStackBound q t u j) : KStackBound (.seq p q) s u (i+j) := by
  obtain ⟨m,hm,P⟩ := P
  obtain ⟨n,hn,Q⟩ := Q
  exact ⟨n+m,by omega,.seq P Q⟩

def kstackClear (a : ℕ) : KStackCode ℕ := .loop a (.pop a)

theorem kstackClearRun (a : ℕ) (s : KStacks ℕ) (xs : List Bool) :
    KStackRun (kstackClear a) (kstackPut s a xs) (kstackPut s a []) (2*xs.length+1) := by
  induction xs with
  | nil => exact .done (by simp [kstackPut])
  | cons b xs I =>
    have hp := KStackRun.pop (kstackPut s a (b::xs)) a
    simp only [kstackPut,Function.update_self,List.tail_cons,Function.update_idem] at hp
    have h := KStackRun.more (p := KStackCode.pop a) (by simp [kstackPut]) hp I
    convert h using 1 <;> first | rfl | simp <;> omega

def kstackCopyTop (a b : ℕ) : KStackCode ℕ := .test a .nop (.push b false) (.push b true)

theorem kstackCopyTopRun (a b : ℕ) (s : KStacks ℕ) (x : Bool) (xs : List Bool)
    (h : s a = x::xs) : KStackRun (kstackCopyTop a b) s (kstackPut s b (x::s b)) 2 := by
  apply KStackRun.test
  cases x <;> simp only [h,List.head?_cons,kstackBranch] <;> exact .push _ _ _

def kstackMove (a b : ℕ) : KStackCode ℕ := .loop a (.seq (kstackCopyTop a b) (.pop a))

theorem kstackMoveRun (a b : ℕ) (ab : a ≠ b) (s : KStacks ℕ) (xs ys : List Bool) :
    KStackRun (kstackMove a b) (kstackPut (kstackPut s a xs) b ys)
      (kstackPut (kstackPut s a []) b (xs.reverse++ys)) (4*xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact .done (by simp [kstackPut,ab])
  | cons x xs I =>
    let u := kstackPut (kstackPut s a (x::xs)) b ys
    have ha : u a = x::xs := by simp [u,kstackPut,ab]
    have hb : u b = ys := by simp [u,kstackPut]
    have c := kstackCopyTopRun a b u x xs ha
    rw [hb] at c
    have d := KStackRun.pop (kstackPut u b (x::ys)) a
    have hd : kstackPut (kstackPut u b (x::ys)) a ((kstackPut u b (x::ys) a).tail) =
        kstackPut (kstackPut s a xs) b (x::ys) := by
      funext j; by_cases A : j=a <;> by_cases B : j=b <;> simp_all [kstackPut,u]
    rw [hd] at d
    have h := KStackRun.more (by rw [ha]; simp) (KStackRun.seq c d) (I (x::ys))
    convert h using 1 <;> first | rfl | simp [u,List.reverse_cons,List.append_assoc] <;> omega

theorem kstackMoveStart (a b : ℕ) (ab : a ≠ b) (s : KStacks ℕ) :
    KStackRun (kstackMove a b) s (kstackPut (kstackPut s a []) b ((s a).reverse++s b)) (4*(s a).length+1) := by
  have h := kstackMoveRun a b ab s (s a) (s b)
  simpa only [kstackPut,Function.update_eq_self] using h

def kstackCopy (a b tmp : ℕ) : KStackCode ℕ := .seq (.loop a
  (.seq (kstackCopyTop a b) (.seq (kstackCopyTop a tmp) (.pop a)))) (kstackMove tmp a)

theorem kstackCopyLoop (a b f : ℕ) (ab : a≠b) (af : a≠f) (bf : b≠f)
    (s : KStacks ℕ) (xs ys zs : List Bool) :
    let st := fun x y z => kstackPut (kstackPut (kstackPut s a x) b y) f z
    KStackRun (.loop a (.seq (kstackCopyTop a b) (.seq (kstackCopyTop a f) (.pop a))))
      (st xs ys zs) (st [] (xs.reverse++ys) (xs.reverse++zs)) (6*xs.length+1) := by
  dsimp only
  induction xs generalizing ys zs with
  | nil => exact .done (by simp [kstackPut,ab,af])
  | cons x xs I =>
    let u := kstackPut (kstackPut (kstackPut s a (x::xs)) b ys) f zs
    have ha : u a = x::xs := by simp [u,kstackPut,ab,af]
    have hb : u b = ys := by simp [u,kstackPut,bf]
    have hf : u f = zs := by simp [u,kstackPut]
    have c := kstackCopyTopRun a b u x xs ha
    rw [hb] at c
    have d := kstackCopyTopRun a f (kstackPut u b (x::ys)) x xs (by simp [kstackPut,ab,ha])
    have hz : kstackPut u b (x::ys) f = zs := by simp [kstackPut,Ne.symm bf,hf]
    rw [hz] at d
    have e := KStackRun.pop (kstackPut (kstackPut u b (x::ys)) f (x::zs)) a
    have he : kstackPut (kstackPut (kstackPut u b (x::ys)) f (x::zs)) a
        ((kstackPut (kstackPut u b (x::ys)) f (x::zs) a).tail) =
        kstackPut (kstackPut (kstackPut s a xs) b (x::ys)) f (x::zs) := by
      funext j; by_cases A : j=a <;> by_cases B : j=b <;> by_cases F : j=f <;> simp_all [kstackPut,u]
    rw [he] at e
    have h := KStackRun.more (by rw [ha]; simp) (KStackRun.seq c (KStackRun.seq d e)) (I (x::ys) (x::zs))
    convert h using 1 <;> first | rfl | simp [u,List.reverse_cons,List.append_assoc] <;> omega

theorem stack_reverse_copy_steps (a b f : ℕ) (ab : a≠b) (af : a≠f) (bf : b≠f) (s : KStacks ℕ) (hf : s f = []) :
    KStackRun (kstackCopy a b f) s (kstackPut s b ((s a).reverse++s b)) (10*(s a).length+2) := by
  have h := kstackCopyLoop a b f ab af bf s (s a) (s b) []
  simp only [kstackPut,Function.update_eq_self,List.append_nil] at h
  rw [show Function.update s f [] = s by rw [← hf,Function.update_eq_self]] at h
  let t := kstackPut (kstackPut (kstackPut s a []) b ((s a).reverse++s b)) f (s a).reverse
  have m := kstackMoveStart f a af.symm t
  have H : kstackPut (kstackPut t f []) a ((t f).reverse++t a) = kstackPut s b ((s a).reverse++s b) := by
    funext j; by_cases A : j=a <;> by_cases B : j=b <;> by_cases F : j=f <;> simp_all [t,kstackPut]
  rw [H] at m
  have final := KStackRun.seq h m
  convert final using 1 <;> first | rfl | omega | simp [t,kstackPut] <;> omega
