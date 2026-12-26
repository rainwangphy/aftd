import AFTD.Prelude
import AFTD.Kb.Tcs.StructuredStackProgramPolytime
import AFTD.Kb.Tcs.StackReverseCopySteps
import AFTD.Kb.Tcs.Op75Tm2InhabitedComp

/-!
# bounded_word_expression_polytime

Topic: np_completeness   Node: ee3f1b3460ff

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740 Section 4. Formal polynomial time reduction in the binary input model.

Every bounded word expression evaluated with all free variables initialized to the same input Boolean word is polynomial-time computable on TM2. The expressions include concatenation, binding, suffix iteration, dropping a prefix by length and branching on a top symbol.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def kstackLiteral (out : ℕ) : List Bool → KStackCode ℕ
  | [] => .nop
  | x::xs => .seq (.push out x) (kstackLiteral out xs)

theorem kstackLiteralRun (o : ℕ) (s : KStacks ℕ) (xs : List Bool) :
    KStackRun (kstackLiteral o xs) s (kstackPut s o (xs.reverse++s o)) (xs.length+1) := by
  induction xs generalizing s with
  | nil => simpa [kstackLiteral,kstackPut] using KStackRun.nop s
  | cons x xs I =>
    have h := KStackRun.seq (KStackRun.push s o x) (I (kstackPut s o (x::s o)))
    simpa [kstackLiteral,kstackPut,List.reverse_cons,List.append_assoc,Function.update_idem] using h

def kstackDrop (fuel data : ℕ) : KStackCode ℕ :=
  .loop fuel (.seq (.pop fuel) (.pop data))

theorem kstackDropRun (a b : ℕ) (ab : a≠b) (s : KStacks ℕ) (xs ys : List Bool) :
    KStackRun (kstackDrop a b) (kstackPut (kstackPut s a xs) b ys)
      (kstackPut (kstackPut s a []) b (ys.drop xs.length)) (3*xs.length+1) := by
  induction xs generalizing ys with
  | nil => simpa [kstackDrop] using (KStackRun.done (p := KStackCode.seq (.pop a) (.pop b))
      (s := kstackPut (kstackPut s a []) b ys) (by simp [kstackPut,ab]))
  | cons x xs I =>
    let u := kstackPut (kstackPut s a (x::xs)) b ys
    have ha : u a = x::xs := by simp [u,kstackPut,ab]
    have hp := KStackRun.pop u a
    have hq := KStackRun.pop (kstackPut u a ((u a).tail)) b
    have he : kstackPut (kstackPut u a ((u a).tail)) b ((kstackPut u a ((u a).tail) b).tail) =
        kstackPut (kstackPut s a xs) b ys.tail := by
      funext j; by_cases A : j=a <;> by_cases B : j=b <;> simp_all [kstackPut,u]
    rw [he] at hq
    have h := KStackRun.more (by rw [ha]; simp) (KStackRun.seq hp hq) (I ys.tail)
    convert h using 1 <;> first | rfl | simp [u,← List.drop_one,List.drop_drop,Nat.add_comm] <;> omega

theorem kstackDropStart (a b : ℕ) (ab : a≠b) (s : KStacks ℕ) :
    KStackRun (kstackDrop a b) s (kstackPut (kstackPut s a []) b ((s b).drop (s a).length)) (3*(s a).length+1) := by
  have H := kstackDropRun a b ab s (s a) (s b)
  simpa only [kstackPut,Function.update_eq_self] using H

theorem kstackClearStart (a : ℕ) (s : KStacks ℕ) :
    KStackRun (kstackClear a) s (kstackPut s a []) (2*(s a).length+1) := by
  simpa only [kstackPut,Function.update_eq_self] using kstackClearRun a s (s a)

inductive KWord
  | var (j : ℕ)
  | lit (w : List Bool)
  | cat (a b : KWord)
  | bind (a b : KWord)
  | each (a b : KWord)
  | drop (a b : KWord)
  | test (a e f t : KWord)

def kwordCons {A : Type} (a : A) (env : ℕ → A) : ℕ → A
  | 0 => a
  | n+1 => env n

def kwordEach (f : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | x::xs => f (x::xs) ++ kwordEach f xs

def kwordEval (env : ℕ → List Bool) : KWord → List Bool
  | .var i => env i
  | .lit w => w
  | .cat a b => kwordEval env a ++ kwordEval env b
  | .bind a b => kwordEval (kwordCons (kwordEval env a) env) b
  | .each a b => kwordEach (fun w => kwordEval (kwordCons w env) b) (kwordEval env a)
  | .drop a b => (kwordEval env b).drop (kwordEval env a).length
  | .test a e f t => kstackBranch (kwordEval env e) (kwordEval env f) (kwordEval env t) (kwordEval env a).head?

def kwordProg : KWord → (ℕ → ℕ) → ℕ → ℕ → KStackCode ℕ
  | .var j, env, out, h => kstackCopy (env j) out h
  | .lit w, _, out, _ => kstackLiteral out w
  | .cat a b, env, out, h => .seq (kwordProg a env out h) (kwordProg b env out h)
  | .bind a b, env, out, h => .seq (kwordProg a env h (h+2)) (.seq (kstackMove h (h+1))
        (.seq (kwordProg b (kwordCons (h+1) env) out (h+2)) (kstackClear (h+1))))
  | .each a b, env, out, h => .seq (kwordProg a env h (h+2)) (.seq (kstackMove h (h+1))
        (.loop (h+1) (.seq (kwordProg b (kwordCons (h+1) env) out (h+2)) (.pop (h+1)))))
  | .drop a b, env, out, h => .seq (kwordProg a env h (h+3)) (.seq (kwordProg b env (h+1) (h+3))
        (.seq (kstackMove (h+1) (h+2)) (.seq (kstackDrop h (h+2)) (kstackMove (h+2) out))))
  | .test a e f t, env, out, h => .seq (kwordProg a env h (h+2)) (.seq (kstackMove h (h+1))
        (.test (h+1) (.seq (kstackClear (h+1)) (kwordProg e env out h))
          (.seq (kstackClear (h+1)) (kwordProg f env out h))
          (.seq (kstackClear (h+1)) (kwordProg t env out h))))

def KWordEnv (env : ℕ → ℕ) (out h B : ℕ) (s : KStacks ℕ) : Prop :=
  out < h ∧ (∀ j, env j < h ∧ env j ≠ out ∧ (s (env j)).length ≤ B) ∧ ∀ j, h ≤ j → s j = []

def KWordCorrect (p : KWord) (P : Polynomial ℕ) : Prop :=
  ∀ env out h B s, KWordEnv env out h B s →
    let y := kwordEval (s ∘ env) p
    ∃ n, KStackRun (kwordProg p env out h) s (kstackPut s out (y.reverse ++ s out)) n ∧ n+y.length ≤ P.eval B

theorem kwordEnvRead {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s) (k : ℕ)
    (hk : k = out ∨ h ≤ k) (v : List Bool) : kstackPut s k v ∘ env = s ∘ env := by
  funext j
  have he := H.2.1 j
  simp only [Function.comp_apply,kstackPut,Function.update_of_ne (show env j ≠ k by rcases hk with rfl | hk <;> omega)]

theorem kwordEnvOut {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s)
    (v : List Bool) : KWordEnv env out h B (kstackPut s out v) := by
  refine ⟨H.1,fun j => ?_,fun j hj => ?_⟩
  · obtain ⟨a,b,c⟩ := H.2.1 j
    exact ⟨a,b,by simpa [kstackPut,b] using c⟩
  · simpa [kstackPut,show j≠out by have := H.1; omega] using H.2.2 j hj

theorem kwordEnvLocal {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s)
    (k t : ℕ) (hk : h ≤ k) (ht : k < t) : KWordEnv env k t B s := by
  exact ⟨ht,fun j => by obtain ⟨a,b,c⟩ := H.2.1 j; exact ⟨by omega,by omega,c⟩,
    fun j hj => H.2.2 j (by omega)⟩

theorem kwordEnvExtend {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s)
    (v : List Bool) (k t : ℕ) (hk : h ≤ k) (ht : k < t) :
    KWordEnv (kwordCons k env) out t (B+v.length) (kstackPut s k v) := by
  refine ⟨by have := H.1; omega,fun j => ?_,fun j hj => ?_⟩
  · cases j with
    | zero =>
      change k<t ∧ k≠out ∧ (kstackPut s k v k).length ≤ _
      simp [kstackPut,ht,show k≠out by have := H.1; omega]
    | succ j =>
      obtain ⟨a,b,c⟩ := H.2.1 j
      change env j<t ∧ env j≠out ∧ (kstackPut s k v (env j)).length ≤ _
      exact ⟨by omega,b,by simp [kstackPut,show env j≠k by omega]; omega⟩
  · simpa [kstackPut,show j≠k by omega] using H.2.2 j (by omega)

theorem kwordExtendRead {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s)
    (v : List Bool) (k : ℕ) (hk : h ≤ k) :
    kstackPut s k v ∘ kwordCons k env = kwordCons v (s ∘ env) := by
  funext j
  cases j with
  | zero => simp [kwordCons,kstackPut]
  | succ j =>
    have he := H.2.1 j
    simp [kwordCons,kstackPut,show env j≠k by omega]

theorem kwordExtractLocal {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s) (e : KWord)
    (P : Polynomial ℕ) (I : KWordCorrect e P) :
    let x := kwordEval (s ∘ env) e
    ∃ n, KStackRun (.seq (kwordProg e env h (h+2)) (kstackMove h (h+1))) s
      (kstackPut s (h+1) x) n ∧ n+x.length ≤ 6*(P.eval B)+1 := by
  dsimp only
  let x := kwordEval (s ∘ env) e
  obtain ⟨n,hn,hb⟩ := I env h (h+2) B s (kwordEnvLocal H h (h+2) le_rfl (by omega))
  change KStackRun _ s (kstackPut s h (x.reverse++s h)) n at hn
  have h0 := H.2.2 h le_rfl
  have h1 := H.2.2 (h+1) (by omega)
  rw [h0,List.append_nil] at hn
  have m := kstackMoveStart h (h+1) (by omega) (kstackPut s h x.reverse)
  have ht : kstackPut (kstackPut (kstackPut s h x.reverse) h []) (h+1)
      (((kstackPut s h x.reverse) h).reverse++kstackPut s h x.reverse (h+1)) = kstackPut s (h+1) x := by
    have U : Function.update s h [] = s := by rw [← h0,Function.update_eq_self]
    simp [kstackPut,h1,Function.update_idem,U]
  rw [ht] at m
  simp only [kstackPut,Function.update_self,List.length_reverse] at m
  have E := KStackRun.seq hn m
  exact ⟨_,E,by change n+x.length ≤ _ at hb; change (4*x.length+1+n)+x.length ≤ _; omega⟩

theorem kstackSeqAssoc {K : Type} [DecidableEq K] {a b c : KStackCode K} {s t n}
    (h : KStackRun (.seq (.seq a b) c) s t n) : KStackRun (.seq a (.seq b c)) s t n := by
  cases h with
  | seq H C => cases H with
    | seq A B => simpa only [Nat.add_assoc] using KStackRun.seq A (KStackRun.seq B C)

theorem kwordClearLocal {s : KStacks ℕ} {h out : ℕ} (hne : h ≠ out) (hzero : s h = [])
    (x z : List Bool) :
    KStackRun (kstackClear h) (kstackPut (kstackPut s h x) out z) (kstackPut s out z) (2*x.length+1) := by
  have H := kstackClearStart h (kstackPut (kstackPut s h x) out z)
  have E : kstackPut (kstackPut (kstackPut s h x) out z) h [] = kstackPut s out z := by
    funext i; by_cases A : i=h <;> by_cases B : i=out <;> simp_all [kstackPut]
  rw [E] at H
  simpa only [kstackPut,Function.update_of_ne hne,Function.update_self] using H

theorem kwordSavedLocal {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s)
    (i k t : ℕ) (hi : h ≤ i) (hk : h ≤ k) (it : i<t) (kt : k<t) (x : List Bool) :
    KWordEnv env k t B (kstackPut s i x) := by
  refine ⟨kt,fun j => ?_,fun j hj => ?_⟩
  · obtain ⟨a,b,c⟩ := H.2.1 j
    exact ⟨by omega,by omega,by simpa [kstackPut,show env j≠i by omega] using c⟩
  · simpa [kstackPut,show j≠i by omega] using H.2.2 j (by omega)

theorem kwordDropLocalRun (s : KStacks ℕ) (o k : ℕ) (ho : o<k)
    (h0 : s k = []) (h1 : s (k+1) = []) (h2 : s (k+2) = []) (x y : List Bool) :
    ∃ n ≤ 8*y.length+3*x.length+3,
      KStackRun (.seq (kstackMove (k+1) (k+2)) (.seq (kstackDrop k (k+2)) (kstackMove (k+2) o)))
        (kstackPut (kstackPut s k x.reverse) (k+1) y.reverse)
        (kstackPut s o ((y.drop x.length).reverse++s o)) n := by
  let a := kstackPut (kstackPut s k x.reverse) (k+1) y.reverse
  let b := kstackPut (kstackPut s k x.reverse) (k+2) y
  let c := kstackPut s (k+2) (y.drop x.length)
  have m := kstackMoveStart (k+1) (k+2) (by omega) a
  have r : kstackPut (kstackPut a (k+1) []) (k+2) ((a (k+1)).reverse++a (k+2)) = b := by
    funext j; by_cases A : j=k <;> by_cases B : j=k+1 <;> by_cases C : j=k+2 <;>
      simp_all [a,b,kstackPut]
  rw [r] at m
  have d := kstackDropStart k (k+2) (by omega) b
  have r' : kstackPut (kstackPut b k []) (k+2) ((b (k+2)).drop (b k).length) = c := by
    funext j; by_cases A : j=k <;> by_cases C : j=k+2 <;> simp_all [b,c,kstackPut]
  rw [r'] at d
  have u := kstackMoveStart (k+2) o (by omega) c
  have r'' : kstackPut (kstackPut c (k+2) []) o ((c (k+2)).reverse++c o) =
      kstackPut s o ((y.drop x.length).reverse++s o) := by
    funext j; by_cases A : j=o <;> by_cases C : j=k+2 <;> simp_all [c,kstackPut,show o≠k+2 by omega] <;> omega
  rw [r''] at u
  refine ⟨_,?_,.seq m (.seq d u)⟩
  simp [a,b,c,kstackPut]; omega

theorem kwordLoopRun {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s)
    (p : KWord) (P : Polynomial ℕ) (I : KWordCorrect p P) (w z : List Bool) (L : ℕ) (hl : w.length ≤ L) :
    let ev := fun t => kwordEval (kwordCons t (s ∘ env)) p
    ∃ n, KStackRun (.loop (h+1) (.seq (kwordProg p (kwordCons (h+1) env) out (h+2)) (.pop (h+1))))
      (kstackPut (kstackPut s out z) (h+1) w)
      (kstackPut s out ((kwordEach ev w).reverse++z)) n ∧
      n+(kwordEach ev w).length ≤ (P.eval (B+L)+2)*w.length+1 := by
  dsimp only
  let ev := fun t => kwordEval (kwordCons t (s ∘ env)) p
  have hne : h+1 ≠ out := by have := H.1; omega
  have h0 : s (h+1) = [] := H.2.2 _ (by omega)
  induction w generalizing z with
  | nil =>
    have he : kstackPut (kstackPut s out z) (h+1) [] = kstackPut s out z := by
      rw [show ([] : List Bool) = kstackPut s out z (h+1) by simp [kstackPut,hne,h0],kstackPut,Function.update_eq_self]
    rw [he]
    exact ⟨1,by simpa [kwordEach] using (KStackRun.done (p := KStackCode.seq _ _)
      (s := kstackPut s out z) (by simp [kstackPut,hne,h0])),by simp [kwordEach]⟩
  | cons x xs IH =>
    let y := ev (x::xs)
    let st := kstackPut (kstackPut s out z) (h+1) (x::xs)
    have H' := kwordEnvOut H z
    have E := kwordEnvExtend H' (x::xs) (h+1) (h+2) (by omega) (by omega)
    obtain ⟨n,run,bd⟩ := I _ out (h+2) (B+(x::xs).length) st E
    have he : st ∘ kwordCons (h+1) env = kwordCons (x::xs) (s ∘ env) := by
      rw [show st = _ from rfl,kwordExtendRead H' _ _ (by omega),kwordEnvRead H out (Or.inl rfl)]
    rw [he] at run bd
    change n+y.length ≤ P.eval (B+(x::xs).length) at bd
    have hm := Op75GeneralComposition.poly_eval_mono P (show B+(x::xs).length ≤ B+L by omega)
    have hs : st out=z := by simp [st,kstackPut,hne.symm]
    change KStackRun _ st (kstackPut st out (y.reverse++st out)) n at run
    rw [hs] at run
    have pop := KStackRun.pop (kstackPut st out (y.reverse++z)) (h+1)
    have he' : kstackPut (kstackPut st out (y.reverse++z)) (h+1)
        ((kstackPut st out (y.reverse++z) (h+1)).tail) = kstackPut (kstackPut s out (y.reverse++z)) (h+1) xs := by
      funext j; by_cases A : j=out <;> by_cases B' : j=h+1 <;> simp_all [kstackPut,st]
    rw [he'] at pop
    obtain ⟨m,rest,bm⟩ := IH (y.reverse++z) (by simp at hl; omega)
    have allrun := KStackRun.more (by simp [st,kstackPut]) (KStackRun.seq run pop) rest
    refine ⟨m+(1+n)+1,?_,?_⟩
    · simpa only [kwordEach,List.reverse_append,List.append_assoc,y,ev] using allrun
    · simp only [kwordEach,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one] at *
      change _+(y.length+_) ≤ _
      omega

theorem kwordChooseRun {env : ℕ → ℕ} {out h B s} (H : KWordEnv env out h B s) (x : List Bool)
    (e f t : KWord) (E F T : Polynomial ℕ) (Ie : KWordCorrect e E) (If' : KWordCorrect f F) (It : KWordCorrect t T) :
    let word := kstackBranch (kwordEval (s ∘ env) e) (kwordEval (s ∘ env) f) (kwordEval (s ∘ env) t) x.head?
    ∃ n, KStackRun (.test (h+1) (.seq (kstackClear (h+1)) (kwordProg e env out h))
      (.seq (kstackClear (h+1)) (kwordProg f env out h)) (.seq (kstackClear (h+1)) (kwordProg t env out h)))
      (kstackPut s (h+1) x) (kstackPut s out (word.reverse++s out)) n ∧
      n+word.length ≤ 2*x.length+2+E.eval B+F.eval B+T.eval B := by
  dsimp only
  have clear := kstackClearRun (h+1) s x
  rw [show kstackPut s (h+1) [] = s by rw [← H.2.2 (h+1) (by omega),kstackPut,Function.update_eq_self]] at clear
  have key (p : KWord) (P : Polynomial ℕ) (I : KWordCorrect p P) := I env out h B s H
  cases hh : x.head? with
  | none =>
    obtain ⟨n,R,bd⟩ := key e E Ie
    exact ⟨_,.test (by simp only [kstackPut,Function.update_self,hh,kstackBranch]; exact .seq clear R),by simp [kstackBranch]; omega⟩
  | some b => cases b with
    | false =>
      obtain ⟨n,R,bd⟩ := key f F If'
      exact ⟨_,.test (by simp only [kstackPut,Function.update_self,hh,kstackBranch]; exact .seq clear R),by simp [kstackBranch]; omega⟩
    | true =>
      obtain ⟨n,R,bd⟩ := key t T It
      exact ⟨_,.test (by simp only [kstackPut,Function.update_self,hh,kstackBranch]; exact .seq clear R),by simp [kstackBranch]; omega⟩

theorem kwordCorrect (p : KWord) : ∃ P, KWordCorrect p P := by
  induction p with
  | var j =>
    refine ⟨Polynomial.C 11 * Polynomial.X + Polynomial.C 2,?_⟩
    intro env out h B s H
    obtain ⟨hj,hjo,hb⟩ := H.2.1 j
    refine ⟨_,stack_reverse_copy_steps _ _ _ hjo (by omega) (by have := H.1; omega) s (H.2.2 h le_rfl),?_⟩
    simp [kwordEval]; omega
  | lit w =>
    refine ⟨Polynomial.C (2*w.length+1),?_⟩
    intro env out h B s H
    exact ⟨_,kstackLiteralRun out s w,by simp [kwordEval]; omega⟩
  | cat a b A B' =>
    obtain ⟨P,I⟩ := A
    obtain ⟨Q,J⟩ := B'
    refine ⟨P+Q,?_⟩
    intro env o h B s H
    let x := kwordEval (s ∘ env) a
    let y := kwordEval (s ∘ env) b
    obtain ⟨n,hu,hn⟩ := I env o h B s H
    let z := x.reverse++s o
    obtain ⟨m,hv,hm⟩ := J env o h B (kstackPut s o z) (kwordEnvOut H z)
    rw [kwordEnvRead H o (Or.inl rfl)] at hv hm
    refine ⟨m+n,?_,?_⟩
    · simpa [kwordProg,kwordEval,kstackPut,Function.update_idem,z,x,List.reverse_append,List.append_assoc] using KStackRun.seq hu hv
    · simp only [kwordEval,List.length_append,Polynomial.eval_add]; omega
  | bind a b A D =>
    obtain ⟨P,I⟩ := A
    obtain ⟨Q,J⟩ := D
    refine ⟨Polynomial.C 8*P+Q.comp (Polynomial.X+P)+Polynomial.C 2,?_⟩
    intro env o h B s H
    let x := kwordEval (s ∘ env) a
    obtain ⟨n,read,hr⟩ := kwordExtractLocal H a P I
    let s' := kstackPut s (h+1) x
    have he := kwordEnvExtend H x (h+1) (h+2) (by omega) (by omega)
    obtain ⟨m,R,hb⟩ := J _ o (h+2) (B+x.length) s' he
    rw [show s' ∘ kwordCons (h+1) env = _ from kwordExtendRead H x _ (by omega)] at R hb
    let y := kwordEval (kwordCons x (s ∘ env)) b
    have hne : h+1 ≠ o := by have := H.1; omega
    have ho : s' o = s o := by simp [s',kstackPut,hne.symm]
    rw [ho] at R
    have C := kwordClearLocal hne (H.2.2 (h+1) (by omega)) x (y.reverse++s o)
    have allrun := kstackSeqAssoc (KStackRun.seq read (KStackRun.seq R C))
    obtain ⟨na,_,ha⟩ := I env o h B s H
    change na+x.length ≤ _ at ha
    have mono := Op75GeneralComposition.poly_eval_mono Q (show B+x.length≤B+P.eval B by omega)
    change Q.eval (B+x.length) ≤ Q.eval (B+P.eval B) at mono
    refine ⟨_,allrun,?_⟩
    change n+x.length ≤ _ at hr
    change m+y.length ≤ _ at hb
    change _+y.length ≤ _
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_X]; omega
  | each a b A D =>
    obtain ⟨P,I⟩ := A
    obtain ⟨Q,J⟩ := D
    refine ⟨Polynomial.C 6*P + (Q.comp (Polynomial.X+P)+Polynomial.C 2)*P+Polynomial.C 2,?_⟩
    intro env o h B s H
    let x := kwordEval (s ∘ env) a
    obtain ⟨n,read,hr⟩ := kwordExtractLocal H a P I
    obtain ⟨na,_,ha⟩ := I env o h B s H
    change na+x.length ≤ _ at ha
    obtain ⟨m,R,hb⟩ := kwordLoopRun H b Q J x (s o) (P.eval B) (by omega)
    simp only [kstackPut,Function.update_eq_self] at R
    have hh := kstackSeqAssoc (KStackRun.seq read R)
    refine ⟨_,hh,?_⟩
    have mul := Nat.mul_le_mul_left (Q.eval (B+P.eval B)+2) (show x.length ≤ P.eval B by omega)
    change n+x.length ≤ _ at hr
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
    change m+n+(kwordEach _ x).length ≤ _
    omega
  | drop a b A D =>
    obtain ⟨P,I⟩ := A
    obtain ⟨Q,J⟩ := D
    refine ⟨Polynomial.C 4*P+Polynomial.C 10*Q+Polynomial.C 3,?_⟩
    intro env o h B s H
    let x := kwordEval (s ∘ env) a
    let y := kwordEval (s ∘ env) b
    obtain ⟨n,R,hn⟩ := I env h (h+3) B s (kwordEnvLocal H _ _ le_rfl (by omega))
    rw [H.2.2 h le_rfl,List.append_nil] at R
    let s' := kstackPut s h x.reverse
    obtain ⟨m,S,hm⟩ := J env (h+1) (h+3) B s' (kwordSavedLocal H _ _ _ le_rfl (by omega) (by omega) (by omega) _)
    have hr : s' ∘ env = s ∘ env := kwordEnvRead H _ (Or.inr le_rfl) _
    have hf : s' (h+1) = [] := by simp [s',kstackPut,H.2.2 (h+1) (by omega)]
    rw [hr,hf,List.append_nil] at S
    rw [hr] at hm
    obtain ⟨l,hl,F⟩ := kwordDropLocalRun s o h H.1 (H.2.2 _ le_rfl) (H.2.2 _ (by omega)) (H.2.2 _ (by omega)) x y
    refine ⟨_,KStackRun.seq R (KStackRun.seq S F),?_⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    change n+x.length ≤ _ at hn
    change m+y.length ≤ _ at hm
    change _+(y.drop x.length).length ≤ _
    simp; omega
  | test a e f t A E F T =>
    obtain ⟨P,I⟩ := A
    obtain ⟨U,J⟩ := E
    obtain ⟨V,D⟩ := F
    obtain ⟨W,G⟩ := T
    refine ⟨Polynomial.C 8*P+U+V+W+Polynomial.C 3,?_⟩
    intro env o h B s H
    let x := kwordEval (s ∘ env) a
    obtain ⟨n,rd,hr⟩ := kwordExtractLocal H a P I
    obtain ⟨m,R,hm⟩ := kwordChooseRun H x e f t U V W J D G
    obtain ⟨na,_,ha⟩ := I env o h B s H
    change na+x.length ≤ _ at ha
    change n+x.length ≤ _ at hr
    dsimp [x] at hm hr ha
    exact ⟨_,kstackSeqAssoc (KStackRun.seq rd R),by
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,kwordEval]; omega⟩

theorem bounded_word_expression_polytime (p : KWord) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun w => kwordEval (fun _ => w) p)) := by
  obtain ⟨P,I⟩ := kwordCorrect p
  let pr : KStackCode ℕ := .seq (kwordProg p (fun _ => 0) 1 3) (.seq (kstackClear 0) (kstackMove 1 2))
  apply kstackNat_polytime 0 2 pr _ (Polynomial.C 6*P+Polynomial.C 2*Polynomial.X+Polynomial.C 2)
  intro x
  let s := kstackOnly 0 x
  have H : KWordEnv (fun _ => 0) 1 3 x.length s := by
    refine ⟨by decide,fun j => ⟨by norm_num,by norm_num,?_⟩,fun j hj => ?_⟩
    · simp [s,kstackOnly,kstackPut]
    · simp [s,kstackOnly,kstackPut,show j ≠ 0 by omega]
  obtain ⟨n,R,hn⟩ := I (fun _ => 0) 1 3 x.length s H
  have hr : s ∘ (fun _ : ℕ => 0) = fun _ => x := by funext j; simp [s,kstackOnly,kstackPut]
  rw [hr] at R hn
  let y := kwordEval (fun _ => x) p
  change KStackRun _ s (kstackPut s 1 (y.reverse++s 1)) n at R
  rw [show s 1 = [] by simp [s,kstackOnly,kstackPut],List.append_nil] at R
  have cl := kstackClearStart 0 (kstackPut s 1 y.reverse)
  let u := kstackOnly 1 y.reverse
  have Hc : kstackPut (kstackPut s 1 y.reverse) 0 [] = u := by
    funext j; by_cases A : j=0 <;> by_cases B : j=1 <;> simp_all [s,u,kstackOnly,kstackPut]
  rw [Hc] at cl
  have m := kstackMoveStart 1 2 (by decide) u
  have Hm : kstackPut (kstackPut u 1 []) 2 ((u 1).reverse++u 2) = kstackOnly 2 y := by
    funext j; by_cases A : j=1 <;> by_cases B : j=2 <;> simp_all [u,kstackOnly,kstackPut]
  rw [Hm] at m
  refine ⟨_,?_,KStackRun.seq R (KStackRun.seq cl m)⟩
  simp [s,u,kstackOnly,kstackPut]
  change n+y.length ≤ _ at hn
  omega
