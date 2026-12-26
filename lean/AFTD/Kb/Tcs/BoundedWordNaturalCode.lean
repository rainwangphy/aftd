import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedWordExpressionPolytime
import AFTD.Kb.Tcs.StructuredStackProgramPolytime
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.Ks2PaddingDimensionBound

/-!
# bounded_word_natural_code

Topic: np_completeness   Node: c2abdb49b36c

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740 Section 4. Formal polynomial time reduction in the binary input model.

Whenever a natural number is representable in unary by a bounded word expression relative to an environment, its self-delimiting binary code is also representable in that environment.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def kwordShift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => f i + 1

def kwordRename (f : ℕ → ℕ) : KWord → KWord
  | .lit w => .lit w
  | .var i => .var (f i)
  | .cat a b => .cat (kwordRename f a) (kwordRename f b)
  | .bind a b => .bind (kwordRename f a) (kwordRename (kwordShift f) b)
  | .each a b => .each (kwordRename f a) (kwordRename (kwordShift f) b)
  | .drop a b => .drop (kwordRename f a) (kwordRename f b)
  | .test a e f' t => .test (kwordRename f a) (kwordRename f e) (kwordRename f f') (kwordRename f t)

theorem kwordRenameEval (p : KWord) (env : ℕ → List Bool) (f : ℕ → ℕ) :
    kwordEval env (kwordRename f p) = kwordEval (env ∘ f) p := by
  have ext (w : List Bool) (u : ℕ → List Bool) (g : ℕ → ℕ) :
      kwordCons w u ∘ kwordShift g = kwordCons w (u ∘ g) := by funext i; cases i <;> rfl
  induction p generalizing env f <;> simp [kwordRename,kwordEval, *, ext]

abbrev KWordCtx (A : Type) := A → ℕ → List Bool

def KWordDef {A : Type} (C : KWordCtx A) (f : A → List Bool) : Prop :=
  ∃ e : KWord, ∀ a, kwordEval (C a) e = f a

def kwordUnary (n : ℕ) : List Bool := List.replicate n true

def KNatDef {A : Type} (C : KWordCtx A) (f : A → ℕ) : Prop := KWordDef C (fun a => kwordUnary (f a))

def kwordCtxExt {A : Type} (C : KWordCtx A) : KWordCtx (A × ℕ) :=
  fun x => kwordCons (kwordUnary x.2) (C x.1)

theorem kwordLitDef {A : Type} (C : KWordCtx A) (w : List Bool) : KWordDef C (fun _ => w) :=
  ⟨.lit w,fun _ => rfl⟩

theorem kwordVarDef {A : Type} (C : KWordCtx A) (j : ℕ) : KWordDef C (fun a => C a j) :=
  ⟨.var j,fun _ => rfl⟩

theorem kwordCatDef {A : Type} {C : KWordCtx A} {f g : A → List Bool} (F : KWordDef C f) (G : KWordDef C g) :
    KWordDef C (fun a => f a ++ g a) := by
  obtain ⟨e,E⟩ := F; obtain ⟨d,D⟩ := G
  exact ⟨.cat e d,fun a => by simp [kwordEval,E,D]⟩

theorem kwordDropDef {A : Type} {C : KWordCtx A} {f g : A → List Bool} (F : KWordDef C f) (G : KWordDef C g) :
    KWordDef C (fun a => (g a).drop (f a).length) := by
  obtain ⟨e,E⟩ := F; obtain ⟨d,D⟩ := G
  exact ⟨.drop e d,fun a => by simp [kwordEval,E,D]⟩

theorem kwordCaseDef {A : Type} {C : KWordCtx A} {v z f t : A → List Bool} (V : KWordDef C v)
    (Z : KWordDef C z) (F : KWordDef C f) (T : KWordDef C t) :
    KWordDef C (fun a => kstackBranch (z a) (f a) (t a) (v a).head?) := by
  obtain ⟨e,E⟩ := V; obtain ⟨b,B⟩ := Z; obtain ⟨d,D⟩ := F; obtain ⟨c,G⟩ := T
  exact ⟨.test e b d c,fun a => by simp [kwordEval,E,B,D,G]⟩

theorem kwordWeak {A : Type} {C : KWordCtx A} {f : A → List Bool} (F : KWordDef C f) :
    KWordDef (kwordCtxExt C) (fun x => f x.1) := by
  obtain ⟨e,E⟩ := F
  exact ⟨kwordRename Nat.succ e,fun x => by rw [kwordRenameEval]; exact E x.1⟩

theorem knatWeak {A : Type} {C : KWordCtx A} {f : A → ℕ} (F : KNatDef C f) :
    KNatDef (kwordCtxExt C) (fun x => f x.1) := kwordWeak F

theorem knatIndex {A : Type} (C : KWordCtx A) : KNatDef (kwordCtxExt C) Prod.snd :=
  ⟨.var 0,fun _ => rfl⟩

theorem knatConst {A : Type} (C : KWordCtx A) (n : ℕ) : KNatDef C (fun _ => n) := kwordLitDef _ _

theorem kwordEachOffsets (f : List Bool → List Bool) (g : ℕ → List Bool) (w : List Bool) (t : ℕ)
    (h : ∀ (s : List Bool), s ≠ [] → s.length ≤ w.length → f s = g (t+w.length-s.length)) :
    kwordEach f w = (List.range' t w.length).flatMap g := by
  induction w generalizing t with
  | nil => simp [kwordEach]
  | cons x xs I =>
    rw [kwordEach,List.length_cons,List.range'_succ,List.flatMap_cons,h (x::xs) (by simp) le_rfl]
    simp only [List.length_cons, Nat.add_sub_cancel_right,Nat.add_one]
    congr 1
    apply I
    intro s ne lt
    have hh := h s ne (by simp; omega)
    convert hh using 2 <;> simp <;> omega

theorem kwordFlatRangeDef {A : Type} {C : KWordCtx A} {n : A → ℕ}
    {f : A × ℕ → List Bool} (N : KNatDef C n) (F : KWordDef (kwordCtxExt C) f) :
    KWordDef C (fun a => (List.range (n a)).flatMap (fun i => f (a,i))) := by
  obtain ⟨e,E⟩ := N
  obtain ⟨b,B⟩ := F
  let g : ℕ → ℕ := kwordCons 0 (fun i => i+3)
  refine ⟨.bind e (.each (.var 0) (.bind (.drop (.var 0) (.var 1)) (kwordRename g b))),?_⟩
  intro a
  simp only [kwordEval,E,kwordCons]
  rw [List.range_eq_range']
  conv_rhs => rw [show n a = (kwordUnary (n a)).length by simp [kwordUnary]]
  apply kwordEachOffsets
  intro s _ hlen
  rw [kwordRenameEval,← B]
  congr 1
  funext j
  cases j with
  | zero => simp [g,kwordCtxExt,kwordCons,kwordUnary,List.drop_replicate,Function.comp_def]
  | succ j => rfl

theorem kwordLengthDef {A : Type} {C : KWordCtx A} {f : A → List Bool} (F : KWordDef C f) :
    KNatDef C (fun a => (f a).length) := by
  obtain ⟨e,E⟩ := F
  have H (w : List Bool) : kwordEach (fun _ => [true]) w = kwordUnary w.length := by
    induction w <;> simp [kwordEach,kwordUnary,List.replicate_succ, *]
  exact ⟨.each e (.lit [true]),fun a => by simp [kwordEval,E,H]⟩

theorem knatPlus {A : Type} {C : KWordCtx A} {f g : A → ℕ} (F : KNatDef C f) (G : KNatDef C g) :
    KNatDef C (fun a => f a+g a) := by
  unfold KNatDef; simpa only [kwordUnary,List.replicate_add] using kwordCatDef F G

theorem knatMinus {A : Type} {C : KWordCtx A} {f g : A → ℕ} (F : KNatDef C f) (G : KNatDef C g) :
    KNatDef C (fun a => f a-g a) := by
  unfold KNatDef; simpa [kwordUnary,List.drop_replicate] using kwordDropDef G F

theorem kwordSumUnary (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).flatMap (fun i => kwordUnary (f i)) = kwordUnary (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simp [kwordUnary]
  | succ n I =>
    rw [List.range_succ,List.flatMap_append,I,sum_range_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,kwordUnary,List.replicate_add]

theorem knatSum {A : Type} {C : KWordCtx A} {n : A → ℕ} {f : A × ℕ → ℕ}
    (N : KNatDef C n) (F : KNatDef (kwordCtxExt C) f) :
    KNatDef C (fun a => ∑ i ∈ range (n a), f (a,i)) := by
  unfold KNatDef
  simpa only [kwordSumUnary] using kwordFlatRangeDef N F

theorem knatTimes {A : Type} {C : KWordCtx A} {f g : A → ℕ} (F : KNatDef C f) (G : KNatDef C g) :
    KNatDef C (fun a => f a*g a) := by
  simpa using knatSum F (knatWeak G)

theorem kwordIfZero {A : Type} {C : KWordCtx A} {n : A → ℕ} {f g : A → List Bool}
    (N : KNatDef C n) (F : KWordDef C f) (G : KWordDef C g) :
    KWordDef C (fun a => if n a=0 then f a else g a) := by
  obtain ⟨e,E⟩ := kwordCaseDef N F G G
  refine ⟨e,fun a => ?_⟩
  rw [E]
  cases h : n a <;> simp [h,kwordUnary,kstackBranch,List.replicate_succ]

theorem knatIfZero {A : Type} {C : KWordCtx A} {n f g : A → ℕ} (N : KNatDef C n)
    (F : KNatDef C f) (G : KNatDef C g) : KNatDef C (fun a => if n a=0 then f a else g a) := by
  simpa only [KNatDef,apply_ite] using kwordIfZero N F G

def KPredDef {A : Type} (C : KWordCtx A) (p : A → Prop) : Prop :=
  ∃ f : A → ℕ, KNatDef C f ∧ ∀ a, f a ≠ 0 ↔ p a

theorem kpredWeak {A : Type} {C : KWordCtx A} {p : A → Prop} (P : KPredDef C p) :
    KPredDef (kwordCtxExt C) (fun x => p x.1) := by
  obtain ⟨f,F,h⟩ := P
  exact ⟨_,knatWeak F,fun x => h x.1⟩

theorem kwordIf {A : Type} {C : KWordCtx A} {p : A → Prop} [DecidablePred p] {f g : A → List Bool}
    (P : KPredDef C p) (F : KWordDef C f) (G : KWordDef C g) :
    KWordDef C (fun a => if p a then f a else g a) := by
  obtain ⟨n,N,h⟩ := P
  obtain ⟨e,E⟩ := kwordIfZero N G F
  refine ⟨e, fun a => ?_⟩
  rw [E]
  by_cases hn : n a = 0
  · have neg : ¬ p a := fun hp => (h a).2 hp hn
    simp [hn, neg]
  · simp [hn, (h a).1 hn]

theorem knatIf {A : Type} {C : KWordCtx A} {p : A → Prop} [DecidablePred p] {f g : A → ℕ}
    (P : KPredDef C p) (F : KNatDef C f) (G : KNatDef C g) :
    KNatDef C (fun a => if p a then f a else g a) := by
  simpa only [KNatDef,apply_ite] using kwordIf P F G

theorem kpredLt {A : Type} {C : KWordCtx A} {f g : A → ℕ} (F : KNatDef C f) (G : KNatDef C g) :
    KPredDef C (fun a => f a < g a) := ⟨_,knatMinus G F,fun _ => by omega⟩

theorem kpredNot {A : Type} {C : KWordCtx A} {p : A → Prop} (P : KPredDef C p) :
    KPredDef C (fun a => ¬p a) := by
  classical
  exact ⟨_,knatIf P (knatConst _ 0) (knatConst _ 1),fun a => by by_cases h : p a <;> simp [h]⟩

theorem kpredAnd {A : Type} {C : KWordCtx A} {p q : A → Prop} (P : KPredDef C p) (Q : KPredDef C q) :
    KPredDef C (fun a => p a ∧ q a) := by
  classical
  obtain ⟨f,F,h⟩ := Q
  exact ⟨_,knatIf P F (knatConst _ 0),fun a => by by_cases hp : p a <;> simp [hp,h]⟩

theorem kpredLe {A : Type} {C : KWordCtx A} {f g : A → ℕ} (F : KNatDef C f) (G : KNatDef C g) :
    KPredDef C (fun a => f a≤g a) := by simpa using kpredNot (kpredLt G F)

theorem kpredEq {A : Type} {C : KWordCtx A} {f g : A → ℕ} (F : KNatDef C f) (G : KNatDef C g) :
    KPredDef C (fun a => f a=g a) := by simpa only [le_antisymm_iff] using kpredAnd (kpredLe F G) (kpredLe G F)

theorem kwordBitAt {A : Type} {C : KWordCtx A} {f : A → List Bool} {n : A → ℕ}
    (F : KWordDef C f) (N : KNatDef C n) : KPredDef C (fun a => (f a).getD (n a) false = true) := by
  have D := kwordDropDef N F
  obtain ⟨e,E⟩ := kwordCaseDef D (kwordLitDef C []) (kwordLitDef C []) (kwordLitDef C [true])
  let w := fun a => kwordEval (C a) e
  refine ⟨fun a => (w a).length,kwordLengthDef ⟨e,fun _ => rfl⟩,fun a => ?_⟩
  simp only [w,E,kwordUnary,List.length_replicate,List.head?_drop,List.getD_eq_getElem?_getD]
  cases (f a)[n a]? with
  | none => simp [kstackBranch]
  | some b => cases b <;> simp [kstackBranch]

theorem kpredExists {A : Type} {C : KWordCtx A} {n : A → ℕ} {p : A × ℕ → Prop}
    (N : KNatDef C n) (P : KPredDef (kwordCtxExt C) p) : KPredDef C (fun a => ∃ i < n a, p (a,i)) := by
  classical
  have h := knatSum N (knatIf P (knatConst _ 1) (knatConst _ 0))
  refine ⟨_,h,fun a => ?_⟩
  simp [Finset.sum_boole,Finset.card_ne_zero,Finset.Nonempty]

theorem kwordCountPrefix (m n : ℕ) (h : n ≤ m) : (∑ j ∈ range m, if j < n then 1 else 0) = n := by
  classical
  have he : (range m).filter (fun i => i < n) = range n := by ext i; simp; omega
  simp [Finset.sum_boole,he]

theorem knatDiv {A : Type} {C : KWordCtx A} {n d : A → ℕ} (N : KNatDef C n) (D : KNatDef C d) :
    KNatDef C (fun a => n a / d a) := by
  classical
  let pred := fun x : A×ℕ => (x.2+1)*d x.1 ≤ n x.1
  have pr : KPredDef (kwordCtxExt C) pred :=
    kpredLe (knatTimes (knatPlus (knatIndex C) (knatConst _ 1)) (knatWeak D)) (knatWeak N)
  have val := knatIfZero D (knatConst C 0) (knatSum N (knatIf pr (knatConst _ 1) (knatConst _ 0)))
  convert val using 1
  funext a
  by_cases hd : d a=0
  · simp [hd]
  · simp only [hd,if_false]
    rw [← kwordCountPrefix (n a) (n a/d a) (Nat.div_le_self _ _)]
    apply sum_congr rfl
    intro j hj
    simp only [pred,← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd),Nat.succ_le_iff]

theorem knatMod {A : Type} {C : KWordCtx A} {n d : A → ℕ} (N : KNatDef C n) (D : KNatDef C d) :
    KNatDef C (fun a => n a % d a) := by
  have h := knatMinus N (knatTimes D (knatDiv N D))
  convert h using 1
  funext a
  have := Nat.mod_add_div (n a) (d a)
  omega

def kwordPow (v : ℕ) : Prop := v=2^(Nat.log 2 v)

instance kwordPowDec (v : ℕ) : Decidable (kwordPow v) := inferInstanceAs (Decidable (v=2^(Nat.log 2 v)))

theorem kwordPowIff (v : ℕ) : kwordPow v ↔ ∃ j : ℕ, v=2^j :=
  ⟨fun h => ⟨_,h⟩,fun ⟨j,h⟩ => by simp [kwordPow,h,Nat.log_pow]⟩

theorem kwordPowTest (v : ℕ) : kwordPow v ↔ 0 < v ∧
    ¬ ∃ j < v+1, 1 < j ∧ j%2=1 ∧ v%j=0 := by
  rw [kwordPowIff]
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨by positivity,?_⟩
    rintro ⟨j,_,hj,ho,hd⟩
    have odd : Odd j := Nat.odd_iff.mpr ho
    have cp : Nat.Coprime j (2^k) := odd.coprime_two_right.pow_right _
    have eq := Nat.eq_one_of_dvd_coprimes cp (dvd_refl j) (Nat.dvd_of_mod_eq_zero hd)
    omega
  · rintro ⟨hv,h⟩
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd v with e | ⟨p,hp,hd,ho⟩
    · exact e
    · exact (h ⟨p,by have := Nat.le_of_dvd hv hd; omega,hp.one_lt,Nat.odd_iff.mp ho,Nat.mod_eq_zero_of_dvd hd⟩).elim

theorem kpredPower {A : Type} {C : KWordCtx A} {n : A → ℕ} (N : KNatDef C n) :
    KPredDef C (fun a => kwordPow (n a)) := by
  simp only [kwordPowTest]
  exact kpredAnd (kpredLt (knatConst _ 0) N) (kpredNot (kpredExists (knatPlus N (knatConst _ 1))
    (kpredAnd (kpredLt (knatConst _ 1) (knatIndex C)) (kpredAnd
    (kpredEq (knatMod (knatIndex C) (knatConst _ 2)) (knatConst _ 1))
    (kpredEq (knatMod (knatWeak N) (knatIndex C)) (knatConst _ 0))))))

theorem kwordNextPowTest (n t : ℕ) : (∃ j < t+1, n≤j ∧ kwordPow j) ↔ 2^(Nat.clog 2 n) ≤ t := by
  constructor
  · rintro ⟨j,hj,hn,hp⟩
    obtain ⟨k,rfl⟩ := (kwordPowIff j).mp hp
    exact (Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow hn)).trans (by omega)
  · intro h
    exact ⟨_,by omega,Nat.le_pow_clog (by decide) _,(kwordPowIff _).mpr ⟨_,rfl⟩⟩

theorem knatNextPow {A : Type} {C : KWordCtx A} {n : A → ℕ} (N : KNatDef C n) :
    KNatDef C (fun a => 2^(Nat.clog 2 (n a))) := by
  classical
  let bound := fun a => 2*n a+1
  have Q : KNatDef C bound := knatPlus (knatTimes (knatConst _ 2) N) (knatConst _ 1)
  have tst := kpredExists (knatPlus (knatIndex C) (knatConst _ 1))
    (kpredAnd (kpredLe (knatWeak (knatWeak N)) (knatIndex (kwordCtxExt C)))
      (kpredPower (knatIndex (kwordCtxExt C))))
  have val := knatSum Q (knatIf (kpredNot tst) (knatConst _ 1) (knatConst _ 0))
  convert val using 1
  funext a
  have hb : 2^Nat.clog 2 (n a) ≤ bound a := by
    have h := ks2_padding_bound (n a)
    dsimp [bound]; omega
  simpa only [kwordNextPowTest,not_le] using (kwordCountPrefix (bound a) _ hb).symm

def kwordWeights (n : ℕ) : List ℕ := (List.range (n+1)).filter (fun p => decide (kwordPow p))

theorem kwordWeightsEq (n : ℕ) : kwordWeights n = (List.range n.size).map (fun i => 2^i) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_lt_range.filter _
  · exact List.pairwise_lt_range.map _ (fun _ _ h => Nat.pow_lt_pow_right (by decide) h)
  · intro p
    simp only [kwordWeights,List.mem_filter,List.mem_range,decide_eq_true_eq,kwordPowIff,List.mem_map,Nat.lt_size]
    constructor
    · rintro ⟨hle,i,rfl⟩
      exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨by omega,i,rfl⟩

theorem kwordBitsWeights (n : ℕ) : n.bits = (kwordWeights n).map (fun p => decide (n/p%2=1)) := by
  rw [kwordWeightsEq,List.map_map]
  apply List.ext_getElem
  · simp [Nat.size_eq_bits_len]
  · intro i hi hj
    rw [← List.getI_eq_getElem n.bits hi,← Nat.testBit_eq_inth]
    simp [Nat.testBit_eq_decide_div_mod_eq]

theorem kwordFlatFilter {A B : Type} (p : A → Bool) (f : A → List B) (xs : List A) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons a xs I => cases h : p a <;> simp [h,I]

theorem bounded_word_natural_code {A : Type} {C : KWordCtx A} {n : A → ℕ} (N : KNatDef C n) :
    KWordDef C (fun a => nat_self_delimiting_code (n a)) := by
  let bit := fun z : A×ℕ => n z.1 / z.2 % 2 = 1
  have bw : KPredDef (kwordCtxExt C) bit :=
    kpredEq (knatMod (knatDiv (knatWeak N) (knatIndex C)) (knatConst _ 2)) (knatConst _ 1)
  have b := kwordIf bw (kwordLitDef _ [true,true]) (kwordLitDef _ [true,false])
  have V := kwordCatDef (kwordFlatRangeDef (knatPlus N (knatConst _ 1))
    (kwordIf (kpredPower (knatIndex C)) b (kwordLitDef _ []))) (kwordLitDef _ [false])
  convert V using 1
  funext a
  simp only [nat_self_delimiting_code,kwordBitsWeights (n a),List.flatMap_map,kwordWeights,kwordFlatFilter]
  congr 1
  apply congrArg (fun f : ℕ → List Bool => (List.range (n a+1)).flatMap f)
  funext i
  by_cases h : kwordPow i <;> by_cases hb : n a/i%2=1 <;> simp [bit,h,hb]
