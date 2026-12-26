import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2AnchorWire
import AFTD.Kb.Tcs.Ks2OkDef
import AFTD.Kb.Tcs.BoundedWordNaturalCode
import AFTD.Kb.Tcs.BoundedWordExpressionPolytime
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode
import AFTD.Kb.Tcs.Ks2AnchorCodeEquivalence

/-!
# ks2_anchor_code_def

Topic: np_completeness   Node: 8cc44a285492

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Problem 1.1 and Section 4. Direct two-sparse construction for the decision threshold with variable rational norm bound.

Given definable dimensions and a uniformly definable incidence predicate supported on those dimensions, with fixed bounds on edge size and vertex degree, the full numerical wire encoding of the anchor frame is definable by bounded word expressions for any fixed rational parameters.
-/

open Finset
open scoped Classical

noncomputable def ksaClip (n m : ℕ) (p : ℕ → ℕ → Prop) (e v : ℕ) : Prop :=
  e < m ∧ v < n ∧ p e v

theorem ksaClipEq (n m : ℕ) (p : ℕ → ℕ → Prop) :
    ksaGraph n m (ksaClip n m p) = ksaGraph n m p := by
  funext e
  ext v
  simp [ksaGraph,ksaClip]

noncomputable def ksaScaled (D n m : ℕ) (p : ℕ → ℕ → Prop) (v : ℕ) :=
  ∑ e ∈ range m, if p e v then D.factorial / ksaSize n p e else 0

theorem ksaScaledEq {n m D : ℕ} {p : ℕ → ℕ → Prop} (G : ksaGood (ksaGraph n m p) D) (v : ℕ) :
    ksaLoad n m p v = (ksaScaled D n m p v:ℚ)/D.factorial := by
  have pos : (0:ℚ)<D.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [ksaLoad,ksaScaled,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun e he => ?_
  split
  · let u : Fin m := ⟨e,mem_range.mp he⟩
    have hl : 0 < ksaSize n p e := by rw [ksaSizeEq n m p u]; exact lt_of_lt_of_le (by decide) (G.1 u)
    have hu : ksaSize n p e ≤ D := by rw [ksaSizeEq n m p u]; exact G.2.1 u
    have div : ksaSize n p e ∣ D.factorial := Nat.dvd_factorial hl hu
    rw [Nat.cast_div div (by exact_mod_cast hl.ne' : (ksaSize n p e:ℚ)≠0)]
    have hq : (0:ℚ) < ksaSize n p e := by exact_mod_cast hl
    field_simp
  · simp

theorem ksaScaledLe {n m D : ℕ} {p : ℕ → ℕ → Prop} (G : ksaGood (ksaGraph n m p) D)
    (P : ∀ e v, p e v → v < n) (v : ℕ) :
    ksaScaled D n m p v ≤ D*D.factorial := by
  by_cases hv : v<n
  · rw [ksaScaled,← Fin.sum_univ_eq_sum_range,← sum_filter]
    let s := univ.filter (fun e : Fin m => p e.val v)
    have hs : s.card ≤ D := by simpa [s,ksaGraph] using G.2.2 ⟨v,hv⟩
    refine le_trans (b := ∑ _e ∈ s, D.factorial) (sum_le_sum fun _ _ => Nat.div_le_self _ _) ?_
    simpa using Nat.mul_le_mul_right D.factorial hs
  · have neg (e : ℕ) : ¬p e v := fun h => hv (P _ _ h)
    simp [ksaScaled,neg]

theorem ksaLookup {A : Type} {C : KWordCtx A} {f : A → ℕ} (F : KNatDef C f)
    (D : ℕ) (h : ∀ x, f x ≤ D) (u : ℕ → List Bool) :
    KWordDef C (fun a => u (f a)) := by
  have aux (d : ℕ) : KWordDef C (fun a => u (min (f a) d)) := by
    induction d with
    | zero => simpa using kwordLitDef C (u 0)
    | succ d ih =>
      convert kwordIf (kpredLe (knatConst C (d+1)) F) (kwordLitDef C (u (d+1))) ih using 1
      funext a
      split
      · rw [min_eq_right (by omega)]
      · rw [min_eq_left (by omega),min_eq_left (by omega)]
  simpa only [min_eq_left (h _)] using aux D

structure KsaDef {A : Type} (C : KWordCtx A) (n m : A → ℕ) (p : A → ℕ → ℕ → Prop)
    (D : ℕ) : Prop where
  nv : KNatDef C n
  ne : KNatDef C m
  good : ∀ a, ksaGood (ksaGraph (n a) (m a) (p a)) D
  active : ∀ a i j, p a i j → i < m a ∧ j < n a
  hit : ∀ {B : Type} {U : KWordCtx B} (π : B → A),
    (∀ j, KWordDef U (fun b => C (π b) j)) →
    ∀ {i j : B → ℕ}, KNatDef U i → KNatDef U j →
      KPredDef U (fun b => p (π b) (i b) (j b))

theorem ksaWeak {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) :
    KsaDef (kwordCtxExt C) (fun x => n x.1) (fun x => m x.1) (fun x => p x.1) D := by
  refine ⟨knatWeak G.nv,knatWeak G.ne,fun x => G.good x.1,fun x => G.active x.1,?_⟩
  intro B U π h i j I J
  exact G.hit (fun b => (π b).1) (fun k => h (k+1)) I J

theorem ksaHit {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) {i j : A → ℕ} (I : KNatDef C i) (J : KNatDef C j) :
    KPredDef C (fun x => p x (i x) (j x)) :=
  G.hit id (kwordVarDef C) I J

theorem ksaSizeDef {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) {i : A → ℕ} (I : KNatDef C i) :
    KNatDef C (fun x => ksaSize (n x) (p x) (i x)) :=
  knatSum G.nv (knatIf (ksaHit (ksaWeak G) (knatWeak I) (knatIndex _)) (knatConst _ 1) (knatConst _ 0))

theorem ksaScaleCode {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) {i : A → ℕ} (I : KNatDef C i) :
    KWordDef C (fun x => rat_self_delimiting_code (1/(2*(ksaSize (n x) (p x) (i x):ℚ)))) := by
  apply ksaLookup (ksaSizeDef G I) D _ (fun k => rat_self_delimiting_code (1/(2*(k:ℚ))))
  intro x
  by_cases h : i x < m x
  · rw [ksaSizeEq (n x) (m x) (p x) (⟨i x,h⟩ : Fin (m x))]
    exact (G.good x).2.1 ⟨i x,h⟩
  · have H (j : ℕ) : ¬p x (i x) j := fun he => h (G.active x _ _ he).1
    simp [ksaSize,H]

theorem ksaFillerCode {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) {v : A → ℕ} (V : KNatDef C v) (ρ a : ℚ) :
    KWordDef C (fun x => rat_self_delimiting_code (1-a-ksaLoad (n x) (m x) (p x) (v x)*ρ^2)) := by
  have S : KNatDef C (fun x => ksaScaled D (n x) (m x) (p x) (v x)) :=
    knatSum G.ne (knatIf (ksaHit (ksaWeak G) (knatIndex _) (knatWeak V))
      (knatDiv (knatConst _ D.factorial) (ksaSizeDef (ksaWeak G) (knatIndex _))) (knatConst _ 0))
  have L := ksaLookup S (D*D.factorial)
    (fun x => ksaScaledLe (G.good x) (fun i j hj => (G.active x i j hj).2) (v x))
    (fun k => rat_self_delimiting_code (1-a-(k:ℚ)/D.factorial*ρ^2))
  simpa only [ksaScaledEq (G.good _)] using L

theorem ksaAxisCode {A : Type} {C : KWordCtx A} {w : A → ℚ} {d v : A → ℕ}
    (L : KNatDef C d) (V : KNatDef C v) (W : KWordDef C (fun x => rat_self_delimiting_code (w x))) :
    KWordDef C (fun x => ksaEmit (d x) (w x) (ksaAxis (v x))) := by
  unfold ksaEmit
  apply kwordCatDef (kwordCatDef W (bounded_word_natural_code L))
  simp only [ksaAxis,apply_ite ksaRealBits]
  exact kwordFlatRangeDef L (kwordIf (kpredEq (knatIndex _) (knatWeak V))
    (kwordLitDef _ (ksaRealBits 1)) (kwordLitDef _ (ksaRealBits 0)))

theorem ksaPairCode {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) {e v : A → ℕ} (E : KNatDef C e) (V : KNatDef C v) (ρ : ℚ) (b : Bool) :
    KWordDef C (fun x => ksaEmit (n x+m x) (1/(2*(ksaSize (n x) (p x) (e x):ℚ)))
      (ksaPair (n x) (v x) (e x) ρ b)) := by
  unfold ksaEmit
  apply kwordCatDef (kwordCatDef (ksaScaleCode G E) (bounded_word_natural_code (knatPlus G.nv G.ne)))
  by_cases hb : b
  · simp only [ksaPair,hb,if_true,apply_ite ksaRealBits]
    exact kwordFlatRangeDef (knatPlus G.nv G.ne) (kwordIf (kpredEq (knatIndex _) (knatWeak V))
      (kwordLitDef _ (ksaRealBits ρ)) (kwordIf (kpredEq (knatIndex _) (knatWeak (knatPlus G.nv E)))
        (kwordLitDef _ (ksaRealBits 1)) (kwordLitDef _ (ksaRealBits 0))))
  · simp only [ksaPair,if_neg hb,apply_ite ksaRealBits]
    exact kwordFlatRangeDef (knatPlus G.nv G.ne) (kwordIf (kpredEq (knatIndex _) (knatWeak V))
      (kwordLitDef _ (ksaRealBits ρ)) (kwordIf (kpredEq (knatIndex _) (knatWeak (knatPlus G.nv E)))
        (kwordLitDef _ (ksaRealBits (-1))) (kwordLitDef _ (ksaRealBits 0))))

theorem ks2_anchor_code_def {A : Type} {C : KWordCtx A} {n m : A → ℕ} {p : A → ℕ → ℕ → Prop} {D : ℕ}
    (G : KsaDef C n m p D) (α ρ a : ℚ) :
    KWordDef C (fun x => ksaCode (n x) (m x) (p x) α ρ a) := by
  have T := knatConst C 2
  have W := ksaWeak G
  have U := ksaWeak W
  have Z := knatIndex C
  have X := knatWeak Z
  have Y := knatIndex (kwordCtxExt C)
  have R := knatPlus G.nv G.ne
  exact kwordCatDef
    (kwordCatDef (kwordCatDef (bounded_word_natural_code R) (kwordLitDef C (rat_self_delimiting_code α)))
      (bounded_word_natural_code (knatPlus (knatTimes G.nv T)
        (knatSum G.ne (knatTimes (ksaSizeDef W Z) (knatConst _ 2))))))
    (kwordCatDef (kwordFlatRangeDef G.nv (kwordCatDef
      (ksaAxisCode (w := fun _ => a) (knatWeak R) Z (kwordLitDef _ (rat_self_delimiting_code a)))
      (ksaAxisCode (knatWeak R) Z (ksaFillerCode W Z ρ a))))
      (kwordFlatRangeDef G.ne (kwordFlatRangeDef W.nv (kwordIf (ksaHit U X Y)
        (kwordCatDef (ksaPairCode U X Y ρ true) (ksaPairCode U X Y ρ false)) (kwordLitDef _ [])))))
