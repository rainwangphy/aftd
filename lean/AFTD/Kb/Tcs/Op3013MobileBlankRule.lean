import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013PostJumpDensity
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_mobile_blank_rule

Topic: automata   Node: fad9a7116445

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. Experiment 86659, IN-3219.

Prescribe C and a positive spacing L as functions of a jump δ in [1,E]. At most 6(E+1)K admissible factors force the following on Ready words with d−r≥K+1, d+2δ+1≤C and C−δ+L+K+2≤n. If the first F from C is at S>C, and T=C+L+e−δ is among the first K occurrences of G from S+L, the whole interval [C−δ,S−δ] misses F.
-/

namespace GateWidth.Mobile
open GateWidth.Horizon GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {F G : α → Prop}
variable {w : List α} {n d e r D A W P S δ K : ℕ}
set_option maxHeartbeats 1500000

def watch (f : ℕ → α → ℕ) (F G : α → Prop) (n d A W δ K : ℕ) (w : List α) :=
  ∀ a<2, ∀ b<3, ∀ k<K, (Clock.mk f F G n d A W (δ+a) b k).tested w

lemma buy (f : ℕ → α → ℕ) (F G : α → Prop) (n d A W δ K : ℕ) :
    Forces f n d (2*(3*(K*1))) (watch f F G n d A W δ K) := by
  exact Forces.ranged 2 (3*(K*1))
    (fun a w => ∀ b<3, ∀ k<K, (Clock.mk f F G n d A W (δ+a) b k).tested w)
    fun a _ => Forces.ranged 3 (K*1)
      (fun b w => ∀ k<K, (Clock.mk f F G n d A W (δ+a) b k).tested w)
      fun b _ => Forces.ranged K 1
        (fun k => (Clock.mk f F G n d A W (δ+a) b k).tested)
        fun k _ => Clock.pay (Clock.mk f F G n d A W (δ+a) b k)

lemma choose (ap : A ≤ P) (lo : P+δ ≤ S) (strict : A < P ∨ P+δ < S) :
    ∃ a < 2, ∃ b < 3, P+(δ+a) ≤ S ∧
      (if b=2 then min (P-A) 1 else (P-A)%2)=min b 1 ∧
      (if b=2 then min (S-(P+(δ+a))) 1 else (S-(P+(δ+a)))%2)≠min b 1 := by
  by_cases pos : A < P
  · exact choose_bit pos lo
  by_cases odd : (S-(P+δ))%2=1
  · exact ⟨0,by decide,0,by decide,by omega,by simp; omega,by simp; omega⟩
  exact ⟨1,by decide,0,by decide,by omega,by simp; omega,by simp; omega⟩

lemma crowd (checks : watch f F G n d A W δ K w)
    (ready : Ready f t w n d e r D) (spare : K+1 ≤ d-r) (left : d+δ+1 ≤ A)
    (right : W+K+2 ≤ n) (order : A < W) (jump : 0 < δ)
    (first : First w F A P) (second : First w F (P+δ) S)
    (strict : A < P ∨ P+δ < S) (se : S ≤ A+e) (ht : W+e < w.length)
    (goal : G w[W+e]) : K ≤ amount G w (S+(W-A)) (W+e) := by
  obtain ⟨a,ha,b,hb,low,go,pass⟩ := choose first.le second.le strict
  let k := amount G w (S+(W-A)) (W+e)
  by_contra! few
  have kk : k < K := few
  let g := Clock.mk f F G n d A W (δ+a) b k
  have ok : g.Ok := by
    have := ready.hf
    constructor <;> dsimp [g,Clock.V] <;> first | assumption | omega
  have next : First w F (P+(δ+a)) S :=
    ⟨low,second.lt,second.hit,fun i hi ih ie => second.prior i hi (by omega) ie⟩
  have move := g.transfer ok ready first next go pass (by dsimp [g]; omega)
  have last := g.ordinal ok move (by dsimp [g]; omega) ht goal (by rfl)
  exact g.finish ok ready (by dsimp [g]; omega) last (checks a ha b hb k kk ok)

lemma blank (checks : watch f F G n d A W δ K w)
    (ready : Ready f t w n d e r D) (spare : K+1 ≤ d-r) (left : d+δ+1 ≤ A)
    (right : W+K+2 ≤ n) (order : A < W) (jump : 0 < δ)
    (first : First w F (A+δ) S) (pos : A+δ < S) (se : S ≤ A+e)
    (ht : W+e < w.length) (goal : G w[W+e]) (few : amount G w (S+(W-A)) (W+e) < K) :
    ∀ p, ∀ hp : p < w.length, A ≤ p → p+δ ≤ S → ¬ F w[p] := by
  intro p hp low high hit
  obtain ⟨q,qp,atQ⟩ := find_first w F A p low hp hit
  have aq := atQ.le
  have fin : First w F (q+δ) S :=
    ⟨by omega,first.lt,first.hit,fun i hi ih ie => first.prior i hi (by omega) ie⟩
  exact few.not_ge (crowd checks ready spare left right order jump atQ fin (by omega) se ht goal)
end GateWidth.Mobile

open GateWidth GateWidth.Mobile GateWidth.Anchor GateWidth.Horizon in
theorem op_3013_mobile_blank_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F G : α → Prop) (n d E K : ℕ) (C L : ℕ → ℕ) :
    Forces f n d (6*(E+1)*K) (fun w =>
      ∀ e r D, Ready f t w n d e r D → K+1 ≤ d-r →
      ∀ δ, 0 < δ → δ ≤ E → d+2*δ+1 ≤ C δ → 0 < L δ → C δ-δ+L δ+K+2 ≤ n →
      ∀ S T, First w F (C δ) S → C δ < S → S+L δ ≤ T → T+δ=C δ+L δ+e →
      ∀ ht : T < w.length, G w[T] → amount G w (S+L δ) T < K →
      ∀ p, ∀ hp : p < w.length, C δ ≤ p+δ → p+δ ≤ S → ¬ F w[p]) := by
  have pool := Forces.ranged (E+1) (2*(3*(K*1)))
    (fun δ => watch f F G n d (C δ-δ) (C δ-δ+L δ) δ K)
    (fun _ _ => buy _ _ _ _ _ _ _ _ _)
  refine pool.mono (by exact le_of_eq (by ring)) ?_
  intro w tests e r D ready spare δ pos cap left step right S T first cs st eq ht goal few p hp lo hi
  have key : T=C δ-δ+L δ+e := by omega
  subst T
  have start : First w F (C δ-δ+δ) S := by rwa [Nat.sub_add_cancel (by omega : δ ≤ C δ)]
  exact blank (tests δ (by omega)) ready spare (by omega) right (by omega) pos start
    (by omega) (by omega) ht goal (by simpa using few) p hp (by omega) hi
