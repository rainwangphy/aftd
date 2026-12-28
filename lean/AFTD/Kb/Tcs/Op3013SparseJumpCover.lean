import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_sparse_jump_cover

Topic: automata   Node: 2e705e89b21c

Provenance: helper lemma. OP-3013, IN-3141, arXiv:2612.05989 §5. Experiments 85843 and 85849 with dfa_reverse_wait and dfa_late_spacing. Reuses GateWidth.Anchor.Plan.two and the quota from op_3013_cubic_suffix_agreement.

For any predicate and naturals E and m, at most (32m+5)E admissible factors force a spacing bound on every late hit of a Ready word with r<d, d+2+2E≤n and e≤E. If a hit is at n+e−y with 1≤y≤E, it has a strictly earlier hit between n−y and that position, at distance at most 1+floor(E/(1+m·quota(E,y−1))).
-/

namespace GateWidth.SparseGrid
open GateWidth.Anchor
variable {α : Type}
set_option maxHeartbeats 2400000

def stride (E K : ℕ) := E/(K+1)+1

lemma chooseJump (E K J p u : ℕ) (ep : J ≤ p) (eu : u ≤ J+E)
    (gap : p+stride E K<u) :
    ∃ j < K+1, ∃ k < 2, let δ := j*stride E K-k
      1 ≤ δ ∧ δ ≤ E ∧ p+δ ≤ u ∧ u ≤ p+δ+stride E K ∧ (u-(p+δ))%2 ≠ (p-J)%2 := by
  let R := stride E K
  have pos : 0 < R := Nat.succ_pos _
  have cover : E < (K+1)*R := by
    unfold R stride
    rw [Nat.mul_comm (K+1)]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<K+1)).mp (Nat.lt_succ_self _)
  let j := (u-p)/R
  have top : j<K+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have jp : 1≤j := (Nat.le_div_iff_mul_le pos).mpr (by change p+R<u at gap; omega)
  have a : R ≤ j*R := by simpa using Nat.mul_le_mul_right R jp
  have b : j*R ≤ u-p := Nat.div_mul_le_self _ _
  have c : u-p < (j+1)*R := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self j)
  rw [Nat.succ_mul] at c
  change p+R<u at gap
  refine ⟨j,top,if (u-(p+j*R))%2=(p-J)%2 then 1 else 0,by split <;> omega,?_⟩
  change let δ := j*R-(if (u-(p+j*R))%2=(p-J)%2 then 1 else 0)
         1 ≤ δ ∧ δ ≤ E ∧ p+δ ≤ u ∧ u ≤ p+δ+R ∧ (u-(p+δ))%2 ≠ (p-J)%2
  dsimp only
  split_ifs <;> omega

def tests (f : ℕ → α → ℕ) (F : α → Prop) (n d E J K : ℕ) (w : List α) :=
  Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,0,3⟩ w ∧
    (∀ j < K+1, ∀ k < 2, ∀ b < 2,
      Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,j*stride E K-k,b⟩ w)

lemma build (f : ℕ → α → ℕ) (F : α → Prop) (n d E J K : ℕ) :
    Forces f n d (4*K+5) (tests f F n d E J K) := by
  have a := Anchor.test (Plan.mk f (fun _ => True) F n d (d+1) J 0 3)
  have b := Forces.ranged (K+1) (2*(2*1))
    (fun j w => ∀ k<2, ∀ v<2, Anchor.tested
      ⟨f,fun _ => True,F,n,d,d+1,J,j*stride E K-k,v⟩ w)
    (fun j _ => Forces.ranged 2 (2*1)
      (fun k w => ∀ v<2, Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,j*stride E K-k,v⟩ w)
      (fun k _ => Forces.ranged 2 1
        (fun v => Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,j*stride E K-k,v⟩)
        (fun v _ => Anchor.test ⟨f,fun _ => True,F,n,d,d+1,J,j*stride E K-k,v⟩)))
  exact (a.joint b).mono (by omega) fun _ h => h

variable {f : ℕ → α → ℕ} {t : α → ℕ} {F : α → Prop} {w : List α}
    {n d e r D J E K : ℕ}

lemma force (a : tests f F n d E J K w) (ready : Ready f t w n d e r D)
    (rd : r < d) (ej : d+2+E≤J) (jn : J<n) (ee : e ≤ E)
    (hw : J+e<w.length) (hit : F w[J+e]) :
    ∃ p, ∃ hp : p<w.length, J ≤ p ∧ p < J+e ∧ J+e ≤ p+stride E K ∧ F w[p] := by
  have hf := ready.hf
  have init : First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,by intros; omega⟩
  obtain ⟨p,pu,l⟩ := find_first w F J (J+e) (by omega) hw hit
  have jp := l.le
  have pw := l.lt
  by_cases eq : p=J+e
  · subst p
    let g := Plan.mk f (fun _ => True) F n d (d+1) J 0 3
    have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
    have first := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) l
    have out := g.one first hw
    rw [g.release ok _ _ l.hit,if_neg (by dsimp [g]; omega)] at out
    exact (g.coast ok ready rd out (by dsimp [g]; omega) (a.1 ok)).elim
  by_contra no
  have gap : p+stride E K<J+e := by
    by_contra! le
    exact no ⟨p,pw,jp,by omega,le,l.hit⟩
  obtain ⟨j,hj,k,hk,go⟩ := chooseJump E K J p (J+e) jp (by omega) gap
  let δ := j*stride E K-k
  change 1 ≤ δ ∧ δ ≤ E ∧ p+δ ≤ J+e ∧ J+e ≤ p+δ+stride E K ∧
    (J+e-(p+δ))%2 ≠ (p-J)%2 at go
  have fin : First w F (p+δ) (J+e) := by
    refine ⟨go.2.2.1,hw,hit,?_⟩
    intro q hq lo up yes
    exact no ⟨q,hq,by omega,up,by omega,yes⟩
  let g := Plan.mk f (fun _ => True) F n d (d+1) J δ ((p-J)%2)
  have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
  have first := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) l
  exact g.two ok ready rd (by dsimp [g]; omega) l fin rfl go.2.2.2.2 rfl first
    (a.2 j hj k hk _ (by omega) ok)

end GateWidth.SparseGrid

open GateWidth GateWidth.SparseGrid GateWidth.Color in
theorem op_3013_sparse_jump_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d E m : ℕ) (F : α → Prop) :
    Forces f n d ((32*m+5)*E) (fun w =>
      ∀ e r D, Ready f t w n d e r D → r < d → d+2+2*E ≤ n → e ≤ E →
      ∀ i < E, let J := n-(i+1)
        ∀ hw : J+e<w.length, F w[J+e] →
        ∃ p, ∃ hp : p<w.length, J ≤ p ∧ p<J+e ∧
          J+e ≤ p+stride E (m*quota E i) ∧ F w[p]) := by
  have all := Forces.budget E (fun i => 4*(m*quota E i)+5)
    (fun i => tests f F n d E (n-(i+1)) (m*quota E i))
    (fun i _ => build f F n d E (n-(i+1)) (m*quota E i))
  refine all.mono ?_ ?_
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
      Finset.card_range,smul_eq_mul]
    have cost := Nat.mul_le_mul_left m (quota_sum E)
    nlinarith only [cost]
  intro w passed e r D ready rd room ee i ie J hw hit
  exact SparseGrid.force (passed i ie) ready rd (by omega) (by omega) ee hw hit
