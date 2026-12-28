import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013UnanchoredGapRule
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_backward_gap_cover

Topic: automata   Node: 679226db7aeb

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. Experiment 85837 tests the backward gap chain and the parity correction.

For any letter predicate F, positive L and d+2+2(k+1)E at most n, at most 16(E+1)+19k(kE+1) admissible factors force 2^k L < e on each Ready word with e at most E, 3L at most d-r, a hit at n+D and a miss at n+e.
-/

namespace GateWidth.Backward
open GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {F : α → Prop} {t : α → ℕ}
variable {n d J L e r D p u E k : ℕ} {w : List α}
set_option maxHeartbeats 1500000

def probes (f : ℕ → α → ℕ) (F : α → Prop) (n d J B L : ℕ) (w : List α) :=
  Twin.tested ⟨f,F,n,d,J,1,3,0⟩ w ∧
  ∀ a<3, ∀ c<3, ∀ b<2, tested ⟨f,fun _ => True,F,n,d,d+1,J,B-a*L+c-1,b⟩ w

lemma price (f : ℕ → α → ℕ) (F : α → Prop) (n d J B L : ℕ) :
    Forces f n d 19 (probes f F n d J B L) := by
  have z := Twin.test (Twin.Meter.mk f F n d J 1 3 0)
  have a := Forces.ranged 3 (3*(2*1))
    (fun a w => ∀ c<3, ∀ b<2, tested ⟨f,fun _ => True,F,n,d,d+1,J,B-a*L+c-1,b⟩ w)
    (fun a _ => Forces.ranged 3 (2*1)
      (fun c w => ∀ b<2, tested ⟨f,fun _ => True,F,n,d,d+1,J,B-a*L+c-1,b⟩ w)
      (fun c _ => Forces.ranged 2 1 (fun b => tested ⟨f,fun _ => True,F,n,d,d+1,J,B-a*L+c-1,b⟩)
        (fun b _ => test ⟨f,fun _ => True,F,n,d,d+1,J,B-a*L+c-1,b⟩)))
  exact z.joint a

lemma grow {B H : ℕ} (check : probes f F n d J B L w)
    (ready : Ready f t w n d e r D) (spare : 1<d-r)
    (room : d+2+e≤J) (left : d+2+(n-J)≤J) (endRoom : J+3≤n)
    (l : First w F J p) (prev : First w F (u-H) u) (timed : u=J+e)
    (hL : 1≤L) (le : L≤H) (below : B≤e) (above : e≤B+H) :
    p-J<e ∧ e-B+2*L<p-J := by
  have jp := l.le
  have pw := l.lt
  have uw := prev.lt
  have hf := ready.hf
  have small : p<u := by
    by_contra! big
    have eq : p=u := le_antisymm (le_of_not_gt fun h => l.prior u uw (by omega) h prev.hit) big
    let g := Twin.Meter.mk f F n d J 1 3 0
    have ok : g.Ok := by constructor <;> dsimp [g,Twin.Meter.Z] <;> first | exact hf | omega
    exact g.pass ok ready spare (g.front ok ready) l (by dsimp [g]; omega)
      (by dsimp [g]; omega) (by dsimp [g]; omega) (check.1 ok)
  have sep : p<u-H := lt_of_not_ge fun h => prev.prior p pw h small l.hit
  refine ⟨by omega,?_⟩
  by_contra! low
  obtain ⟨a,ah,pa,ap⟩ : ∃ a<3, p+(B-a*L)≤u ∧ u-H≤p+(B-a*L) := by
    by_cases z : p+B≤u
    · exact ⟨0,by decide,by simp; omega,by simp; omega⟩
    by_cases y : p+(B-L)≤u
    · exact ⟨1,by decide,by simpa using y,by simp; omega⟩
    exact ⟨2,by decide,by omega,by omega⟩
  let v := B-a*L
  have ok' : p+v≤u ∧ u-H≤p+v ∧ v≤e := ⟨pa,ap,Nat.sub_le _ _ |>.trans below⟩
  let c := if (u-(p+v))%2 ≠ (p-J)%2 then 1 else if p+v<u then 2 else 0
  have cc : c<3 := by unfold c; split_ifs <;> omega
  let δ := v+c-1
  have prop : u-H≤p+δ ∧ p+δ≤u ∧ (u-(p+δ))%2≠(p-J)%2 ∧
      1≤δ ∧ d+1+δ≤J := by
    unfold δ c
    split_ifs <;> omega
  have fin : First w F (p+δ) u :=
    ⟨by omega,uw,prev.hit,fun i hi a b => prev.prior i hi (by omega) b⟩
  have init : First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,by intros; omega⟩
  let g := Plan.mk f (fun _ => True) F n d (d+1) J δ ((p-J)%2)
  have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
  have first := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) l
  exact g.two ok ready (by dsimp [g]; omega) (by dsimp [g]; omega) l fin rfl
    prop.2.2.1 timed first (check.2 a ah c cc _ (by omega) ok)


def trials (f : ℕ → α → ℕ) (F : α → Prop) (n d E k L : ℕ) (w : List α) :=
  ∀ i<k, ∀ j<k*E+1, probes f F n d (n-j) (j/(i+1)) (2^i*L) w

lemma forceTrials (f : ℕ → α → ℕ) (F : α → Prop) (n d E k L : ℕ) :
    Forces f n d (k*((k*E+1)*19)) (trials f F n d E k L) := by
  exact Forces.ranged k ((k*E+1)*19)
    (fun i w => ∀ j<k*E+1, probes f F n d (n-j) (j/(i+1)) (2^i*L) w)
    (fun i _ => Forces.ranged (k*E+1) 19
      (fun j => probes f F n d (n-j) (j/(i+1)) (2^i*L))
      (fun _ _ => price _ _ _ _ _ _ _))

lemma consequence (checks : trials f F n d E k L w)
    (ready : Ready f t w n d e r D) (spare : 1<d-r) (small : e≤E)
    (room : d+2+2*(k*E)≤n) (one : 1≤L)
    (start : First w F n u) (early : u+3≤n+e) (gap : n+L≤u) :
    2^k*L<e := by
  have go (i : ℕ) (ik : i≤k) : ∃ v H, First w F (v-H) v ∧ 2^i*L≤H ∧ H<e ∧
      v+3≤n+e ∧ n+e≤v+(i+1)*e ∧ v+(i+1)*(e-H)≤n+e := by
    induction i with
    | zero =>
      refine ⟨u,u-n,?_,?_⟩
      · rwa [show u-(u-n)=n by omega]
      simp only [pow_zero,one_mul]
      omega
    | succ i ih =>
      obtain ⟨v,H,prev,hl,he,ve,near,far⟩ := ih (by omega)
      have maxcost : (i+1)*e≤k*E := Nat.mul_le_mul (by omega) small
      have ek : e≤k*E := by have := Nat.mul_le_mul_right e (show 1 ≤ i+1 by omega); omega
      let J := v-e
      let j := n-J
      have dims : d+2+e≤J ∧ d+2+(n-J)≤J ∧ J+3≤n ∧ v=J+e ∧ j≤k*E ∧
          n-j=J ∧ j≤(i+1)*e ∧ (i+1)*(e-H)≤j := by unfold j J; omega
      have below : j/(i+1)≤e := Nat.div_le_of_le_mul dims.2.2.2.2.2.2.1
      have above : e-H≤j/(i+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [Nat.mul_comm]; exact dims.2.2.2.2.2.2.2)
      obtain ⟨p,_,l⟩ := find_first w F J v (by omega) prev.lt prev.hit
      have hk := checks i (by omega) j (by omega)
      rw [dims.2.2.2.2.2.1] at hk
      have pos : 1≤2^i*L := Nat.mul_pos (by positivity) one
      obtain ⟨a,b⟩ := grow hk ready spare (by omega) (by omega) (by omega) l prev
        (by omega) pos hl below (by omega)
      have jp := l.le
      have high : (i+1)*(e-(p-J))≤j :=
        by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp (show e-(p-J)≤j/(i+1) by omega)
      refine ⟨p,p-J,?_,?_⟩
      · rwa [show p-(p-J)=J by omega]
      rw [pow_succ',Nat.mul_assoc,Nat.succ_mul (i+1),Nat.succ_mul (i+1)]
      unfold j at *
      omega
  obtain ⟨_,_,_,a,b,_⟩ := go k le_rfl
  exact a.trans_lt b

end GateWidth.Backward

open GateWidth GateWidth.Backward in
theorem op_3013_backward_gap_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F : α → Prop) (n d E k L : ℕ) (lp : 1≤L) (room : d+2+2*((k+1)*E)≤n) :
    Forces f n d (16*(E+1)+k*((k*E+1)*19)) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e≤E → 3*L≤d-r →
      ∀ he : n+e<w.length, ¬F w[n+e] →
      ∀ ht : n+D<w.length, F w[n+D] → 2^k*L<e) := by
  rw [Nat.succ_mul k] at room
  have pre := op_3013_unanchored_gap_rule f t F n d E L lp (by omega)
  refine (pre.joint (forceTrials f F n d E k L)).mono le_rfl ?_
  rintro w ⟨base,checks⟩ e r D ready small spare he miss ht hit
  obtain ⟨u,_,first,_,gap,_⟩ := base e r D ready small spare he miss ht hit
  have ut : u≤n+D := le_of_not_gt fun h => first.prior (n+D) ht (by omega) h hit
  have := ready.eqn
  exact consequence checks ready (by omega) small (by omega) lp first (by omega) gap
