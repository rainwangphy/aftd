import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BackwardGapCover
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.Op3013UnanchoredGapRule
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual

/-!
# op_3013_prescribed_windows

Topic: automata   Node: 4be7f4f7c226

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See experiment 85873 and backward.md in the campaign.

For each scale v with v≥128 and 8v<m=floor(log₂(n−d−1)), put E=16·2^(m−2v), k=2^floor(v/3), L=1+floor(E/2^k). Prescribe k cuts in [n−kE,n−3]. At a cost of 204800 n admissible factors simultaneously in v, every Ready word with e≤E, d−r≥3, a marker at n+D and none at n+e for radius 2^(m−8v) has d−r<3L and both kinds of letter in each prescribed length L interval.
-/

namespace GateWidth.Backward
open GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {F : α → Prop} {t : α → ℕ}
variable {n d J L e r D p u E k : ℕ} {w : List α}
set_option maxHeartbeats 1500000

variable {B : ℕ}

def watch (f : ℕ → α → ℕ) (F : α → Prop) (n d B E k L : ℕ) (w : List α) :=
  ∀ i<k, ∀ j<k*E+1, probes f F n d (B-j) (j/(i+1)) (2^i*L) w

lemma forceWatch (f : ℕ → α → ℕ) (F : α → Prop) (n d B E k L : ℕ) :
    Forces f n d (k*((k*E+1)*19)) (watch f F n d B E k L) := by
  exact Forces.ranged k ((k*E+1)*19)
    (fun i w => ∀ j<k*E+1, probes f F n d (B-j) (j/(i+1)) (2^i*L) w)
    (fun i _ => Forces.ranged (k*E+1) 19
      (fun j => probes f F n d (B-j) (j/(i+1)) (2^i*L))
      (fun _ _ => price _ _ _ _ _ _ _))

lemma nearCut (checks : watch f F n d B E k L w)
    (ready : Ready f t w n d e r D) (spare : 1<d-r) (small : e≤E)
    (room : d+2+2*((n-B)+k*E)≤n) (one : 1≤L) (bn : B+3≤n)
    (start : First w F B u) (early : u<B+e) (gap : B+L≤u) :
    2^k*L<e := by
  have bounds : d+2+k*E≤B ∧ d+2+n+2*(k*E)≤2*B := by omega
  clear room
  have go (i : ℕ) (ik : i≤k) : ∃ v H, First w F (v-H) v ∧ 2^i*L≤H ∧ H<e ∧
      v+3≤n+e ∧ B+e≤v+(i+1)*e ∧ v+(i+1)*(e-H)≤B+e := by
    induction i with
    | zero =>
      refine ⟨u,u-B,?_,?_⟩
      · rwa [show u-(u-B)=B by omega]
      simp only [pow_zero,one_mul]
      omega
    | succ i ih =>
      obtain ⟨v,H,prev,hl,he,ve,near,far⟩ := ih (by omega)
      have maxcost : (i+1)*e≤k*E := Nat.mul_le_mul (by omega) small
      have ek : e≤k*E := by have := Nat.mul_le_mul_right e (show 1 ≤ i+1 by omega); omega
      let J := v-e
      let j := B-J
      have dims : d+2+e≤J ∧ d+2+(n-J)≤J ∧ J+3≤n ∧ v=J+e ∧ j≤k*E ∧
          B-j=J ∧ j≤(i+1)*e ∧ (i+1)*(e-H)≤j := by
        unfold j J
        omega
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


def bounded (t : α → ℕ) (f : ℕ → α → ℕ) (F : α → Prop)
    (n d B E L : ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → 1<d-r → e≤E →
    ∀ z, ∀ hz : z<w.length, B≤z → z+3≤n+e → F w[z] →
    ∃ u, First w F B u ∧ u<B+L

lemma window (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d B E k L : ℕ)
    (room : d+2+2*((n-B)+k*E)≤n) (one : 1≤L) (bn : B+3≤n)
    (limit : E≤2^k*L) :
    Forces f n d (n-B+1+k*((k*E+1)*19)) (bounded t f F n d B E L) := by
  have each := Forces.ranged (n-B+1) 1
    (fun i => Twin.tested ⟨f,F,n,d,n-i,1,3,0⟩)
    (fun i _ => Twin.test ⟨f,F,n,d,n-i,1,3,0⟩)
  refine (each.joint (forceWatch f F n d B E k L)).mono (by omega) ?_
  rintro w ⟨tests,checks⟩ e r D ready spare small z hz bz zn hit
  obtain ⟨u,uz,start⟩ := find_first w F _ z bz hz hit
  have early : u<B+e := by
    by_contra! bad
    let J := u-e
    have dims : B≤J ∧ J+3≤n ∧ u=J+e := by unfold J; omega
    have check := tests (n-J) (by omega)
    rw [show n-(n-J)=J by omega] at check
    have l : First w F J u :=
      ⟨by omega,start.lt,start.hit,fun _ h i j => start.prior _ h (by omega) j⟩
    let g := Twin.Meter.mk f F n d J 1 3 0
    have hf := ready.hf
    have ok : g.Ok := by constructor <;> dsimp [g,Twin.Meter.Z] <;> first | exact hf | omega
    exact g.pass ok ready spare (g.front ok ready) l (by dsimp [g]; omega)
      (by dsimp [g]; omega) (by dsimp [g]; omega) (check ok)
  exact ⟨u,start,lt_of_not_ge fun h =>
    not_lt_of_ge (small.trans limit) (nearCut checks ready spare small room one bn start early h)⟩

end GateWidth.Backward

namespace GateWidth.Backward
open GateWidth.Tower GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {F : α → Prop} {t : α → ℕ}
variable {n d J L e r D p u E k : ℕ} {w : List α}
set_option maxHeartbeats 2000000

def mixed (F : α → Prop) (w : List α) (B L : ℕ) :=
  (∃ u, First w F B u ∧ u<B+L) ∧ (∃ u, First w (fun a => ¬F a) B u ∧ u<B+L)

def covers (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E k L : ℕ)
    (A : ℕ → ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → e≤E → 3≤d-r →
    ∀ he : n+e<w.length, ¬F w[n+e] →
    ∀ ht : n+D<w.length, F w[n+D] →
    d-r<3*L ∧ ∀ i<k, A i+3≤n → n≤A i+k*E → mixed F w (A i) L

lemma pool (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E k L : ℕ) (A : ℕ → ℕ)
    (hk : 1≤k) (ep : 1≤E) (room : d+2+4*(k*E)≤n) (one : 1≤L)
    (limit : E≤2^k*L) :
    Forces f n d (200*(k^3*E)) (covers f t F n d E k L A) := by
  let cost := k*E+1+k*((k*E+1)*19)
  let rule := fun (i : ℕ) (w : List α) => A i+3≤n → n≤A i+k*E →
     bounded t f F n d (A i) E L w ∧ bounded t f (fun a => ¬F a) n d (A i) E L w
  have pair (i : ℕ) (_ : i<k) : Forces f n d (2*cost) (rule i) := by
    by_cases ok : A i+3≤n ∧ n≤A i+k*E
    swap
    · exact Forces.pure fun _ a b => False.elim (ok ⟨a,b⟩)
    have test (G : α → Prop) := window f t G n d (A i) E k L (by omega) one ok.1 limit
    exact ((test F).joint (test (fun a => ¬F a))).mono (by unfold cost; omega) fun _ h _ _ => h
  have big := Forces.ranged k (2*cost) rule pair
  have ek : E≤k*E := by simpa using Nat.mul_le_mul_right E hk
  have a := op_3013_unanchored_gap_rule f t F n d E 1 (by omega) (by omega)
  have b := op_3013_backward_gap_cover f t F n d E k L one (by rw [Nat.succ_mul k]; omega)
  refine ((big.joint a).joint b).mono ?_ ?_
  · have p : k≤k*E := by simpa using Nat.mul_le_mul_left k ep
    have le := Nat.mul_le_mul_left k ek
    have le' := Nat.mul_le_mul_left k le
    have a1 := Nat.mul_le_mul_left k p
    unfold cost
    ring_nf at *
    omega
  rintro w ⟨⟨checks,single⟩,multi⟩ e r D ready small spare he miss ht hit
  obtain ⟨u,p,start,_,gap,_⟩ := single e r D ready small (by omega) he miss ht hit
  have hn : n<w.length := by have := ready.len; omega
  have free : ¬F w[n] := start.prior n hn le_rfl (by omega)
  have eq := ready.eqn
  refine ⟨lt_of_not_ge fun h => not_lt_of_ge (small.trans limit)
    (multi e r D ready small h he miss ht hit),?_⟩
  intro i ik an na
  obtain ⟨yes,no⟩ := checks i ik an na
  exact ⟨yes e r D ready (by omega) small (n+D) ht (by omega) (by omega) hit,
    no e r D ready (by omega) small n hn (by omega) (by omega) free⟩

def depth (v : ℕ) := 2^(v/3)
def spanSize (m v : ℕ) := 16*cap m v / 2^(depth v) + 1
def run (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (A : ℕ → ℕ → ℕ) (w : List α) :=
  128≤v → 8*v < m → covers f t (mark t d (base m v)) n d (16*cap m v)
    (depth v) (spanSize m v) (A v) w

lemma grouped (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (A : ℕ → ℕ → ℕ)
    (lo : d+1+2^m≤n) :
    Forces f n d (3200*Packed.fee m v) (run f t n d m v A) := by
  by_cases inBand : 128≤v ∧ 8*v < m
  swap
  · exact Forces.pure fun _ a b => False.elim (inBand ⟨a,b⟩)
  have hk : 1≤depth v := Nat.two_pow_pos _
  have ep : 1≤16*cap m v := by unfold cap; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have room : d+2+4*(depth v*(16*cap m v))≤n := by
    have p : 128*(depth v*cap m v)≤2^m := by
      unfold cap depth
      rw [show (128:ℕ)=2^7 by decide,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have q := Nat.mul_le_mul_left (depth v) ep
    ring_nf at p q ⊢
    omega
  have fit : 16*cap m v ≤ 2^(depth v)*spanSize m v := by
    have h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (depth v))).mp
      (show 16*cap m v / 2^depth v < spanSize m v from Nat.lt_succ_self _)
    rw [Nat.mul_comm (2^depth v)]; exact h.le
  have fee : depth v^3*cap m v ≤ Packed.fee m v := by
    unfold depth cap Packed.fee
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  refine (pool f t (mark t d (base m v)) n d (16*cap m v) (depth v)
    (spanSize m v) (A v) hk ep room (Nat.succ_pos _) fit).mono ?_ (fun _ h _ _ => h)
  exact le_trans (le_of_eq (show 200*(depth v^3*(16*cap m v))=3200*(depth v^3*cap m v) by ring))
    (Nat.mul_le_mul_left _ fee)

end GateWidth.Backward

open GateWidth GateWidth.Backward GateWidth.Tower in
theorem op_3013_prescribed_windows {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (A : ℕ → ℕ → ℕ) :
    Forces f n d (204800*n) (fun w =>
      let m := Nat.log 2 (n-(d+1))
      ∀ v, 128≤v → 8*v < m →
      ∀ e r D, Ready f t w n d e r D → e≤16*cap m v → 3≤d-r →
      ∀ he : n+e<w.length, ¬mark t d (base m v) w[n+e] →
      ∀ ht : n+D<w.length, mark t d (base m v) w[n+D] →
      d-r<3*spanSize m v ∧ ∀ i<Backward.depth v, A v i+3≤n → n≤A v i+Backward.depth v*(16*cap m v) →
        mixed (mark t d (base m v)) w (A v i) (spanSize m v)) := by
  let m := Nat.log 2 (n-(d+1))
  by_cases dim : n-(d+1)=0
  · exact Forces.pure fun _ _ _ bad => False.elim (by simp [dim] at bad)
  have lo : 2^m≤n-(d+1) := Nat.pow_log_le_self 2 dim
  have all := Forces.budget (m+1) (fun v => 3200*Packed.fee m v)
    (fun v => Backward.run f t n d m v A) (fun v _ => grouped f t n d m v A (by omega))
  refine all.mono ?_ ?_
  · rw [← Finset.mul_sum]
    have := Packed.sum_fee m
    omega
  intro w h
  dsimp only
  intro v hv high
  change 8*v < m at high
  exact h v (by omega) hv high
