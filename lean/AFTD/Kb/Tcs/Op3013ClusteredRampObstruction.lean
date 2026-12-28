import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoWaitRampObstruction
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_clustered_ramp_obstruction

Topic: automata   Node: a52f0010d74b

Provenance: helper lemma. OP-3013, IN-3141. Experiments 85769, 85772, 85780 and 85789 on combining the ramp obstruction, long-gap rule and the timing checks in dfa_late_gate. See state/campaigns/op_3013_missing_marker_cover_clocks.md.

For any positive L, the reverse hit set GateWidth.RampCluster.hit at excess E=64000000L has 20001 separated hits with at least 6L prior misses, more than the square-root quota. All its hits are even. For every target y up to E no multiple of y comes within L from below of E. The first release p from reverse position E+y is strictly earlier than y and the shift to p−y misses. The wait takes at least L steps or is immediate and both subsequent scans from E and E−1 finish early after at least L steps. Up to 193000000L neither the ordinary release nor a synchronization at offsets a y and a jump within 1000000L of y/h succeeds for a=0,1,2,3 and h=1,2,3. These are timing restrictions only.
-/

namespace GateWidth.RampCluster

open Ramp
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-- The original hit positions from 49 on, preceded in reverse coordinates
by a cluster with 12L spacing. -/
def hit (L y : ℕ) : Prop :=
  (∃ i < 20001, y=(12*i+6)*L) ∨
  (∃ i ∈ events, 49 ≤ i ∧ y=1000000*L*i)

/-- A wait beginning at reverse coordinate u releases at reverse coordinate z. -/
def seen (L u z : ℕ) : Prop :=
  hit L z ∧ z ≤ u ∧ ∀ w, hit L w → w ≤ u → w ≤ z

variable {L y z u p a h δ : ℕ}

lemma small (_hl : 0 < L) {i : ℕ} (hi : i < 20001) :
    6*L ≤ (12*i+6)*L ∧ (12*i+6)*L ≤ 1000000*L := by
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.mul_le_mul_right _ (by omega)

lemma longGaps (hl : 0 < L) (i : ℕ) (hi : i < 20001) :
    let y := (12*i+6)*L
    hit L y ∧ y+6*L < 64000000*L ∧
      ∀ z, y < z → z ≤ y+6*L → ¬hit L z := by
  dsimp only
  have top := small hl hi
  refine ⟨Or.inl ⟨i,hi,rfl⟩,by omega,?_⟩
  rintro z lo up (⟨j,_,eq⟩|⟨j,_,jb,eq⟩)
  · have diff : i<j := by
      by_contra! le
      have q := Nat.mul_le_mul_right L (show 12*j+6 ≤ 12*i+6 by omega)
      omega
    have q := Nat.mul_le_mul_right L (show 12*i+6+12 ≤ 12*j+6 by omega)
    rw [Nat.add_mul (12*i+6) 12 L] at q
    omega
  have q := Nat.mul_le_mul_left (1000000*L) jb
  omega

lemma quota (hl : 0 < L) : Color.quota (64000000*L) (6*L-1) < 20001 := by
  let A := 64000000*L*(6*L-1)
  let B := 64000000*L*(6*L)
  have eq : A+64000000*L=B := by
    unfold A B
    rw [← Nat.mul_succ,show (6*L-1).succ=6*L by omega]
  have large : (16000*L)^2 ≤ A := by
    unfold B at eq
    nlinarith [Nat.mul_le_mul_left L hl]
  have al : 16000*L ≤ Nat.sqrt A := Nat.le_sqrt'.mpr large
  have bd : Nat.sqrt B < Nat.sqrt A + 4000 := by
    by_contra! ge
    have m := Nat.pow_le_pow_left ge 2
    nlinarith only [Nat.sqrt_le' B,Nat.lt_succ_sqrt' A,eq,al,m,hl]
  unfold Color.quota
  rw [show 6*L-1+1=6*L by omega]
  change 4*(Nat.sqrt B-Nat.sqrt A+1)<20001
  omega

lemma evenHit (hy : hit L y) : y%2=0 := by
  rcases hy with ⟨i,_,rfl⟩|⟨i,_,_,rfl⟩
  · rw [Nat.add_mul, Nat.mul_assoc 12]
    omega
  rw [Nat.mul_assoc]
  omega

lemma place (hl : 0 < L) (hy : hit L y) (yt : y ≤ 68000000*L) :
    (∃ i < 20001, y=(12*i+6)*L) ∨
      y=49000000*L ∨ y=60000000*L ∨ y=63000000*L ∨ y=68000000*L := by
  rcases hy with h|⟨i,mem,lo,rfl⟩
  · exact Or.inl h
  right
  have it : i ≤ 68 := Nat.le_of_mul_le_mul_left
    (show 1000000*L*i ≤ 1000000*L*68 by omega) (by omega)
  have fin : ∀ j ∈ events, 49 ≤ j → j ≤ 68 → j=49 ∨ j=60 ∨ j=63 ∨ j=68 := by
    simp [events]
  rcases fin _ mem lo it with rfl|rfl|rfl|rfl <;> omega

lemma at49 : hit L (49000000*L) := Or.inr ⟨49,by decide,by decide,by omega⟩
lemma at60 : hit L (60000000*L) := Or.inr ⟨60,by decide,by decide,by omega⟩
lemma at63 : hit L (63000000*L) := Or.inr ⟨63,by decide,by decide,by omega⟩

lemma near (hl : 0 < L) (seenP : seen L u p)
    (lo : 63000000*L ≤ u) (up : u < 68000000*L) : p=63000000*L := by
  have ph := seenP.2.1
  have pl := seenP.2.2 _ at63 lo
  rcases place hl seenP.1 (by omega) with ⟨j,jh,rfl⟩|rfl|rfl|rfl|rfl
  · have := small hl jh
    omega
  all_goals omega

def rightmost (u : ℕ) : Bool :=
  decide (u < 49) ||
    (decide (prev u ∈ events ∧ 49 ≤ prev u ∧ prev u ≤ u) &&
      events.all (fun j => decide (j ≤ u → j ≤ prev u)))

def cert (i a : ℕ) : Bool :=
  let v := 64+i+a*i
  rightmost v && rightmost (prev v-a*i) &&
    decide (earlier i ∈ events ∧ i < earlier i)

set_option maxHeartbeats 5000000 in
lemma certify :
    (events.filter (· ≤ 193)).all (fun i => [0,1,2,3].all (cert i)) = true := by
  decide

lemma maximum (hl : 0<L) (test : rightmost u=true) (lo : 49 ≤ u)
    (obs : seen L (1000000*L*u) p) : p=1000000*L*prev u := by
  simp only [rightmost,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with lt|⟨⟨mem,low,high⟩,all⟩
  · omega
  have ge := obs.2.2 _ (Or.inr ⟨prev u,mem,low,rfl⟩) (Nat.mul_le_mul_left _ high)
  apply Nat.le_antisymm _ ge
  have gt := Nat.mul_le_mul_left (1000000*L) low
  have le := obs.2.1
  rcases obs.1 with ⟨i,hi,rfl⟩|⟨i,mem,_,rfl⟩
  · have := small hl hi
    omega
  have lim : i ≤ u := Nat.le_of_mul_le_mul_left le (by omega)
  exact Nat.mul_le_mul_left _ ((of_decide_eq_true (List.all_eq_true.mp all _ mem)) lim)

lemma ramp (hl : 0 < L) (hy : hit L y) (yt : y ≤ 193000000*L)
    (ha : a ≤ 3) (pa : seen L (64000000*L+y+a*y) p)
    (za : seen L (p-a*y) z) :
    z ≠ y ∧ ∀ h δ : ℕ, 1 ≤ h → h ≤ 3 →
      y ≤ h*(δ+1000000*L) → h*δ ≤ y+h*(1000000*L) →
      ¬ (y+δ ≤ z ∧ ∀ w, hit L w → y < w → z < w+δ) := by
  rcases hy with ⟨i,hi,rfl⟩|⟨i,hi,il,rfl⟩
  · let Y := (12*i+6)*L
    have ub : Y ≤ 1000000*L := (small hl hi).2
    have av : a*Y ≤ 3000000*L := (Nat.mul_le_mul ha ub).trans (by omega)
    have p63 : 63000000*L ≤ p := pa.2.2 _ at63 (by omega)
    have z60 : 60000000*L ≤ z := za.2.2 _ at60 (by unfold Y at av; omega)
    change z ≠ Y ∧ ∀ h δ : ℕ, 1 ≤ h → h ≤ 3 →
      Y ≤ h*(δ+1000000*L) → h*δ ≤ Y+h*(1000000*L) →
      ¬ (Y+δ ≤ z ∧ ∀ w, hit L w → Y < w → z < w+δ)
    refine ⟨by omega,?_⟩
    rintro h δ hh ht _ up ⟨_,tight⟩
    have := tight _ at49 (by omega)
    interval_cases h <;> omega
  let k := 1000000*L
  have kp : 0 < k := by unfold k; omega
  have it : i ≤ 193 := Nat.le_of_mul_le_mul_left
    (show k*i ≤ k*193 by unfold k; omega) kp
  have c := List.all_eq_true.mp certify i (List.mem_filter.mpr ⟨hi,decide_eq_true it⟩)
  have b := List.all_eq_true.mp c a (by simp; omega)
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at b
  have eq : 64000000*L+1000000*L*i+a*(1000000*L*i) = k*(64+i+a*i) := by
    unfold k
    ring
  rw [eq] at pa
  have pe : p=k*prev (64+i+a*i) := maximum hl b.1.1 (by omega) pa
  have eq2 : p-a*(1000000*L*i) = k*(prev (64+i+a*i)-a*i) := by
    rw [pe,Nat.mul_sub]
    unfold k
    rw [show a*(1000000*L*i)=1000000*L*(a*i) by ring]
  rw [eq2] at za
  by_cases lt : prev (64+i+a*i)-a*i < 49
  · have le := za.2.1
    have zy : z<k*i := le.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) kp)
    exact ⟨zy.ne,fun _ _ _ _ _ _ bad => (zy.not_ge ((Nat.le_add_right _ _).trans bad.1))⟩
  have ze : z=k*first i a := maximum hl b.1.2 (by omega) za
  have firstNe : first i a ≠ i := by
    have s := List.all_eq_true.mp Ramp.table i (List.mem_filter.mpr ⟨hi,decide_eq_true it⟩)
    have r := List.all_eq_true.mp s a (by simp; omega)
    have f := List.all_eq_true.mp r 1 (by simp)
    simp only [apart,decide_eq_true_eq] at f
    exact f.1
  rw [ze]
  refine ⟨fun e => firstNe (Nat.eq_of_mul_eq_mul_left kp e),?_⟩
  rintro h δ hh ht low high ⟨go,tight⟩
  have order := b.2.2
  have later : hit L (k*earlier i) := Or.inr ⟨earlier i,b.2.1,by omega,rfl⟩
  have out := tight _ later (Nat.mul_lt_mul_of_pos_left order kp)
  have up : h*δ ≤ k*(i+h) := by
    rw [Nat.mul_add, Nat.mul_comm k h]
    exact high
  exact (op_3013_two_wait_ramp_obstruction k i a h δ kp hi it ha hh ht low up).2 ⟨go,out⟩

lemma timeout (hl : 0 < L) (hy : hit L y) (yt : y ≤ 64000000*L)
    (j : ℕ) (lo : j*y ≤ 64000000*L) : j*y+L ≤ 64000000*L := by
  have lift (a : ℕ) (eq : y=a*L) (ne : j*a ≠ 64000000) : j*y+L ≤ 64000000*L := by
    rw [eq,← Nat.mul_assoc] at lo ⊢
    have lim := Nat.le_of_mul_le_mul_right lo hl
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases place hl hy (by omega) with ⟨i,_,eq⟩|eq|eq|eq|eq
  · apply lift _ eq
    rw [Nat.mul_add,Nat.mul_comm 12 i,← Nat.mul_assoc j i 12]
    omega
  · exact lift _ eq (by omega)
  · exact lift _ eq (by omega)
  · exact lift _ eq (by omega)
  omega

lemma initial (hl : 0 < L) (hy : hit L y) (yt : y ≤ 64000000*L)
    (pa : seen L (64000000*L+y) p) :
    (y ≤ 1000000*L ∧ p=63000000*L) ∨ (y=49000000*L ∧ p=110000000*L) ∨
    (y=60000000*L ∧ p=124000000*L) ∨ (y=63000000*L ∧ p=124000000*L) := by
  rcases place hl hy (by omega) with ⟨i,hi,eq⟩|eq|eq|eq|eq
  · have := small hl hi
    exact Or.inl ⟨by omega,near hl pa (by omega) (by omega)⟩
  · rw [show 64000000*L+y=1000000*L*113 by omega] at pa
    have pe := maximum hl (by decide : rightmost 113=true) (by omega) pa
    rw [show prev 113=110 by decide] at pe
    omega
  · rw [show 64000000*L+y=1000000*L*124 by omega] at pa
    have pe := maximum hl (by decide : rightmost 124=true) (by omega) pa
    rw [show prev 124=124 by decide] at pe
    omega
  · rw [show 64000000*L+y=1000000*L*127 by omega] at pa
    have pe := maximum hl (by decide : rightmost 127=true) (by omega) pa
    rw [show prev 127=124 by decide] at pe
    omega
  omega

lemma noCross (hl : 0 < L) (hy : hit L y) (yt : y ≤ 64000000*L)
    (pa : seen L (64000000*L+y) p) :
    y<p ∧ ¬hit L (p-y) ∧
    (p+L ≤ 64000000*L+y ∨ (p=64000000*L+y ∧
      ∀ k z : ℕ, k ≤ 1 → seen L (64000000*L-k) z → y<z ∧ z+L ≤ 64000000*L-k)) := by
  have lo : 0 < y := by
    rcases place hl hy (by omega) with ⟨i,hi,eq⟩|eq|eq|eq|eq
    · have := small hl hi
      omega
    all_goals omega
  have args := initial hl hy yt pa
  refine ⟨by omega,?_,?_⟩
  · intro f
    rcases place hl f (by omega) with ⟨i,hi,eq⟩|eq|eq|eq|eq
    · have := small hl hi
      omega
    all_goals omega
  by_cases cap : p+L ≤ 64000000*L+y
  · exact Or.inl cap
  refine Or.inr ⟨by omega,?_⟩
  intro k z kl reach
  have eq := near hl reach (by omega) (by omega)
  omega

end GateWidth.RampCluster

open GateWidth.RampCluster in
theorem op_3013_clustered_ramp_obstruction (L : ℕ) (hl : 0<L) :
    GateWidth.Color.quota (64000000*L) (6*L-1) < 20001 ∧
    (∀ i < 20001, let y := (12*i+6)*L
      hit L y ∧ y+6*L < 64000000*L ∧ ∀ z, y < z → z ≤ y+6*L → ¬hit L z) ∧
    (∀ y, hit L y → y%2=0) ∧
    (∀ y, hit L y → y ≤ 64000000*L →
      (∀ j, j*y ≤ 64000000*L → j*y+L ≤ 64000000*L) ∧
      ∀ p, seen L (64000000*L+y) p →
        y<p ∧ ¬hit L (p-y) ∧
        (p+L ≤ 64000000*L+y ∨ (p=64000000*L+y ∧
          ∀ k z : ℕ, k ≤ 1 → seen L (64000000*L-k) z → y<z ∧ z+L ≤ 64000000*L-k))) ∧
    (∀ y, hit L y → y ≤ 193000000*L →
      ∀ a p z, a ≤ 3 → seen L (64000000*L+y+a*y) p → seen L (p-a*y) z →
        z ≠ y ∧ ∀ h δ : ℕ, 1 ≤ h → h ≤ 3 →
          y ≤ h*(δ+1000000*L) → h*δ ≤ y+h*(1000000*L) →
          ¬ (y+δ ≤ z ∧ ∀ w, hit L w → y < w → z < w+δ)) := by
  exact ⟨quota hl,longGaps hl,fun _ => evenHit,
    fun _ hy yt => ⟨timeout hl hy yt,fun _ => noCross hl hy yt⟩,
    fun _ hy yt _ _ _ => ramp hl hy yt⟩
