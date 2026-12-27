import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TranslatedWindowComparison
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013LocalLatticeComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison

/-!
# op_3013_translated_lattice_start

Topic: automata   Node: fccf3aa91b73

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Initial lattice for the calibrated comparison method, using the translated comparison and experiment 84042.

Given the ordinary ancestor waits at threshold d−Y, a prepared word of excess e≥C+Y with r rounded up to iH has terminal bucket at least i and satisfies WindowEq at H through k. Under the indicated size conditions the comparison cost is bounded by the displayed sum, logarithmic in the ratio of the interval to the initial window plus the interval divided by C for each path.
-/

set_option maxHeartbeats 1400000
namespace GateWidth.Transfer
variable {α : Type} {f : ℕ → α → ℕ} {n d : ℕ}

/-- Double the available distance to the wait state until the length cap
is reached. Split off the last edge when the remainder would be too small. -/
lemma chain (P : ℕ → List α → ℕ) (M W C s z u F : ℕ)
    (hw : 1 ≤ W) (hc : 2*W ≤ C) (zm : z ≤ M)
    (hs : u+2*W ≤ s) (room : s+W ≤ z)
    (edge : ∀ v l, s ≤ v → W ≤ l → l ≤ C → u+l ≤ v → v+l ≤ z →
      Forces f n d F (fun w => P v w = P (v+l) w)) :
    Forces f n d ((2+M/C+(Nat.log 2 M-Nat.log 2 W))*F) (fun w => P s w = P z w) := by
  have walk (k v : ℕ) (sv : s ≤ v) (vz : v+W ≤ z)
      (fee : 2 + M/C + Nat.log 2 M ≤ k + (v-u)/C + Nat.log 2 (v-u)) :
      Forces f n d (k*F) (fun w => P v w = P z w) := by
    induction k generalizing v with
    | zero =>
      have lg := Nat.log_mono_right (b:=2) (show v-u ≤ M by omega)
      have dq := Nat.div_le_div_right (show v-u ≤ M by omega) (c:=C)
      omega
    | succ k ih =>
      have lg := Nat.log_mono_right (b:=2) (show v-u ≤ M by omega)
      have dq := Nat.div_le_div_right (show v-u ≤ M by omega) (c:=C)
      have two : 2 ≤ k+1 := by omega
      have last (a : ℕ) (sa : s ≤ a) (az : a+W ≤ z) (cap : z ≤ a+2*W) :
          Forces f n d F (fun w => P a w = P z w) := by
        simpa only [Nat.add_sub_of_le (show a ≤ z by omega)] using
          edge a (z-a) sa (by omega) (by omega) (by omega) (by omega)
      by_cases stop : z ≤ v+2*W
      · exact (last v sv vz stop).mono (by rw [Nat.succ_mul]; omega) fun _ h => h
      let l := min C (min (v-u) (z-v-W))
      have el : l = min C (min (v-u) (z-v-W)) := rfl
      have first := edge v l sv (by omega) (by omega) (by omega) (by omega)
      have rest : Forces f n d (k*F) (fun w => P (v+l) w = P z w) := by
        by_cases close : z ≤ v+l+2*W
        · apply (last (v+l) (by omega) (by omega) close).mono _ (fun _ h => h)
          exact le_trans (le_of_eq (one_mul F).symm) (Nat.mul_le_mul_right F (by omega))
        have grow : (v-u)/C + Nat.log 2 (v-u) + 1 ≤
            (v+l-u)/C + Nat.log 2 (v+l-u) := by
          by_cases atCap : l=C
          · have h := Nat.log_mono_right (b:=2) (show v-u ≤ v+l-u by omega)
            rw [show v+l-u=v-u+C by omega,Nat.add_div_right _ (by omega)]
            rw [show v+l-u=v-u+C by omega] at h
            omega
          have h := Nat.div_le_div_right (show v-u ≤ v+l-u by omega) (c:=C)
          have a := Nat.log_mul_base (b:=2) (n:=v-u) (by decide) (by omega)
          rw [show (v-u)*2=v+l-u by omega] at a
          omega
        apply ih (v+l) (by omega) (by omega) (by omega)

      exact (first.joint rest).mono (by rw [Nat.succ_mul]; omega) fun _ h => h.1.trans h.2
  have lg := Nat.log_mono_right (b:=2) (show W ≤ s-u by omega)
  have aux : Nat.log 2 M ≤ Nat.log 2 M-Nat.log 2 W+Nat.log 2 W := by
    exact le_of_eq (Nat.sub_add_cancel (Nat.log_mono_right (b:=2) (show W ≤ M by omega))).symm
  apply walk _ s le_rfl room
  have hsum : Nat.log 2 M ≤ Nat.log 2 M-Nat.log 2 W+Nat.log 2 (s-u) := aux.trans (Nat.add_le_add_left lg _)
  exact (Nat.add_le_add_left hsum (2+M/C)).trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.le_add_right _ _) _)

def Between (t : α → ℕ) (d y H i s z e : ℕ) (w : List α) : Prop :=
  min (i+9) (max (i-1) (bucket t w d H (e+1+y+s))) =
    min (i+9) (max (i-1) (bucket t w d H (e+1+y+z)))

lemma compare (t : α → ℕ) (M W C s z H i b R : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n) (hi : 1 ≤ i)
    (hh : 1 ≤ H) (hw : H ≤ W) (hc : 2*W ≤ C) (zm : z ≤ M)
    (hb : i*H+H ≤ b) (bd : b ≤ d)
    (hs : b+2*W ≤ s+i*H) (room : s+W ≤ z) :
    Forces f n d ((2+M/C+(Nat.log 2 M-Nat.log 2 W))*(W*(10*2))) (fun w =>
      ∀ (e r D p : ℕ), Ready f t w n d e r D →
        trigger t w d R p → r ≤ i*H → C+d ≤ e+b → p < e+1+b → e+1+b ≤ p+W →
        Between t d (i*H) H i s z e w) := by
  classical
  let calls (w : List α) (e : ℕ) := ∃ r D p, Ready f t w n d e r D ∧
    trigger t w d R p ∧ r ≤ i*H ∧ C+d ≤ e+b ∧ p < e+1+b ∧ e+1+b ≤ p+W
  let P (v : ℕ) (w : List α) (e : ℕ) :=
    min (i+9) (max (i-1) (bucket t w d H (e+1+i*H+v)))
  let run (v : ℕ) (w : List α) := if h : ∃ e, calls w e then P v w h.choose else 0
  have agree (w : List α) (e : ℕ) (h : calls w e) (v : ℕ) : run v w = P v w e := by
    have e' : ∃ e, calls w e := ⟨e,h⟩
    unfold run
    rw [dif_pos e']
    obtain ⟨_,_,_,a,_⟩ := h
    obtain ⟨_,_,_,a',_⟩ := e'.choose_spec
    have la := a.len
    have lb := a'.len
    rw [show e'.choose=e by omega]
  have edge (v l : ℕ) (sv : s ≤ v) (wl : W ≤ l) (lc : l ≤ C)
      (ul : b-i*H+l ≤ v) (vz : v+l ≤ z) :
      Forces f n d (W*(10*2)) (fun w => run v w = run (v+l) w) := by
    let J (a : ℕ) := d+1+l-(a+1)
    let Z := d+1+l+v+i*H-b
    let test (a j : ℕ) (w : List α) := ∀ e r D p, Ready f t w n d e r D →
      trigger t w d R p → J a ≤ p → r ≤ b-H →
      p+(n-H-J a)+l+1+d=w.length+(b-H) →
      (signal t w d ((i+j-1)*H+1) H (p+(Z-J a)) ↔
        signal t w d ((i+j-1)*H+1) H (p+(Z-J a)+l))
    have one (a : ℕ) (ha : a < W) (j : ℕ) (_ : j < 10) :
        Forces f n d 2 (test a j) :=
      op_3013_translated_window_comparison f t n d R ((i+j-1)*H+1) (J a) Z H l (b-H)
        hf (by unfold J; omega) hh (by omega) (by unfold J Z; omega)
        (by unfold Z; omega) (by omega)
    have all := Forces.ranged W (10*2) (fun a w => ∀ j, j < 10 → test a j w)
      (fun a ha => Forces.ranged 10 2 (test a) (one a ha))
    refine all.mono le_rfl ?_
    intro w checks
    by_cases call : ∃ e, calls w e
    swap
    · simp [run,call]
    obtain ⟨e,he⟩ := call
    rw [agree w e he,agree w e he]
    obtain ⟨r,D,p,ready,tr,ry,large,pa,pb⟩ := he
    let a := e+b-p
    have ea : p+a=e+b := by unfold a; omega
    have az : a < W := by omega
    have len := ready.len
    have first : p+(Z-J a)=e+1+i*H+v := by unfold J Z; omega
    have check (m : ℕ) (im : i ≤ m) (mi : m ≤ i+9) :
        m ≤ bucket t w d H (e+1+i*H+v) ↔ m ≤ bucket t w d H (e+1+i*H+(v+l)) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le im
      have h := checks a az j (by omega) e r D p ready tr
        (by unfold J; omega) (by omega) (by unfold J; omega)
      rw [first,show e+1+i*H+v+l=e+1+i*H+(v+l) by omega] at h
      rwa [local_bucket_iff _ _ _ _ _ _ hh (by omega),local_bucket_iff _ _ _ _ _ _ hh (by omega)]
    dsimp only [P]
    by_contra bad
    rcases lt_or_gt_of_ne bad with h|h
    · have := check (min (i+9) (max (i-1) (bucket t w d H (e+1+i*H+v)))+1)
        (by omega) (by omega)
      omega
    · have := check (min (i+9) (max (i-1) (bucket t w d H (e+1+i*H+(v+l))))+1)
        (by omega) (by omega)
      omega
  refine (chain run M W C s z (b-i*H) _ (by omega) hc zm (by omega) room edge).mono le_rfl ?_
  intro w law e r D p ready tr ry large pa pb
  have call : calls w e := ⟨r,D,p,ready,tr,ry,large,pa,pb⟩
  rw [agree w e call,agree w e call] at law
  exact law

end GateWidth.Transfer

theorem op_3013_translated_lattice_start {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d M C Y H i k : ℕ) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (hi : 1 ≤ i) (hh : 1 ≤ H) (hy : 4*H ≤ Y) (cap : 2*Y ≤ C)
    (room : 8*Y ≤ M) (sites : 8*H+k*(32*H) ≤ 3*Y)
    (dy : i*H+2*H ≤ d) (yd : d+H ≤ i*H+Y) :
    GateWidth.Forces f n d
      ((2+M/C+(Nat.log 2 M-Nat.log 2 Y))*(Y*(10*2)) + (4*Y+1) +
        (k+1)*((2+M/C+(Nat.log 2 M-Nat.log 2 (3*H)))*(3*H*(10*2)))) (fun w =>
      GateWidth.noLate f t n d d (d-Y) M w →
      ∀ (e r D : ℕ), GateWidth.Ready f t w n d e r D → C+Y ≤ e →
        r ≤ i*H → i*H < r+H → ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
        i ≤ GateWidth.terminal t w d e i H M ∧
        GateWidth.WindowEq t w d e H i k (GateWidth.terminal t w d e i H M)) := by
  let y := i*H
  let R := (i-1)*H+1
  have ey : y = i*H := rfl
  have er : R+H = y+1 := by
    unfold R y
    rw [add_right_comm,← Nat.add_one_mul, Nat.sub_add_cancel hi]
  have far := GateWidth.Transfer.compare (f:=f) t M Y C (4*Y) M H i d (d-Y) hf mn hi hh
    (by omega) cap le_rfl (by omega) le_rfl (by omega) (by omega)
  have late := GateWidth.noLate_force f t n d (y+2*H) R (4*Y) (by omega) (by omega) hf
  have each (j : ℕ) (hj : j < k+1) :=
    GateWidth.Transfer.compare (f:=f) t M (3*H) C (8*H+j*(32*H)) (4*Y) H i (y+2*H) R hf
      mn hi hh (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := Nat.mul_le_mul_right (32*H) (show j ≤ k by omega); omega)
  have near := GateWidth.Forces.ranged (k+1) _ (fun j w =>
    ∀ (e r D p : ℕ), GateWidth.Ready f t w n d e r D →
      GateWidth.trigger t w d R p → r ≤ i*H → C+d ≤ e+(y+2*H) →
        p < e+1+(y+2*H) → e+1+(y+2*H) ≤ p+3*H →
        GateWidth.Transfer.Between t d (i*H) H i (8*H+j*(32*H)) (4*Y) e w) each
  refine ((far.joint late).joint near).mono le_rfl ?_
  rintro w ⟨⟨long,wait⟩,short⟩ base e r D ready large ry yr hw rt td
  have hl := ready.len
  have eq := ready.eqn
  obtain ⟨p,hp,dp,pl,pt,pe,no⟩ := base e r D (n+D) ready ready.hr hw (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have tr : GateWidth.trigger t w d (d-Y) p :=
    ⟨hp,dp,pl,by omega,no⟩
  have farEq := long e r D p ready tr ry (by omega) pe (by omega)
  let U (s : ℕ) := GateWidth.bucket t w d H (e+1+i*H+s)
  have sig (s : ℕ) : i ≤ U s ↔ GateWidth.signal t w d R H (e+1+y+s) :=
    GateWidth.local_bucket_iff t w d H _ i hh hi
  have bottom : i ≤ U M := (sig _).mpr ⟨n+D,hw,by omega,by omega,by omega,td⟩
  change min (i+9) (max (i-1) (U (4*Y))) = min (i+9) (max (i-1) (U M)) at farEq
  obtain ⟨Q,hQ,zQ,qz,tq,qd⟩ := (sig (4*Y)).mp (by omega)
  obtain ⟨p',hp',dp',pl',pt',pe',no'⟩ := wait e r D Q ready (by omega)
    hQ (by omega) tq (by omega) (by omega) (by omega)
  have tr' : GateWidth.trigger t w d R p' := ⟨hp',dp',pl',by omega,no'⟩
  have same (j : ℕ) (jk : j ≤ k) :
      min (i+9) (max (i-1) (U (8*H+j*(32*H)))) = min (i+9) (max (i-1) (U M)) := by
    exact (short j (by omega) e r D p' ready tr' ry (by omega) pe' (by omega)).trans farEq
  have zero := same 0 (Nat.zero_le k)
  rw [zero_mul,add_zero] at zero
  have upper : U (8*H) ≤ i+8 := by
    apply GateWidth.bucket_bound hh
    intro v hv lo up vd
    have a := (ready.letters v hv).2
    rw [Nat.add_mul]
    omega
  have top : U M ≤ i+8 := by omega
  refine ⟨bottom,top,?_⟩
  intro j jk
  rw [Nat.add_assoc (e+1+i*H) (8*H)]
  change U (8*H+j*(32*H)) = U M
  have := same j jk
  omega
