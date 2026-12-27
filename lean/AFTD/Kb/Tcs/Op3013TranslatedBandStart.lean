import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BandDescent
import AFTD.Kb.Tcs.Op3013TranslatedLatticeStart
import AFTD.Kb.Tcs.Op3013NarrowLevels
import AFTD.Kb.Tcs.Op3013ThinGroupRule
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013LocalLatticeComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison

/-!
# op_3013_translated_band_start

Topic: automata   Node: 162981ac2c3b

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Transfer to the narrow probes in op_3013_band_descent from op_3013_translated_lattice_start. See the campaign notes sharing.md and narrow.md.

Let M=n−d−1, X=2^m, 51+24p≤m, 128X≤Y, 8Y≤M and 2Y≤C. For Ready words with excess at least C+Y, positive r, X≤d−r<2X and terminal label between r and d, the common ordinary waits returning to d at threshold d−Y imply BeginAt at depth p after at most 2^(100+60p)·(2+⌊M/C⌋+⌊log₂ M⌋−⌊log₂ X⌋)·Y additional admissible factors.
-/

set_option maxHeartbeats 2600000
namespace GateWidth.Thin.Plant
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}

def pathCost (M C W : ℕ) := 2+M/C+(Nat.log 2 M-Nat.log 2 W)

def startPrice (M C Y h k : ℕ) :=
  pathCost M C Y*(Y*(10*2)) + (4*Y+1) +
    (k+2)*(pathCost M C (3*h)*(3*h*(10*2)))

def rounded (v H : ℕ) := ((v-1)/H+1)*H

def Demand (f : ℕ → α → ℕ) (t : α → ℕ) (n d M C Y H h k i : ℕ) (w : List α) : Prop :=
  1 ≤ i → i*h+2*h ≤ d → d+h ≤ i*h+Y →
  noLate f t n d d (d-Y) M w →
  ∀ (e r D : ℕ), Ready f t w n d e r D → C+Y ≤ e →
    r ≤ i*h → i*h < r+h → ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    Lattice t w d e (rounded (i*h) H) H h k 0

/-- The fine return determines the coarse return. -/
lemma roundExact (r h H i : ℕ) (rp : 1 ≤ r) (hp : 1 ≤ H)
    (dv : h ∣ H) (lo : r ≤ i*h) (hi : i*h < r+h) :
    rounded (i*h) H=rounded r H := by
  have lower := (half_ceil r H rp hp).1.1
  change r ≤ ((r-1)/H+1)*H at lower
  have le : i*h ≤ ((r-1)/H+1)*H := by
    by_contra! gt
    have div : h ∣ i*h-((r-1)/H+1)*H :=
      Nat.dvd_sub (dvd_mul_left _ _) (Nat.dvd_trans dv (dvd_mul_left _ _))
    have := Nat.le_of_dvd (show 0 < i*h-((r-1)/H+1)*H by omega) div
    omega
  have one := Nat.div_le_div_right (show r-1 ≤ i*h-1 by omega) (c:=H)
  have two : (i*h-1)/H < (r-1)/H+1 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  unfold rounded
  rw [show (i*h-1)/H=(r-1)/H by omega]

lemma point (M C Y H h k i : ℕ) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (hh : 1 ≤ h) (thin : 8*h ≤ H) (dv : h ∣ H) (hy : 4*H ≤ Y)
    (cap : 2*Y ≤ C) (room : 8*Y ≤ M) (sites : 9*H+k*(32*H) ≤ 3*Y) :
    Forces f n d (startPrice M C Y h k) (Demand f t n d M C Y H h k i) := by
  by_cases good : 1 ≤ i ∧ i*h+2*h ≤ d ∧ d+h ≤ i*h+Y
  swap
  · exact Forces.pure fun _ a b c => False.elim (good ⟨a,b,c⟩)
  obtain ⟨hi,dy,yd⟩ := good
  let y := i*h
  let u := rounded y H
  let R := (i-1)*h+1
  have ey : y = i*h := rfl
  have er : R+h = y+1 := by
    unfold R y
    rw [add_right_comm,← Nat.add_one_mul, Nat.sub_add_cancel hi]
  have pair : y ≤ u ∧ u < y+H :=
    (half_ceil y H (Nat.mul_pos hi hh) (by omega)).1
  have gap : u+h ≤ y+H := by
    have du : h ∣ u := Nat.dvd_trans dv (dvd_mul_left H _)
    have dy' : h ∣ y := dvd_mul_left _ _
    have := Nat.le_of_dvd (show 0 < y+H-u by omega) (Nat.dvd_sub (dvd_add dy' dv) du)
    omega
  let s (j : ℕ) := if j=0 then 8*h else 8*H+(j-1)*(32*H)+(u-y)
  have bounds (j : ℕ) (hj : j < k+2) : 8*h ≤ s j ∧ s j ≤ 3*Y := by
    have a := Nat.mul_le_mul_right (32*H) (show j-1 ≤ k by omega)
    unfold s
    split <;> omega
  have far := Transfer.compare (f:=f) t M Y C (4*Y) M h i d (d-Y) hf mn hi hh
    (by omega) cap le_rfl (by omega) le_rfl (by omega) (by omega)
  have late := noLate_force f t n d (y+2*h) R (4*Y) (by omega) (by omega) hf
  have each (j : ℕ) (hj : j < k+2) :=
    Transfer.compare (f:=f) t M (3*h) C (s j) (4*Y) h i (y+2*h) R hf
      mn hi hh (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := bounds j hj; omega) (by have := bounds j hj; omega)
  have near := Forces.ranged (k+2) _ (fun j w =>
    ∀ (e r D p : ℕ), Ready f t w n d e r D →
      trigger t w d R p → r ≤ i*h → C+d ≤ e+(y+2*h) →
        p < e+1+(y+2*h) → e+1+(y+2*h) ≤ p+3*h →
        Transfer.Between t d (i*h) h i (s j) (4*Y) e w) each
  refine ((far.joint late).joint near).mono le_rfl ?_
  rintro w ⟨⟨long,wait⟩,short⟩ _ _ _ base e r D ready large ry yr hw rt td
  have hl := ready.len
  have eq := ready.eqn
  obtain ⟨p,hp,dp,pl,pt,pe,no⟩ := base e r D (n+D) ready ready.hr hw (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have tr : trigger t w d (d-Y) p := ⟨hp,dp,pl,by omega,no⟩
  have farEq := long e r D p ready tr ry (by omega) pe (by omega)
  let U (v : ℕ) := bucket t w d h (e+1+i*h+v)
  have sig (v : ℕ) : i ≤ U v ↔ signal t w d R h (e+1+y+v) :=
    local_bucket_iff t w d h _ i hh hi
  have bottom : i ≤ U M := (sig _).mpr ⟨n+D,hw,by omega,by omega,by omega,td⟩
  change min (i+9) (max (i-1) (U (4*Y))) = min (i+9) (max (i-1) (U M)) at farEq
  obtain ⟨Q,hQ,zQ,qz,tq,qd⟩ := (sig (4*Y)).mp (by omega)
  obtain ⟨p',hp',dp',pl',pt',pe',no'⟩ := wait e r D Q ready (by omega)
    hQ (by omega) tq (by omega) (by omega) (by omega)
  have tr' : trigger t w d R p' := ⟨hp',dp',pl',by omega,no'⟩
  have same (j : ℕ) (jk : j < k+2) :
      min (i+9) (max (i-1) (U (s j))) = min (i+9) (max (i-1) (U M)) := by
    exact (short j jk e r D p' ready tr' ry (by omega) pe' (by omega)).trans farEq
  have zero := same 0 (by omega)
  rw [show s 0=8*h by simp [s]] at zero
  have upper : U (8*h) ≤ i+8 := by
    apply bucket_bound hh
    intro v hv lo up vd
    have a := (ready.letters v hv).2
    rw [Nat.add_mul]
    omega
  have top : U M ≤ i+8 := by omega
  intro j jk
  let z := e+1+u+0+8*H+j*(32*H)
  have position : e+1+i*h+s (j+1)=z := by
    simp only [s,if_neg (show j+1≠0 by omega),Nat.add_sub_cancel,z]
    omega
  have interval : i ≤ bucket t w d h z ∧ bucket t w d h z ≤ i+8 := by
    rw [← position]
    change i ≤ U (s (j+1)) ∧ U (s (j+1)) ≤ i+8
    have := same (j+1) (by omega)
    omega
  change Tile t w d u H z h
  constructor
  · have hit : signal t w d R h z := (local_bucket_iff t w d h z i hh hi).mp interval.1
    obtain ⟨v,hv,lo,up,tv,vd⟩ := hit
    exact ⟨v,hv,lo,up,by omega,vd⟩
  intro v hv lo up vd
  by_contra! bad
  have big : i+9 ≤ bucket t w d h z := by
    refine (local_bucket_iff t w d h z (i+9) hh (by omega)).mpr ⟨v,hv,lo,up,?_,vd⟩
    rw [show i+9-1=i+8 by omega,Nat.add_mul]
    omega
  omega

lemma pathCostBound (M X m p C Y h k : ℕ) (xp : X=2^m)
    (hp : 1 ≤ h) (hy : 3*h ≤ Y) (xy : X ≤ Y)
    (he : h=2^(m-48-24*p-10-3*p)) (ke : k=2^p) :
    blockCount X 1 h * startPrice M C Y h k ≤
      2^(100+60*p)*pathCost M C X*Y := by
  let L := pathCost M C X
  have lp : 1 ≤ L := (show 1 ≤ (2:ℕ) by decide).trans ((Nat.le_add_right 2 (M/C)).trans (Nat.le_add_right _ _))
  have yp : 1 ≤ Y := by omega
  have kp : 1 ≤ k := by rw [ke]; exact Nat.two_pow_pos _
  have pk : p < k := by rw [ke]; exact Nat.lt_two_pow_self
  have count : blockCount X 1 h ≤ 2^(60+27*p) := by
    have mass : 2*X ≤ 2^(59+27*p)*h := by
      rw [xp,he,← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have q : 2*X/h ≤ 2^(59+27*p) :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self (2*X) h).trans mass) hp
    have enough : 2^1 ≤ (2:ℕ)^(59+27*p) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold blockCount
    rw [one_mul,show 60+27*p=59+27*p+1 by omega,pow_succ]
    omega
  have high : pathCost M C Y ≤ L := by
    have le := Nat.log_mono_right (b:=2) xy
    unfold L pathCost
    omega
  have low : pathCost M C (3*h) ≤ 64*k*L := by
    have le := Nat.log_mono_right (b:=2) (show h ≤ 3*h by omega)
    have logh : Nat.log 2 h=m-48-24*p-10-3*p := by
      rw [he,Nat.log_pow (by decide)]
    have logx : Nat.log 2 X=m := by rw [xp,Nat.log_pow (by decide)]
    have a := Nat.mul_le_mul_left k lp
    have b := Nat.mul_le_mul_right L kp
    rw [Nat.mul_one] at a
    rw [Nat.one_mul] at b
    rw [Nat.mul_assoc]
    have hx : pathCost M C (3*h) ≤ L+58+27*p := by unfold L pathCost; omega
    omega
  have unit : 1 ≤ k^2 := Nat.pow_pos kp
  have unitY : Y ≤ L*Y := by simpa using Nat.mul_le_mul_right Y lp
  have unitK : L*Y ≤ k^2*(L*Y) := by simpa using Nat.mul_le_mul_right (L*Y) unit
  have single : startPrice M C Y h k ≤ 2^(12+2*p)*L*Y := by
    unfold startPrice
    calc
      _ ≤ L*(Y*(10*2)) + (4*Y+1) + (3*k)*(64*k*L*(Y*(10*2))) := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ high) le_rfl)
          (Nat.mul_le_mul (by omega) (Nat.mul_le_mul low (Nat.mul_le_mul_right _ hy)))
      _ = 20*(L*Y)+(4*Y+1)+3840*(k^2*(L*Y)) := by ring
      _ ≤ 4096*(k^2*(L*Y)) := by omega
      _ = _ := by
        rw [show 12+2*p=12+p*2 by omega,pow_add,pow_mul,← ke]
        ring
  calc
    _ ≤ 2^(60+27*p) * (2^(12+2*p)*L*Y) := Nat.mul_le_mul count single
    _ = 2^((60+27*p)+(12+2*p))*L*Y := by rw [pow_add 2 (60+27*p) (12+2*p)]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L
      (Nat.pow_le_pow_right (by decide) (by omega)))

end GateWidth.Thin.Plant

open GateWidth GateWidth.Thin GateWidth.Thin.Plant in
theorem op_3013_translated_band_start {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d M X m p C Y : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (mn : d+1+M=n) (xp : X=2^m) (lg : 51+24*p ≤ m)
    (cap : 2*Y ≤ C) (room : 8*Y ≤ M) (very : 128*X ≤ Y) :
    Forces f n d (2^(100+60*p) * (2+M/C+(Nat.log 2 M-Nat.log 2 X)) * Y) (fun w =>
      noLate f t n d d (d-Y) M w →
      ∀ e r D, Ready f t w n d e r D → C+Y ≤ e → 1 ≤ r → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → X ≤ d-r → d-r < 2*X →
      Band.BeginAt t w d e r m p) := by
  let b := m-48-24*p
  let H := 2^b
  let h := hair m b
  let k := 2^dep m b
  have de : dep m b=p := by unfold dep b; omega
  have he : h=2^(m-48-24*p-10-3*p) := by unfold h hair; rw [de]
  have ke : k=2^p := by unfold k; rw [de]
  have hp : 1 ≤ h := Nat.two_pow_pos _
  have Hp : 1 ≤ H := Nat.two_pow_pos _
  have thin : 8*h ≤ H := by
    rw [he,show (8:ℕ)=2^3 by decide,← pow_add]
    unfold H b
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dv : h ∣ H := by
    rw [he]
    unfold H b
    exact pow_dvd_pow _ (by omega)
  have size : 16*H ≤ X := by
    unfold H b
    rw [show (16:ℕ)=2^4 by decide,← pow_add,xp]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have chain : k*(32*H) ≤ X := by
    unfold H b
    rw [ke,show (32:ℕ)=2^5 by decide,← pow_add,← pow_add,xp]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have all (j : ℕ) (_ : j < blockCount X 1 h) :=
    Plant.point (t:=t) M C Y H h k (groupOf d 1 h j) hf mn hp thin dv
      (by omega) cap room (by omega)
  refine (Forces.ranged _ _ _ all).mono
    (Plant.pathCostBound M X m p C Y h k xp hp (by omega) (by omega) he ke) ?_
  intro w data base e r D ready large rp hw rt td xl xu
  let i := (r-1)/h+1
  have ip : 1 ≤ i := Nat.succ_pos _
  obtain ⟨ry,yr⟩ := (half_ceil r h rp hp).1
  change r ≤ i*h at ry
  change i*h < r+h at yr
  have rd := ready.hr
  obtain ⟨j,hj,le,lt⟩ := get_group d X h 1 i hp le_rfl (by omega) (by omega)
  have a := data j hj
  rw [show groupOf d 1 h j=i by omega] at a
  have lat := a ip (by omega) (by omega) base e r D ready large ry yr hw rt td
  rw [roundExact r h H i rp Hp dv ry yr] at lat
  simp only [Band.BeginAt,if_neg (show r≠0 by omega)]
  exact Or.inr lat
