import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ThinGroupRule
import AFTD.Kb.Tcs.Op3013ThinLateGate
import AFTD.Kb.Tcs.Op3013PrivateScanGate
import AFTD.Kb.Tcs.Op3013NarrowLevels
import AFTD.Kb.Tcs.Op3013NarrowLatticeGate
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_narrow_pools

Topic: automata   Node: 0e478adc3ac9

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Section 5. Middle part of the short-suffix cover, developed in the campaign note narrow.md. Experiment 83427 checks the arithmetic on sparse words.

The combined far and near comparison rule holds at every valid level for an advancing counter. Its factor cost is at most 10 to the power 15 times the sum of floor(M/k) times the square of j+12 and floor(M/H).
-/

namespace GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α}
variable {n d e r D : ℕ}
set_option maxHeartbeats 2000000

/-- An early trigger from the preceding width. -/
def Tight (t : α → ℕ) (w : List α) (d e W A H : ℕ) : Prop :=
  ∃ i, ∃ hi : i < w.length, d < i ∧ W < t w[i] ∧ t w[i] ≤ d ∧
    i ≤ e+1+W+A ∧ i ≤ e+1+t w[i]+20*H

def calibrate (t : α → ℕ) (d W A H B i : ℕ) (a : α) :=
  if t a ≤ d then min B ((t a+A-(i+W))/H) else 0

lemma calibrate_bound (t : α → ℕ) (d W A H B i : ℕ) (a : α) :
    calibrate t d W A H B i a ≤ B := by
  unfold calibrate
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

lemma find_correct (ready : Ready f t w n d e r D)
    (W A H B : ℕ) (hh : 1 ≤ H) (ba : 2*A ≤ B*H)
    (cap : W+A ≤ d) (early : Tight t w d e W A H) :
    ∃ p z, trigger t w d (W+1) p ∧ p=e+1+W+z ∧ z ≤ A ∧
      ∃ v < 22*H, readAt (calibrate t d W A H B) w p 0 (A+1)*H+v=z+A := by
  obtain ⟨i,hi,di,wi,td,ia,near⟩ := early
  obtain ⟨p,hp,dp,pi,wp,tp,no⟩ := first_low w t n d e (W+1) i ready.letters hi di ⟨wi,by omega⟩
  let z := p-(e+1+W)
  have pz : p=e+1+W+z := by unfold z; omega
  let c := calibrate t d W A H B
  let u := readAt c w p 0 (A+1)
  refine ⟨p,z,⟨hp,dp,wp,?_,?_⟩,pz,by omega,?_⟩
  · -- Low hits above d need not release the clipped test.
    exact le_trans (show t w[p] ≤ W+A by omega) cap
  · intro j hj dj jp a
    exact no j hj dj jp ⟨a.1,by omega⟩
  have high : u ≤ (z+A)/H := by
    unfold u readAt
    apply Finset.sup_le
    intro j _
    split
    next hj =>
      dsimp only [c,calibrate]
      split
      next hit =>
        have := (ready.letters _ hj).2
        exact (min_le_right _ _).trans (Nat.div_le_div_right (by omega))
      exact Nat.zero_le _
    exact Nat.zero_le _
  have low : (t w[i]+A-(i-p+W))/H ≤ u := by
    have mi : i-p ∈ Finset.Ico 0 (A+1) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    unfold u readAt
    refine le_trans ?_ (Finset.le_sup mi)
    have le : (t w[i]+A-(i-p+W))/H ≤ B := by
      have := (ready.letters _ hi).2
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hh,Nat.succ_mul]
      omega
    simp only [dif_pos (show p+(i-p) < w.length by omega), Nat.add_sub_of_le pi,
      dif_pos hi,c,calibrate,if_pos td,min_eq_right le,le_refl]
  have uh := (Nat.le_div_iff_mul_le hh).mp high
  have ul := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_of_le low)
  rw [Nat.succ_mul] at ul
  exact ⟨z+A-u*H,by omega,by change u*H+_=_; omega⟩

def probeCode (t : α → ℕ) (d W Q h b j : ℕ) (a : α) :=
  if j ≤ b+Q then hitCode t d W h (j-b) a else 0

lemma probe_bound (t : α → ℕ) (d W Q h b G : ℕ) (hh : 1 ≤ h) (qp : 1 ≤ Q) (qg : Q ≤ G*h)
    (j : ℕ) (a : α) : probeCode t d W Q h b j a ≤ G := by
  unfold probeCode hitCode
  split
  · split
    · have : 1 ≤ Q := qp
      apply (Nat.div_lt_iff_lt_mul hh).mpr
      omega
    omega
  omega

lemma probe_eq (W Q h b s v : ℕ) (eq : v+b=e+1+W+s) :
    readAt (probeCode t d W Q h b) w v (b+1) (b+Q+1) = hits t w d e W Q h s := by
  unfold hits readAt
  apply le_antisymm
  · apply Finset.sup_le
    intro j mj
    obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp mj
    have m : j-b ∈ Finset.Ico 1 (Q+1) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (Finset.le_sup m)
    simp only [probeCode,if_pos (show j ≤ b+Q by omega),show e+1+W+s+(j-b)=v+j by omega,le_refl]
  · apply Finset.sup_le
    intro j mj
    obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp mj
    have m : b+j ∈ Finset.Ico (b+1) (b+Q+1) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (Finset.le_sup m)
    simp only [probeCode,if_pos (show b+j ≤ b+Q by omega),Nat.add_sub_cancel_left,
      show v+(b+j)=e+1+W+s+j by omega,le_refl]

def Same (f : ℕ → α → ℕ) (t : α → ℕ) (n d W A H Q h s u : ℕ) (w : List α) :=
  ∀ (e r D : ℕ), Ready f t w n d e r D → r ≤ W+A → Tight t w d e W A H →
    hits t w d e W Q h s = hits t w d e W Q h u

lemma edge (rule : FarRule f t n d) (M W A H B Q h s Δ G j : ℕ)
    (m : d+1+M=n) (hh : 1 ≤ H) (aa : 1 ≤ A) (ba : 2*A ≤ B*H)
    (hp : 1 ≤ h) (qp : 1 ≤ Q) (qg : Q ≤ G*h) (g : G=2^j)
    (early : A+A+Δ ≤ s) (short : Q ≤ Δ) (late : s+Q+Δ ≤ M+A)
    (cap : W+A+Δ ≤ d) (budget : A*(B+1)+Q*G+1 ≤ Δ) :
    Forces f n d (22*H*((j+12)*2)) (Same f t n d W A H Q h s (s+Δ)) := by
  classical
  let b := s-A
  let c := calibrate t d W A H B
  let g' := probeCode t d W Q h b
  let cal (v a : ℕ) := 2*A-(a*H+v)
  let P (v : ℕ) (i : ℕ × Bool) (w : List α) :=
    ∀ (e r D p z : ℕ), Ready f t w n d e r D → r ≤ W+A →
      trigger t w d (W+1) p → p=e+1+W+z → z ≤ A →
      readAt c w p 0 (A+1)*H+v=z+A →
      testOne i (hits t w d e W Q h s) → testOne i (hits t w d e W Q h (s+Δ))
  have one (v : ℕ) (_ : v < 22*H) (i) (_ : i ∈ testSet j) : Forces f n d 1 (P v i) := by
    obtain ⟨K,ok,hit⟩ := rule M (W+1) (W+A) A (b+1) (b+Q) Δ B G c g' (cal v) (testOne i)
      (calibrate_bound _ _ _ _ _ _) (probe_bound _ _ _ _ _ _ _ hp qp qg) m aa
      (by unfold b; omega) (by omega) (by omega) (by unfold b; omega) cap
      (by have := Nat.mul_le_mul_right G (show b+Q-(b+1) ≤ Q by omega); omega)
    refine ⟨{K},by simp,by simpa using ok,?_⟩
    intro w hw e r D p z ready rz tr pz za eq a
    by_contra neg
    refine hit w e r D p (A-z) ready rz tr (by omega) (by omega)
      (by unfold cal; rw [eq]; omega) ?_ ?_ (hw K (Finset.mem_singleton_self _))
    · rw [probe_eq W Q h b s (e+1+(W+A)) (e:=e) (by unfold b; omega)]
      exact a
    · rw [probe_eq W Q h b (s+Δ) (e+1+(W+A)+Δ) (e:=e) (by unfold b; omega)]
      exact neg
  refine (Forces.ranged _ _ _ (fun v hv => Forces.allOf _ _ _ (one v hv))).mono ?_ ?_
  · simp only [testSet,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool,
      Nat.mul_one,le_refl]
  intro w a e r D ready rz anchor
  obtain ⟨p,z,tr,pz,za,v,vh,eq⟩ := find_correct ready W A H B hh ba (by omega) anchor
  have bd (s' : ℕ) : hits t w d e W Q h s' ≤ G+32 := by
    unfold hits readAt
    apply Finset.sup_le
    intro i hi
    obtain ⟨_,le⟩ := Finset.mem_Ico.mp hi
    split
    · unfold hitCode
      split
      · apply (Nat.div_lt_iff_lt_mul hp).mpr
        have := Nat.mul_le_mul_right h (show G ≤ G+32 by omega)
        omega
      omega
    omega
  by_contra ne
  obtain ⟨i,hi,h1,h2⟩ := test_pick j G _ _ g (bd s) (bd (s+Δ)) ne
  exact h2 (a v vh i hi e r D p z ready rz tr pz za eq h1)

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 1400000

structure Specs (n d M B W H A Q G J L h : ℕ) : Prop where
  m : d+1+M=n
  hh : 1 ≤ H
  hp : 1 ≤ h
  fit : Q+2*H ≤ A
  bp : 2*A ≤ B
  ba : 2*A ≤ L*H
  qp : 1 ≤ Q
  qg : Q ≤ G*h
  g : G=2^J
  cap : W+A+4*B ≤ d
  budget : A*(L+1)+Q*G+1 ≤ B
  lo : 32*B ≤ M
  hi : M ≤ 1024*B

def Has (f : ℕ → α → ℕ) (t : α → ℕ) (n d _M W H A Q h s T : ℕ) (w : List α) :=
  ∀ (e r D y : ℕ), Ready f t w n d e r D → ∀ hw : n+D < w.length,
    r ≤ t w[n+D] → t w[n+D] ≤ d → Tight t w d e W A H →
    W < r → r ≤ y → y < r+T → y+h ≤ W+Q → h ∣ y-W →
    Tile t w d y T (e+1+y+s) h

lemma far_chain_to_terminal (rule : FarRule f t n d) (M B W H A Q G J L h : ℕ)
    (spec : Specs n d M B W H A Q G J L h)
    (j s : ℕ) (hs : 6*B ≤ s) (stop : s ≤ M+2*H) (close : M ≤ s+j*B) :
    Forces f n d ((j+2)*(22*H*((J+12)*2))) (Same f t n d W A H Q h s M) := by
  let cost := 22*H*((J+12)*2)
  have fit := spec.fit
  have bp := spec.bp
  have qp := spec.qp
  have lo := spec.lo
  have cap := spec.cap
  have budget := spec.budget
  have step (u v : ℕ) (first : 6*B ≤ u) (gap : u+B ≤ v) (last : v ≤ u+4*B)
      (endp : v ≤ M+2*H) :
      Forces f n d cost (Same f t n d W A H Q h u v) := by
    have e := edge rule M W A H L Q h u (v-u) G J spec.m spec.hh (by omega) spec.ba
      spec.hp spec.qp spec.qg spec.g (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : u ≤ v)] at e
  have near (u k : ℕ) (low : M ≤ u+B) (up : u ≤ M+2*H) :
      Forces f n d ((k+2)*cost) (Same f t n d W A H Q h u M) := by
    let p := M-2*B
    have piv : 6*B ≤ p ∧ p+B ≤ u ∧ u ≤ p+4*B ∧ p+B ≤ M ∧ M ≤ p+4*B := by
      unfold p
      omega
    have a := step p u piv.1 (by omega) (by omega) up
    have b := step p M piv.1 (by omega) (by omega) (by omega)
    refine (a.joint b).mono ?_ ?_
    · rw [Nat.add_mul, Nat.two_mul]
      omega
    intro w hw e r D ready bound tight
    exact (hw.1 e r D ready bound tight).symm.trans (hw.2 e r D ready bound tight)
  change Forces f n d ((j+2)*cost) _
  induction j generalizing s with
  | zero =>
    rw [Nat.zero_mul] at close
    exact near s 0 (by omega) stop
  | succ j ih =>
    by_cases endp : M ≤ s+B
    · exact near s (j+1) endp stop
    rw [Nat.succ_mul] at close
    have a := step s (s+B) hs le_rfl (by omega) (by omega)
    have b := ih (s+B) (by omega) (by omega) (by omega)
    refine (a.joint b).mono ?_ ?_
    · change cost + (j+2)*cost ≤ ((j+2)+1)*cost
      exact le_of_eq ((Nat.add_comm _ _).trans (Nat.succ_mul (j+2) cost).symm)
    intro w hw e r D ready bound tight
    exact (hw.1 e r D ready bound tight).trans (hw.2 e r D ready bound tight)

lemma far_tile (rule : FarRule f t n d) (M B W H A Q G J L h T : ℕ)
    (spec : Specs n d M B W H A Q G J L h)
    (s : ℕ) (hs : 7*B ≤ s) (up : s ≤ M) (hT : h ∣ T) (le : h ≤ T) (tt : T ≤ 2*H) :
    Forces f n d ((T/h+1)*(1026*(22*H*((J+12)*2)))) (Has f t n d M W H A Q h s T) := by
  have fit := spec.fit
  have bp := spec.bp
  have hi := spec.hi
  have all (j : ℕ) (hj : j < T/h+1) :
      Forces f n d (1026*(22*H*((J+12)*2))) (Same f t n d W A H Q h (s-h+j*h) M) := by
    have jh := (Nat.le_div_iff_mul_le spec.hp).mp (show j ≤ T/h by omega)
    exact far_chain_to_terminal rule M B W H A Q G J L h spec 1024 (s-h+j*h)
      (by omega) (by omega) (by omega)
  refine (Forces.ranged _ _ _ all).mono le_rfl ?_
  intro w hw e r D y ready hn rt td tight wr ry yr yq div
  apply tile_of_hits W Q h s T y spec.hp (by omega) le wr ry yr yq div hT
  intro j jh
  have jlim := (Nat.le_div_iff_mul_le spec.hp).mpr jh
  exact (hw j (by omega) e r D ready (by omega) tight).trans
    (final_hits ready M W Q h spec.m wr (by omega) hn rt td)

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type}

def base (u H : ℕ) := ((u-2)/2)*(2*H)
def arm (k H : ℕ) := (k+68)*H
def extent (k H : ℕ) := (k+12)*H

def FarData (f : ℕ → α → ℕ) (t : α → ℕ) (n d M B W H k h v : ℕ) (w : List α) :=
  let A := arm (k^8) H
  let Q := extent (k^8) H
  Has f t n d M W H A Q h M H w ∧
  (∀ j ≤ k, Has f t n d M W H A Q h (8*B+8*H+j*(32*H)) H w) ∧
  (∀ j ≤ k, Has f t n d M W H A Q v (8*B+16*H+j*(64*H)) (2*H) w)

def LateData (f : ℕ → α → ℕ) (t : α → ℕ) (n d M R H k h u : ℕ) (w : List α) :=
  ∀ (e r D i p : ℕ), Ready f t w n d e r D → r ≤ i*H → i*H+18*H ≤ d →
    u ≤ i → i < u+k → 1 ≤ i → trigger t w d R p → p ≤ e+1+i*H+17*H →
    Tile t w d (i*H) H (e+1+i*H+M) h → p < e+1+i*H

def NearData (f : ℕ → α → ℕ) (t : α → ℕ) (n d M B H k h v u : ℕ) (w : List α) :=
  let R := base u H + 1
  LateData f t n d M R H k h u w ∧
  LocalData f t n d R H h v k u (8*B) w

def Fare (M H k j : ℕ) := (M/k)*(j+12)^2 + M/H

def FarPool (f : ℕ → α → ℕ) (t : α → ℕ) (n d M B H k h v : ℕ) (w : List α) :=
  ∀ i, i*H+16*B ≤ d → d ≤ i*H+2*M →
    ∃ u, u ≤ i ∧ i < u+k^8 ∧ FarData f t n d M B (base u H) H k h v w

def NearPool (f : ℕ → α → ℕ) (t : α → ℕ) (n d M B H k h v : ℕ) (w : List α) :=
  ∀ i, i*H+16*B ≤ d → d ≤ i*H+2*M →
    ∃ u, u ≤ i ∧ i < u+k ∧ NearData f t n d M B H k h v u w

def PoolRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) :=
  ∀ (M B H k j h v : ℕ), d+1+M=n → Level M B H k j h v →
    Forces f n d (1000000000000000*Fare M H k j)
      (fun w => FarPool f t n d M B H k h v w ∧ NearPool f t n d M B H k h v w)

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}

set_option maxHeartbeats 1600000

/-- The same two register sizes work for the narrow probes at the current
and the parent width. -/
private lemma far_specs (M B H k j h v W g : ℕ) (m : d+1+M=n)
    (lev : Level M B H k j h v) (cap : W+arm (k^8) H+4*B ≤ d)
    (gp : 1 ≤ g) (gq : H ≤ 1024*k^3*g) :
    Specs n d M B W H (arm (k^8) H) (extent (k^8) H)
      (2^(11*j+14)) (11*j+14) (2*(k^8+68)) g := by
  have kp := lev.kp
  have hh := lev.hh
  have p8 : 1 ≤ k^8 := Nat.pow_pos kp
  have code : (2:ℕ)^(11*j+14) = 16384*k^11 := by
    rw [lev.kj,show (16384:ℕ)=2^14 by decide,← pow_mul,← pow_add,
      show 11*j+14=14+j*11 by omega]
  have size : extent (k^8) H ≤ 2^(11*j+14)*g := by
    unfold extent
    calc
      _ ≤ (13*k^8)*(1024*k^3*g) := Nat.mul_le_mul (by omega) gq
      _ = 13312*(k^11*g) := by ring
      _ ≤ _ := by rw [code,Nat.mul_assoc 16384]; omega
  have span := lev.span
  have lo := lev.lo
  rw [Nat.mul_assoc] at span
  refine ⟨m,hh,gp,?_,?_,?_,?_,size,rfl,cap,lev.edge,by omega,lev.hi⟩
  · unfold extent arm
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · unfold arm
    omega
  · unfold arm
    rw [Nat.mul_assoc]
  · unfold extent
    exact Nat.mul_pos (by omega) hh

private def far_unit_price (k H j : ℕ) := 1000000000*k^3*H*(j+12)
private def far_block_price (k H j : ℕ) := 100000000000*k^4*H*(j+12)

private lemma far_unit_cost (T g k H j : ℕ) (kp : 1 ≤ k) (gp : 1 ≤ g)
    (q : T ≤ 1024*k^3*g) :
    (T/g+1)*(1026*(22*H*((11*j+14+12)*2))) ≤ far_unit_price k H j := by
  have k3 : 1 ≤ k^3 := Nat.pow_pos kp
  have count : T/g ≤ 1024*k^3 :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self T g).trans q) gp
  unfold far_unit_price
  calc
    _ ≤ (1025*k^3)*(1026*(22*H*((11*(j+12))*2))) := by gcongr <;> omega
    _ = (1025*1026*22*11*2)*k^3*H*(j+12) := by ring
    _ ≤ _ := by gcongr <;> norm_num

private lemma far_lattice_cost (k H j : ℕ) (kp : 1 ≤ k) :
    far_unit_price k H j + ((k+1)*far_unit_price k H j+(k+1)*far_unit_price k H j) ≤
      far_block_price k H j := by
  calc
    _ = (1+2*(k+1))*far_unit_price k H j := by ring
    _ ≤ (5*k)*far_unit_price k H j := Nat.mul_le_mul_right _ (by omega)
    _ = 5000000000*k^4*H*(j+12) := by unfold far_unit_price; ring
    _ ≤ _ := by unfold far_block_price; gcongr <;> norm_num

private lemma far_lattice (rule : FarRule f t n d) (M B H k j h v W : ℕ)
    (m : d+1+M=n) (lev : Level M B H k j h v)
    (cap : W+arm (k^8) H+4*B ≤ d) :
    Forces f n d (far_block_price k H j) (FarData f t n d M B W H k h v) := by
  let A := arm (k^8) H
  let Q := extent (k^8) H
  let cost := far_unit_price k H j
  have lo := lev.lo
  have kp := lev.kp
  have vq := lev.vq
  have k8 : k ≤ k^8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 8)
  have reach (i : ℕ) (hi : i < k+1) : 16*H+i*(64*H) ≤ B := by
    calc
      _ = (16+i*64)*H := by ring
      _ ≤ 256*(k^8+68)*H := Nat.mul_le_mul_right _ (by omega)
      _ ≤ B := lev.span
  have one (g T s : ℕ) (gp : 1 ≤ g) (gt : g ∣ T) (gl : g ≤ T)
      (lh : H ≤ T) (uh : T ≤ 2*H) (tq : T ≤ 1024*k^3*g)
      (hs : 7*B ≤ s) (sm : s ≤ M) :
      Forces f n d cost (Has f t n d M W H A Q g s T) := by
    have spec := far_specs M B H k j h v W g m lev cap gp (lh.trans tq)
    exact (far_tile rule M B W H A Q (2^(11*j+14)) (11*j+14) (2*(k^8+68)) g T
      spec s hs sm gt gl uh).mono (far_unit_cost T g k H j kp gp tq) (fun _ h' => h')
  have final := one h H M lev.hp lev.hd lev.hl le_rfl (by omega) lev.hq (by omega) le_rfl
  have child (i : ℕ) (hi : i < k+1) :
      Forces f n d cost (Has f t n d M W H A Q h (8*B+8*H+i*(32*H)) H) := by
    have le := reach i hi
    rw [show i*(64*H)=2*(i*(32*H)) by ring] at le
    exact one h H _ lev.hp lev.hd lev.hl le_rfl (by omega) lev.hq (by omega) (by omega)
  have parent (i : ℕ) (hi : i < k+1) :
      Forces f n d cost (Has f t n d M W H A Q v (8*B+16*H+i*(64*H)) (2*H)) := by
    have le := reach i hi
    exact one v (2*H) _ lev.vp lev.vd lev.vl (by omega) le_rfl vq (by omega) (by omega)
  refine (final.joint ((Forces.ranged (k+1) cost _ child).joint
    (Forces.ranged (k+1) cost _ parent))).mono (far_lattice_cost k H j kp) ?_
  intro w data
  exact ⟨data.1,fun i hi => data.2.1 i (by omega),fun i hi => data.2.2 i (by omega)⟩

private lemma far_all_cost (M B H k j h v : ℕ) (lev : Level M B H k j h v) :
    blockCount M (k^8) H * far_block_price k H j ≤ 100000000000000*Fare M H k j := by
  let N := blockCount M (k^8) H
  have kp := lev.kp
  have hh := lev.hh
  have lo := lev.lo
  have span := lev.span
  rw [Nat.mul_assoc,Nat.add_mul] at span
  have kh : k^8*H ≤ M := by omega
  have bound : N*(k^8*H) ≤ 4*M := by
    unfold N blockCount
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (2*M) (k^8*H)
    omega
  have raw : N*(k^4*H)*k ≤ 4*M := by
    calc
      _ = N*(k^5*H) := by ring
      _ ≤ N*(k^8*H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right kp (by decide)))
      _ ≤ 4*M := bound
  have fit : k ≤ M := by
    have k8 : k ≤ k^8 := by
      simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 8)
    have : k^8 ≤ k^8*H := by simpa using Nat.mul_le_mul_left (k^8) hh
    omega
  have q : 1 ≤ M/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have floor : M < k*(M/k+1) := Nat.lt_mul_div_succ _ kp
  have tight : N*(k^4*H)*k ≤ (4*(M/k)+4)*k := by
    rw [Nat.add_mul,Nat.mul_assoc 4]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k] at floor
    omega
  have weak := Nat.le_of_mul_le_mul_right tight kp
  have num : N*(k^4*H) ≤ 8*(M/k) := by omega
  have sq : j+12 ≤ (j+12)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < j+12 by omega) (by decide : 1 ≤ 2)
  change N * _ ≤ _
  calc
    _ = 100000000000*(N*(k^4*H))*(j+12) := by unfold far_block_price; ring
    _ ≤ 100000000000*(8*(M/k))*(j+12)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ num) sq
    _ = 800000000000*(M/k*(j+12)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide : (800000000000 : ℕ) ≤ 100000000000000)
      (Nat.le_add_right (M/k*(j+12)^2) (M/H))

lemma far_pool_bound (rule : FarRule f t n d) (M B H k j h v : ℕ)
    (m : d+1+M=n) (lev : Level M B H k j h v) :
    Forces f n d (100000000000000*Fare M H k j) (FarPool f t n d M B H k h v) := by
  let P (z : ℕ) (w : List α) :=
    let W := base (groupOf d (k^8) H z) H
    W+arm (k^8) H+4*B ≤ d → FarData f t n d M B W H k h v w
  have each (z : ℕ) (_ : z < blockCount M (k^8) H) :
      Forces f n d (far_block_price k H j) (P z) := by
    let W := base (groupOf d (k^8) H z) H
    by_cases cap : W+arm (k^8) H+4*B ≤ d
    · exact (far_lattice rule M B H k j h v W m lev cap).mono le_rfl (fun _ u _ => u)
    exact Forces.pure (fun _ a => False.elim (cap a))
  refine (Forces.ranged _ _ P each).mono (far_all_cost _ _ _ _ _ _ _ lev) ?_
  intro w a i hi di
  obtain ⟨z,hz,ui,ik⟩ := get_group d M H (k^8) i lev.hh (Nat.pow_pos lev.kp) (by omega) di
  refine ⟨groupOf d (k^8) H z,ui,ik,a z hz ?_⟩
  let u := groupOf d (k^8) H z
  have le : base u H ≤ i*H := by
    unfold base
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right H (by unfold u; omega)
  have span := lev.span
  rw [Nat.mul_assoc] at span
  change base u H+arm (k^8) H+4*B ≤ d
  unfold arm
  omega

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}
set_option maxHeartbeats 1800000

/-- The two parity choices share a decoded return for all members of the group.
Only the very short late shifts need an individual return. -/
lemma near_late_data (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (late : LateRule f t n d) (M R H k h u : ℕ) (m : d+1+M=n)
    (hh : 1 ≤ H) (hp : 1 ≤ h) (hl : h ≤ H) (fit : 19*H ≤ M) :
    Forces f n d (36*H+k*(1+(h-1)*(k+8))) (LateData f t n d M R H k h u) := by
  classical
  let J := (h-1)*(k+8)
  let P (ε ρ : ℕ) (w : List α) := J+1 ≤ ρ →
    ∀ e r D i p, Ready f t w n d e r D → r ≤ i*H → i*H+18*H ≤ d →
      u ≤ i → i < u+k → 1 ≤ i → i%2=ε → trigger t w d R p →
      p=e+1+i*H+ρ → Tile t w d (i*H) H (e+1+i*H+M) h → False
  have each (ε ρ : ℕ) (hs : ρ < 18*H) : Forces f n d 1 (P ε ρ) := by
    by_cases hj : J+1 ≤ ρ
    swap
    · exact Forces.pure fun _ bad => False.elim (hj bad)
    obtain ⟨K,adm,hit⟩ := late M R ρ h (k+8) (label t d H u k ε) (decode H u ε)
      (label_le t d H u k ε) m hp (by omega) hj
    refine ⟨{K},by simp,by simpa using adm,?_⟩
    intro w ok _ e r D i p ready ry dy ui ik ip eq tr pe tile
    obtain ⟨good,_,dec⟩ := code_ok t w d H u k i (e+1+i*H+M) h hh ui ik ip
    refine hit w e r D p (i*H) ready ry (by omega) tr pe ?_ (ok K (Finset.mem_singleton_self _))
    rw [← eq,good.mpr tile,dec]
  have both (ε : ℕ) (_ : ε < 2) :=
    Forces.ranged (18*H) 1 (P ε) (each ε)
  let Q (j : ℕ) (w : List α) := (u+j)*H ≤ d →
    noLate f t n d ((u+j)*H) R J w
  have simple (j : ℕ) (_ : j < k) : Forces f n d (J+1) (Q j) := by
    by_cases good : (u+j)*H ≤ d
    · exact (noLate_force f t n d ((u+j)*H) R J hd good hf).mono le_rfl fun _ h _ => h
    exact Forces.pure fun _ bad => False.elim (good bad)
  refine ((Forces.ranged 2 _ _ both).joint (Forces.ranged k _ Q simple)).mono ?_ ?_
  · unfold J
    exact le_of_eq (by ring)
  intro w req e r D i p ready ry dy ui ik ip tr top tile
  by_contra! after
  let ρ := p-(e+1+i*H)
  have pe : p=e+1+i*H+ρ := by unfold ρ; omega
  by_cases big : J+1 ≤ ρ
  · exact req.1 (i%2) (by omega) ρ (by omega) big e r D i p ready ry dy ui ik ip
      rfl tr pe tile
  have no := req.2 (i-u) (by omega)
  unfold Q at no
  rw [Nat.add_sub_of_le ui] at no
  obtain ⟨pw,dp,rp,tp,first⟩ := tr
  have eqn := ready.eqn
  obtain ⟨q,qw,dq,rq,tq,early,_⟩ :=
    no (by omega) e r D p ready ry pw dp rp (by omega) (by omega) (by omega)
  exact first q qw dq (by omega) ⟨rq,by omega⟩

lemma near_div_bound (a m z : ℕ) (zp : 1 ≤ z) (zm : z ≤ m)
    (bound : a*z ≤ 4*m) : a ≤ 8*(m/z) := by
  have one : 1 ≤ m/z := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have floor := Nat.lt_mul_div_succ m zp
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm z] at floor
  have tight : a*z ≤ (4*(m/z)+4)*z := by
    rw [Nat.add_mul,Nat.mul_assoc 4]
    omega
  have := Nat.le_of_mul_le_mul_right tight zp
  omega

lemma near_pool_price (M H k j h : ℕ) (hh : 1 ≤ H) (kp : 1 ≤ k) (km : k*H ≤ M)
    (mem : 1024*k^3*(h-1) ≤ H) :
    blockCount M k H * (36*H+k*(1+(h-1)*(k+8))+1000000*H*(j+12)^2) ≤
      100000000000000*Fare M H k j := by
  let N := blockCount M k H
  have raw : N*(k*H) ≤ 4*M := by
    unfold N blockCount
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (2*M) (k*H)
    omega
  have kfit : k ≤ M := le_trans (by simpa using Nat.mul_le_mul_left k hh) km
  have hfit : H ≤ M := le_trans (by simpa using Nat.mul_le_mul_right H kp) km
  have nh : N*H ≤ 8*(M/k) := near_div_bound _ _ _ kp kfit (by
    rw [Nat.mul_assoc,Nat.mul_comm H k]; exact raw)
  have nk : N*k ≤ 8*(M/H) := near_div_bound _ _ _ hh hfit (by
    rw [Nat.mul_assoc]; exact raw)
  have kh : k*((h-1)*(k+8)) ≤ H := by
    have k1 : k ≤ k^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 3)
    have k2 : k^2 ≤ k^3 := Nat.pow_le_pow_right kp (by decide)
    have kk : k*(k+8) ≤ 1024*k^3 := by
      rw [Nat.mul_add,← pow_two]
      omega
    rw [Nat.mul_comm (h-1),← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ kk).trans mem
  have cheap := Nat.mul_le_mul_left N kh
  have total : N*H*(j+12)^2 ≤ 8*(M/k*(j+12)^2) := by
    rw [← Nat.mul_assoc 8]
    exact Nat.mul_le_mul_right _ nh
  have weight : N*H ≤ N*H*(j+12)^2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N*H)
      (show 1 ≤ (j+12)^2 from Nat.pow_pos (by omega))
  calc
    _ = 36*(N*H)+(N*k+N*(k*((h-1)*(k+8))))+1000000*(N*H*(j+12)^2) := by
      unfold N
      ring
    _ ≤ _ := by unfold Fare; omega

lemma near_pool_bound (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (late : LateRule f t n d) (group : GroupRule f t n d)
    (M B H k j h v : ℕ) (m : d+1+M=n) (lev : Level M B H k j h v) :
    Forces f n d (100000000000000*Fare M H k j) (NearPool f t n d M B H k h v) := by
  have kp := lev.kp
  have big : k*H ≤ k^8*H := Nat.mul_le_mul_right H (by
    simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 8))
  have span := lev.span
  rw [Nat.mul_assoc 256,Nat.add_mul] at span
  have lo := lev.lo
  have cost (a : ℕ) (_ : a < blockCount M k H) :
      Forces f n d (36*H+k*(1+(h-1)*(k+8))+1000000*H*(j+12)^2)
        (NearData f t n d M B H k h v (groupOf d k H a)) := by
    let u := groupOf d k H a
    let R := base u H + 1
    have l := near_late_data (t:=t) hd hf late M R H k h u m lev.hh lev.hp lev.hl (by omega)
    have z := group R H h v k u (8*B) j lev.hh lev.hp lev.hl lev.vp lev.vl lev.kj
      (by rw [Nat.mul_assoc 32,Nat.mul_comm H k]; omega) (by omega) lev.mem
    exact l.joint z
  refine (Forces.ranged _ _ _ cost).mono (near_pool_price M H k j h lev.hh lev.kp
    (by omega) lev.hmem) ?_
  intro w req i hy hi
  obtain ⟨a,ha,ui,ik⟩ := get_group d M H k i lev.hh lev.kp (by omega) hi
  exact ⟨_,ui,ik,req a ha⟩

end GateWidth.Thin

theorem op_3013_narrow_pools {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) : GateWidth.Thin.PoolRule f t n d := by
  intro M B H k j h v m lev
  have far := GateWidth.Thin.far_pool_bound (op_3013_private_scan_gate f t n d hf)
    M B H k j h v m lev
  have near := GateWidth.Thin.near_pool_bound hd hf (op_3013_thin_late_gate f t n d hf)
    (op_3013_thin_group_rule f t n d hd hf) M B H k j h v m lev
  exact (far.joint near).mono (by omega) fun _ a => a
