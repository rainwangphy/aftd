import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LinearMiddleTailCover
import AFTD.Kb.Tcs.Op3013NarrowPools
import AFTD.Kb.Tcs.Op3013NarrowLevels
import AFTD.Kb.Tcs.Op3013ThinGroupRule
import AFTD.Kb.Tcs.Op3013PrivateScanGate
import AFTD.Kb.Tcs.Op3013ThinLateGate
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# op_3013_band_descent

Topic: automata   Node: dde3c40c7256

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Dyadic-band adaptation of op_3013_linear_middle_tail_cover and op_3013_narrow_pools, as in the campaign notes narrow.md and sharing.md.

Let M=n−d−1 and X=2^m with 2X≤M. Suppose 48+24p≤m. For any advancing counter and labels, at most 3·10²¹(X+⌊M/2^p⌋) admissible factors exclude all Ready words with terminal label in [r,d] and X≤d−r<2X, provided p=0 or the local narrow lattice at width 2^(m−48−24p) holds for the return r rounded up to that width, using depth and hair computed from m.
-/

namespace GateWidth.Thin.Band
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α}
variable {n d e r D : ℕ}
set_option maxHeartbeats 2500000

structure PathSpecs (n d M B F W H A Q G J L h : ℕ) : Prop where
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
  hi : M ≤ F*B

lemma chainToEnd (rule : FarRule f t n d) (M B F W H A Q G J L h : ℕ)
    (spec : PathSpecs n d M B F W H A Q G J L h)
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

lemma pathTile (rule : FarRule f t n d) (M B F W H A Q G J L h T : ℕ)
    (spec : PathSpecs n d M B F W H A Q G J L h)
    (s : ℕ) (hs : 7*B ≤ s) (up : s ≤ M) (hT : h ∣ T) (le : h ≤ T) (tt : T ≤ 2*H) :
    Forces f n d ((T/h+1)*((F+2)*(22*H*((J+12)*2)))) (Has f t n d M W H A Q h s T) := by
  have fit := spec.fit
  have bp := spec.bp
  have hi := spec.hi
  have all (j : ℕ) (hj : j < T/h+1) :
      Forces f n d ((F+2)*(22*H*((J+12)*2))) (Same f t n d W A H Q h (s-h+j*h) M) := by
    have jh := (Nat.le_div_iff_mul_le spec.hp).mp (show j ≤ T/h by omega)
    exact chainToEnd rule M B F W H A Q G J L h spec F (s-h+j*h)
      (by omega) (by omega) (by omega)
  refine (Forces.ranged _ _ _ all).mono le_rfl ?_
  intro w hw e r D y ready hn rt td tight wr ry yr yq div
  apply tile_of_hits W Q h s T y spec.hp (by omega) le wr ry yr yq div hT
  intro j jh
  have jlim := (Nat.le_div_iff_mul_le spec.hp).mpr jh
  exact (hw j (by omega) e r D ready (by omega) tight).trans
    (final_hits ready M W Q h spec.m wr (by omega) hn rt td)

def WidePool (f : ℕ → α → ℕ) (t : α → ℕ) (n d M X B H k h v : ℕ) (w : List α) :=
  ∀ i, i*H+16*B ≤ d → d ≤ i*H+2*X →
    ∃ u, u ≤ i ∧ i < u+k^8 ∧ FarData f t n d M B (base u H) H k h v w

def ClosePool (f : ℕ → α → ℕ) (t : α → ℕ) (n d M X B H k h v : ℕ) (w : List α) :=
  ∀ i, i*H+16*B ≤ d → d ≤ i*H+2*X →
    ∃ u, u ≤ i ∧ i < u+k ∧ NearData f t n d M B H k h v u w

private lemma pathSpecs (M X B F H k j h v W g : ℕ) (m : d+1+M=n)
    (lev : Level X B H k j h v) (xm : X ≤ M) (reachM : M ≤ F*B) (cap : W+arm (k^8) H+4*B ≤ d)
    (gp : 1 ≤ g) (gq : H ≤ 1024*k^3*g) :
    PathSpecs n d M B F W H (arm (k^8) H) (extent (k^8) H)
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
  refine ⟨m,hh,gp,?_,?_,?_,?_,size,rfl,cap,lev.edge,by omega,reachM⟩
  · unfold extent arm
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · unfold arm
    omega
  · unfold arm
    rw [Nat.mul_assoc]
  · unfold extent
    exact Nat.mul_pos (by omega) hh

private def sitePrice (F k H j : ℕ) := 1000000000*k^3*H*(j+12)*(F+2)
private def groupPrice (F k H j : ℕ) := 100000000000*k^4*H*(j+12)*(F+2)

private lemma priceSite (F T g k H j : ℕ) (kp : 1 ≤ k) (gp : 1 ≤ g)
    (q : T ≤ 1024*k^3*g) :
    (T/g+1)*((F+2)*(22*H*((11*j+14+12)*2))) ≤ sitePrice F k H j := by
  have k3 : 1 ≤ k^3 := Nat.pow_pos kp
  have count : T/g ≤ 1024*k^3 :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self T g).trans q) gp
  unfold sitePrice
  calc
    _ ≤ (1025*k^3)*((F+2)*(22*H*((11*(j+12))*2))) := by gcongr <;> omega
    _ = (1025*22*11*2)*k^3*H*(j+12)*(F+2) := by ring
    _ ≤ _ := by gcongr <;> norm_num

private lemma priceGroup (F k H j : ℕ) (kp : 1 ≤ k) :
    sitePrice F k H j + ((k+1)*sitePrice F k H j+(k+1)*sitePrice F k H j) ≤
      groupPrice F k H j := by
  calc
    _ = (1+2*(k+1))*sitePrice F k H j := by ring
    _ ≤ (5*k)*sitePrice F k H j := Nat.mul_le_mul_right _ (by omega)
    _ = 5000000000*k^4*H*(j+12)*(F+2) := by unfold sitePrice; ring
    _ ≤ _ := by unfold groupPrice; gcongr <;> norm_num

private lemma groupCover (rule : FarRule f t n d) (M X B F H k j h v W : ℕ)
    (m : d+1+M=n) (lev : Level X B H k j h v) (xm : X ≤ M) (reachM : M ≤ F*B)
    (cap : W+arm (k^8) H+4*B ≤ d) :
    Forces f n d (groupPrice F k H j) (FarData f t n d M B W H k h v) := by
  let A := arm (k^8) H
  let Q := extent (k^8) H
  let cost := sitePrice F k H j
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
    have spec := pathSpecs M X B F H k j h v W g m lev xm reachM cap gp (lh.trans tq)
    exact (pathTile rule M B F W H A Q (2^(11*j+14)) (11*j+14) (2*(k^8+68)) g T
      spec s hs sm gt gl uh).mono (priceSite F T g k H j kp gp tq) (fun _ h' => h')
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
    (Forces.ranged (k+1) cost _ parent))).mono (priceGroup F k H j kp) ?_
  intro w data
  exact ⟨data.1,fun i hi => data.2.1 i (by omega),fun i hi => data.2.2 i (by omega)⟩

/-- The chain has O(M/X) edges. Grouping k^8 returns absorbs the cost
of the comparison bits and leaves at least a factor k in the denominator. -/
private lemma priceWide (M X B F H k j h v : ℕ) (lev : Level X B H k j h v)
    (xm : X ≤ M) (scale : X*(F+2) ≤ 2050*M) :
    blockCount X (k^8) H * groupPrice F k H j ≤ 20000000000000000*(M/k) := by
  let N := blockCount X (k^8) H
  have kp := lev.kp
  have hh := lev.hh
  have lo := lev.lo
  have span := lev.span
  rw [Nat.mul_assoc,Nat.add_mul] at span
  have kh : k^8*H ≤ X := by omega
  have bound : N*(k^8*H) ≤ 4*X := by
    unfold N blockCount
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (2*X) (k^8*H)
    omega
  have bits : j+12 ≤ 12*k := by
    have a : j < 2^j := Nat.lt_two_pow_self
    have z := lev.kj
    omega
  have raw : N*(k^4*H)*(j+12)*k ≤ 48*X := by
    calc
      _ ≤ N*(k^4*H)*(12*k)*k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ bits)
      _ = 12*(N*(k^6*H)) := by ring
      _ ≤ 12*(N*(k^8*H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right H (Nat.pow_le_pow_right kp (by decide))))
      _ ≤ 48*X := by omega
  let U := N*(k^4*H)*(j+12)*(F+2)
  have prod : U*k ≤ 100000*M := by
    calc
      _ = N*(k^4*H)*(j+12)*k*(F+2) := by unfold U; ring
      _ ≤ 48*X*(F+2) := Nat.mul_le_mul_right _ raw
      _ ≤ 100000*M := by rw [Nat.mul_assoc]; omega
  have fit : k ≤ M := by
    have k8 : k ≤ k^8 := by
      simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 8)
    have : k^8 ≤ k^8*H := by simpa using Nat.mul_le_mul_left (k^8) hh
    omega
  have q : 1 ≤ M/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have fl : M < k*(M/k+1) := Nat.lt_mul_div_succ _ kp
  have upper : M ≤ 2*(M/k*k) := by
    have le := Nat.mul_le_mul_right k q
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k] at fl
    rw [Nat.one_mul] at le
    omega
  have price : U ≤ 200000*(M/k) := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [Nat.mul_assoc 200000]
    omega
  calc
    _ = 100000000000*U := by unfold U N groupPrice; ring
    _ ≤ 100000000000*(200000*(M/k)) := Nat.mul_le_mul_left _ price
    _ = _ := by ring

lemma wideCover (rule : FarRule f t n d) (M X B F H k j h v : ℕ)
    (m : d+1+M=n) (lev : Level X B H k j h v)
    (xm : X ≤ M) (reachM : M ≤ F*B) (scale : X*(F+2) ≤ 2050*M) :
    Forces f n d (20000000000000000*(M/k)) (WidePool f t n d M X B H k h v) := by
  let P (z : ℕ) (w : List α) :=
    let W := base (groupOf d (k^8) H z) H
    W+arm (k^8) H+4*B ≤ d → FarData f t n d M B W H k h v w
  have each (z : ℕ) (_ : z < blockCount X (k^8) H) :
      Forces f n d (groupPrice F k H j) (P z) := by
    let W := base (groupOf d (k^8) H z) H
    by_cases cap : W+arm (k^8) H+4*B ≤ d
    · exact (groupCover rule M X B F H k j h v W m lev xm reachM cap).mono le_rfl (fun _ u _ => u)
    exact Forces.pure (fun _ a => False.elim (cap a))
  refine (Forces.ranged _ _ P each).mono (priceWide M X B F H k j h v lev xm scale) ?_
  intro w a i hi di
  obtain ⟨z,hz,ui,ik⟩ := get_group d X H (k^8) i lev.hh (Nat.pow_pos lev.kp) (by omega) di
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

lemma closeCover (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (late : LateRule f t n d) (group : GroupRule f t n d)
    (M X B H k j h v : ℕ) (m : d+1+M=n) (lev : Level X B H k j h v) (xm : X ≤ M) :
    Forces f n d (100000000000000*Fare X H k j) (ClosePool f t n d M X B H k h v) := by
  have kp := lev.kp
  have big : k*H ≤ k^8*H := Nat.mul_le_mul_right H (by
    simpa only [pow_one] using Nat.pow_le_pow_right kp (by decide : 1 ≤ 8))
  have span := lev.span
  rw [Nat.mul_assoc 256,Nat.add_mul] at span
  have lo := lev.lo
  have cost (a : ℕ) (_ : a < blockCount X k H) :
      Forces f n d (36*H+k*(1+(h-1)*(k+8))+1000000*H*(j+12)^2)
        (NearData f t n d M B H k h v (groupOf d k H a)) := by
    let u := groupOf d k H a
    let R := base u H + 1
    have l := near_late_data (t:=t) hd hf late M R H k h u m lev.hh lev.hp lev.hl (by omega)
    have z := group R H h v k u (8*B) j lev.hh lev.hp lev.hl lev.vp lev.vl lev.kj
      (by rw [Nat.mul_assoc 32,Nat.mul_comm H k]; omega) (by omega) lev.mem
    exact l.joint z
  refine (Forces.ranged _ _ _ cost).mono (near_pool_price X H k j h lev.hh lev.kp
    (by omega) lev.hmem) ?_
  intro w req i hy hi
  obtain ⟨a,ha,ui,ik⟩ := get_group d X H k i lev.hh lev.kp (by omega) hi
  exact ⟨_,ui,ik,req a ha⟩

lemma endpoints (M X B H k j h v i I u : ℕ)
    (m : d+1+M=n) (lev : Level X B H k j h v) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (rp : 1 ≤ r) (ry : r ≤ i*H) (yr : i*H < r+H)
    (par : I*(2*H)=i*H ∨ I*(2*H)=i*H+H)
    (ui : u ≤ i) (iu : i < u+k^8) (anchor : Marker t w d e (i*H) H)
    (data : FarData f t n d M B (base u H) H k h v w) :
    Tile t w d (i*H) H (e+1+i*H+M) h ∧
    Lattice t w d e (i*H) H h k (8*B) ∧ Lattice t w d e (I*(2*H)) (2*H) v k (8*B) := by
  have hh := lev.hh
  obtain ⟨lo,bnd⟩ := base_bounds _ _ _ _ ui iu hh
  have wr : base u H < r := by omega
  have tight : Tight t w d e (base u H) (arm (k^8) H) H := by
    obtain ⟨p,hp,dp,pt,yt,top,near⟩ := anchor
    unfold arm
    rw [Nat.add_mul]
    exact ⟨p,hp,dp,by omega,top,by omega,by omega⟩
  have fit : i*H+3*H ≤ base u H+extent (k^8) H := by unfold extent; rw [Nat.add_mul]; omega
  have dv : 2*H ∣ base u H := dvd_mul_left _ _
  have dv1 := Nat.dvd_trans lev.hd (dvd_mul_left H 2)
  have dh : h ∣ i*H-base u H :=
    Nat.dvd_sub (Nat.dvd_trans lev.hd (dvd_mul_left _ _)) (Nat.dvd_trans dv1 dv)
  have d2 : v ∣ I*(2*H)-base u H :=
    Nat.dvd_sub (Nat.dvd_trans lev.vd (dvd_mul_left _ _)) (Nat.dvd_trans lev.vd dv)
  have h1 := lev.hl
  have h2 := lev.vl
  refine ⟨data.1 e r D _ ready hw rt td tight wr ry yr (by omega) dh,?_,?_⟩
  · intro a ak
    rw [show e+1+i*H+8*B+8*H+a*(32*H) = e+1+i*H+(8*B+8*H+a*(32*H)) by omega]
    exact data.2.1 a ak e r D _ ready hw rt td tight wr ry yr (by omega) dh
  intro a ak
  rw [show e+1+I*(2*H)+8*B+8*(2*H)+a*(32*(2*H)) =
    e+1+I*(2*H)+(8*B+16*H+a*(64*H)) by ring]
  exact data.2.2 a ak e r D _ ready hw rt td tight wr (by omega) (by omega) (by omega) d2

lemma advanceBand (M X B H k j h v i I : ℕ)
    (m : d+1+M=n) (lev : Level X B H k j h v) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (rp : 1 ≤ r) (ip : 1 ≤ i) (ry : r ≤ i*H) (yr : i*H < r+H)
    (par : I*(2*H)=i*H ∨ I*(2*H)=i*H+H) (half : I=(i+1)/2)
    (low : i*H+16*B ≤ d) (high : d ≤ i*H+2*X)
    (anchor : Marker t w d e (i*H) H) (prior : Previous t w d e H k v I)
    (far : WidePool f t n d M X B H k h v w) (near : ClosePool f t n d M X B H k h v w) :
    Lattice t w d e (i*H) H h k 0 := by
  have hh := lev.hh
  have kp := lev.kp
  have hB : 256*H ≤ B := by
    refine le_trans ?_ lev.span
    have z := Nat.mul_le_mul_right H (show 1 ≤ k^8+68 by omega)
    rw [Nat.mul_assoc 256 (k^8+68)]
    omega
  obtain ⟨z,zi,iz,farD⟩ := far i low high
  obtain ⟨term,child,parent⟩ := endpoints M X B H k j h v i I z m lev ready hw rt td rp ry yr
    par zi iz anchor farD
  obtain ⟨u,ui,iu,late,pool⟩ := near i low high
  obtain ⟨p,tr,ptime,plag⟩ := low_trigger H k i u hh ui iu ready (by omega) anchor
  have early := late e r D i p ready ry (by omega) ui iu ip tr ptime term
  obtain ⟨a,ha,ha',modes⟩ := align_params H k (e+1+i*H) p hh early plag
  let b := 16*H+(I*(2*H)-i*H)
  have hb : b=16*H ∨ b=17*H := by unfold b; omega
  have eq : e+1+i*H+M=n+D+(i*H-r) := by have := ready.eqn; omega
  rw [eq] at term
  have get := pool e r D i I p a b
  have finish (T : ℕ) (tlim : T ≤ (k+32)*H) (J : ℕ) (jt : a+b+J*(64*H) ≤ T) :
      Tile t w d (I*(2*H)) (2*H) (e+1+i*H+8*B+b+J*(64*H)) v := by
    have jp := (parent_index a b J k H hh kp (jt.trans tlim)).1
    have hpar := parent J jp
    rw [show e+1+I*(2*H)+8*B+8*(2*H)+J*(32*(2*H)) =
        e+1+i*H+8*B+b+J*(64*H) by
          rw [show J*(32*(2*H))=J*(64*H) by ring]; unfold b; omega] at hpar
    exact hpar
  rcases modes with ⟨_,eq⟩|⟨al,ag,dv,kk⟩
  · exact get 0 ready ry (by omega) ui iu ip (by omega) (by omega) (by omega) tr ha ha' hb
      (Or.inl ⟨rfl,eq⟩) term child (finish _ (by omega))
  refine get ((k+32)*H) ready ry (by omega) ui iu ip (by omega) (by omega) (by omega)
    tr ha ha' hb (Or.inr ⟨rfl,al,ag,?_,dv,?_,?_⟩) term child (finish _ le_rfl)
  · rw [Nat.add_mul] at plag ⊢
    omega
  · intro less tile
    obtain ⟨q,hq,lq,uq,tq,dq⟩ := tile.1
    have jump := Nat.le_of_dvd (show 0 < e+1+i*H-(p+a) by omega) dv
    have dp := tr.choose_spec.1
    have bd := (ready.letters q hq).2
    have vl := lev.vl
    omega
  intro J jt
  obtain ⟨K,kK,old⟩ := prior.resolve_left (by omega)
  have jK := (parent_index a b J k H hh kp jt).2
  have site := old J (by omega)
  rw [show e+1+I*(2*H)+0+8*(2*H)+J*(32*(2*H)) =
      e+1+i*H+b+J*(64*H) by
        rw [show J*(32*(2*H))=J*(64*H) by ring]; unfold b; omega] at site
  exact site

def StartWait (f : ℕ → α → ℕ) (t : α → ℕ) (n d M X H : ℕ) (w : List α) :=
  ∀ i, i*H ≤ d → d ≤ i*H+2*X → noLate f t n d (i*H) (i*H+1-H) M w

lemma chargeStart (hf : ∀ q a, q+1 ≤ f q a) (hd : d < n) (M X H : ℕ)
    (m : d+1+M=n) (hh : 1 ≤ H) (mh : X ≤ 2^49*H) :
    Forces f n d (2000000000000000*(M+1)) (StartWait f t n d M X H) := by
  have each (j : ℕ) (_ : j < blockCount X 1 H) :=
    noLate_force f t n d (groupOf d 1 H j*H) (groupOf d 1 H j*H+1-H) M hd
      (by simpa only [groupOf,one_mul,mul_one] using
        le_trans (Nat.mul_le_mul_right H (Nat.sub_le (d/H) j)) (Nat.div_mul_le_self d H)) hf
  refine (Forces.ranged _ _ _ each).mono ?_ ?_
  · have bd : blockCount X 1 H ≤ 2000000000000000 := by
      unfold blockCount
      rw [one_mul]
      have h : 2*X/H < 2000000000000000-1 :=
        (Nat.div_lt_iff_lt_mul hh).mpr (by norm_num at mh ⊢; omega)
      omega
    exact Nat.mul_le_mul bd (by omega)
  intro w a i top near
  obtain ⟨j,jb,lt,gt⟩ := get_group d X H 1 i hh le_rfl top near
  rw [show i=groupOf d 1 H j by omega]
  exact a j jb

def BeginAt (t : α → ℕ) (w : List α) (d e r m p : ℕ) : Prop :=
  let b := m-48-24*p
  let H := 2^b
  let i := if r=0 then 0 else (r-1)/H+1
  p=0 ∨ Lattice t w d e (i*H) H (hair m b) (2^dep m b) 0

def GatherBand (f : ℕ → α → ℕ) (t : α → ℕ) (n d M X m p : ℕ) (w : List α) :=
  ∀ b, b+48+24*p ≤ m →
    WidePool f t n d M X (X/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w ∧
    ClosePool f t n d M X (X/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w

lemma gatherBand (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (M X m p : ℕ) (mn : d+1+M=n) (mp : 2^m ≤ X) (xm : X ≤ M) :
    Forces f n d (2000000000000000000000*(X+M/2^p)) (GatherBand f t n d M X m p) := by
  let R := M/2^p
  let c := m-24*p
  let P (b : ℕ) (w : List α) := b+48+24*p ≤ m →
    WidePool f t n d M X (X/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w ∧
    ClosePool f t n d M X (X/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w
  let C (b : ℕ) := 20000000000000000*(fee X m b+fee R c b)
  have each (b : ℕ) (_ : b < c+1) : Forces f n d (C b) (P b) := by
    by_cases ok : b+48+24*p ≤ m
    swap
    · exact Forces.pure fun _ u => False.elim (ok u)
    have lev := op_3013_narrow_levels X m b mp (by omega)
    let F := 1024*(M/X+1)
    have xp : 1 ≤ X := le_trans (Nat.two_pow_pos _) mp
    have reachM : M ≤ F*(X/512) := by
      have fl := Nat.lt_mul_div_succ M xp
      calc
        _ ≤ X*(M/X+1) := fl.le
        _ ≤ 1024*(X/512)*(M/X+1) := Nat.mul_le_mul_right _ lev.hi
        _ = _ := by unfold F; ring
    have scale : X*(F+2) ≤ 2050*M := by
      have bd := Nat.div_mul_le_self M X
      rw [show X*(F+2)=1024*(M/X*X)+1026*X by unfold F; ring]
      omega
    have far := wideCover (op_3013_private_scan_gate f t n d hf)
      M X (X/512) F _ _ _ _ _ mn lev xm reachM scale
    have near := closeCover hd hf (op_3013_thin_late_gate f t n d hf)
      (op_3013_thin_group_rule f t n d hd hf) M X (X/512) _ _ _ _ _ mn lev xm
    have shift : dep m b=p+dep c b := by unfold dep c; omega
    have ratio : M/2^dep m b=R/2^dep c b := by
      unfold R
      rw [Nat.div_div_eq_div_mul,← pow_add,shift]
    have sq : 1 ≤ (dep c b+12)^2 := Nat.pow_pos (by omega)
    have save : M/2^dep m b ≤ fee R c b := by
      rw [ratio]
      have a := Nat.mul_le_mul_left (R/2^dep c b) sq
      rw [Nat.mul_one] at a
      exact a.trans (Nat.le_add_right _ _)
    refine (far.joint near).mono ?_ (fun _ h _ => h)
    change 20000000000000000*(M/2^dep m b)+100000000000000*fee X m b ≤ C b
    unfold C
    omega
  refine (Forces.budget (c+1) C P each).mono ?_ ?_
  · have near : (∑ b ∈ Finset.range (c+1), fee X m b) ≤ 100000*X := by
      refine le_trans ?_ (fees X m)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (by unfold c; omega)
      · intro b _ _
        exact Nat.zero_le _
    have far := fees R c
    unfold C
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    change _ ≤ 2000000000000000000000*(X+R)
    omega
  intro w h b hb
  exact h b (by unfold c; omega) hb

lemma descendBand (levels : AllLevels) (M X m p : ℕ) (mn : d+1+M=n) (mp : 2^m ≤ X)
    (large : 48+24*p ≤ m) (rp : 1 ≤ r) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (mid : X ≤ d-r ∧ d-r < 2*X) (start : BeginAt t w d e r m p)
    (top : p=0 → StartWait f t n d M X (2^(m-48)) w)
    (oracle : GatherBand f t n d M X m p w) :
    Tile t w d r 1 (e+1+r+8) 1 := by
  have hr := ready.hr
  have eqn := ready.eqn
  have all (q b : ℕ) (eq : q+b+48+24*p=m) :
      let H := 2^b
      let i := (r-1)/H+1
      Lattice t w d e (i*H) H (hair m b) (2^dep m b) 0 := by
    induction q generalizing b with
    | _ =>
      let H := 2^b
      let i := (r-1)/H+1
      let I := (r-1)/(2*H)+1
      have lev := levels X m b mp (by omega)
      have hh : 1 ≤ H := lev.hh
      obtain ⟨⟨ry,yr⟩,par⟩ := half_ceil r H rp hh
      have hB : 256*H ≤ X/512 := by
        have z := Nat.mul_le_mul_right H (show 1 ≤ (2^dep m b)^8+68 by omega)
        refine le_trans ?_ lev.span
        rw [Nat.mul_assoc 256]
        unfold H at *
        omega
      have ip : 1 ≤ i := Nat.succ_pos _
      have jp : 1 ≤ I := Nat.succ_pos _
      change r ≤ i*H at ry
      change i*H < r+H at yr
      change I*(2*H)=i*H ∨ I*(2*H)=i*H+H at par
      have yy : i*H+16*(X/512) ≤ d := by omega
      have ii : I=(i+1)/2 := by
        unfold I i
        rw [Nat.mul_comm 2 H,← Nat.div_div_eq_div_mul]
        omega
      obtain ⟨far,near⟩ := oracle b (by omega)
      have applyAll := advanceBand M X (X/512) H (2^dep m b) (dep m b) (hair m b) (hair m (b+1))
        i I mn lev ready hw rt td rp ip ry yr par ii yy (by omega)
      by_cases later : b=m-48-24*p ∧ p≠0
      · obtain ⟨bt,nz⟩ := later
        simp only [BeginAt,if_neg (show r≠0 by omega),← bt] at start
        exact start.resolve_left nz
      refine applyAll ?_ ?_ far near
      all_goals first
      | exact Or.inl (by unfold dep; rw [show m-48-b=0 by omega]; simp)
      | (have meq : m-48=b := by omega
         have waits := top (by omega)
         rw [meq] at waits
         change StartWait f t n d M X H w at waits
         have hy := Nat.mul_le_mul_right H ip
         obtain ⟨p,hp,dp,pt,tp,early,_⟩ := waits i (by omega) (by omega) e r D (n+D) ready
           ry hw (by omega) (by omega) (by omega) (by omega) (by omega)
         exact ⟨p,hp,dp,by omega,by omega,by omega,by omega⟩)
      | (rename_i q ih
         have old := ih (b+1) (by omega)
         dsimp only at old
         rw [pow_succ' 2 b] at old
         change Lattice t w d e (I*(2*H)) (2*H) (hair m (b+1)) (2^dep m (b+1)) 0 at old
         first
         | exact Or.inr ⟨2^dep m (b+1),by
             rw [← pow_succ']
             apply Nat.pow_le_pow_right (by decide : 0 < 2)
             unfold dep
             omega,old⟩
         | have anchor := old 0 (Nat.zero_le _)
           obtain ⟨p,hp,le,gt,pt,td'⟩ := anchor.1
           simp only [zero_mul,add_zero] at le gt
           have low := Nat.mul_le_mul_right (2*H) jp
           have vp := lev.vl
           change hair m (b+1) ≤ 2*H at vp
           exact ⟨p,hp,by omega,by omega,by omega,td',by omega⟩)
  have v := all (m-48-24*p) 0 (by omega)
  dsimp only at v
  have hit := v 0 (Nat.zero_le _)
  simpa only [hair,Nat.zero_sub,pow_zero,Nat.div_one,Nat.sub_add_cancel rp,Nat.zero_mul,
    Nat.add_zero,Nat.mul_one] using hit

end GateWidth.Thin.Band

open GateWidth GateWidth.Thin.Band in
theorem op_3013_band_descent {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d M X m p : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (mn : d+1+M=n) (xp : X=2^m) (xm : 2*X ≤ M) (large : 48+24*p ≤ m) :
    Forces f n d (3000000000000000000000*(X+M/2^p)) (fun w =>
      ∀ e r D, Ready f t w n d e r D → ∀ hw : n+D < w.length,
      r ≤ t w[n+D] → t w[n+D] ≤ d → X ≤ d-r → d-r < 2*X →
      BeginAt t w d e r m p → False) := by
  have mp : 2^m ≤ X := xp.ge
  have wide : 2^48 ≤ X := le_trans (Nat.pow_le_pow_right (by decide) (by omega : 48 ≤ m)) mp
  norm_num at wide
  have last (a : ℕ) (_ : a < 2*X) :=
    noLate_force f t n d (d-a) (d-a) 8 hd (by omega) hf
  have finish := Forces.ranged _ _ _ last
  have waits : Forces f n d (2000000000000000*(M/2^p+1))
      (fun w => p=0 → StartWait f t n d M X (2^(m-48)) w) := by
    by_cases z : p=0
    swap
    · exact Forces.pure fun _ h => False.elim (z h)
    subst p
    have bound : X ≤ 2^49*2^(m-48) := by
      rw [xp,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine (chargeStart (t:=t) hf hd M X _ mn (Nat.two_pow_pos _) bound).mono ?_ (fun _ u _ => u)
    simp
  have all := gatherBand (t:=t) hd hf M X m p mn mp (by omega)
  have zero := noLate_force f t n d 0 0 (M/2^p+X) hd (Nat.zero_le _) hf
  refine (zero.joint (finish.joint (waits.joint all))).mono (by omega) ?_
  intro w h e r D ready hw rt td xl xu start
  obtain ⟨z,o⟩ := h
  by_cases r0 : r=0
  · subst r
    have eq := ready.eqn
    by_cases p0 : p=0
    · subst p
      rw [pow_zero,Nat.div_one] at z
      obtain ⟨_,_,_,_,_,_,_⟩ := z e 0 D (n+D) ready le_rfl hw (by omega)
        rt (by omega) (by omega) (by omega)
      omega
    let b := m-48-24*p
    let H := 2^b
    have lev := op_3013_narrow_levels X m b mp (by unfold b; omega)
    have sm : 8*H ≤ X := by
      unfold H
      rw [show (8:ℕ)=2^3 by decide,← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega)) mp
    have len : GateWidth.Thin.hair m b ≤ H := lev.hl
    have lat : GateWidth.Thin.Lattice t w d e 0 H (GateWidth.Thin.hair m b)
        (2^GateWidth.Thin.dep m b) 0 := by
      simpa only [BeginAt,if_true,Nat.zero_mul,p0,false_or,b,H] using start
    obtain ⟨q,hq,lo,hi,_,td'⟩ := (lat 0 (Nat.zero_le _)).1
    simp only [Nat.zero_mul,Nat.add_zero] at lo hi
    have qb : q ≤ e+1+X := lo.trans (Nat.add_le_add_left sm _)
    obtain ⟨_,_,_,_,_,_,_⟩ := z e 0 D q ready le_rfl hq (by omega)
      (Nat.zero_le _) (by omega) (qb.trans (Nat.add_le_add_left (Nat.le_add_left X (M/2^p)) _)) (by omega)
    omega
  have rp : 1 ≤ r := by omega
  have hit := descendBand op_3013_narrow_levels M X m p mn mp large rp ready hw rt td
    ⟨xl,xu⟩ start o.2.1 o.2.2
  have eq := ready.eqn
  obtain ⟨q,hq,lo,hi,rt',td'⟩ := hit.1
  have late := o.1 (d-r) xu
  rw [Nat.sub_sub_self ready.hr] at late
  obtain ⟨_,_,_,_,_,_,_⟩ := late e r D q ready le_rfl
    hq (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
