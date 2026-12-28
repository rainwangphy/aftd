import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013PostJumpPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_affine_post_obstruction

Topic: automata   Node: 2c9b39251711

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3219, affine.md. Experiment 86751 with dfa_blank_stream.

Fix t>0, N and M≥2. There is a B such that for all K≥1 and L≥BK a binary stream meets every interval of length BK, has hits only at odd positions and no hits within K of the grid points iL through NL, and defeats all the specified two-visit probes at excess tL. Writing q=tL−δ for jump δ, the first site A has |p(A−iL)+rq|≤MK for 1≤p≤M, |r|≤M. The later site W has |W−jL|≤M(q+K) for i≤j and j+t≤N. When i=j require W≤A+K. The first two waits are for the first match of the same bit before and after the jump, and must have unequal lengths. The last scan cannot skip K occurrences spaced two apart of the bit at W+tL. This is a timing obstruction only.
-/

namespace GateWidth.Sieve
open GateWidth.PulsePacking
set_option maxHeartbeats 1800000

structure Size where
  K : ℕ
  M : ℤ
  D : ℤ
  kp : 1 ≤ K
  mp : 2 ≤ M
  dm : 8*M ≤ D
  div : ∀ j : ℤ, 1 ≤ j → j ≤ 2*M → j ∣ D

namespace Size
variable (s : Size)
def err : ℤ := 10*s.K
def radius (H : ℤ) : ℤ := 100*s.M^2*s.D*H
def far (H h : ℤ) := s.radius h < H
def ample (H : ℤ) := 100*s.M^2*s.err < H
def near (z c h : ℤ) := |z-c| ≤ s.radius h
def openAt (z c h : ℤ) := z ≤ c-h ∨ c+s.D*h ≤ z
def delay (x z c h : ℤ) := c-h-s.err ≤ x ∧ c+s.D*h ≤ z ∧ z ≤ c+s.D*h+s.err
def bound (x z h : ℤ) := z-x ≤ 2*s.D*h
end Size

structure ArrayPlan (s : Size) where
  Row : Type
  zero : Row
  H : Row → ℤ
  a : Row → ℤ
  large : ∀ i, s.ample (H i)
  top : ∀ i, H i ≤ H zero
  loc : Row → ℤ → Prop
  main : ∀ i, loc i (a i)
  edge : ∀ i y, loc i y → |y-a i| ≤ s.M*s.D*H zero
  space : ∀ i j, i ≠ j → 20*s.radius (H zero) < |a i-a j|
  apart : ∀ i y z, loc i y → loc i z → y ≠ z → 10*s.radius (H i) < |y-z|

namespace ArrayPlan
variable {s : Size} (b : ArrayPlan s)
def on (z : ℕ) := z%2=1 ∧ ∀ i c, b.loc i c → s.openAt z c (b.H i)

def hop (l r : ℕ) :=
  l ≤ r ∧ permitted b.on s.K l r

def catches (e : ℕ) (g : Probe) :=
  let F := fun z => (b.on z ↔ g.pol=true)
  g.A < g.W ∧ 0 < g.δ ∧
  ∃ P R, scan F g.A P ∧ scan F (P+g.δ) R ∧ R-(P+g.δ) ≠ P-g.A ∧
    R ≤ g.A+e ∧ permitted b.on s.K (R+(g.W-g.A)) (g.W+e)
end ArrayPlan

namespace Size
variable {s : Size} {H h j : ℤ}
lemma mp' (s : Size) : 1 ≤ s.M := by have := s.mp; omega
lemma dp (s : Size) : 1 ≤ s.D := by have := s.mp; have := s.dm; omega
lemma ep (s : Size) : 1 ≤ s.err := by have := s.kp; unfold err; omega
lemma many (s : Size) : 1 ≤ s.M^2 := by nlinarith [s.mp]
lemma big (a : s.ample H) : 100*s.err < H := by
  unfold ample at a
  nlinarith [s.many, s.ep]
lemma hp (a : s.ample H) : 1 ≤ H := by have := s.ep; have := big a; omega
lemma room (a : s.ample H) : 100*(s.D*H) ≤ s.radius H := by
  unfold radius
  have q := mul_pos (by have := s.dp; omega : (0:ℤ)<s.D) (by have := hp a; omega : (0:ℤ)<H)
  nlinarith [s.many]
lemma dh (a : s.ample H) : H ≤ s.D*H := by nlinarith [hp a,s.dp]
lemma rm (s : Size) (a : h ≤ H) : s.radius h ≤ s.radius H := by
  unfold radius
  exact mul_le_mul_of_nonneg_left a (by have := s.dp; positivity)
end Size
namespace Size
variable {s : Size}

lemma grid_gap {u v d : ℤ} (hne : u ≠ v) (hd : 0 ≤ d) :
    d ≤ |(u-v)*d| := by
  rw [abs_mul, abs_of_nonneg hd]
  simpa using mul_le_mul_of_nonneg_right
    (Int.one_le_abs (sub_ne_zero.mpr hne)) hd

def bill (M D : ℤ) (N : ℕ) : ℕ :=
  (20*(100*M^2*D)*((1000*M^2+1)*(10*(100*M^2*D)+1)^(N+1))).toNat+1

lemma grid (s : Size) (t N : ℕ) (tp : 0 < t) :
    ∀ L : ℕ, bill s.M s.D N*s.K ≤ L →
      ∃ b : ArrayPlan s, ∃ row : ℕ → b.Row,
      2*s.D*b.H b.zero+10 ≤ ((bill s.M s.D N*s.K:ℕ):ℤ) ∧
      (∀ i ≤ N, b.a (row i) = (i:ℤ)*L) ∧
      (∀ i j, i < j → j ≤ N → s.far (b.H (row i)) (b.H (row j))) ∧
      (∀ i, i+t ≤ N → ∀ k : ℤ, |k| ≤ s.M*s.D →
        b.loc (row (i+t)) (b.a (row (i+t)) + k*b.H (row i))) := by
  let C := 100*s.M^2*s.D
  let B := 100*s.M^2*s.err
  let R := 10*C + 1
  let V := (1000*s.M^2+1)*s.K
  have md : 0 ≤ s.M*s.D := mul_nonneg (by have := s.mp; omega) (by have := s.dp; omega)
  have cp : 0 ≤ C := mul_nonneg (by positivity : (0:ℤ) ≤ 100*s.M^2)
    (show 0 ≤ s.D by have := s.dp; omega)
  have bp : 0 ≤ B := mul_nonneg (by positivity : (0:ℤ) ≤ 100*s.M^2)
    (show 0 ≤ s.err by have := s.ep; omega)
  have rp : 1 ≤ R := by dsimp only [R]; omega
  have vb : B < V := by
    have pos : 0 < (s.K:ℤ) := by have := s.kp; omega
    unfold V B err
    linarith
  have vp : 0 ≤ V := by omega
  let gridH (i : ℕ) := V*R^(N-i+1)
  have large (i : ℕ) : s.ample (gridH i) := by
    have mul := mul_le_mul_of_nonneg_left (one_le_pow₀ rp (n:=N-i+1)) vp
    exact vb.trans_le (by simpa only [mul_one] using mul)
  have pos (i : ℕ) : 0 < gridH i := by have := hp (large i); omega
  have top (i : ℕ) : gridH i ≤ gridH 0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rp (show N-i+1 ≤ N-0+1 by omega)) vp
  have step (i j : ℕ) (ij : i < j) (jn : j ≤ N) :
      10*s.radius (gridH j) < gridH i := by
    calc
      10*s.radius (gridH j) = (10*C)*gridH j := (mul_assoc _ _ _).symm
      _ < R*gridH j := mul_lt_mul_of_pos_right (by dsimp only [R]; omega) (pos j)
      _ = V*R^(N-j+1+1) := by unfold gridH; rw [pow_succ]; ring
      _ ≤ gridH i := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rp (show N-j+1+1 ≤ N-i+1 by omega)) vp
  have money : 20*s.radius (gridH 0) < ((bill s.M s.D N*s.K:ℕ):ℤ) := by
    let z := 20*C*((1000*s.M^2+1)*R^(N+1))
    have small : z < (bill s.M s.D N : ℤ) := by
      change z < ((z.toNat+1:ℕ):ℤ)
      omega
    have bd := mul_lt_mul_of_pos_right small (show 0 < (s.K:ℤ) by have := s.kp; omega)
    rw [Nat.cast_mul]
    have equal : 20*s.radius (gridH 0)=z*(s.K:ℤ) := by
      unfold Size.radius gridH V z C
      simp only [Nat.sub_zero]
      ring
    rwa [equal]
  intro L lbig
  let a (i : Fin (N+1)) := (i.val : ℤ)*L
  let loc (i : Fin (N+1)) (y : ℤ) := ∃ k : ℤ, |k| ≤ s.M*s.D ∧
    (k = 0 ∨ t ≤ i.val) ∧ y = a i + k*gridH (i.val-t)
  have main (i : Fin (N+1)) : loc i (a i) :=
    ⟨0, by simpa using md, Or.inl rfl, by simp⟩
  have edge (i : Fin (N+1)) (y : ℤ) (hy : loc i y) :
      |y-a i| ≤ s.M*s.D*gridH 0 := by
    obtain ⟨k,hk,_,rfl⟩ := hy
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (pos _)]
    exact mul_le_mul hk (top _) (pos _).le md
  have space (i j : Fin (N+1)) (hne : i ≠ j) :
      20*s.radius (gridH 0) < |a i-a j| := by
    have ne : (i.val : ℤ) ≠ (j.val : ℤ) := by
      intro eq
      exact hne (Fin.ext (by omega))
    dsimp only [a]
    rw [← sub_mul]
    exact lt_of_lt_of_le (by omega) (grid_gap (d := (L : ℤ)) ne (by omega))
  have apart (i : Fin (N+1)) (y z : ℤ) (hy : loc i y) (hz : loc i z)
      (hne : y ≠ z) : 10*s.radius (gridH i.val) < |y-z| := by
    obtain ⟨k,_,kt,rfl⟩ := hy
    obtain ⟨l,_,lt,rfl⟩ := hz
    have ne : k ≠ l := by intro eq; apply hne; rw [eq]
    have ti : t ≤ i.val := by omega
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    exact (step (i.val-t) i.val (by omega) (Nat.le_of_lt_succ i.isLt)).trans_le
      (grid_gap ne (pos _).le)
  let b : ArrayPlan s := {
    Row := Fin (N+1)
    zero := ⟨0,Nat.succ_pos N⟩
    H := fun i => gridH i.val
    a := a
    large := fun i => large i.val
    top := fun i => top i.val
    loc := loc
    main := main
    edge := edge
    space := space
    apart := apart }
  let row (i : ℕ) : Fin (N+1) := ⟨min i N, by omega⟩
  have rv (i : ℕ) (hi : i ≤ N) : (row i).val = i := min_eq_left hi
  refine ⟨b,row,?_,?_,?_,?_⟩
  · change 2*s.D*gridH 0+10 ≤ ((bill s.M s.D N*s.K:ℕ):ℤ)
    have := room (large 0)
    have := dh (large 0)
    have := pos 0
    rw [mul_assoc]
    omega
  · intro i hi
    change ((row i).val : ℤ)*L = (i:ℤ)*L
    rw [rv i hi]
  · intro i j ij jn
    change s.radius (gridH (row j).val) < gridH (row i).val
    rw [rv i (by omega), rv j jn]
    have rn : 0 ≤ s.radius (gridH j) := mul_nonneg cp (pos j).le
    have := step i j ij jn
    omega
  · intro i hin k hk
    change loc (row (i+t)) (a (row (i+t)) + k*gridH (row i).val)
    refine ⟨k,hk,Or.inr ?_,?_⟩
    · rw [rv (i+t) hin]; omega
    · rw [rv i (by omega), rv (i+t) hin, Nat.add_sub_cancel]
end Size
namespace ArrayPlan
variable {s : Size} {b : ArrayPlan s} {l r : ℕ} {i : b.Row} {c : ℤ}

lemma dark (h : b.hop l r) (miss : ¬ b.on r) : (r:ℤ)-l ≤ s.err := by
  have kp := s.kp
  unfold Size.err
  by_contra! long
  let z := l+l%2
  have hz : l ≤ z ∧ z ≤ l+1 ∧ z%2=0 := by unfold z; omega
  apply h.2 z (by omega) (by omega)
  intro k hk
  exact ⟨fun y => False.elim (by have := y.1; omega),fun y => False.elim (miss y)⟩

lemma oddPacket (h : b.hop l r) (hit : b.on r) {u : ℕ}
    (lo : l ≤ u) (hi : u+2*s.K ≤ r) :
    ∃ z : ℕ, u ≤ z ∧ z ≤ u+2*s.K ∧
      ∃ (j : b.Row) (y : ℤ), b.loc j y ∧ ¬s.openAt z y (b.H j) := by
  by_contra none
  let v := u+(1-u%2)
  have hv : u ≤ v ∧ v ≤ u+1 ∧ v%2=1 := by unfold v; omega
  apply h.2 v (by omega) (by omega)
  intro k hk
  refine ⟨fun _ => hit,fun _ => ⟨by omega,?_⟩⟩
  intro j y hy
  by_contra bad
  exact none ⟨v+2*k,by omega,by omega,j,y,hy,bad⟩

lemma packetEdge (b : ArrayPlan s) :
    s.M*s.D*b.H b.zero ≤ s.radius (b.H b.zero) := by
  have hM : s.M ≤ 100*s.M^2 := by nlinarith [s.mp, sq_nonneg (s.M-1)]
  have hp : 0 ≤ s.D*b.H b.zero := by
    have := Size.dh (b.large b.zero)
    have := Size.hp (b.large b.zero)
    omega
  simpa only [Size.radius, mul_assoc] using mul_le_mul_of_nonneg_right hM hp

lemma nearPacketRow {z : ℤ} (hc : b.loc i c) (near : s.near z c (b.H i)) :
    |z-b.a i| ≤ 2*s.radius (b.H b.zero) := by
  unfold Size.near at near
  have left := abs_le.mp near
  have right := abs_le.mp (b.edge i c hc)
  have small := s.rm (b.top i)
  have big := b.packetEdge
  exact abs_le.mpr ⟨by omega,by omega⟩

lemma packetRow {j : b.Row} {z : ℤ}
    (lft : |z-b.a i| ≤ 2*s.radius (b.H b.zero))
    (rgt : |z-b.a j| ≤ 2*s.radius (b.H b.zero)) : i=j := by
  by_contra ne
  have hl := abs_le.mp lft
  have hr := abs_le.mp rgt
  exact (b.space i j ne).not_ge (abs_le.mpr ⟨by omega,by omega⟩)

lemma packetUnique {j : b.Row} {z y : ℤ}
    (hc : b.loc i c) (hy : b.loc j y)
    (nc : s.near z c (b.H i)) (ny : s.near z y (b.H j)) : i=j ∧ c=y := by
  have same := packetRow (nearPacketRow hc nc) (nearPacketRow hy ny)
  subst j
  refine ⟨rfl,?_⟩
  by_contra ne
  unfold Size.near at nc ny
  have left := abs_le.mp nc
  have right := abs_le.mp ny
  exact (b.apart i c y hc hy ne).not_ge (abs_le.mpr ⟨by omega,by omega⟩)

lemma packetNear {z : ℤ} (lo : c-b.H i-s.err ≤ z) (hi : z ≤ c+s.D*b.H i+s.err) :
    s.near z c (b.H i) := by
  have wide := Size.room (b.large i)
  have tall := Size.big (b.large i)
  have grow := Size.dh (b.large i)
  have pos := s.ep
  unfold Size.near
  exact abs_le.mpr ⟨by omega,by omega⟩

lemma packetLong (h : b.hop l r) (long : s.err < (r:ℤ)-l) :
    ∃ (j : b.Row) (y : ℤ), b.loc j y ∧ s.near r y (b.H j) ∧ s.delay l r y (b.H j) := by
  have hit : b.on r := by
    by_contra miss
    exact long.not_ge (dark h miss)
  have kp := s.kp
  have ee : s.err=10*(s.K:ℤ) := by unfold Size.err; omega
  obtain ⟨z,zl,zh,j,y,hy,hole⟩ :=
    oddPacket h hit (u:=r-2*s.K) (by omega) (by omega)
  have openR := hit.2 j y hy
  unfold Size.openAt at hole openR
  have lower : y+s.D*b.H j ≤ (r:ℤ) := by omega
  have upper : (r:ℤ) ≤ y+s.D*b.H j+s.err := by omega
  have dh := Size.dh (b.large j)
  have hp := Size.hp (b.large j)
  have ep := s.ep
  refine ⟨j,y,hy,packetNear (b:=b) (i:=j) (by omega) upper,?_,lower,upper⟩
  by_contra! early
  let u := (y-b.H j-2*(s.K:ℤ)).toNat
  have eu : (u:ℤ) = y-b.H j-2*(s.K:ℤ) := by unfold u; omega
  obtain ⟨v,vl,vh,k,w,hw,bad⟩ := oddPacket h hit (u:=u) (by omega) (by omega)
  have ny : s.near v y (b.H j) := packetNear (b:=b) (i:=j) (by omega) (by omega)
  have nw : s.near v w (b.H k) := by
    unfold Size.openAt at bad
    exact packetNear (b:=b) (i:=k) (by omega) (by omega)
  obtain ⟨eqk,eqw⟩ := packetUnique hy hw ny nw
  subst k
  subst w
  exact bad (Or.inl (by omega))

lemma packetScale {H : ℤ} (a : s.ample H) : H+2*s.err ≤ s.D*H := by
  have dp : 2 ≤ s.D := by have := s.mp; have := s.dm; omega
  have hp : 0 ≤ H := by have := Size.hp a; omega
  have two := mul_le_mul_of_nonneg_right dp hp
  have big := Size.big a
  have ep := s.ep
  omega

lemma packetBound {x z y H : ℤ} (a : s.ample H) (d : s.delay x z y H) :
    s.bound x z H := by
  have := packetScale a
  unfold Size.delay at d
  unfold Size.bound
  rw [mul_assoc]
  omega

lemma packetShort {x z H : ℤ} (a : s.ample H) (short : z-x ≤ s.err) :
    s.bound x z H := by
  have := packetScale a
  have := Size.hp a
  have := s.ep
  unfold Size.bound
  rw [mul_assoc]
  omega

lemma coarse (h : b.hop l r) : s.bound l r (b.H b.zero) := by
  by_cases long : s.err < (r:ℤ)-l
  · obtain ⟨j,y,_,_,d⟩ := packetLong h long
    have bound := packetBound (b.large j) d
    have dp : 0 ≤ 2*s.D := by have := s.dp; omega
    unfold Size.bound at bound ⊢
    exact bound.trans (mul_le_mul_of_nonneg_left (b.top j) dp)
  exact packetShort (b.large b.zero) (le_of_not_gt long)

lemma localBound (h : b.hop l r) (close : s.near r (b.a i) (b.H b.zero)) :
    s.bound l r (b.H i) := by
  by_cases long : s.err < (r:ℤ)-l
  · obtain ⟨j,y,hy,ny,d⟩ := packetLong h long
    have side : |(r:ℤ)-b.a i| ≤ 2*s.radius (b.H b.zero) := by
      unfold Size.near at close
      have := abs_nonneg ((r:ℤ)-b.a i)
      omega
    have eqj := packetRow side (nearPacketRow hy ny)
    subst j
    exact packetBound (b.large i) d
  exact packetShort (b.large i) (le_of_not_gt long)

lemma focus (h : b.hop l r) (hc : b.loc i c) (close : s.near r c (b.H i))
    (long : s.err < (r:ℤ)-l) : s.delay l r c (b.H i) := by
  obtain ⟨j,y,hy,ny,d⟩ := packetLong h long
  obtain ⟨eqj,eqy⟩ := packetUnique hc hy close ny
  subst j
  subst y
  exact d
end ArrayPlan
namespace Size
variable {s : Size} {p r h Z Y : ℤ}

lemma affineError (a : s.ample h) : 100*(s.M*s.err) < h := by
  have hm : s.M ≤ s.M^2 := by nlinarith [s.mp]
  have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ s.err by have := s.ep; omega)
  unfold ample at a
  linarith

lemma affineSize (a : s.ample h) :
    2*(s.M*s.err) + s.M*(h+3*s.err) + s.err < s.D*h := by
  have hn : 0 ≤ h := by have := hp a; omega
  have hd := mul_le_mul_of_nonneg_right s.dm hn
  have hm := mul_le_mul_of_nonneg_right s.mp' hn
  linarith [affineError a, big a, hp a]

lemma steepCoefficient (a : s.ample h) {c : ℤ} (ne : c ≠ 0) (hr : |r| ≤ s.M)
    (hy : |Y| ≤ h+3*s.err) (hs : |c*Z-r*Y| ≤ 2*(s.M*s.err))
    (hz : s.D*h-s.err ≤ Z) : False := by
  have hc : 1 ≤ |c| := by have := abs_pos.mpr ne; omega
  have hy' : |r*Y| ≤ s.M*(h+3*s.err) := by
    rw [abs_mul]
    exact mul_le_mul hr hy (abs_nonneg _) (by have := s.mp; omega)
  have up : Z ≤ 2*(s.M*s.err) + s.M*(h+3*s.err) := by
    calc
      Z ≤ |Z| := le_abs_self _
      _ = 1 * |Z| := by rw [one_mul]
      _ ≤ |c| * |Z| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = |c*Z-r*Y+r*Y| := by rw [sub_add_cancel, abs_mul]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs hy')
  have := affineSize a
  omega

lemma missImpossible (big : s.ample h) (p1 : 1 ≤ p) (_pm : p ≤ s.M) (rm : |r| ≤ s.M)
    (pulse : s.openAt Y 0 h) (slope : |(p+r)*Z-r*Y| ≤ s.M*s.err)
    (edge : s.D*h-s.err ≤ Z) (_endpt : Z ≤ s.D*h+s.err)
    (lo : -h-3*s.err ≤ Y) (hi : Y < s.D*h) : False := by
  have pos := hp big
  have ep := s.ep
  have yl : Y ≤ -h := by unfold openAt at pulse; omega
  by_cases zero : p+r=0
  · have hr : 1 ≤ |r| := by
      rw [abs_of_nonpos (show r ≤ 0 by omega)]
      omega
    have hy : h ≤ |Y| := by
      rw [abs_of_nonpos (show Y ≤ 0 by omega)]
      omega
    have low := mul_le_mul_of_nonneg_right hr (abs_nonneg Y)
    rw [zero, zero_mul, zero_sub, abs_neg, abs_mul] at slope
    have := affineError big
    omega
  · have hy : |Y| ≤ h+3*s.err := abs_le.mpr (by omega)
    refine steepCoefficient big zero rm hy ?_ edge
    have := abs_nonneg ((p+r)*Z-r*Y)
    omega

lemma lateImpossible (big : s.ample h) (p1 : 1 ≤ p) (_pm : p ≤ s.M) (rm : |r| ≤ s.M)
    (less : r < p) (slope : |p*Z-r*Y| ≤ 2*s.M*s.err)
    (order : Y ≤ Z) (edge : s.D*h-s.err ≤ Z) (lo : -h-3*s.err ≤ Y) : False := by
  have up : (p-r)*Y ≤ 2*(s.M*s.err) := by
    have hmul := mul_nonneg (show 0 ≤ p by omega) (sub_nonneg.mpr order)
    linarith [(abs_le.mp slope).2]
  have pos := hp big
  have ep := s.ep
  have bound : Y ≤ h := by
    by_contra! bad
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ p-r by omega) (show 0 ≤ Y by omega)
    have := affineError big
    omega
  have hy : |Y| ≤ h+3*s.err := abs_le.mpr (by omega)
  refine steepCoefficient big (show p ≠ 0 by omega) rm hy ?_ edge
  linarith

lemma shortImpossible (big : s.ample h) (_p1 : 1 ≤ p) (pm : p ≤ s.M) (rm : |r| ≤ s.M)
    (less : r < p) (slope : |p*Z-r*Y| ≤ 2*s.M*s.err)
    {X : ℤ} (pulse : s.openAt X 0 h) (lo : Y ≤ X) (hi : X ≤ Z)
    (small : 10*s.M*(Z-Y) ≤ h) : False := by
  have dz : 0 ≤ Z-Y := by omega
  have py := mul_le_mul_of_nonneg_right pm dz
  have rz := mul_le_mul_of_nonneg_right (abs_le.mp rm).1 dz
  have fee := affineError big
  have pos := hp big
  have yl : -h < (p-r)*Y := by linarith [(abs_le.mp slope).1]
  have zu : (p-r)*Z < h := by linarith [(abs_le.mp slope).2]
  have pr : 1 ≤ p-r := by omega
  unfold openAt at pulse
  rcases pulse with left | right
  · have := mul_le_mul_of_nonpos_right pr (show Y ≤ 0 by omega)
    omega
  · have high := dh big
    have := mul_le_mul_of_nonneg_right pr (show 0 ≤ Z by omega)
    omega
end Size

namespace Size
variable {s : Size} {H h j p r z y q x u v w : ℤ}

lemma trBound (a b : ℤ) : |a-b| ≤ |a|+|b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

lemma demote (p1 : 1 ≤ p) : |z| ≤ |p*z| := by
  rw [abs_mul,abs_of_pos (by omega : 0<p)]
  nlinarith [abs_nonneg z]

lemma mscale (m : |p| ≤ s.M) (x0 : 0 ≤ x) : |p*x| ≤ s.M*x := by
  rw [abs_mul,abs_of_nonneg x0]
  exact mul_le_mul_of_nonneg_right m x0

lemma project (pg : 1 ≤ p) (rm : |r| ≤ s.M) (q0 : 0 ≤ q)
    (fit : |p*z+r*q| ≤ s.M*s.err) : |z| ≤ s.M*(q+2*s.err) := by
  have ha := trBound (p*z+r*q) (r*q)
  rw [add_sub_cancel_right] at ha
  have me : 0 ≤ s.M*s.err := by have := s.mp; have := s.ep; positivity
  linarith only [fit,ha,mscale rm q0,demote (z:=z) pg,me]

lemma reaches (hs : s.ample h) (q0 : 0 ≤ q) (qs : q ≤ 6*s.D*h)
    (proj : |z| ≤ s.M*(q+2*s.err)) (out : |y-z| ≤ q+s.err) :
    |y| ≤ s.radius h := by
  have dh := dh hs
  have hh := big hs
  have qa := mul_le_mul_of_nonneg_left (show q+2*s.err ≤ 7*(s.D*h) by linarith [s.ep])
    (show 0 ≤ s.M by have := s.mp; omega)
  have ha := abs_add_le (y-z) z
  rw [sub_add_cancel] at ha
  have h₁ := mul_le_mul_of_nonneg_right (show s.M ≤ s.M^2 by nlinarith [s.mp])
    (show 0 ≤ s.D*h by have := s.ep; omega)
  have h₂ := room hs
  unfold radius at *
  linarith

lemma falls (hs : s.ample h) (fa : s.far H h) : h < H := by
  have := room hs
  have := dh hs
  have := hp hs
  unfold far at fa
  omega

lemma scaled (hs : s.ample h) (fa : s.far H h)
    (short : z ≤ s.err+2*s.D*h) : 10*s.M*z ≤ H := by
  have hh := big hs
  have dd := dh hs
  have me := s.mp
  have a := mul_le_mul_of_nonneg_left (show z ≤ 3*(s.D*h) by linarith [s.ep]) (show 0 ≤ s.M by omega)
  have b := mul_le_mul_of_nonneg_right (show s.M ≤ s.M^2 by nlinarith)
    (show 0 ≤ s.D*h by have := s.ep; omega)
  have c := room hs
  unfold far radius at *
  linarith [s.ep]

lemma secondary (large : s.ample H) (p1 : 1 ≤ p) (pm : p ≤ s.M) (rm : |r| ≤ s.M)
    (q0 : 0 ≤ q) (yz : y ≤ z)
    (slope : |p*z+r*q| ≤ s.M*s.err) (onset : s.D*H ≤ y+q) (last : y+q ≤ s.D*H+s.err) :
    r < p ∧ ∃ k : ℤ, |k| ≤ s.M*s.D ∧
      |p*(z-k*H)-r*(y-k*H)| ≤ 2*s.M*s.err := by
  have mp := s.mp
  have dp := s.dp
  have ep := s.ep
  have mh := dh large
  have hl := hp large
  have ee : s.M*s.err < H := by
    have a := affineError large
    omega
  have lt : r < p := by
    by_contra! bad
    have u := (abs_le.mp slope).2
    have t := mul_le_mul_of_nonneg_right bad q0
    have l := mul_le_mul_of_nonneg_left (show s.D*H ≤ z+q by omega)
      (show 0 ≤ p by omega)
    have k := mul_le_mul_of_nonneg_right p1 (show 0 ≤ s.D*H by omega)
    linarith
  have rr := abs_le.mp rm
  obtain ⟨m,hm⟩ := s.div (p-r) (by omega) (by omega)
  have ma : 0 ≤ m := by
    by_contra! bad
    have := mul_neg_of_pos_of_neg (show 0 < p-r by omega) bad
    omega
  have ml : m ≤ s.D := by nlinarith
  refine ⟨lt,-r*m,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg ma]
    exact mul_le_mul rm ml ma (by omega)
  have key : p*(z- -r*m*H)-r*(y- -r*m*H) = p*z+r*q-r*(y+q-s.D*H) := by
    rw [hm]; ring
  rw [key]
  have sc := mscale rm (show 0 ≤ y+q-s.D*H by omega)
  have up := mul_le_mul_of_nonneg_left (show y+q-s.D*H ≤ s.err by omega)
    (show 0 ≤ s.M by omega)
  linarith only [slope,sc,up,trBound (p*z+r*q) (r*(y+q-s.D*H))]

lemma around (hs : s.ample h) (_p1 : 1 ≤ p) (_pm : p ≤ s.M) (rm : |r| ≤ s.M)
    (less : r < p) (slope : |p*z-r*y| ≤ 2*s.M*s.err) (yz : y ≤ z)
    (short : z-y ≤ 4*s.D*h) {i : ℤ} (lo : y ≤ i) (hi : i ≤ z+s.err) :
    |i| ≤ s.radius h := by
  have sc := mscale rm (show 0 ≤ z-y by omega)
  have ha := trBound (p*z-r*y) (r*(z-y))
  rw [show p*z-r*y-r*(z-y)=(p-r)*z by ring] at ha
  have dm := demote (z:=z) (show 1 ≤ p-r by omega)
  exact reaches (z:=z) (q:=z-y) hs (by omega) (by linarith [dh hs,hp hs])
    (by linarith only [sc,ha,dm,slope]) (by have := s.ep; rw [abs_le]; omega)

lemma central (hs : s.ample h) (gap : s.far H h) (pg : 1 ≤ p)
    (rm : |r| ≤ s.M) (slope : |p*z+r*q| ≤ s.M*s.err)
    (q0 : 0 ≤ q) (bound : q ≤ 5*s.D*h) : -H < z ∧ z < H := by
  have := project pg rm q0 slope
  have hh := big hs
  have dd := dh hs
  have m := s.mp
  have a := mul_le_mul_of_nonneg_left (show q+2*s.err ≤ 7*(s.D*h) by linarith [s.ep])
    (show 0 ≤ s.M by omega)
  have b := mul_le_mul_of_nonneg_right (show s.M ≤ s.M^2 by nlinarith)
    (show 0 ≤ s.D*h by have := s.ep; omega)
  have c := room hs
  unfold far radius at *
  have : |z| < H := by linarith
  exact abs_lt.mp this

lemma few (hs : s.ample h) (q0 : 0 ≤ q) (pg : 1 ≤ p)
    (rm : |r| ≤ s.M) (slope : |p*z+r*q| ≤ s.M*s.err)
    (pulse : s.openAt y 0 h) (diff : z-y=q) : 4*s.err < q := by
  by_contra! small
  have proj := project pg rm q0 slope
  have he := affineError hs
  have ee := big hs
  have := dh hs
  have hh := mul_le_mul_of_nonneg_left (show q+2*s.err ≤ 6*s.err by omega)
    (show 0 ≤ s.M by have := s.mp; omega)
  have : |z| ≤ 6*(s.M*s.err) := by linarith only [proj,hh]
  have := abs_le.mp this
  unfold openAt at pulse
  omega

lemma tiny (hs : s.ample h) (_lag : 0 ≤ z) (small : z ≤ 2*s.err) :
    10*s.M*z ≤ h := by
  have hh := affineError hs
  have := mul_le_mul_of_nonneg_left small (show 0 ≤ s.M by have := s.mp; omega)
  linarith [s.ep,big hs]

lemma reachWindow (hs : s.ample h) (pg : 1 ≤ p) (rm : |r| ≤ s.M) (q0 : 0 ≤ q)
    (qs : q ≤ 6*s.D*h) (fit : |p*z+r*q| ≤ s.M*s.err)
    (out : |y-z| ≤ q+s.err) : |y| ≤ s.radius h :=
  reaches hs q0 qs (project pg rm q0 fit) out

end Size

namespace ArrayPlan
open GateWidth.PulsePacking
variable {s : Size} {b : ArrayPlan s} {g : Probe} {e P R : ℕ} {i l f : b.Row} {p r : ℤ}

lemma toHop {l t : ℕ} {bit : Bool}
    (one : scan (fun z => (b.on z ↔ bit=true)) l t) : b.hop l t := by
  refine ⟨one.1,?_⟩
  intro u lo hi hits
  have kp := s.kp
  have eq := hits 0 (by omega)
  simp only [mul_zero,add_zero] at eq
  exact one.2.2 u lo (by omega) (eq.trans one.2.1)

structure Schedule (b : ArrayPlan s) (e : ℕ) (g : Probe) (i l f : b.Row) (p r : ℤ) : Prop where
  center : b.a l=b.a i+e
  prior : s.far (b.H i) (b.H l)
  sizes : b.H f ≤ b.H l
  last : (f=l ∧ (g.W:ℤ)-g.A ≤ s.err) ∨ s.far (b.H l) (b.H f)
  offsets : ∀ k : ℤ, |k| ≤ s.M*s.D → b.loc l (b.a l+k*b.H i)
  pg : 1 ≤ p
  pm : p ≤ s.M
  rm : |r| ≤ s.M
  fit : |p*(g.A-b.a i)+r*((e:ℤ)-g.δ)| ≤ s.M*s.err
  final : |(g.W:ℤ)+e-b.a f| ≤ s.M*((e:ℤ)-g.δ+2*s.err)

structure Track (b : ArrayPlan s) (e : ℕ) (g : Probe) (P R : ℕ) : Prop where
  aw : g.A < g.W
  one : scan (fun z => (b.on z ↔ g.pol=true)) g.A P
  two : scan (fun z => (b.on z ↔ g.pol=true)) (P+g.δ) R
  diff : R-(P+g.δ) ≠ P-g.A
  cap : R ≤ g.A+e
  three : b.hop (R+(g.W-g.A)) (g.W+e)

structure Times (e : ℕ) (g : Probe) (P R : ℕ) (x u v q : ℤ) : Prop where
  xeq : (P:ℤ)-g.A=x
  ueq : (R:ℤ)-((P:ℤ)+g.δ)=u
  veq : (g.W:ℤ)+e-(R+((g.W:ℤ)-g.A))=v
  qeq : (e:ℤ)-g.δ=q
  xn : 0 ≤ x
  un : 0 ≤ u
  vn : 0 ≤ v
  sum : x+u+v=q

variable {x u v q : ℤ}
lemma restrict (tr : Track b e g P R) (sc : Schedule b e g i l f p r)
    (t : Times e g P R x u v q) :
    u ≤ 2*s.D*b.H l ∧ v ≤ 2*s.D*b.H f ∧
      s.near P (b.a i) (b.H i) := by
  have h₁ := toHop tr.one
  have h₂ := toHop tr.two
  have h₃ := tr.three
  have aw := tr.aw
  have hP := coarse h₁
  have hR := coarse h₂
  have hT := coarse h₃
  unfold Size.bound at hP hR hT
  push_cast [Nat.cast_sub aw.le] at hP hR hT
  obtain ⟨xq,uq,vq,eq,xn,un,vn,sum⟩ := t
  have qn : 0 ≤ q := by omega
  have qs : q ≤ 6*s.D*b.H b.zero := by linarith only [hP,hR,hT,xq,uq,vq,sum]
  have sl := sc.fit
  have fl := sc.final
  rw [eq] at sl fl
  have ctr := sc.center
  have ep := s.ep
  have cl : s.near R (b.a l) (b.H b.zero) := by
    exact Size.reachWindow (b.large _) sc.pg sc.rm qn qs sl (by rw [abs_le]; omega)
  have cf : s.near (↑(g.W+e) : ℤ) (b.a f) (b.H b.zero) := by
    unfold Size.near
    push_cast
    exact Size.reaches (b.large _) qn qs fl (by rw [abs_le]; omega)
  have rr := localBound h₂ cl
  have tt := localBound h₃ cf
  unfold Size.bound at rr tt
  push_cast [Nat.cast_sub aw.le] at rr tt
  have ru : u ≤ 2*s.D*b.H l := by omega
  have tv : v ≤ 2*s.D*b.H f := by omega
  have ep' := s.ep
  have hk := Size.dh (b.large l)
  have dd := mul_le_mul_of_nonneg_left sc.sizes (show 0 ≤ s.D by have := s.dp; omega)
  have oo := Size.falls (b.large l) sc.prior
  have dl := mul_le_mul_of_nonneg_left oo.le (show 0 ≤ s.D by have := s.dp; omega)
  have side : s.near P (b.a i) (b.H b.zero) := by
    exact Size.reachWindow (b.large _) sc.pg sc.rm qn qs sl (by rw [abs_le]; omega)
  have bd := localBound h₁ side
  unfold Size.bound at bd
  have qz : q ≤ 6*s.D*b.H i := by linarith only [xq,sum,bd,ru,tv,dd,dl]
  exact ⟨ru,tv,Size.reachWindow (b.large _) sc.pg sc.rm qn qz sl (by rw [abs_le]; omega)⟩

lemma tailDelay (tr : Track b e g P R) (t : Times e g P R x u v q)
    {c : ℤ} (hc : b.loc l c) (near : |(g.W:ℤ)+e-c| ≤ s.radius (b.H l))
    (lg : s.err < v) :
    s.delay (R+((g.W:ℤ)-g.A)) (g.W+e) c (b.H l) := by
  have aw := tr.aw
  have veq := t.veq
  have hf := focus tr.three hc (by unfold Size.near; push_cast; exact near) (by omega)
  push_cast [Nat.cast_sub aw.le] at hf
  exact hf

lemma darkStart (tr : Track b e g P R) (sc : Schedule b e g i l f p r)
    (t : Times e g P R x u v q)
    (us : u ≤ 2*s.D*b.H l) (vs : v ≤ 2*s.D*b.H f) (short : x ≤ s.err) : False := by
  have ap := tr.one.1
  have pr := tr.two.1
  have aw := tr.aw
  have d := tr.diff
  have ep := s.ep
  have ctr := sc.center
  have ht := b.large l
  have ht' := b.large f
  have hd := Size.dh ht
  have he := Size.big ht
  have dd := mul_le_mul_of_nonneg_left sc.sizes (show 0 ≤ s.D by have := s.dp; omega)
  have h := t.qeq
  have sl := sc.fit
  rw [h] at sl
  have qpos : 0 ≤ q := by have := t.sum; have := t.xn; have := t.un; have := t.vn; omega
  have qb : q ≤ 5*s.D*b.H l := by have := t.sum; linarith
  have inn := Size.central ht sc.prior sc.pg sc.rm sl qpos qb
  have no : ¬b.on g.A := by
    intro hit
    have := hit.2 i _ (b.main i)
    have dh := Size.dh (b.large i)
    unfold Size.openAt at *
    omega
  have pn : ¬g.pol=true := by
    intro pol
    have bit := tr.one.2.1.mpr pol
    have tip := bit.2 i _ (b.main i)
    have dd' := Size.dh (b.large i)
    have fa := sc.prior
    have xq := t.xeq
    have inside : |(P:ℤ)-b.a i| ≤ s.radius (b.H l) :=
      Size.reachWindow ht sc.pg sc.rm qpos (by linarith) sl (by rw [abs_le]; omega)
    unfold Size.far at fa
    unfold Size.openAt at tip
    have := abs_le.mp inside
    omega
  have eq : P=g.A := by
    by_contra ne
    exact tr.one.2.2 g.A le_rfl (by omega) ⟨fun on => False.elim (no on),fun a => False.elim (pn a)⟩
  have pre : b.on (P+g.δ) := by
    by_contra miss
    exact tr.two.2.2 _ le_rfl (by omega)
      ⟨fun yes => False.elim (miss yes),fun a => False.elim (pn a)⟩
  have bit := pre.2 l _ (b.main l)
  push_cast at bit
  have hit : s.openAt ((P:ℤ)+g.δ-b.a l) 0 (b.H l) := by
    unfold Size.openAt at *
    omega
  have delay : u ≤ s.err := by
    have dark₂ := dark (toHop tr.two) (fun a => pn (tr.two.2.1.mp a))
    have := t.ueq
    omega
  have tt := t
  obtain ⟨xq,uq,vq,qe,xn,un,vn,sum⟩ := t
  have qt := Size.few ht qpos sc.pg sc.rm sl hit (by omega)
  rcases sc.last with ⟨same,wd⟩ | later
  · subst f
    have close : |(g.W:ℤ)+e-b.a l| ≤ s.radius (b.H l) :=
      Size.reachWindow ht sc.pg sc.rm qpos (by linarith) sl (by rw [abs_le]; omega)
    have zone := tailDelay tr tt (b.main l) close (by omega)
    unfold Size.delay at zone
    have fit : |(p+r)*((g.A:ℤ)-b.a i)-r*((P:ℤ)+g.δ-b.a l)| ≤ s.M*s.err := by
      rw [show (P:ℤ)+g.δ-b.a l=(g.A:ℤ)-b.a i-q by omega]
      rw [show (p+r)*((g.A:ℤ)-b.a i)-r*((g.A:ℤ)-b.a i-q)=p*(g.A-b.a i)+r*q by ring]
      exact sl
    exact Size.missImpossible ht sc.pg sc.pm sc.rm hit fit
      (by omega) (by omega) (by omega) (by omega)
  · have pl := Size.project sc.pg sc.rm qpos sl
    have hlow := Size.dh ht'
    have e' := Size.big ht'
    have qsmall : q ≤ 5*s.D*b.H f := by linarith
    have inside : |(P:ℤ)+g.δ-b.a l| ≤ s.radius (b.H f) :=
      Size.reachWindow ht' sc.pg sc.rm qpos (by linarith) sl (by rw [abs_le]; omega)
    unfold Size.far at later
    unfold Size.openAt at hit
    have := abs_le.mp inside
    omega

lemma brightStart (tr : Track b e g P R) (sc : Schedule b e g i l f p r)
    (t : Times e g P R x u v q)
    (us : u ≤ 2*s.D*b.H l) (vs : v ≤ 2*s.D*b.H f) (close : s.near P (b.a i) (b.H i))
    (long : s.err < x) : False := by
  have aw := tr.aw
  have ep := s.ep
  have ctr := sc.center
  have ht := b.large l
  have hd := Size.dh ht
  have he := Size.big ht
  have dd := mul_le_mul_of_nonneg_left sc.sizes (show 0 ≤ s.D by have := s.dp; omega)
  have sl := sc.fit
  have tt := t
  obtain ⟨xq,uq,vq,qe,xn,un,vn,sum⟩ := t
  rw [qe] at sl
  have h₁ := toHop tr.one
  have h₂ := toHop tr.two
  have pg := focus h₁ (b.main i) close (by omega)
  unfold Size.delay at pg
  have yes : b.on P := by
    by_contra no
    have := dark h₁ no
    omega
  have onR := tr.two.2.1.mpr (tr.one.2.1.mp yes)
  obtain ⟨lt,k,km,est⟩ := Size.secondary (b.large i) sc.pg sc.pm sc.rm
    (show 0 ≤ q by omega)
    (show (P:ℤ)+g.δ-b.a l ≤ (g.A:ℤ)-b.a i by omega) sl (by omega) (by omega)
  let c := b.a l + k*b.H i
  let Z := (g.A:ℤ)+e-c
  let Y := (P:ℤ)+g.δ-c
  have c1 := sc.offsets k km
  have est' : |p*Z-r*Y| ≤ 2*s.M*s.err := by
    rw [show Z=(g.A:ℤ)-b.a i-k*b.H i by unfold Z c; omega,
        show Y=(P:ℤ)+g.δ-b.a l-k*b.H i by unfold Y c; omega]
    exact est
  have span : Z-Y=u+v ∧ Y+u=R-c ∧ Z+((g.W:ℤ)-g.A)=(g.W:ℤ)+e-c := by unfold Z Y; omega
  have len : Z-Y ≤ 4*s.D*b.H l := by linarith only [span.1,us,vs,dd]
  have cl : s.near R c (b.H l) :=
    Size.around ht sc.pg sc.pm sc.rm lt est' (by omega) len (by omega) (by omega)
  have pass : u ≤ s.err := by
    by_contra! bad
    have scan := focus h₂ c1 cl (by omega)
    unfold Size.delay at scan
    unfold Y at *
    unfold c at *
    exact Size.lateImpossible ht sc.pg sc.pm sc.rm lt est' (by omega) (by omega) (by omega)
  have lit : s.openAt ((R:ℤ)-c) 0 (b.H l) := by
    have o := onR.2 l _ c1
    unfold Size.openAt at *
    unfold c at *
    omega
  by_cases late : v ≤ s.err
  · exact Size.shortImpossible ht sc.pg sc.pm sc.rm lt est' lit (by omega) (by omega)
      (Size.tiny ht (by omega) (by omega))
  rcases sc.last with ⟨same,wd⟩ | later
  · subst f
    have ch : |(g.W:ℤ)+e-c| ≤ s.radius (b.H l) :=
      Size.around ht sc.pg sc.pm sc.rm lt est' (by omega) len (by omega) (by omega)
    have scn := tailDelay tr tt c1 ch (by omega)
    unfold Size.delay at scn
    unfold Y at *
    unfold c at *
    exact Size.lateImpossible ht sc.pg sc.pm sc.rm lt est' (by omega) (by omega) (by omega)
  · exact Size.shortImpossible ht sc.pg sc.pm sc.rm lt est' lit (by omega) (by omega)
      (Size.scaled (b.large f) later (by omega))

lemma shield (sc : Schedule b e g i l f p r) : ¬b.catches e g := by
  rintro ⟨aw,_,P,R,h₁,h₂,diff,cap,final⟩
  have hh := h₁.1
  have hn := h₂.1
  have tr : Track b e g P R := ⟨aw,h₁,h₂,diff,cap,by exact ⟨by omega,final⟩⟩
  have ts : Times e g P R ((P:ℤ)-g.A) ((R:ℤ)-((P:ℤ)+g.δ)) ((g.A:ℤ)+e-R) ((e:ℤ)-g.δ) := by
    constructor <;> omega
  obtain ⟨uu,vv,cl⟩ := restrict tr sc ts
  rcases le_or_gt ((P:ℤ)-g.A) s.err with short | long
  · exact darkStart tr sc ts uu vv short
  exact brightStart tr sc ts uu vv cl long

end ArrayPlan

namespace ArrayPlan
variable {s : Size} {b : ArrayPlan s}
lemma frequent (b : ArrayPlan s) (B : ℕ) (cap : 2*s.D*b.H b.zero+10 ≤ (B:ℤ))
    (u : ℕ) : ∃ v, u ≤ v ∧ v < u+B ∧ b.on v := by
  classical
  let z := u+(1-u%2)
  have iz : u ≤ z ∧ z ≤ u+1 ∧ z%2=1 := by unfold z; omega
  have ht := Size.hp (b.large b.zero)
  have hd := Size.dh (b.large b.zero)
  rw [mul_assoc] at cap
  by_cases yes : b.on z
  · exact ⟨z,iz.1,by omega,yes⟩
  obtain ⟨i,c,hc,bad⟩ : ∃ i c, b.loc i c ∧ ¬s.openAt z c (b.H i) := by
    by_contra! no
    exact yes ⟨iz.2.2,no⟩
  unfold Size.openAt at bad
  let a := (c+s.D*b.H i).toNat
  let v := a+(1-a%2)
  have av : c+s.D*b.H i ≤ (v:ℤ) ∧ (v:ℤ) ≤ c+s.D*b.H i+1 ∧ v%2=1 := by
    unfold v a; omega
  have di := mul_le_mul_of_nonneg_left (b.top i) (show 0 ≤ s.D by have := s.dp; omega)
  have mi := b.top i
  refine ⟨v,by omega,by omega,av.2.2,?_⟩
  intro j y hy
  by_contra miss
  have eps := s.ep
  have hi := Size.hp (b.large i)
  have bi := Size.dh (b.large i)
  have close : s.near v c (b.H i) := packetNear (b:=b) (i:=i) (by omega) (by omega)
  have other : s.near v y (b.H j) := by
    unfold Size.openAt at miss
    exact packetNear (b:=b) (i:=j) (by omega) (by omega)
  obtain ⟨il,cy⟩ := packetUnique hc hy close other
  subst j
  subst y
  exact miss (Or.inr av.1)
end ArrayPlan

open GateWidth.PulsePacking

def outcome (F : ℕ → Prop) (K e : ℕ) (g : Probe) :=
  let test := fun z => (F z ↔ g.pol=true)
  g.A < g.W ∧ 0 < g.δ ∧
  ∃ P R, scan test g.A P ∧ scan test (P+g.δ) R ∧ R-(P+g.δ) ≠ P-g.A ∧
    R ≤ g.A+e ∧ permitted F K (R+(g.W-g.A)) (g.W+e)

def family (K t N L : ℕ) (M : ℤ) (g : Probe) :=
  let q := ((t*L:ℕ):ℤ)-g.δ
  ∃ i j : ℕ, i ≤ j ∧ j+t ≤ N ∧ (i=j → g.W ≤ g.A+K) ∧
    |(g.W:ℤ)-j*L| ≤ M*(q+K) ∧
    ∃ p r : ℤ, 1 ≤ p ∧ p ≤ M ∧ |r| ≤ M ∧ |p*((g.A:ℤ)-i*L)+r*q| ≤ M*K

lemma witness (s : Size) (t N : ℕ) (tp : 0 < t) :
    let B := Size.bill s.M s.D N*s.K
    ∀ L : ℕ, B ≤ L → ∃ F : ℕ → Prop,
      (∀ u, ∃ v, u ≤ v ∧ v < u+B ∧ F v) ∧ (∀ v, F v → v%2=1) ∧
      (∀ i ≤ N, ∀ z, i*L ≤ z+s.K → z ≤ i*L+s.K → ¬F z) ∧
      ∀ g, family s.K t N L s.M g → ¬outcome F s.K (t*L) g := by
  have build := s.grid t N tp
  intro B L lb
  obtain ⟨b,row,cap,base,sep,sites⟩ := build L lb
  refine ⟨b.on,b.frequent B cap,fun v hv => hv.1,?_,?_⟩
  · intro i hi z lo hi' on
    have := Size.big (b.large (row i))
    have ek : (s.K:ℤ) ≤ s.err := by unfold Size.err; omega
    have h := on.2 (row i) _ (b.main _)
    have hh := Size.hp (b.large (row i))
    have dh := Size.dh (b.large (row i))
    unfold Size.openAt at h
    rw [base i hi] at h
    have pc : (i:ℤ)*L=↑(i*L) := (Nat.cast_mul _ _).symm
    omega
  intro g test
  obtain ⟨i,j,ij,jn,adj,fin,p,r,pg,pm,rm,fit⟩ := test
  have level : s.far (b.H (row i)) (b.H (row (i+t))) := sep i (i+t) (by omega) (by omega)
  have cmp : j=i ∨ s.far (b.H (row (i+t))) (b.H (row (j+t))) := by
    rcases eq_or_lt_of_le ij with a|a
    · exact Or.inl a.symm
    exact Or.inr (sep _ _ (by omega) jn)
  have me := s.mp
  have ek : (s.K:ℤ) ≤ s.err := by unfold Size.err; omega
  apply ArrayPlan.shield (b:=b) (i:=row i) (l:=row (i+t)) (f:=row (j+t)) (p:=p) (r:=r)
  constructor
  · rw [base _ (by omega),base i (by omega),Nat.cast_add,Nat.cast_mul]
    ring
  · exact level
  · rcases cmp with h|a
    · subst j; exact le_rfl
    exact (Size.falls (b.large _) a).le
  · rcases cmp with h|a
    · subst j; exact Or.inl ⟨rfl,by have := adj rfl; omega⟩
    exact Or.inr a
  · exact sites i (by omega)
  · exact pg
  · exact pm
  · exact rm
  · rw [base i (by omega)]
    exact fit.trans (mul_le_mul_of_nonneg_left ek (by omega))
  · rw [base _ jn]
    rw [show (g.W:ℤ)+(↑(t*L) : ℤ)-↑(j+t)*↑L=(g.W:ℤ)-↑j*↑L by push_cast; ring]
    exact fin.trans (mul_le_mul_of_nonneg_left (by have := s.ep; omega) (by omega))

end GateWidth.Sieve

open GateWidth.Sieve in
theorem op_3013_affine_post_obstruction (t N M : ℕ)
    (tp : 0 < t) (mp : 2 ≤ M) :
    ∃ B : ℕ, ∀ K L : ℕ, 1 ≤ K → B*K ≤ L → ∃ F : ℕ → Prop,
      (∀ u, ∃ v, u ≤ v ∧ v < u+B*K ∧ F v) ∧ (∀ v, F v → v%2=1) ∧
      (∀ i ≤ N, ∀ z, i*L ≤ z+K → z ≤ i*L+K → ¬F z) ∧
      ∀ g, family K t N L M g → ¬outcome F K (t*L) g := by
  let D := (8*M)*(2*M).factorial
  have size : 8*M ≤ D := by
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have div : ∀ j : ℤ, 1 ≤ j → j ≤ 2*(M:ℤ) → j ∣ (D:ℤ) := by
    intro j one cap
    have hd := Nat.dvd_factorial (show 0 < j.toNat by omega) (show j.toNat ≤ 2*M by omega)
    have : (j.toNat:ℤ) ∣ (D:ℤ) := by
      exact_mod_cast (dvd_mul_of_dvd_right hd (8*M) : j.toNat ∣ D)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  refine ⟨Size.bill M D N,?_⟩
  intro K L kp lb
  exact witness ⟨K,M,D,kp,by omega,by omega,div⟩ t N tp L lb
