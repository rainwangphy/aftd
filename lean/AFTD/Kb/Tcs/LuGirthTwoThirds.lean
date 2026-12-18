import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonomialInflation
import AFTD.Kb.Tcs.LuDyadicCharacteristicGirth
import AFTD.Kb.Tcs.LuPowerSplitPair
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuGirthShiftCount
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_girth_two_thirds

Topic: graphs   Node: 0c2120e24817

Provenance: original. Related work: OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2209.01896 Theorem 2 and (36) for dyadic lifting. Experiments 66022 and 66030. Uses lu_power_split_pair, lu_parity_split_iff and the polynomial division of lu_girth_shift_count.

Let F be a finite field of odd characteristic p and order at least five. For all k≥2 and every positive integer R with k+4≤R³, the girth is at least k+4 and at most k+4+120pR². Taking the least such R gives a sublinear additive error of order k^(2/3) at fixed p.
-/

set_option maxHeartbeats 2500000
namespace LUInflate
open Polynomial LUCurve LUCount LUGap LUShift LUNil
variable {F : Type} [Field F] {h i : ℕ}

lemma path_good (h2 : (2:F)≠0) {P : F[X]} (g : good (h+1) P) : Path F h := by
  let B : F[X] := X^(2*h+1)
  let Y := subst2 0 P
  have hd : B.natDegree = 2*h+1 := natDegree_X_pow _
  have e : subst2 1 (X^h:F[X]) = B := by
    rw [subst2,pow_one,map_pow,expand_X,←pow_mul,←pow_succ']
  have hs : Sign (0+1) B ∧ Sign 0 Y := by
    rw [← e]; exact ⟨subst2_sign 1 _,subst2_sign 0 _⟩
  have q : splitTest B Y (2*h+1) := by
    rw [← e]
    apply (lu_parity_split_iff (show 0+1=1 from rfl) (Y:=P)
      (pow_ne_zero h (X_ne_zero (R:=F)))).mpr
    rw [pow_one,pow_zero,one_mul,←pow_succ',show (2*h+1+1)/2=h+1 by omega,
        show (2*h+1)/2=h by omega]
    exact g
  have hf : LUShift.Free B Y (2*h+1) := fun a b he =>
    q.2 a b (by omega) (by omega)
  have H : LUShift.Rel B Y (2*h+2) 0 B 0 :=
    ⟨low_of_deg (by omega),by intro _ _;simp,by simp⟩
  have H' : LUShift.Rel B Y (2*h+1) 1 (Y%B) 1 := by
    have d := degree_mod_lt Y (show B≠0 from pow_ne_zero _ X_ne_zero)
    rw [show B.degree=↑(2*h+1) from degree_X_pow _] at d
    refine ⟨(degree_lt_iff_coeff_zero _ _).mp d,?_,?_
      ⟩
    · intro i hi; simp [coeff_one,show i ≠ 0 by omega]
    exact ⟨-(Y/B),by linear_combination EuclideanDomain.div_add_mod Y B⟩
  obtain ⟨u,z,hu,h0,hz,hb,_⟩ := LUShift.divide h2 hs hf (2*h) 0 rfl B 0 (Y%B) 1 H H'
    (by simp [B]) (by simp)
  exact ⟨u,z,hu,h0,hz,hb⟩

def Ready (F : Type) [Field F] (h : ℕ) : Prop :=
  h=0 ∨ (1≤h ∧ ∃ i ≤ 1, family F (h+1) i)

lemma extract (t : F) (ht : ∀ j : ℕ, j≤2 → t ≠ (j:F))
    (s : Ready F h) : ∃ P : F[X], good (h+1) P ∧ P.coeff 0=1 := by
  rcases s with rfl|⟨hh,i,hi,hf⟩
  · exact ⟨1,seed,coeff_one_zero⟩
  exact realize (by omega) hf t (fun j hj => ht j (by omega))

lemma child (t : F) (ht : ∀ j : ℕ, j≤2 → t ≠ (j:F))
    (s : Ready F h) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : Ready F (4*h+i) := by
  refine .inr ⟨by omega,?_⟩
  have a := restart _ (extract t ht s)
  have b : family F (h+h+1+1) 0 := by convert a using 1; omega
  interval_cases i
  · refine ⟨0,by omega,?_⟩
    rw [show 4*h+1+1=h+h+1+(h+h+1) by omega]
    apply restart
    rcases s with rfl|⟨hh,j,hj,hf⟩
    · exact ⟨1,seed,coeff_one_zero⟩
    exact realize (by omega) (grow _ j hh hf) t (fun l hl => ht l (by omega))
  · refine ⟨1,by omega,?_⟩
    rw [show 4*h+2+1=(h+h+1)+(h+h+1)+1 by omega]
    exact grow _ 0 (by omega) b
  · refine ⟨0,by omega,?_⟩
    rw [show 4*h+3+1=(h+h+1+1)+(h+h+1+1) by omega]
    exact restart _ (realize (by omega) b t (fun l hl => ht l (by omega)))

end LUInflate

set_option maxHeartbeats 2400000
namespace LUInflate

lemma choose3 (l r : ℕ → ℕ) {y x : ℕ}
    (lo : y*l 1 ≤ x) (hi : x ≤ y*r 3) (ovlp : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → l (i+1) ≤ r i) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ y*l i ≤ x ∧ x ≤ y*r i := by
  by_cases a : x ≤ y*r 1
  · exact ⟨1,le_rfl,by decide,lo,a⟩
  by_cases b : x ≤ y*r 2
  · exact ⟨2,by decide,by decide,(Nat.mul_le_mul_left y (ovlp 1 le_rfl (by decide))).trans
      (le_of_not_ge a),b⟩
  exact ⟨3,by decide,le_rfl,(Nat.mul_le_mul_left y (ovlp 2 (by decide) le_rfl)).trans
    (le_of_not_ge b),hi⟩

def floorProd (a b : ℕ) := (3*a+1)*(3*b+1)
def ceilProd (a b : ℕ) := 9*(a+1)*(b+1)

lemma cover {a b x y : ℕ} (ab : a ≤ b) (ba : b ≤ 6*a+1)
    (lo : y*16*floorProd a b ≤ x) (hi : x ≤ y*16*ceilProd a b) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ 1 ≤ j ∧ j ≤ 3 ∧
      y*floorProd (4*a+i) (4*b+j) ≤ x ∧ x ≤ y*ceilProd (4*a+i) (4*b+j) := by
  have u := choose3 (fun i => floorProd (4*a+i) (4*b+1))
    (fun i => ceilProd (4*a+i) (4*b+3)) (y:=y) (x:=x)
    (by convert lo using 1;unfold floorProd;ring)
    (by convert hi using 1;unfold ceilProd;ring) (by
      intro i il ih; unfold floorProd ceilProd; nlinarith)
  obtain ⟨i,il,ih,al,ah⟩ := u
  obtain ⟨j,jl,jh,bl,bh⟩ := choose3 (fun j => floorProd (4*a+i) (4*b+j))
    (fun j => ceilProd (4*a+i) (4*b+j)) al ah (by
      intro j jl jh; unfold floorProd ceilProd; nlinarith)
  exact ⟨i,j,il,ih,jl,jh,bl,bh⟩

lemma grid {F : Type} [Field F] (t : F) (ht : ∀ j : ℕ, j ≤ 2 → t ≠ (j:F))
    (r x y : ℕ) (lo : y*16^r ≤ x) (hi : x ≤ y*16^r*18) :
    ∃ a b : ℕ, Ready F a ∧ Ready F b ∧ a ≤ b ∧ b ≤ 6*a+1 ∧ b+1 ≤ 2*4^r ∧
      y*floorProd a b ≤ x ∧ x ≤ y*ceilProd a b := by
  induction r generalizing y with
  | zero =>
    have z : Ready F 0 := .inl rfl
    have o : Ready F 1 := child t ht z 1 (by decide) (by decide)
    simp only [pow_zero,mul_one] at lo hi
    by_cases e : x ≤ y*9
    · exact ⟨0,0,z,z,by decide,by decide,by decide,by simpa [floorProd] using lo,e⟩
    exact ⟨0,1,z,o,by decide,by decide,by decide,by change y*4 ≤ x;omega,hi⟩
  | succ r ih =>
    rw [pow_succ' 16 r,←mul_assoc] at lo hi
    obtain ⟨a,b,ha,hb,ab,ba,bb,l,h⟩ := ih (y*16) lo hi
    obtain ⟨i,j,il,iu,jl,ju,l',h'⟩ := cover ab ba l h
    have ai := child t ht ha i il iu
    have bj := child t ht hb j jl ju
    rw [pow_succ 4 r]
    rcases le_total (4*a+i) (4*b+j) with u|u
    · exact ⟨_,_,ai,bj,u,by omega,by omega,l',h'⟩
    refine ⟨_,_,bj,ai,u,by omega,by omega,?_,?_⟩
    · unfold floorProd;rw [mul_comm (3*(4*b+j)+1)];exact l'
    · unfold ceilProd at h' ⊢;rw [mul_right_comm];exact h'
end LUInflate

set_option maxHeartbeats 2400000
namespace LUInflate

lemma nextPower {R p : ℕ} (hr : 0<R) (pp : p.Prime) :
    ∃ j : ℕ, R < p^j ∧ p^j ≤ p*R := by
  refine ⟨Nat.log p R+1,Nat.lt_pow_succ_log_self pp.one_lt R,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hr.ne')

lemma grid_scale {w R x : ℕ} (hr : 0<R) (hw : 8*R ≤ w) (hs : w ≤ 9*x)
    (hx : x ≤ R^3) : ∃ r : ℕ, w*16^r ≤ 9*x ∧ 9*x ≤ w*16^r*18 ∧ 4^r ≤ 2*R := by
  have wp : 0<w := by omega
  let r := Nat.log 16 (9*x/w)
  have l : w*16^r ≤ 9*x := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le wp).mp (Nat.pow_log_le_self _ (Nat.div_pos hs wp).ne')
  have h : 9*x < 16^(r+1)*w := (Nat.div_lt_iff_lt_mul wp).mp
    (Nat.lt_pow_succ_log_self (by decide : 1<16) _)
  refine ⟨r,l,?_,?_⟩
  · rw [pow_succ] at h;nlinarith
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [← pow_mul,Nat.mul_comm r, pow_mul,show 4^2=(16:ℕ) by decide]
    nlinarith [Nat.mul_le_mul_right (16^r) hw,show 0 ≤ R^3 by omega]

lemma mesh {F : Type} [Field F] (t : F) (ht : ∀ j : ℕ, j ≤ 2 → t ≠ (j:F))
    {x p R P : ℕ} (hr : 0<R) (hx : x ≤ R^3) (pp : p.Prime) (ll : R < P) (hh : P ≤ p*R) :
    ∃ a b : ℕ, Ready F a ∧ Ready F b ∧ x ≤ 8*(P-1)*(a+1)*(b+1) ∧
      8*P*(a+1)*(b+1) ≤ x+120*p*R^2 := by
  have pr := pp.two_le
  have he : 1 ≤ R := hr
  have ne : P-1+1=P := by omega
  by_cases hs : 8*(P-1) ≤ 9*x
  · obtain ⟨r,l,h,m⟩ := grid_scale hr (w:=8*(P-1)) (by omega) hs hx
    obtain ⟨a,b,ha,hb,ab,ba,bb,lo,hi⟩ := grid t ht r _ _ l h
    refine ⟨a,b,ha,hb,?_,?_⟩
    · unfold ceilProd at hi
      nlinarith
    have ra : a+1 ≤ 4*R := by omega
    have rb : b+1 ≤ 4*R := by omega
    have small : ceilProd a b ≤ floorProd a b + 48*R := by
      unfold ceilProd floorProd;nlinarith
    have e := (Nat.mul_le_mul_left (8*(P-1)) small).trans
      (show 8*(P-1)*(floorProd a b+48*R) ≤ 9*x+8*(p*R)*(48*R) by
        rw [mul_add]
        exact Nat.add_le_add lo (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
    unfold ceilProd at e
    have v : 8*(P-1)*(a+1)*(b+1)+8*(a+1)*(b+1)=8*P*(a+1)*(b+1) := by
      conv => rhs;rw [←ne]
      ring
    nlinarith [Nat.mul_le_mul ra rb,Nat.mul_le_mul_right (R^2) pr]
  refine ⟨0,0,.inl rfl,.inl rfl,by simp only [zero_add,mul_one];omega,?_⟩
  simp only [zero_add,mul_one]
  nlinarith [Nat.mul_le_mul_left (p*R) he]

end LUInflate

namespace LUInflate
open Polynomial

lemma odd_char {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (hp : p≠2) :
    (2:F) ≠ 0 := by
  intro h
  have d := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
  exact hp ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left (Fact.out : p.Prime).ne_one)

lemma realize_walk (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {a b j k : ℕ} (hk : 2≤k) (u : Path F a) (v : Path F b)
    (l : k+4 ≤ 8*(p^j-1)*(a+1)*(b+1)) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ 8*p^j*(a+1)*(b+1) := by
  obtain ⟨w,hw,nw,dw⟩ := initial F p j
  have pos : 0 < p^j := pow_pos (Fact.out : Nat.Prime p).pos _
  obtain ⟨y,hy,ny,dy⟩ := lu_monomial_inflation u w (p^j-1) (by rw [hw]; exact even_two_mul _)
    nw (by rw [Nat.sub_add_cancel pos];exact dw)
  obtain ⟨z,hz,nz,dz⟩ := lu_monomial_inflation v y _ (by rw [hy,mul_assoc];exact even_two_mul _) ny dy
  have len : z.length=8*p^j*(a+1)*(b+1) := by rw [hz,hy,hw];ring
  have non : z ≠ [] := by
    apply List.length_pos_iff.mp
    rw [len];positivity
  have hu := lu_transfer_cycle_bound F k _ hk (by nlinarith) z non nz dz
  rw [len] at hu
  have low := lazebnik_ustimenko_lambda_graph_egirth_lower_bound F k hk
  have below : ((k+4:ℕ):ℕ∞) ≤ (lazebnik_ustimenko_lambda_graph F k).egirth :=
    le_trans (by split <;> norm_cast <;> omega) low
  have nt := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu
  exact ⟨by simpa only [SimpleGraph.girth,ENat.toNat_natCast] using ENat.toNat_le_toNat below nt,
         by simpa only [SimpleGraph.girth,ENat.toNat_natCast] using ENat.toNat_le_toNat hu (ENat.natCast_ne_top _)⟩

end LUInflate

theorem lu_girth_two_thirds (F : Type) [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (k R : ℕ) (hk : 2 ≤ k)
    (hr : 0 < R) (hx : k+4 ≤ R^3) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4 + 120*p*R^2 := by
  classical
  have pp : Nat.Prime p := Fact.out
  have h2 : (2:F)≠0 := LUInflate.odd_char (p:=p) hp
  let s := (Finset.range 3).image (fun j : ℕ => (j:F))
  have h : s.card < (Finset.univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hq)
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have ht' : ∀ j : ℕ, j≤2 → t ≠ (j:F) := by
    intro j hj e
    exact ht (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),e.symm⟩)
  obtain ⟨j,l,h⟩ := LUInflate.nextPower hr pp
  obtain ⟨a,b,ha,hb,s₁,s₂⟩ := LUInflate.mesh t ht' hr hx pp l h
  obtain ⟨P,pa,_⟩ := LUInflate.extract t ht' ha
  obtain ⟨Q,pb,_⟩ := LUInflate.extract t ht' hb
  have z := LUInflate.realize_walk F p hk (LUInflate.path_good h2 pa)
    (LUInflate.path_good h2 pb) s₁
  exact ⟨z.1,z.2.trans s₂⟩
