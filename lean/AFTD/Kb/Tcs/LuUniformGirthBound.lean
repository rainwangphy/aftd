import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthTwoThirds
import AFTD.Kb.Tcs.LuGirthLinearFields
import AFTD.Kb.Tcs.LuTwoScaleGirthLimit
import AFTD.Kb.Tcs.LuMonomialInflation
import AFTD.Kb.Tcs.LuPowerSplitPair
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.G

/-!
# lu_uniform_girth_bound

Topic: graphs   Node: ebbe70a0dffc

Provenance: original. Related work: OP-3475, Conjecture 1 of arXiv:2612.15984. Compare the dyadic family in arXiv:2209.01896 Theorem 2 and (36), lifting in arXiv:2611.32201 and the lengths in arXiv:2611.16470. AFTD's lu_girth_linear_fields and lu_power_split_pair. Experiments 66022, 66030 and 66104.

For every finite field of odd order q≥5 and every k≥2 the girth lies between k+4 and k+4+51R² for any natural R with k+4≤R³. For S with k+4≤S² there is also the upper bound k+4+241S when the field is nonprime or S≤2^(q−2). Taking the least such R and S gives an additive error of order k^(2/3) simultaneously in all odd fields in the conjecture, improving to order √k over nonprime fields and when q is at least logarithmic in k.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
namespace LUUniform
open LUInflate Polynomial
variable {F : Type} [Field F] {x R P : ℕ}

lemma locate (p : ℕ) (pp : p.Prime) (hr : 0<R) :
    ∃ n s : ℕ, R<n*p^s ∧ n*p^s ≤ 30*R ∧ (n ≤ 2 ∨ 20*n<p) := by
  let j := Nat.log p R
  have pos : 0 < p^j := pow_pos pp.pos _
  have l : p^j ≤ R := Nat.pow_log_le_self _ hr.ne'
  have u : R < p^(j+1) := Nat.lt_pow_succ_log_self pp.one_lt R
  let a := R/p^j
  have al : a*p^j ≤ R := Nat.div_mul_le_self _ _
  by_cases h : a+1 ≤ 2 ∨ 20*(a+1)<p
  · refine ⟨a+1,j,?_,?_,h⟩
    · rw [mul_comm];exact Nat.lt_mul_div_succ _ pos
    rw [add_mul,one_mul];omega
  refine ⟨1,j+1,by simpa using u,?_,.inl (by decide)⟩
  rw [one_mul,pow_succ']
  have hh := Nat.mul_le_mul_right (p^j) (by omega : p ≤ 30*a)
  nlinarith

lemma start (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : p≠2) (hr : 2 ≤ R) :
    ∃ P : ℕ, R < P ∧ P ≤ 30*R ∧
      (lazebnik_ustimenko_lambda_graph F (2*P-4)).girth = 2*P := by
  obtain ⟨m,pp,q⟩ := FiniteField.card F p
  have pq : p ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card,q]
    exact Nat.le_self_pow m.pos.ne' p
  obtain ⟨n,s,l,u,h⟩ := locate p pp (by omega : 0<R)
  refine ⟨_,l,u,?_⟩
  have v := lu_girth_linear_fields F p hp (2*(n*p^s)-4) n s (by omega)
    (.inl (by rw [mul_assoc];omega)) (by omega)
  rwa [mul_assoc] at v

lemma path_bound (F : Type) [Field F] {a b k : ℕ} (hk : 2 ≤ k) (hp : 3 ≤ P)
    (high : (lazebnik_ustimenko_lambda_graph F (2*P-4)).girth=2*P)
    (u : Path F a) (v : Path F b) (l : k+4 ≤ 8*(P-1)*(a+1)*(b+1)) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ 8*P*(a+1)*(b+1) := by
  have hna : ¬ (lazebnik_ustimenko_lambda_graph F (2*P-4)).IsAcyclic := by
    rw [←SimpleGraph.girth_eq_zero,high];omega
  obtain ⟨v₀,w₀,h₀,e⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
  obtain ⟨w,len₀,nw,dw⟩ := LUFrac.identity_of_cycle (by omega : 2 ≤ 2*P-4)
    (by omega : 2*P-4+4=2*P) w₀ h₀
  have hw : w.length=2*P := by omega
  have pos : 0<P := by omega
  obtain ⟨y,hy,ny,dy⟩ := lu_monomial_inflation u w (P-1) (by rw [hw]; exact even_two_mul _)
    nw (by rw [Nat.sub_add_cancel pos];exact dw)
  obtain ⟨z,hz,nz,dz⟩ := lu_monomial_inflation v y _ (by rw [hy,mul_assoc];exact even_two_mul _) ny dy
  have len : z.length=8*P*(a+1)*(b+1) := by rw [hz,hy,hw];ring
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


lemma gap {a b : ℕ} (ab : a ≤ b) (ba : b ≤ 6*a+1) :
    (6*a+6*b+8)^2 ≤ 64*floorProd a b := by
  unfold floorProd
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  have q := Nat.mul_le_mul_left d (show 3*(a+d)+1 ≤ 9*(3*a+1) by omega)
  nlinarith [Nat.pow_le_pow_left (show 6*a+6*(a+d)+8 ≤ 2*(3*(3*a+1)+(3*(a+d)+1)) by omega) 2]

lemma estimate {a b : ℕ} (hr : 0<R) (hx : x ≤ R^3)
    (ll : R<P) (hh : P ≤ 30*R) (ab : a≤b) (ba : b≤6*a+1)
    (lo : 8*(P-1)*floorProd a b ≤ 9*x) :
    8*P*(a+1)*(b+1) ≤ x+51*R^2 := by
  let g := 6*a+6*b+8
  have l : 8*(P-1)*floorProd a b ≤ 9*R^3 := lo.trans (Nat.mul_le_mul_left 9 hx)
  have z : 8*(a+1)*(b+1) ≤ 9*R^2 := by
    have f : (a+1)*(b+1) ≤ floorProd a b :=
      Nat.mul_le_mul (by omega) (by omega)
    have z' := Nat.mul_le_mul (show R ≤ P-1 by omega) f
    apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith
  have g' : 8*(P-1)*g ≤ 378*R^2 := by
    have q : g^2 ≤ 64*floorProd a b := gap ab ba
    have h := Nat.mul_le_mul_left ((8*(P-1))^2) q
    have j := Nat.mul_le_mul (show P-1 ≤ 30*R by omega) l
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith [Nat.zero_le (R^4)]
  have er : 9*(a+1)*(b+1) = floorProd a b + g := by unfold floorProd g;ring
  have e := congrArg (fun t => 8*(P-1)*t) er
  have eq : 8*(P-1)*(a+1)*(b+1)+8*(a+1)*(b+1)=8*P*(a+1)*(b+1) := by
    conv => rhs;rw [←Nat.sub_add_cancel (by omega : 1≤P)]
    ring
  nlinarith

lemma paths (h2 : (2:F) ≠ 0) (t : F) (ht : ∀ j : ℕ, j≤2 → t ≠ (j:F))
    (hr : 0<R) (hx : x≤R^3) (ll : R<P) (hh : P≤30*R)
    (hs : 8*(P-1)≤9*x) :
    ∃ a b : ℕ, Path F a ∧ Path F b ∧ x ≤ 8*(P-1)*(a+1)*(b+1) ∧
      8*P*(a+1)*(b+1) ≤ x+51*R^2 := by
  obtain ⟨r,l,h,_⟩ := grid_scale hr (w:=8*(P-1)) (by omega) hs hx
  obtain ⟨a,b,ha,hb,ab,ba,_,lo,hi⟩ := grid t ht r _ _ l h
  obtain ⟨A,ga,_⟩ := extract t ht ha
  obtain ⟨B,gb,_⟩ := extract t ht hb
  refine ⟨a,b,path_good h2 ga,path_good h2 gb,?_,estimate hr hx ll hh ab ba lo⟩
  unfold ceilProd at hi
  nlinarith

end LUUniform
lemma LUUniform.cube (F : Type) [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (k R : ℕ) (hk : 2 ≤ k) (hx : k+4 ≤ R^3) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4+51*R^2
:= by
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
  have hr : 2 ≤ R := by
    by_contra! r
    have h := Nat.pow_le_pow_left (show R≤1 by omega) 3
    rw [one_pow] at h;omega
  obtain ⟨P,l,u,g⟩ := LUUniform.start F p hp hr
  by_cases h : 8*(P-1) ≤ 9*(k+4)
  · obtain ⟨a,b,ga,gb,lo,hi⟩ := LUUniform.paths h2 t ht' (by omega) hx l u h
    obtain ⟨z₁,z₂⟩ := LUUniform.path_bound F hk (by omega) g ga gb lo
    exact ⟨z₁,z₂.trans hi⟩
  obtain ⟨z₁,z₂⟩ := LUGap.project F hk (by omega : k+4 ≤ 2*P) g
  exact ⟨z₁,z₂.trans (by nlinarith)⟩
lemma LUUniform.square (F : Type) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (k R : ℕ) (hk : 2 ≤ k) (hx : k+4 ≤ R^2)
    (hq : p < Fintype.card F ∨ R ≤ 2^(Fintype.card F-2)) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4+241*R
:= by
  classical
  have h2 : (2:F) ≠ 0 := LUInflate.odd_char (p:=p) hp
  have hr : 2 ≤ R := by
    by_contra! r
    have h := Nat.pow_le_pow_left (show R≤1 by omega) 2
    rw [one_pow] at h;omega
  obtain ⟨P,l,h,g⟩ := LUUniform.start F p hp hr
  let a := (k+3)/(8*(P-1))
  have z : a*(8*(P-1)) ≤ k+3 := Nat.div_mul_le_self _ _
  have small : 8*a ≤ R := by
    apply (mul_le_mul_iff_left₀ (by omega : 0<R)).mp
    nlinarith [Nat.mul_le_mul_left a (show R ≤ P-1 by omega)]
  have e : LUInflate.Path F a := by
    rcases hq with hq|hq
    · have pp : Nat.Prime p := Fact.out
      let s := (Finset.range p).image (fun j : ℕ => (j:F))
      have h : s.card < (Finset.univ : Finset F).card :=
        lt_of_le_of_lt Finset.card_image_le (by simpa using hq)
      obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
      have ht' (j : ℕ) : t ≠ (j:F) := by
        intro e
        exact ht (Finset.mem_image.mpr ⟨j%p,Finset.mem_range.mpr (Nat.mod_lt _ pp.pos),
          (CharP.cast_eq_mod F p j).symm.trans e.symm⟩)
      obtain ⟨A,_,u⟩ := lu_power_split_pair a t (fun j _ => ht' j) (a+1)
        (Nat.succ_pos _) (Nat.succ_le_succ (Nat.lt_two_pow_self (n:=a)).le)
      exact LUInflate.path_good h2 u
    · let q := Fintype.card F
      let s := (Finset.range (q-2+1)).image (fun j : ℕ => (j:F))
      have qq : 1<q := Fintype.one_lt_card
      have v : s.card < (Finset.univ : Finset F).card :=
        lt_of_le_of_lt Finset.card_image_le (by rw [Finset.card_range,Finset.card_univ];unfold q at *;omega)
      obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card v
      obtain ⟨A,_,u⟩ := lu_power_split_pair (q-2) t (by
        intro j hj e
        exact ht (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),e.symm⟩))
        (a+1) (Nat.succ_pos _) (Nat.succ_le_succ ((show a≤R by omega).trans hq))
      exact LUInflate.path_good h2 u
  have v : LUInflate.Path F 0 := ⟨[1],1,rfl,by simp,one_ne_zero,by simp [lu_transfer]⟩
  have low : k+4 ≤ 8*(P-1)*(a+1)*(0+1) := by
    rw [zero_add,mul_one]
    exact Nat.lt_mul_div_succ (k+3) (by omega)
  obtain ⟨below,above⟩ := LUUniform.path_bound F hk (by omega) g e v low
  refine ⟨below,above.trans ?_⟩
  have m : 8*P*(a+1)=a*(8*(P-1))+8*a+8*P := by
    nth_rw 1 3 [←Nat.sub_add_cancel (by omega : 1≤P)];ring
  rw [zero_add,mul_one,m]
  omega

theorem lu_uniform_girth_bound (F : Type) [Field F] [Fintype F] (hq : 3 < Fintype.card F)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (k R : ℕ) (hk : 2 ≤ k) (hx : k+4 ≤ R^3) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4+51*R^2 ∧
      ∀ S : ℕ, k+4 ≤ S^2 →
        (p < Fintype.card F ∨ S ≤ 2^(Fintype.card F-2)) →
        (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4+241*S := by
  obtain ⟨l,u⟩ := LUUniform.cube F hq p hp k R hk hx
  exact ⟨l,u,fun S hs v => (LUUniform.square F p hp k S hk hs v).2⟩
