import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleAdditiveGapBudget
import AFTD.Kb.Physics.SpringChainTunedLowRounding
import AFTD.Kb.Physics.PerfectCradleLinearGapBudget
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainLocalSpacingReference
import AFTD.Kb.Physics.SpringChainUpperBandDiscrepancyStability
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.PerfectCradleExponentialGapBudget
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSpacedReference
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.V

/-!
# perfect_cradle_length_independent_gap_budget

Topic: classical_mechanics   Node: 9050c70db946

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. For B=16Q tune the low slope to 10¹⁰⁰Q²+√2. Use the linear budget for shorter chains. For longer chains combine the normalized low-band estimate with the upper-band discrepancy construction, absorbing the component factors into 1+1/Q².

For all positive natural n,Q and odd natural D with 10¹⁶⁰ Q²≤D, there are n+1 positive masses and n positive spring constants forming a free reflection-symmetric chain with positive odd integer frequency gaps at most D and contrast at most 1+1/Q².
-/

open Finset
namespace CradleUniform
open CradleCuts CradleScale CradleSharp
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
variable {n D : ℕ} {s G B A : ℝ} {f p v m : Vec n} {k : Fin n → ℝ}

lemma chain (p0 : p 0=0)
    (old : ∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ p i.succ-p i.castSucc=r)
    (j : Fin (n+1)) : ∃ l : ℤ, p j=(j.val:ℝ)+2*l := by
  induction j using Fin.induction with
  | zero => exact ⟨0,by simp [p0]⟩
  | succ i ih =>
    obtain ⟨l,e⟩ := ih
    obtain ⟨r,⟨u,t⟩,_,h⟩ := old i
    refine ⟨l+u,?_⟩
    rw [t] at h
    rw [Fin.val_succ]
    push_cast at h ⊢
    simp only [Fin.val_castSucc] at e
    linarith only [h,e]

lemma splice (hn : 1 ≤ n) (odd : Odd D) (ps : 6400 ≤ s)
    (pb : 16 ≤ B) (bn : B ≤ n) (pg : 38400 ≤ G) (ge : 100*G=s*B)
    (both : 200000*B*s ≤ (D:ℝ)-8) (short : rad s B ≤ 1/2)
    {S : ℝ} (pS : 0 < S) (lim : last s B*(last s B*S) ≤ 1+64/B^2)
    (h : CradleLowPick.Ref f s G)
    (g : ∀ i : Fin n, 2*s ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ 200000*B*s)
    (ub : ∀ i, f i ≤ 2*n*s*B)
    (gs : ∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2)
    (W : Spectral (fun j => v j^2) m k)
    (v0 : v 0=0) (nv : CradleLowPick.Near f v)
    (ident : ∀ i, 3*((n:ℝ)*100*G)/5 < f i → v i=f i)
    (grid : ∀ i, i ≠ 0 → f i ≤ 3*((n:ℝ)*100*G)/5 → ∃ r : ℤ, v i=(i.val:ℝ)+2*(r:ℝ))
    (mm' : ∀ i, m i.rev=m i) (km' : ∀ i, k i.rev=k i)
    (ov : spring_chain_contrast m k ≤ S) (cv : ∀ i j, k i ≤ S*((n:ℝ)*s*B)^2*m j) :
    ∃ (m : Vec n) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+64/B^2 := by
  have h0 := h.zero
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have eq : (n:ℝ)*100*G=(n:ℝ)*s*B := by linarith only [congrArg (fun q => (n:ℝ)*q) ge]
  let U := last s B*S
  have at1 : 1 ≤ last s B := one_le_pow₀ (le_add_of_nonneg_right (by unfold rad;positivity))
  have pt1 := zero_lt_one.trans_le at1
  have pU : 0 < U := mul_pos pt1 pS
  have uU : U ≤ 1+64/B^2 := (le_mul_of_one_le_left pU.le at1).trans lim
  have uS : S ≤ 1+64/B^2 := (le_mul_of_one_le_left pS.le at1).trans uU
  have b (i : Fin n) : s+4 ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ (D:ℝ)-4 :=
    ⟨by linarith only [(g i).1,ps],by linarith only [(g i).2,both]⟩
  have ps' : 3200 ≤ s := by linarith only [ps]
  obtain ⟨p,y,p0,y0,gaps,fy,yp,s1,s2,pf,yf⟩ := CradleScale.paired_round h0 odd ps' b
  have coset (i) (ne : i≠0) (l : f i ≤ 3*((n:ℝ)*100*G)/5) :
      ∃ r : ℤ, v i=p i+2*(r:ℝ) := by
    obtain ⟨r,u⟩ := grid i ne l
    obtain ⟨t,u'⟩ := chain p0 gaps i
    exact ⟨r-t,by push_cast;linarith only [u,u']⟩
  let a := paste f v y G
  let w := paste f v p G
  have h1 : CradleLowPick.Near f p := fun i => (pf i).trans (by norm_num)
  have h2 : CradleLowPick.Near f y := fun i => (yf i).trans (by norm_num)
  have h3 : CradleLowPick.Near f a := near nv h2
  have h4 : CradleLowPick.Near f w := near nv h1
  have a0 : a 0=0 := by unfold a paste;split <;> assumption
  have w0 : w 0=0 := by unfold w paste;split <;> assumption
  have mf := CradleLowPick.mono h (CradleLowPick.self f)
  have sm1 : smallSums v a := by
    have r := restrict_high mf s1 v G
    rw [pasted ident] at r;exact r
  have sm2 : smallSums a w := restrict_high mf s2 v G
  have va (i) (q : (-1:ℝ)^i.val=1) : v i=a i := by
    have e := congrFun (pasted ident) i
    exact e.symm.trans (by simp only [a,paste,fy i q])
  have aw (i) (q : (-1:ℝ)^i.val = -1) : a i=w i := by simp only [a,w,paste,yp i q]
  have far1 (i) (ne : v i≠a i) :
      (n:ℝ)*s*B/2 ≤ v i ∧ (n:ℝ)*s*B/2 ≤ a i := by
    have t := above hn pg (CradleLowPick.self f) h2 v i
    rw [pasted ident,eq] at t
    exact t ne
  have far2 (i) (ne : a i≠w i) :
      (n:ℝ)*s*B/2 ≤ a i ∧ (n:ℝ)*s*B/2 ≤ w i := by
    rw [←eq];exact above hn pg h2 h1 v i ne
  obtain ⟨m1,k1,⟨X⟩,m1r,k1r,_⟩ := CradleLowPick.realize a0 (CradleLowPick.mono h h3)
  have firststep : spring_chain_contrast m1 k1 ≤ U ∧ ∀ i j, k1 i ≤ U*((n:ℝ)*s*B)^2*m1 j :=
    spring_chain_upper_band_discrepancy_stability hn W X v0 a0 ps pb bn nv h3 ub gs
      (CradleLowPick.separated h nv) (CradleLowPick.separated h h3) mm' m1r km' k1r
      (by norm_num : (1:ℝ)^2=1) va far1 sm1 pS.le uS ov cv short
  obtain ⟨m2,k2,⟨Y⟩,m2r,k2r,det⟩ := CradleLowPick.realize w0 (CradleLowPick.mono h h4)
  have laststep : spring_chain_contrast m2 k2 ≤ last s B*U :=
    (spring_chain_upper_band_discrepancy_stability hn X Y a0 w0 ps pb bn h3 h4 ub gs
      (CradleLowPick.separated h h3) (CradleLowPick.separated h h4) m1r m2r k1r k2r
      (by norm_num : (-1:ℝ)^2=1) aw far2 sm2 pU.le uU firststep.1 firststep.2 short).1
  exact ⟨m2,k2,⟨Y.hm,Y.hk,m2r,k2r,w,w0,det,rounded v0 p0 coset gaps
    (CradleLowPick.separated h h4) sp (fun i => (g i).2.trans both) h4⟩,laststep.trans lim⟩

lemma budget (pb : 16 ≤ B) (pg : 10^16*B^2 ≤ G) (ge : 100*G=s*B)
    (pa : 10^90*B^2 ≤ A) :
    rad s B ≤ 1/2 ∧ last s B*(last s B*((1+10^80/A)^2*(1+2/B^2))) ≤ 1+64/B^2 := by
  have bp : 0 < B := by linarith
  have b1 : 1 ≤ B^2 := one_le_pow₀ (by linarith)
  have gp : 0 < G := by linarith only [b1,pg]
  have bs : B ≤ s := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [pg,ge,b1]
  have sp := bp.trans_le bs
  let y := 1/B^2
  have yp : 0 < y := by unfold y;positivity
  have yu : y ≤ 1 := by unfold y;rw [div_le_iff₀ (by positivity)];linarith only [b1]
  have ry : 0 ≤ rad s B := by unfold rad;positivity
  have rs : rad s B ≤ y/100 := by
    have e : 8192/(s*B) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith only [pg,ge,b1]
    have e' : (8192/(s*B))^2 ≤ 8192/(s*B) := by nlinarith only [e,show 0 ≤ 8192/(s*B) by positivity]
    have a : 32768/s^2 ≤ 32768/(s*B) := by
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos sp bp)
        (by linarith only [mul_le_mul_of_nonneg_left bs sp.le])
    refine le_trans (b:=10^7/(s*B)) ?_ ?_
    · unfold rad
      linarith only [a,e',show 0 ≤ 1/(s*B) by positivity,
        show 8192/(s*B)=8192*(1/(s*B)) by ring,show 32768/(s*B)=32768*(1/(s*B)) by ring,
        show 10^7/(s*B)=10^7*(1/(s*B)) by ring]
    unfold y;field_simp
    apply le_of_mul_le_mul_right _ bp
    linarith only [pg,ge,b1]
  have high : last s B*last s B ≤ 1+y/4 := by
    unfold last
    rw [←pow_add]
    exact CradleSegment.grow (by positivity) yp.le yu (by push_cast;linarith only [rs,yp])
  have ap : 0 < A := by linarith only [pa,b1]
  have low : (1+10^80/A)^2 ≤ 1+y := by
    have q : 10^80/A ≤ y/4 := by
      unfold y;field_simp
      linarith only [pa,b1]
    have pos : 0 ≤ 10^80/A := by positivity
    linarith only [q,yp,mul_le_mul_of_nonneg_left (q.trans (by linarith : y/4 ≤ 1)) pos]
  have pf : 0 < (1+10^80/A)^2 := by positivity
  have comp : last s B*last s B*(1+10^80/A)^2 ≤ 1+2*y := by
    refine (mul_le_mul high low pf.le (by positivity)).trans ?_
    nlinarith only [yp,yu]
  refine ⟨by linarith only [rs,yu],?_⟩
  rw [←mul_assoc,←mul_assoc]
  rw [show 2/B^2=2*y by unfold y;ring,show 64/B^2=64*y by unfold y;ring]
  refine (mul_le_mul_of_nonneg_right comp (by positivity : 0 ≤ 1+2*y)).trans ?_
  nlinarith only [yp,yu]

lemma trans {a b R z u v x y : ℝ}
    (pa : 0 < a) (pr : 0 < R) (pb : 0 < b) (pz : 0 < z)
    (lo : u/z ≤ a*x) (hi : y ≤ a*(v/z)) (base : x ≤ R*b*y) :
    u ≤ a^2*R*b*v := by
  apply le_of_mul_le_mul_right _ (inv_pos.mpr pz)
  rw [←div_eq_mul_inv,←div_eq_mul_inv]
  refine (lo.trans (mul_le_mul_of_nonneg_left (base.trans (mul_le_mul_of_nonneg_left hi
    (mul_pos pr pb).le)) pa.le)).trans_eq ?_
  ring

lemma finish (hn : 1 ≤ n) (odd : Odd D) (ps : 6400 ≤ s)
    (pb : 16 ≤ B) (bn : B ≤ n) (pg : 10^16*B^2 ≤ G) (ge : 100*G=s*B)
    (pa : 10^90*B^2 ≤ A)
    (both : 200000*B*s ≤ (D:ℝ)-8)
    {b d : ℕ → ℝ} (c : CradleSegment.Chain (2*n) b) (flat : CradleSegment.Flat n B b)
    (prof : CradleSegment.Profile n b d)
    (h : CradleLowPick.Ref f s G)
    (g : ∀ i : Fin n, 2*s ≤ f i.succ-f i.castSucc ∧ f i.succ-f i.castSucc ≤ 200000*B*s)
    (ub : ∀ i, f i ≤ 2*n*s*B)
    (gs : ∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-f i^2 ≤ 32*(n:ℝ)^2*(f j-f i)^2)
    (W : Spectral (fun j => v j^2) m k) (v0 : v 0=0) (nv : CradleLowPick.Near f v)
    (ident : ∀ i, 3*((n:ℝ)*100*G)/5 < f i → v i=f i)
    (grid : ∀ i, i ≠ 0 → f i ≤ 3*((n:ℝ)*100*G)/5 → ∃ r : ℤ, v i=(i.val:ℝ)+2*(r:ℝ))
    (mm' : ∀ i, m i.rev=m i) (km' : ∀ i, k i.rev=k i)
    {z : ℝ} (pz : 0 < z)
    (mass : ∀ i, d i.val^2 ≤ (1+10^80/A)*(m i/z) ∧ m i/z ≤ (1+10^80/A)*d i.val^2)
    (spring : ∀ i, (s*CradleSegment.edge b d i.val)^2 ≤ (1+10^80/A)*(k i/z) ∧
      k i/z ≤ (1+10^80/A)*(s*CradleSegment.edge b d i.val)^2) :
    ∃ (m : Vec n) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+64/B^2 := by
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have ap : 0 < A := by nlinarith only [pa,pb]
  have pg' : 38400 ≤ G := by nlinarith only [pg,pb]
  obtain ⟨short,lim⟩ := budget pb pg ge pa
  have old := CradleSegment.ratios hn (by linarith : 2 ≤ B) c flat prof s sp
  have pm (i : Fin (n+1)) := pow_pos (prof.pos i.val (by omega)) 2
  have pk (i : Fin n) : 0 < (s*CradleSegment.edge b d i.val)^2 := pow_pos
    (mul_pos sp (mul_pos (prof.pos _ i.isLt.le) (c.p _ (by omega) (by omega)))) 2
  have cmp := (spring_chain_contrast_le_iff _ _ pm pk _).mp old
  have q {u v x y : ℝ} := @trans (1+10^80/A) 1 (1+2/B^2) z u v x y
    (by positivity) (by positivity) (by norm_num) pz
  apply splice hn odd ps pb bn pg' ge both short (by positivity) lim h g ub gs W v0 nv ident grid mm' km'
  · rw [spring_chain_contrast_le_iff _ _ W.hm W.hk]
    constructor
    · intro i j
      simpa only [mul_one] using q (mass i).2 (mass j).1 (by rw [mul_one];exact cmp.1 _ _)
    intro i j
    simpa only [mul_one] using q (spring i).2 (spring j).1 (by rw [mul_one];exact cmp.2 _ _)
  intro i j
  apply trans (by positivity) (by positivity) (by positivity) pz (spring i).2 (mass j).1
  have le : b (2*i.val+1)^2 ≤ ((n:ℝ)*B)^2 := by
    rw [flat _ (by omega) (by omega)]
    by_cases ij : 2*i.val+1 ≤ n
    · have l : ((2*i.val+1:ℕ):ℝ) ≤ n := by exact_mod_cast ij
      exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    have l : (n:ℝ)+1 ≤ ((2*i.val+1:ℕ):ℝ) := by exact_mod_cast (show n+1 ≤ 2*i.val+1 by omega)
    exact sub_le_self _ (mul_nonneg (by linarith) (by linarith))
  unfold CradleSegment.edge
  have right := cmp.1 i.castSucc j
  simp only [Fin.val_castSucc] at right
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (s*d i.val)),
    mul_le_mul_of_nonneg_left right (sq_nonneg ((n:ℝ)*s*B))]


lemma large (hn : 10^14 ≤ n) (odd : Odd D) (pb : 16 ≤ B) (bn : B ≤ n)
    (pa : 10^90*B^2 ≤ A) (big : 10^30*A ≤ (n:ℝ))
    (q : ℤ) (pq : 10^90 ≤ q) (tune : A=q+Real.sqrt 2)
    (room : 10^7*A+8 ≤ D) :
    ∃ (m : Vec n) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+64/B^2 := by
  have pn : 1 ≤ n := by omega
  have bp : 0 < B := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have lp := mul_pos np bp
  have p4 : 4 ≤ B := by linarith
  have p2 : 2 ≤ B := by linarith
  have b1 : B ≤ B^2 := by nlinarith
  have ap : 0 < A := by linarith
  obtain ⟨b,c,g⟩ := CradleSegment.generate pn p2
  obtain ⟨v,z,w,r⟩ := CradleEdge.spectrum pn p4 bn c g
  obtain ⟨d,f⟩ := CradleSegment.create c g
  let S := ∑ j ∈ Finset.range n, 2*((n:ℝ)*B/(2*b (2*j+1)))
  let a := fun j => (n:ℝ)*B/(2*b (2*j+1))
  have ha := (spring_chain_quadratic_reflected_phase pn pb c g).1
  have l := cradle_arcsine_slope_control a ha n le_rfl
  have ps := l.1
  have hs := l.2.1
  change (n:ℝ)/2 ≤ CradleSlope.slope a n 0 at ps
  change CradleSlope.slope a n 0 ≤ 2*n at hs
  rw [CradleSlope.zero] at ps hs
  change (n:ℝ)/2 ≤ S at ps
  change S ≤ 2*n at hs
  have dS : S=(n:ℝ)*B*(∑ j ∈ Finset.range n, 1/b (2*j+1)) := by
    unfold S
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let s := A*S/(Real.pi*((n:ℝ)*B))
  have sp : 0 < s := by
    have : 0 < S := by linarith
    unfold s;positivity
  have e : s*(Real.pi*((n:ℝ)*B))=A*S := div_mul_cancel₀ _ (by positivity)
  have mult : s*Real.pi=A*(∑ j ∈ Finset.range n, 1/b (2*j+1)) := by
    apply mul_right_cancel₀ lp.ne'
    rw [dS] at e
    linarith only [e]
  have min : A ≤ 8*(s*B) := by
    apply le_of_mul_le_mul_left _ np
    linarith only [mul_le_mul_of_nonneg_left ps ap.le,e,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (mul_pos sp lp).le]
  have max : s*B ≤ 2*A := by
    apply le_of_mul_le_mul_left _ np
    linarith only [mul_le_mul_of_nonneg_left hs ap.le,e,
      mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) (mul_pos sp lp).le]
  have ps' : 6400 ≤ s := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [min,b1,pa,bp]
  let G := s*B/100
  have ge : 100*G=s*B := by unfold G;ring
  have pg : 10^16*B^2 ≤ G := by linarith only [ge,min,pa,sq_nonneg B]
  have both : 200000*B*s ≤ (D:ℝ)-8 := by linarith only [max,room,ap]
  let u := fun i => s*v i
  have h0 : u 0=0 := by simp [u,z]
  have gaps (i : Fin n) : 2*s ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B*s := by
    obtain ⟨l,h,_⟩ := r i
    unfold u
    rw [←mul_sub,mul_comm 2,mul_comm (200000*B)]
    exact ⟨mul_le_mul_of_nonneg_left l sp.le,mul_le_mul_of_nonneg_left h sp.le⟩
  have mono : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ];intro i;linarith [(gaps i).1]
  have p (i) : 0 ≤ u i := h0 ▸ mono.monotone (Fin.zero_le _)
  have ab (i) : u i ≤ 2*n*s*B := by
    obtain ⟨w',e⟩ := w i
    unfold u
    linarith only [mul_le_mul_of_nonneg_left (CradleSegment.upper (by linarith) c g e) sp.le]
  have gs : ∀ i j, i ≠ j → 4*((n:ℝ)*s*B)^2-u i^2 ≤ 32*(n:ℝ)^2*(u j-u i)^2 := by
    have dir (i j : Fin (n+1)) (ij : i < j) :
        4*((n:ℝ)*s*B)^2-u i^2 ≤ 32*(n:ℝ)^2*(u j-u i)^2 := by
      obtain ⟨l,rfl⟩ : ∃ l : Fin n, i=l.castSucc := ⟨⟨i.val,by omega⟩,rfl⟩
      have f : u l.succ ≤ u j := mono.monotone (show l.val+1 ≤ j.val from ij)
      have g : 4*((n:ℝ)*s*B)^2-u l.castSucc^2 ≤ 32*(n:ℝ)^2*(u l.succ-u l.castSucc)^2 := by
        unfold u
        linarith only [mul_le_mul_of_nonneg_left (r l).2.2 (sq_nonneg s)]
      exact g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [(gaps l).1])
        (sub_le_sub f le_rfl) 2) (by positivity))
    intro i j ij
    rcases lt_or_gt_of_ne ij with l|l
    · exact dir i j l
    linarith only [dir j i l,pow_le_pow_left₀ (p j) (mono l).le 2]
  have eq : (n:ℝ)*100*G=(n:ℝ)*s*B := by linarith only [congrArg (fun q => (n:ℝ)*q) ge]
  have ref : CradleLowPick.Ref u s G := by
    refine ⟨pn,ps',by linarith only [pg,b1,pb],h0,fun i => ⟨(gaps i).1,?_⟩,?_⟩
    · linarith only [(gaps i).2,ge]
    intro i j ne;rw [eq];exact gs i j ne
  have mv : StrictMono v := by
    rw [Fin.strictMono_iff_lt_succ];intro i;linarith [(r i).1]
  have h : StrictMono (fun i => v i^2) := CradleLowPick.square z mv
  have spec : Nonempty (Spectral (fun i => v i^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2)) := by
    refine CradleCuts.makeSpectral (by simp [z]) h.injective ?_ ?_ ?_ ?_ ?_
    · intro i;exact pow_pos (f.pos _ (by omega)) _
    · intro i
      exact pow_pos (mul_pos (f.pos i.val i.isLt.le) (c.p _ (by omega) (by omega))) 2
    · intro i;rw [show i.rev.val = n-i.val by simp [Fin.val_rev],f.rev _ (by omega)]
    · intro i
      rw [Fin.val_rev,show n-(i.val+1)=n-1-i.val by omega,CradleSegment.rev_edge c g f _ i.isLt]
    intro j
    obtain ⟨w',e⟩ := w j
    simpa only [one_mul] using CradleSegment.convert_mode c f e 1
  obtain ⟨V⟩ := spec
  obtain ⟨y,m,k,W,z,pz,zy,_,near,ident,grid,mm,kk,mass,spring⟩ :=
    spring_chain_tuned_low_rounding hn pb c g f mv z V q pq tune mult ref ge big ab
  exact finish pn odd ps' pb bn pg ge pa both c g f ref gaps ab gs W zy near ident grid mm kk pz mass spring

end
end CradleUniform

set_option maxHeartbeats 2200000

theorem perfect_cradle_length_independent_gap_budget {n D Q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ Q)
    (odd : Odd D) (big : 10^160*Q^2 ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+1/(Q:ℝ)^2 := by
  have pq : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have q2 : 1 ≤ (Q:ℝ)^2 := one_le_pow₀ pq
  have bp : (10:ℝ)^160*(Q:ℝ)^2 ≤ D := by exact_mod_cast big
  have d : 0 < (D:ℝ) := by linarith only [bp,q2]
  let q : ℤ := 10^100*(Q:ℤ)^2
  let A := (q:ℝ)+Real.sqrt 2
  let B := 16*(Q:ℝ)
  have pb : 16 ≤ B := by unfold B;linarith
  have bq : 10^90 ≤ q := by
    have a : (1:ℤ) ≤ Q := by exact_mod_cast hq
    have z : (1:ℤ) ≤ (Q:ℤ)^2 := one_le_pow₀ a
    unfold q
    linarith only [z]
  have eq : A=10^100*(Q:ℝ)^2+Real.sqrt 2 := by unfold A q;push_cast;norm_num
  have us : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  have pa : 10^90*B^2 ≤ A := by
    unfold B
    linarith only [eq,q2,Real.sqrt_nonneg 2]
  have room : 10^7*A+8 ≤ D := by linarith only [eq,bp,q2,us]
  rcases le_or_gt (10^30*A) (n:ℝ) with g|g
  · have large : 10^14 ≤ n := by
      have h : (10:ℝ)^14 ≤ n := by linarith only [eq,q2,g,Real.sqrt_nonneg 2]
      exact_mod_cast h
    have bn : B ≤ n := by linarith only [pa,g,show B ≤ B^2 by nlinarith]
    obtain ⟨m,k,c,u⟩ := CradleUniform.large large odd pb bn pa g q bq rfl room
    refine ⟨m,k,c,u.trans (add_le_add le_rfl ?_)⟩
    unfold B
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [q2]
  have small : 10^13*((n:ℝ)+1) ≤ D := by linarith only [eq,g,bp,q2,us]
  obtain ⟨m,k,c,u⟩ := perfect_cradle_linear_gap_budget n D hn small
  refine ⟨m,k,c,u.trans (add_le_add le_rfl ?_)⟩
  rw [div_le_div_iff₀ d (by positivity)]
  linarith only [bp,q2]
