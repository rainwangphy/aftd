import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts

/-!
# coloring_profile_projection_credit

Topic: information   Node: 930a1cbada85

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. In the projected deficit proof retain a lower bound on the quadratic corrections to the three singleton charges. The charge of an empty singleton class vanishes.

Take a ColoringProjection.Budget E at positive z for a finite row family F. Append rows R,S,T and denote the radius of the resulting covered graph by r. Write s,t,u for z times their respective sizes and assume 2z≤s≤t≤u<1. For all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤t assume E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). Assume r<z and (1−t)(1−u)≤s. Let p,q,v be z times the respective numbers of letters in each appended row alone among the three. There exist P≥p,Q≥q,V≥v of sum below one, each zero when its respective lower bound vanishes, with ∑(1+P−Q−V)(1−s)−(3−P−Q−V)E+2z∑(1−P)(P−p)<1−P²−Q²−V²+2PQV. Both sums are cyclic.
-/

namespace ColoringCredit
noncomputable section
variable {s t u P Q R z E : ℝ}
set_option maxHeartbeats 1800000 in
lemma stronger {h a b c x y v n o l I J L e U K : ℝ}
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (zp : 0 ≤ z) (en : 0 ≤ e) (hn : 0 ≤ h) (un : 0 ≤ U) (kn : 0 ≤ K)
    (s1 : s = P-x+b+c+h) (s2 : t = Q-y+a+c+h) (s3 : u = R-v+a+b+h)
    (all : e+x+y+v+n+o+l ≤ E)
    (_xn : 0 ≤ x) (_yn : 0 ≤ y) (_vn : 0 ≤ v) (nn : 0 ≤ n) (on' : 0 ≤ o) (ln : 0 ≤ l)
    (b1 : J+L+U+K ≤ (1-z)*(E-e-x-o-l))
    (b2 : I+L+U+K ≤ (1-z)*(E-e-y-n-l))
    (b3 : I+J+U+K ≤ (1-z)*(E-e-v-n-o))
    (mon : 1-P^2-Q^2-R^2+2*P*Q*R ≤ 2*z*((1-P)*x+(1-Q)*y+(1-R)*v)+
      (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E) :
    (1-P)*(a+n+I)+(1-Q)*(b+o+J)+(1-R)*(c+l+L)+(h+e+U+K) ≤
      (1-P)*(1-Q)*(1-R) := by
  have a1 : J+L+U+K ≤ E-e-x-o-l-z*(y+v) := by
    linarith only [b1,mul_nonneg zp (show 0 ≤ E-e-x-o-l-(y+v) by linarith only [all,nn])]
  have a2 : I+L+U+K ≤ E-e-y-n-l-z*(x+v) := by
    linarith only [b2,mul_nonneg zp (show 0 ≤ E-e-y-n-l-(x+v) by linarith only [all,on'])]
  have a3 : I+J+U+K ≤ E-e-v-n-o-z*(x+y) := by
    linarith only [b3,mul_nonneg zp (show 0 ≤ E-e-v-n-o-(x+y) by linarith only [all,ln])]
  rw [s1,s2,s3] at mon
  linarith only [mon,
    mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1+P-Q-R by linarith only [sm,pn]),
    mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1+Q-P-R by linarith only [sm,qn]),
    mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1+R-P-Q by linarith only [sm,rn]),
    mul_nonneg (sub_nonneg.mpr sm) (show 0 ≤ e+h+U+K by positivity)]

end
end ColoringCredit

open ColoringHigh ColoringDiff ColoringProjection Finset in
set_option maxHeartbeats 1800000 in
theorem coloring_profile_projection_credit {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (small : r < z) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → (1-t)*(1-u) ≤ s →
    tests z E s t u →
    ∃ P Q V : ℝ,
      ((solo R S T).card:ℝ)*z ≤ P ∧ ((solo S R T).card:ℝ)*z ≤ Q ∧
      ((solo T R S).card:ℝ)*z ≤ V ∧ P+Q+V < 1 ∧
      (((solo R S T).card:ℝ)*z = 0 → P = 0) ∧ (((solo S R T).card:ℝ)*z = 0 → Q = 0) ∧
      (((solo T R S).card:ℝ)*z = 0 → V = 0) ∧
      2*z*((1-P)*(P-((solo R S T).card:ℝ)*z)+(1-Q)*(Q-((solo S R T).card:ℝ)*z)+
        (1-V)*(V-((solo T R S).card:ℝ)*z))+
      (1+P-Q-V)*(1-s)+(1+Q-P-V)*(1-t)+(1+V-P-Q)*(1-u)-(3-P-Q-V)*E <
        1-P^2-Q^2-V^2+2*P*Q*V := by
  intro s t u sz st tu ul f1 test
  have en := (quad zp bd (q := 1) zero_lt_one le_rfl).1
  obtain ⟨ue,zl⟩ := margins zp sz st tu ul en test
  let p := ((solo R S T).card:ℝ)*z
  let q := ((solo S R T).card:ℝ)*z
  let g := ((solo T R S).card:ℝ)*z
  let a := ((pair R S T).card:ℝ)*z
  let b := ((pair S R T).card:ℝ)*z
  let c := ((pair T R S).card:ℝ)*z
  let h := ((core R S T).card:ℝ)*z
  let M := h+a+b+c
  have gp : grid z p := ⟨_,rfl⟩
  have gq : grid z q := ⟨_,rfl⟩
  have gg : grid z g := ⟨_,rfl⟩
  have ga : grid z a := ⟨_,rfl⟩
  have gb : grid z b := ⟨_,rfl⟩
  have gc : grid z c := ⟨_,rfl⟩
  have gh : grid z h := ⟨_,rfl⟩
  have an := ga.nonneg zp
  have bn := gb.nonneg zp
  have cn := gc.nonneg zp
  have hn := gh.nonneg zp
  have asg : grid z (M-a) := by
    rw [show M-a=b+c+h by unfold M; ring]
    exact (gb.add gc).add gh
  have bsg : grid z (M-b) := by
    rw [show M-b=a+c+h by unfold M; ring]
    exact (ga.add gc).add gh
  have csg : grid z (M-c) := by
    rw [show M-c=a+b+h by unfold M; ring]
    exact (ga.add gb).add gh
  have h1 : s=p+(M-a) := by
    unfold M
    rw [show h+a+b+c-a=b+c+h by ring]
    exact row_card R S T z
  have h2 : t=q+(M-b) := by
    unfold M
    rw [show h+a+b+c-b=a+c+h by ring]
    have r := row_card S R T z
    rwa [show pair T S R = pair T R S by rw [pair,pair,inter_comm S R],
      show core S R T = core R S T by rw [core,core,inter_comm S R]] at r
  have h3 : u=g+(M-c) := by
    unfold M
    rw [show h+a+b+c-c=a+b+h by ring]
    have r := row_card T R S z
    rwa [show pair R T S = pair R S T by rw [pair,pair,inter_comm T S],
      show pair S T R = pair S R T by rw [pair,pair,inter_comm T R],
      show core T R S = core R S T by simp only [core,inter_comm,inter_left_comm]] at r
  have ps : p+E<1 := by linarith only [h1,asg.nonneg zp,st,tu,ue]
  have qt : q+E<1 := by linarith only [h2,bsg.nonneg zp,tu,ue]
  have gu : g+E<1 := by linarith only [h3,csg.nonneg zp,ue]
  obtain ⟨x,y,v,d,f,l,I,J,L,e,U,K,xn,yn,vn,dn,fn',ln,ni,nj,nl,ne,nu,nk,
    xe,ye,ve,_,_,_,_,cap1,cap2,cap3,_,all,a1,a2,a3,rev1,rev2,rev3,fwd,k1,k2,k3,bad⟩ :=
    coloring_profile_projection_cuts hr zp (by linarith only [zl]) bd small ps qt gu
  have sp : 0 < s := by linarith only [sz,zp]
  have tp := sp.trans_le st
  have up := tp.trans_le tu
  have dx := make_dim (P := p+x) zp (show x ≤ E by linarith only [all,ne,yn,vn,dn,fn',ln])
    sp (by linarith only [st,tu,ue]) xn an (asg.nonneg zp) h1 rfl xe gp asg
  have dy := make_dim (P := q+y) zp (show y ≤ E by linarith only [all,ne,xn,vn,dn,fn',ln])
    tp (by linarith only [tu,ue]) yn bn (bsg.nonneg zp) h2 rfl ye gq bsg
  have dv := make_dim (P := g+v) zp (show v ≤ E by linarith only [all,ne,xn,yn,dn,fn',ln])
    up ue vn cn (csg.nonneg zp) h3 rfl ve gg csg
  have pp : s-(p+x)=M-x-a := by linarith only [h1]
  have qq : t-(q+y)=M-y-b := by linarith only [h2]
  have rr : u-(g+v)=M-v-c := by linarith only [h3]
  have total : 3*K ≤ 2*((p+x)*I+(q+y)*J+(g+v)*L) := by linarith only [k1,k2,k3]
  have fail : (1-(p+x))*(1-(q+y))*(1-(g+v)) <
      (1-(p+x))*(a+d+I)+(1-(q+y))*(b+f+J)+(1-(g+v))*(c+l+L)+(h+e+U+K) := by
    simpa only [← sub_add_eq_sub_sub] using bad
  rcases lt_or_ge ((p+x)+(q+y)+(g+v)) 1 with lo|high
  · refine ⟨p+x,q+y,g+v,le_add_of_nonneg_right xn,le_add_of_nonneg_right yn,
      le_add_of_nonneg_right vn,lo,?_,?_,?_,?_⟩
    · intro h; change p = 0 at h; rw [xe h,h,add_zero]
    · intro h; change q = 0 at h; rw [ye h,h,add_zero]
    · intro h; change g = 0 at h; rw [ve h,h,add_zero]
    have ep : 0 ≤ p+x := add_nonneg (gp.nonneg zp) xn
    have eq : 0 ≤ q+y := add_nonneg (gq.nonneg zp) yn
    have er : 0 ≤ g+v := add_nonneg (gg.nonneg zp) vn
    by_contra! mon
    unfold p q g at mon
    simp only [add_sub_cancel_left] at mon
    exact fail.not_ge (ColoringCredit.stronger ep eq er lo.le zp.le ne hn nu nk
      (show s=p+x-x+b+c+h by unfold M at h1; linarith only [h1])
      (show t=q+y-y+a+c+h by unfold M at h2; linarith only [h2])
      (show u=g+v-v+a+b+h by unfold M at h3; linarith only [h3])
      all xn yn vn dn fn' ln a1 a2 a3 (by unfold p q g; linarith only [mon]))
  exfalso
  have pay := priced (by linarith only [zl] : 0 < 1-z) nu nk ni nj nl dn fn' ln
    (show M=h+a+b+c from rfl) pp qq rr all cap1 cap2 cap3 total (fwd zl).1
    (fwd zl).2.1 (fwd zl).2.2 rev1 rev2 rev3 fail
  have f2 : (1-s)*(1-u) ≤ t := by
    linarith only [f1,mul_nonneg (sub_nonneg.mpr st) up.le]
  have f3 : (1-s)*(1-t) ≤ u := by
    linarith only [f2,mul_nonneg (sub_nonneg.mpr tu) sp.le]
  exact coloring_profile_projection_sorted zp zl en dx dy dv f1 f2 f3 (by unfold M; linarith only [hn])
    high pay st (st.trans tu) test
