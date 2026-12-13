import AFTD.Prelude
import AFTD.Kb.Tcs.BernoulliMeanWeightListCost
import AFTD.Kb.Tcs.BernoulliMeanWeightWaterFillingLp
import AFTD.Kb.Tcs.WseptVarianceUpperCurve
import AFTD.Kb.Tcs.WaterFillingEnergyLeCappedVolumeCharges
import AFTD.Kb.Tcs.BernoulliMeanWeightListCostRealizedWaitIdentity
import AFTD.Kb.Tcs.BernoulliMeanWeightWaterFillingLpLeCappedVolumeCharges
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Bit

/-!
# bernoulli_wsept_variance_curve_sharp

Topic: approximation   Node: d45ede5b6223

Provenance: original. Related work: von Aspern, Schulz and Vairo, arXiv:2611.30731 (2026), Theorem 3 and equations (8)–(9). https://arxiv.org/html/2611.30731v1 The sharpness claim and two-batch witnesses are proposed here. Cheung, Fischer, Matuschke and Megow (2014) give an order-of-growth lower bound against optimal policies.

For every real δ ≥ 0 and every real tolerance ε > 0 there are positive numbers of machines and jobs and positive real success lengths b_j with the following properties. Each independent job has length b_j with common probability q=1/(1+δ) and zero otherwise, and has weight q b_j. The expected weighted completion cost W of list scheduling in index order is at least (wsept_variance_upper_curve(δ)−ε) times the Bernoulli mean-weight water-filling LP optimum. Moreover, when δ ≤ 1 the same W is at least that same factor times the expected cost of list scheduling the same jobs in reverse index order. Here both forward and reversed list costs use bernoulli_mean_weight_list_cost, and the LP value is bernoulli_mean_weight_water_filling_lp. The reversed vector maps j to b(j.rev).
-/

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

def F (q u L e x y : ℝ):=2*x-1+(2*q-1)*u*x+(2*(1-e)+2*q*L)*L*y
def D (q u L e v x y : ℝ):=(v+e+(2*q-1)*u)*x+2*q*L^2*y

structure Sizes (u L e v : ℝ) : Prop where
  up : 0<u
  uv : u≤ v
  ep : 0≤ e
  large : v+e≤ L
  mode : e=u ∨ u=1

variable {q u L e v x y K : ℝ} {p r : Row}
theorem clip_upper (z : Sizes u L e v) (a : typeL u p) (b : typeL L r)
    (tx : p.sum=x*m) (ty : r.sum=y*L*m) {w : ℝ} (high : v≤ w)
    (fit : x+v*y≤ v) : clipped w (p++r)≤ (m:ℝ)*w:=by
  have wpos:=(z.up.trans_le z.uv).trans_le high
  have lp : 0<L:=by linarith [z.large,z.ep,z.up,z.uv]
  have yp:=nonnegative (b.pos lp.le)
  have xp:=nonnegative (a.pos z.up.le)
  have R : clipped w r ≤  y*w*m:=by
    rw [clipped,type_sum b (min L w/L) (by simp [min_eq_left wpos.le]) (by field_simp),ty]
    rw [show min L w/L*(y*L*m)=min L w*(y*m) by field_simp]
    have s : 0≤ y*m:=nonneg_of_mul_nonneg_left (by rw [ty] at yp;linarith only [yp] : 0≤ y*m*L) lp
    exact (mul_le_mul_of_nonneg_right (min_le_right L w) s).trans_eq (by ring)
  have rem : 0≤ (m:ℝ)-y*m:=by
    apply nonneg_of_mul_nonneg_left _ (z.up.trans_le z.uv)
    linarith only [mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg m : (0:ℝ)≤ m),xp,tx]
  rw [clip_cat]
  linarith only [R,clip_le w p,tx,mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg m : (0:ℝ)≤ m),
    mul_nonneg (sub_nonneg.mpr high) rem]

theorem J_le_cash (hm : 1≤ m) (p : Row) (h : Pos p) (w : ℝ) :
    energy m p≤ cash w (loads m p):=by
  apply List.sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) ((tpos hm h).trans ((base hm _).2 i hi))

theorem joint (hm : 1≤ m) (z : Sizes u L e v) (a : typeL u p) (b : typeL L r)
    (tx : p.sum=x*m) (ty : r.sum=y*L*m) (one' : 1≤ x) (fit : x+v*y≤ v) (q : ℝ) :
    clipped (v+e) (p++r)≤ (m:ℝ)*(v+e) ∧
    (m:ℝ)*F q u L e x y≤ actual m q (p++r) ∧
    bank q (v+e) (p++r)=(m:ℝ)*D q u L e v x y ∧
    (e=u → actual m q (p++r).reverse≤ (m:ℝ)*D q u L e v x y):=by
  have vp:=z.up.trans_le z.uv
  have ve:=le_add_of_nonneg_right (a:=v) z.ep
  have lp:=(vp.trans_le ve).trans_le z.large
  have u1:=z.uv.trans ve
  have l:=ve.trans z.large
  have f : (m:ℝ)≤ p.sum:=by rw [tx];nlinarith
  have low:=start_ge hm a z.up z.ep z.mode f
  have inc:=increase hm p (b.pos lp.le)
  have ma : (m:ℝ)*F q u L e x y≤ actual m q (p++r):=by
    rw [actual,J_cat,a.sq,b.sq,F]
    have h:=sse hm p
    have i:=mul_le_mul_of_nonneg_right low (nonnegative (b.pos lp.le))
    rw [b.sq] at inc
    rw [ty] at inc;rw [tx] at h;rw [ty] at i
    rw [tx,ty]
    linarith only [inc,h,i]
  have c : cash (v+e) (p++r)=(v+e)*p.sum+L*r.sum:=by
    have t:=(vp.trans_le ve).le
    simp only [cash,List.map_append,List.sum_append]
    rw [type_sum a (v+e) (by simp) (by rw [max_eq_right u1,mul_comm]),
      type_sum b L (by simp) (by rw [max_eq_left z.large])]
  have eq : bank q (v+e) (p++r)=(m:ℝ)*D q u L e v x y:=by
    rw [bank,c,J_cat,a.sq,b.sq,tx,ty,D];ring
  refine ⟨clip_upper z a b tx ty ve fit,ma,eq,?_⟩
  intro eu
  have cap:=clip_upper z a b tx ty (le_refl v) fit
  have bc : typeL L r.reverse:=fun x hx=>b x (List.mem_reverse.mp hx)
  have ac : typeL u p.reverse:=fun x hx=>a x (List.mem_reverse.mp hx)
  rw [clip_cat] at cap
  have cap' : clipped v (r.reverse++p.reverse)≤ (m:ℝ)*v:=by
    rw [clip_cat];simp only [clipped,List.map_reverse,List.sum_reverse] at cap ⊢;linarith
  have lc : clipped v r.reverse≤ (m:ℝ)*v:=by
    rw [clip_cat] at cap';linarith [clip_pos v vp.le (ac.pos z.up.le)]
  have h:=flow hm (bc.pos lp.le) (ac.pos z.up.le) vp cap' (v+e) ve (by
    intro x hx;rcases ac x hx with t|t <;>linarith [z.up])
  rw [(long_zero hm bc vp l lc _ z.large).1,List.sum_reverse,List.sum_reverse] at h
  have nn : Pos (r.reverse++p.reverse):=by
    intro x hx;rcases List.mem_append.mp hx with g|g
    · exact bc.pos lp.le x g
    exact ac.pos z.up.le x g
  rw [←eq,bank,actual,show J (p++r).reverse=J (p++r) by simp [J,add_comm],c,List.reverse_append]
  exact add_le_add_left ((J_le_cash hm _ nn (v+e)).trans (h.trans_eq (add_comm ..))) _
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

theorem crude (hm : 1≤ m) {q : ℝ} (hq : q∈Set.Icc (0:ℝ) 1) {K : ℝ} (kp : 0<K)
    (p : Row) (h : ∀ x∈p, x∈Set.Icc (0:ℝ) K) (t : p.sum≤ m*K) :
    clipped (2*K) p≤ m*(2*K) ∧
    bank q (2*K) p≤ m*(3*K^2) ∧ actual m q p.reverse≤ m*(3*K^2):=by
  have nn : Pos p:=fun x hx=>(h _ hx).1
  have cap:=clip_le (2*K) p
  have cash' : cash (2*K) p=2*K*p.sum:=by
    rw [cash,←cmul]
    apply congrArg List.sum;apply List.map_congr_left
    intro x hx;rw [max_eq_right (by linarith [(h x hx).2] : x≤ 2*K),mul_comm]
  have js : J p≤ K*p.sum:=by
    rw [←cmul];apply List.sum_le_sum
    intro x hx;rw [sq];exact mul_le_mul_of_nonneg_right (h x hx).2 (h x hx).1
  have j0 : 0≤ J p:=List.sum_nonneg (by intro a ha;obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha;exact sq_nonneg _)
  have sm : 0≤ (m:ℝ):=by positivity
  have key : bank q (2*K) p≤ m*(3*K^2):=by
    unfold bank
    rw [cash']
    linarith only [js,mul_le_mul_of_nonneg_left t kp.le,mul_le_mul_of_nonneg_right hq.2 j0]
  refine ⟨by nlinarith,key,le_trans ?_ key⟩
  have pr : Pos p.reverse:=fun x hx=>nn x (List.mem_reverse.mp hx)
  have g:=flow hm (show Pos [] by simp [Pos]) pr kp
    (by simp only [List.nil_append,clipped,List.map_reverse,List.sum_reverse];exact (clip_le K p).trans t)
    (2*K) (by linarith) (by intro x hx;linarith [(h x (List.mem_reverse.mp hx)).2])
  simp only [List.nil_append,List.sum_reverse,show cash (2*K) (loads m [])=0 by simp [loads,cash],zero_add] at g
  rw [bank,cash',actual,show J p.reverse=J p by simp [J]]
  exact add_le_add_left ((J_le_cash hm _ pr _).trans g) _

end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {a : ℕ}
def countHits (i : Fin a → Fin n) (S : Ω n) :=∑ j,bit (i j) S
def normHits (m : ℕ) (c : ℝ) (i : Fin a → Fin n) (S : Ω n):=c*countHits i S/m
theorem linear (q : ℝ) (i : Fin a → Fin n) :
    avg q (countHits i)=a*q:=by
  have e (j : Fin n) : avg q (bit j)=q:=by
    simpa only [mul_one,avg_const] using fresh q j (fun _=>1) (by intros;rfl)
  change avg q (fun S=>∑ j,bit (i j) S)=_
  rw [swap];simp [e]
theorem cross (q : ℝ) {i : Fin a → Fin n} (inj : Function.Injective i) (j k : Fin a) :
    avg q (fun S=>(bit (i j) S-q)*(bit (i k) S-q))=if k=j then q*(1-q) else 0:=by
  have e (l : Fin n) : avg q (bit l)=q:=by
    simpa only [mul_one,avg_const] using fresh q l (fun _=>1) (by intros;rfl)
  by_cases eq : k=j
  · subst k
    have b (S) : (bit (i j) S-q)*(bit (i j) S-q)=(1-2*q)*bit (i j) S+q^2:=by
      unfold bit;split <;>ring
    simp only [b,if_true,plus,factor,avg_const,e];ring
  have fr:=fresh q (i j) (fun S=>bit (i k) S-q) (by
    intro S T h;unfold bit;simp [h _ (inj.ne eq)])
  simp only [sub_mul,minus,fr,factor q q,if_neg eq]
  ring
theorem variance (q : ℝ) {i : Fin a → Fin n} (inj : Function.Injective i) :
    avg q (fun S=>(countHits i S-a*q)^2)=a*(q*(1-q)):=by
  have e (S : Ω n) : (countHits i S-a*q)^2=
      ∑ j,∑ k,(bit (i j) S-q)*(bit (i k) S-q):=by
    simp_rw [←mul_sum,←sum_mul,sum_sub_distrib]
    simp [countHits,sq]
  simp_rw [e]
  rw [swap]
  simp_rw [swap,cross q inj]
  simp

theorem mean_error {q c x : ℝ} (hq : q∈Set.Ioc (0:ℝ) 1) (hm : 1≤ m)
    (cp : 0<c) (lower : (a:ℝ)*q*c≤ (m:ℝ)*x) (upper : (m:ℝ)*x≤ ((a:ℝ)+1)*q*c)
    {i : Fin a → Fin n} (inj : Function.Injective i) :
    avg q (fun S=>(normHits m c i S-x)^2)≤  (c*x+c^2)/(m:ℝ):=by
  have mp : (1:ℝ)≤ m:=by exact_mod_cast hm
  have mh : 0<(m:ℝ):=by linarith
  have qp:=hq.1
  have qt:=hq.2
  let d:=(a:ℝ)*q*c-(m:ℝ)*x
  have dl : -c≤ d:=by unfold d; nlinarith
  have du : d≤ 0:=sub_nonpos.mpr lower
  let r (S):=countHits i S-(a:ℝ)*q
  have dev (S) : (m:ℝ)^2*(normHits m c i S-x)^2 =
      c^2*r S^2+2*c*d*r S+d^2:=by unfold normHits r d;field_simp;ring
  have ident : (m:ℝ)^2*avg q (fun S=>(normHits m c i S-x)^2)=c^2*(a*(q*(1-q)))+d^2:=by
    rw [←factor]
    simp only [dev]
    rw [plus,plus,factor q (c^2),factor q (2*c*d),avg_const]
    have mean : avg q r=0:=by
      unfold r;rw [minus,linear,avg_const,sub_self]
    rw [mean,show avg q (fun S=>r S^2)=_ from variance q inj];ring
  have second : d^2≤ (m:ℝ)*c^2:=by nlinarith [mul_le_mul_of_nonneg_right mp (sq_nonneg c)]
  have ax:=mul_le_mul_of_nonneg_left lower cp.le
  have lose : 0≤ (a:ℝ)*q^2*c^2:=by positivity
  apply (le_div_iff₀ mh).mpr
  apply le_of_mul_le_mul_left _ mh
  linarith only [ident,second,ax,lose]
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {u L e v q K X Y : ℝ}
def units (a b : ℕ) (u L : ℝ) : Fin (a+b) → ℝ:=Fin.append (fun _=>u) (fun _=>L)
theorem unit_test (a b : ℕ) (u L : ℝ) (i : Fin (a+b)) :
    units a b u L i=u ∨ units a b u L i=L:=by
  induction i using Fin.addCases <;> simp [units]

theorem one_row {a : ℕ} (u : ℝ) (i : Fin a → Fin n) (S : Ω n) :
    let p:=List.ofFn (fun j=>if i j∈S then u else 0)
    typeL u p ∧ p.sum=u*countHits i S ∧ p.sum≤ a*u ∨ u<0:=by
  by_cases g : 0≤ u
  · left
    let p:=List.ofFn (fun j=>if i j∈S then u else 0)
    have t : typeL u p:=by
      intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx
      split <;>simp
    refine ⟨t,?_,?_⟩
    · simp only [List.sum_ofFn,countHits,mul_sum]
      exact sum_congr rfl (by intros;unfold bit;split <;>simp)
    have h:=total_lt u p (by intro x hx;rcases t x hx with eq|eq <;>linarith)
    simpa [p] using h
  right;linarith

def GoodBatch (m : ℕ) (u L x y K : ℝ) (p : Row) : Prop:=
    (∀ a∈p,a∈Set.Icc (0:ℝ) K) ∧ p.sum≤ m*K ∧
    ∃ s t : Row,p=s++t ∧ typeL u s ∧ typeL L t ∧ s.sum=x*m ∧ t.sum=y*L*m

theorem pair_rows (hm : 1≤ m) {a b : ℕ} (z : Sizes u L e v) (kl : L≤ K)
    (upper : a*u+b*L≤ m*K) (S : Ω (a+b)) :
    GoodBatch m u L (normHits m u (Fin.castAdd b) S) (normHits m 1 (Fin.natAdd a) S)
      K (packet (units a b u L) S):=by
  have u0:=z.up
  have l0 : 0<L:=by linarith [z.large,z.ep,z.uv]
  have pm : 0<(m:ℝ):=by exact_mod_cast hm
  let P:=List.ofFn (fun i : Fin a=>if Fin.castAdd b i∈S then u else 0)
  let R:=List.ofFn (fun i : Fin b=>if Fin.natAdd a i∈S then L else 0)
  have eq : packet (units a b u L) S=P++R:=by
    unfold packet P R;rw [←List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    induction i using Fin.addCases <;>simp [units,trial]
  obtain ⟨h1,t1,b1⟩:=(one_row u (Fin.castAdd b) S).resolve_right u0.not_gt
  obtain ⟨h2,t2,b2⟩:=(one_row L (Fin.natAdd a) S).resolve_right l0.not_gt
  rw [eq]
  refine ⟨?_,?_,P,R,rfl,h1,h2,?_,?_⟩
  · intro x hx
    rw [Set.mem_Icc]
    rcases List.mem_append.mp hx with g|g
    · rcases h1 _ g with eq|eq <;>constructor <;>linarith [z.uv,z.large,z.ep]
    rcases h2 _ g with eq|eq <;>constructor <;>linarith
  · rw [List.sum_append]; exact (add_le_add b1 b2).trans upper
  · rw [normHits,div_mul_cancel₀ _ pm.ne'];exact t1
  rw [normHits,one_mul,mul_right_comm,div_mul_cancel₀ _ pm.ne',mul_comm _ L];exact t2

theorem rounding (m : ℕ) {q c x : ℝ} (qp : 0<q) (cp : 0<c) (xp : 0≤ x) :
    ∃ a : ℕ,(a:ℝ)*q*c≤ (m:ℝ)*x ∧ (m:ℝ)*x<((a:ℝ)+1)*q*c:=by
  let t:=(m:ℝ)*x/(q*c)
  have p:=mul_pos qp cp
  have h : 0≤ t:=by dsimp [t];positivity
  exact ⟨⌊t⌋₊,by rw [mul_assoc];exact (le_div_iff₀ p).mp (Nat.floor_le h),
    by rw [mul_assoc];exact (div_lt_iff₀ p).mp (Nat.lt_floor_add_one t)⟩

end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

open Filter Topology
variable {q c u L e v X Y x y K d γ C : ℝ}

def radius (X Y x y : ℝ):=(x-X)^2+(y-Y)^2
def near (q c u L e v X Y d γ : ℝ):=∀ x y,radius X Y x y<d →
    1≤ x ∧ x+v*y≤ v ∧ c*D q u L e v x y+γ≤ F q u L e x y

theorem room (hi : 1<X) (fit : X+v*Y<v)
    (ratio : c*D q u L e v X Y < F q u L e X Y) :
    ∃ d γ : ℝ,0<d ∧ 0<γ ∧ near q c u L e v X Y d γ:=by
  obtain ⟨a,lo,up⟩:=_root_.exists_between ratio
  let γ:=a-c*D q u L e v X Y
  have g : 0<γ:=sub_pos.mpr lo
  have r : c*D q u L e v X Y+γ<F q u L e X Y:=by unfold γ;linarith
  have env : ∀ᶠ p : ℝ × ℝ in 𝓝 (X,Y), 1<p.1 ∧ p.1+v*p.2<v ∧
      c*D q u L e v p.1 p.2+γ < F q u L e p.1 p.2:=by
    refine Eventually.and (ContinuousAt.eventually_lt continuousAt_const continuous_fst.continuousAt hi)
      (Eventually.and ?_ ?_)
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const fit
    exact ContinuousAt.eventually_lt (by unfold D;fun_prop) (by unfold F;fun_prop) r
  obtain ⟨δ,dp,t⟩:=Metric.eventually_nhds_iff.mp env
  refine ⟨δ^2,γ,by positivity,g,?_⟩
  intro x y h
  have lt : dist (x,y) (X,Y)<δ:=by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    unfold radius at h
    constructor <;>rw [abs_lt] <;>constructor <;>dsimp <;>nlinarith [sq_nonneg (x-X),sq_nonneg (y-Y)]
  obtain ⟨a,b,k⟩:=t lt
  exact ⟨a.le,b.le,k.le⟩

theorem point (hm : 1≤ m) (z : Sizes u L e v) (kp : 0<K)
    (hq : q∈Set.Icc (0:ℝ) 1) (cp : 0≤ c)
    (env : near q c u L e v X Y d γ) (cp' : 0≤ C) (cg : c*(3*K^2)+γ≤ C*d)
    {p : Row} (h : GoodBatch m u L x y K p) :
    ∃ w : ℝ,0<w ∧ clipped w p≤ m*w ∧
      c*bank q w p≤ actual m q p+m*(C*radius X Y x y-γ) ∧
      (e=u → c*actual m q p.reverse≤ actual m q p+m*(C*radius X Y x y-γ)):=by
  have pm : (0:ℝ)≤ m:=by positivity
  by_cases lt : radius X Y x y<d
  · obtain ⟨one,fit,r⟩:=env x y lt
    obtain ⟨_,_,s,t,rfl,a,b,tx,ty⟩:=h
    obtain ⟨cap,low,eq,rev⟩:=joint hm z a b tx ty one fit q
    have k : c*(m*D q u L e v x y)≤ actual m q (s++t)+m*(C*radius X Y x y-γ):=by
      have nn : 0≤ radius X Y x y:=by unfold radius;positivity
      linarith only [low,mul_le_mul_of_nonneg_left r pm,mul_nonneg pm (mul_nonneg cp' nn)]
    exact ⟨v+e,by linarith [z.up,z.uv,z.ep],cap,by rw [eq];exact k,
      fun A=>(mul_le_mul_of_nonneg_left (rev A) cp).trans k⟩
  obtain ⟨cap,b,r⟩:=crude hm hq kp p h.1 h.2.1
  have a:=actpos hm hq.1 p (fun i hi=>(h.1 i hi).1)
  have s : c*(m*(3*K^2))≤ actual m q p+m*(C*radius X Y x y-γ):=by
    have g:=cg.trans (mul_le_mul_of_nonneg_left (le_of_not_gt lt) cp')
    linarith only [a,mul_le_mul_of_nonneg_left g pm]
  exact ⟨2*K,by positivity,cap,(mul_le_mul_of_nonneg_left b cp).trans s,
    fun _=>(mul_le_mul_of_nonneg_left r cp).trans s⟩
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {q c u L e v X Y K d γ C : ℝ}
def Wins (q c : ℝ) (low : Prop) := ∃ (m n : ℕ) (_ : 1≤ m) (_ : 1≤ n) (b : Fin n → ℝ),
    (∀ j,0<b j) ∧ c*bernoulli_mean_weight_water_filling_lp m n q b≤ 
        bernoulli_mean_weight_list_cost m n q b ∧
      (low → c*bernoulli_mean_weight_list_cost m n q (fun j=>b j.rev)≤ 
        bernoulli_mean_weight_list_cost m n q b)

theorem apply_avg (hm : 1≤ m) (hn : 1≤ n) {b : Fin n → ℝ} (hb : ∀ i,0<b i)
    (hq : q∈Set.Ioc (0:ℝ) 1)
    {B : ℝ} (cp : 0≤ c) (bc : B≤ c) {low : Prop} (E : Ω n → ℝ)
    (err : avg q E≤ 0)
    (pt : ∀ S : Ω n,∃ w : ℝ,0<w ∧ clipped w (packet b S)≤ m*w ∧
      c*bank q w (packet b S)≤ actual m q (packet b S)+E S ∧
      (low → c*actual m q (packet b S).reverse≤ actual m q (packet b S)+E S)) :
    Wins q B low:=by
  choose w wp wc wf wr using pt
  have hq' : q∈Set.Icc (0:ℝ) 1:=⟨hq.1.le,hq.2⟩
  obtain ⟨lp,ub⟩:=relax hm hq hb w wp wc
  let A (S):=actual m q (packet b S)
  have k : avg q (fun S=>A S+E S)≤ 2*bernoulli_mean_weight_list_cost m n q b:=by
    rw [plus,cost_avg hm]
    exact add_le_of_nonpos_right err
  refine ⟨m,n,hm,hn,b,hb,?_,?_⟩
  · have h:=le_trans (cmp hq' wf) k
    rw [factor] at h
    linarith only [h,mul_le_mul_of_nonneg_left ub cp,mul_le_mul_of_nonneg_right bc lp]
  intro hl
  have h:=le_trans (cmp hq' (fun S=>wr S hl)) k
  rw [factor,←reverse_cost hm] at h
  have rr : 0≤ 2*bernoulli_mean_weight_list_cost m n q (fun j=>b j.rev):=by
    rw [reverse_cost hm,←avg_const (n:=n) q 0]
    apply cmp hq'
    intro S
    apply actpos hm hq.1.le
    intro x hx
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact trialP hb S i
  linarith only [h,mul_le_mul_of_nonneg_right bc rr]

theorem produce (hm : 1≤ m) (z : Sizes u L e v) (kl : L≤ K)
    (hq : q∈Set.Ioc (0:ℝ) 1) (cp : 0≤ c)
    (env : near q c u L e v X Y d γ) (cp' : 0≤ C) (cg : c*(3*K^2)+γ≤ C*d)
    {a b : ℕ} (ab : 1≤ a+b)
    (ka : (a:ℝ)*q*u≤ m*X) (kb : (m:ℝ)*X≤ ((a:ℝ)+1)*q*u)
    (la : (b:ℝ)*q*1≤ m*Y) (lb : (m:ℝ)*Y≤ ((b:ℝ)+1)*q*1)
    (sz : a*u+b*L≤ m*K)
    (big : C*((u*X+u^2)+(1*Y+1^2))≤ γ*m)
    {B : ℝ} (bc : B≤ c) {low : Prop} (lo : low → e=u) :
    Wins q B low:=by
  let x:=normHits m u (@Fin.castAdd a b)
  let y:=normHits m 1 (Fin.natAdd a : Fin b → Fin (a+b))
  have lp : 0<L:=by linarith [z.up,z.uv,z.ep,z.large]
  have kp:=lp.trans_le kl
  have p : ∀ i,0<units a b u L i:=by intro i;rcases unit_test a b u L i with h|h <;>rw [h];exact z.up;exact lp
  let E (S):=(m:ℝ)*(C*radius X Y (x S) (y S)-γ)
  have small : avg q E≤ 0:=by
    have f:=mean_error hq hm z.up ka kb (Fin.castAdd_injective a b)
    have g:=mean_error hq hm zero_lt_one la lb (Fin.natAdd_injective b a)
    have mp : 0<(m:ℝ):=by exact_mod_cast hm
    have t:=mul_le_mul_of_nonneg_left (add_le_add f g) cp'
    rw [←add_div,←mul_div_assoc] at t
    unfold E radius
    rw [factor,minus,avg_const,factor,plus]
    exact mul_nonpos_of_nonneg_of_nonpos mp.le (sub_nonpos.mpr (t.trans ((div_le_iff₀ mp).mpr big)))
  apply apply_avg hm ab p hq cp bc E small
  intro S
  obtain ⟨w,wp,cap,good,rev⟩:=point hm z kp ⟨hq.1.le,hq.2⟩ cp env cp' cg (pair_rows hm z kl sz S)
  exact ⟨w,wp,cap,good,fun h=>rev (lo h)⟩
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {q c u L e v X Y : ℝ}
theorem win {B : ℝ} {low : Prop} (hq : q∈Set.Ioc (0:ℝ) 1) (cp : 0≤ c) (bc : B≤ c)
    (z : Sizes u L e v) (lo : low → e=u) (hi : 1<X) (yp : 0<Y) (fit : X+v*Y<v)
    (ratio : c*D q u L e v X Y < F q u L e X Y) : Wins q B low:=by
  obtain ⟨d,γ,dp,gp,env⟩:=room hi fit ratio
  have xp:=zero_lt_one.trans hi
  have lp : 0<L:=by linarith [z.up,z.uv,z.ep,z.large]
  have qp:=hq.1
  let K:=L+(X+Y*L)/q
  have kl : L≤ K:=le_add_of_nonneg_right (by positivity)
  let C:=(c*(3*K^2)+γ)/d
  have cp' : 0≤ C:=by unfold C;positivity
  have cg : c*(3*K^2)+γ≤ C*d:=by unfold C;rw [div_mul_cancel₀ _ dp.ne']
  obtain ⟨m,h⟩:=exists_nat_gt (max 1 (max (q*u/X) (C*((u*X+u^2)+(1*Y+1^2))/γ)))
  obtain ⟨p,w,t⟩:=show 1<(m:ℝ) ∧ q*u/X< m ∧ C*((u*X+u^2)+(1*Y+1^2))/γ< m by
    simpa only [max_lt_iff] using h
  have hm : 1≤ m:=by exact_mod_cast p.le
  obtain ⟨a,ka,kb⟩:=rounding m qp z.up xp.le
  obtain ⟨b,la,lb⟩:=rounding m qp zero_lt_one yp.le
  have ab : 1≤ a+b:=by
    have ap : 0<a:=by
      by_contra! bad
      rw [show a=0 by omega] at kb
      push_cast at kb
      linarith only [kb,(div_lt_iff₀ xp).mp w]
    omega
  have sz : a*u+b*L≤ m*K:=by
    have y : X+Y*L≤ K*q:=by unfold K;rw [add_mul,div_mul_cancel₀ _ qp.ne'];nlinarith
    apply le_of_mul_le_mul_right _ qp
    linarith only [ka,mul_le_mul_of_nonneg_right la lp.le,
      mul_le_mul_of_nonneg_left y (Nat.cast_nonneg m : (0:ℝ)≤ m)]
  have big : C*((u*X+u^2)+(1*Y+1^2))≤ γ*m:=by linarith only [(div_lt_iff₀ gp).mp t]
  exact produce hm z kl hq cp env cp' cg ab ka kb.le la lb.le sz big bc lo
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

open Filter Topology

theorem perturb {q c r L v y B : ℝ} (hq : q∈Set.Ioc (0:ℝ) 1) (bp : B>0) (cb : c<B)
    (modes : r=0 ∨ r=1) (hi : 1<v) (big : v<L) (yp : 0<y) (fit : 1+v*y=v)
    (dp : 0< D q r L 0 v 1 y)
    (ratio : B*D q r L 0 v 1 y = F q r L 0 1 y) :
    Wins q c (r=0):=by
  let z:=max 0 c
  have lo : z<B:=max_lt bp cb
  have gap : z*D q r L 0 v 1 y < F q r L 0 1 y:=
    (mul_lt_mul_of_pos_right lo dp).trans_eq ratio
  let e (t : ℝ):=(1-r)*t
  let f (t : ℝ):=F q (r+e t) L (e t) (1+t) (y-2*t)
  let g (t : ℝ):=z*D q (r+e t) L (e t) v (1+t) (y-2*t)
  have env : ∀ᶠ t in 𝓝 (0:ℝ),g t<f t:=by
    have p : Continuous g:=by unfold g D e;fun_prop
    have s : Continuous f:=by unfold f F e;fun_prop
    apply p.continuousAt.eventually_lt s.continuousAt
    simpa [f,g,e] using gap
  have a : ∀ᶠ t in 𝓝 (0:ℝ),t< min 1 (min (L-v) (y/2)):=gt_mem_nhds
    (lt_min zero_lt_one (lt_min (sub_pos.mpr big) (by positivity)))
  obtain ⟨t,tp,lim,w⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
    ((a.and env).filter_mono nhdsWithin_le_nhds)).exists
  simp only [lt_min_iff] at lim
  have s : Sizes (r+e t) L (e t) v:=by
    unfold e
    rcases modes with eq|eq <;>rw [eq] <;>constructor
    all_goals first | linarith | (left;ring1) | (right;ring1)
  exact win hq (le_max_left _ _) (le_max_right _ _) s (by intro h;rw [h,zero_add])
    (by linarith) (by linarith) (by nlinarith [mul_pos (sub_pos.mpr hi) tp]) w

end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

theorem low_ratio {a : ℝ} (ap : 0<a) :
    let q:ℝ:=1/(2*a^2)
    let L:ℝ:=1+2*a
    let v:ℝ:=(1+2*a)/(1+a)
    let y:ℝ:=a/(1+2*a)
    let B:ℝ:=1+2*a^2/(2+4*a)
    1<v ∧ v<L ∧ 0<y ∧ 1+v*y=v ∧ 0 < D q 0 L 0 v 1 y ∧
      B*D q 0 L 0 v 1 y=F q 0 L 0 1 y:=by
  dsimp only
  have l : 0<1+2*a:=by positivity
  have v : 0<1+a:=by positivity
  refine ⟨(one_lt_div v).mpr (by linarith),(div_lt_iff₀ v).mpr (by nlinarith),by positivity,
    by field_simp;ring,?_,?_⟩
  · unfold D;simp only [mul_zero,add_zero];positivity
  unfold F D
  field_simp;ring

theorem high_ratio {s : ℝ} (sp : 3<s) :
    let q:ℝ:=1/((s^2-5)/2)
    let L:ℝ:=(s+3)/2
    let v:ℝ:=(s+3)/(s+1)
    let y:ℝ:=2/(s+3)
    let B:ℝ:=1+(s^2-5)/2/(3+s)
    1<v ∧ v<L ∧ 0<y ∧ 1+v*y=v ∧ 0 < D q 1 L 0 v 1 y ∧
      B*D q 1 L 0 v 1 y=F q 1 L 0 1 y:=by
  dsimp only
  have g : 0<s:=by linarith
  have t : 0<s^2-5:=by nlinarith
  have v : 0<s+1:=by positivity
  have x : 1<(s+3)/(s+1):=(one_lt_div v).mpr (by linarith)
  refine ⟨x,(div_lt_iff₀ v).mpr (by nlinarith),by positivity,by field_simp;ring,?_,?_⟩
  · unfold D
    have p : 0<1/((s^2-5)/2):=by positivity
    apply add_pos _ (by positivity)
    linarith
  unfold F D
  field_simp;ring

theorem mode_low {δ c : ℝ} (hδ : 0≤ δ) (low : δ≤ 1)
    (h : c < wsept_variance_upper_curve δ) : Wins (1/(1+δ)) c (δ≤ 1):=by
  let a:=Real.sqrt ((1+δ)/2)
  have ap : 0<a:=by dsimp [a];positivity
  have k : a^2=(1+δ)/2:=Real.sq_sqrt (by positivity)
  have e : Real.sqrt (8*(1+δ))=4*a:=by
    rw [←Real.sqrt_sq (show 0≤ 4*a by positivity)]
    congr 1;linarith
  have b : wsept_variance_upper_curve δ=1+2*a^2/(2+4*a):=by
    unfold wsept_variance_upper_curve;rw [if_pos low,e,show 1+δ=2*a^2 by linarith]
  have q : (1:ℝ)/(1+δ)∈Set.Ioc (0:ℝ) 1:=⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  rw [show 1+δ=2*a^2 by linarith] at q ⊢
  rw [b] at h
  obtain ⟨t,l,p,f,d,i⟩:=low_ratio ap
  obtain ⟨m,n,hm,hn,b,hb,a1,a2⟩:=perturb q (by positivity) h (Or.inl rfl) t l p f d i
  exact ⟨m,n,hm,hn,b,hb,a1,fun _=>a2 rfl⟩

theorem mode_high {δ c : ℝ} (high : 1<δ)
    (h : c < wsept_variance_upper_curve δ) : Wins (1/(1+δ)) c (δ≤ 1):=by
  let s:=Real.sqrt (7+2*δ)
  have dp : 0<δ:=by linarith
  have k : s^2=7+2*δ:=Real.sq_sqrt (by positivity)
  have sp : 3<s:=by nlinarith [Real.sqrt_nonneg (7+2*δ),show 0≤ s by unfold s;positivity]
  have t : 0<s^2-5:=by linarith
  have e : 1+δ=(s^2-5)/2:=by linarith
  have b : wsept_variance_upper_curve δ=1+(s^2-5)/2/(3+s):=by
    unfold wsept_variance_upper_curve;rw [if_neg high.not_ge,e]
  have q : (1:ℝ)/(1+δ)∈Set.Ioc (0:ℝ) 1:=⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  rw [e] at q ⊢
  rw [b] at h
  obtain ⟨a,l,p,f,d,i⟩:=high_ratio sp
  have g : 0<s:=by linarith
  obtain ⟨m,n,hm,hn,b,hb,a1,_⟩:=perturb q (by positivity) h (Or.inr rfl) a l p f d i
  exact ⟨m,n,hm,hn,b,hb,a1,fun x=>False.elim (high.not_ge x)⟩
end
end BatchSharp

theorem bernoulli_wsept_variance_curve_sharp (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n) (b : Fin n → ℝ), (∀ j, 0 < b j) ∧
      (let q : ℝ := 1 / (1+δ)
       let c := wsept_variance_upper_curve δ - ε
       let W := bernoulli_mean_weight_list_cost m n q b
       c * bernoulli_mean_weight_water_filling_lp m n q b ≤ W ∧
         (δ ≤ 1 → c * bernoulli_mean_weight_list_cost m n q (fun j => b j.rev) ≤ W)) := by
  have h : wsept_variance_upper_curve δ - ε < wsept_variance_upper_curve δ:=by linarith
  rcases le_or_gt δ 1 with low|high
  · exact BatchSharp.mode_low hδ low h
  exact BatchSharp.mode_high high h
