import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingEnergyLeCappedVolumeCharges
import AFTD.Kb.Tcs.BernoulliMeanWeightListCostRealizedWaitIdentity
import AFTD.Kb.Tcs.WaterFillingSelectedJobsDualBound
import AFTD.Kb.Tcs.BernoulliMeanWeightWaterFillingLp
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.BernoulliMeanWeightListCost
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.F

/-!
# bernoulli_mean_weight_water_filling_lp_le_capped_volume_charges

Topic: approximation   Node: ce87eba5df0e

Provenance: helper lemma. AFTD construction for OP-3182, using the water-filling energy and stochastic LP (8) of arXiv:2611.30731. This auxiliary claim is used in the lower construction for Theorem 3.

For m positive, b positive and 0<q≤1, let v(S)>0 be any level depending on the set S of successful jobs. In each realization put p_j=b_j on S and zero elsewhere, and require the sum of min(p_j,v(S)) to be at most m v(S). The stochastic mean-weight LP optimum is nonnegative and twice that optimum is at most the expected sum of p_j max(p_j,v(S)) plus (2q−1) times the squared realized lengths.
-/

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {p r : Row} {u L : ℝ}
def typeL (u : ℝ) (p : Row) := ∀ x∈p,x=0 ∨ x=u
theorem typeL.sub (a : typeL u (p++r)) : typeL u p:=fun x h=>a x (List.mem_append_left _ h)
theorem typeL.pos (a : typeL u p) (up : 0≤ u) : Pos p:=by
  intro x h;rcases a x h with rfl|rfl <;>simp [up]

theorem nonnegative (a : Pos p) : 0≤ p.sum:=List.sum_nonneg a
theorem cmul (l : Row) (x : ℝ) : (l.map (fun a=>x*a)).sum=x*l.sum:=by
  induction l <;>simp_all [mul_add]
theorem constant (l : Row) (x : ℝ) : (l.map (fun _=>x)).sum=l.length*x:=by
  induction l <;>simp_all;ring
theorem type_sum {f : ℝ → ℝ} (a : typeL u p) (k : ℝ) (z : f 0=0) (y : f u=k*u) :
    (p.map f).sum=k*p.sum:=by
  rw [←cmul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx;rcases a x hx with rfl|rfl <;>simp [z,y]
theorem typeL.sq (a : typeL u p) : J p=u*p.sum:=
  type_sum a _ (by norm_num) (by ring)

theorem total_lt (c : ℝ) (l : Row) (w : ∀ a∈l,a≤ c) : l.sum≤ l.length*c:=by
  rw [←constant]
  simpa using (List.sum_le_sum (l:=l) (f:=id) (g:=fun _=>c) w)

theorem start_ge (hm : 1≤ m) (s : typeL u p) (up : 0<u)
    {e : ℝ} (ep : 0≤ e) (cases' : e=u ∨ u=1) (mass : (m:ℝ)≤ p.sum) :
    1-e≤ top m p:=by
  have shape (l : Row) (h : typeL u l) :
      ∀ a∈loads m l, (a=0 ∨ u≤ a) ∧
        (top m l<1-e → a≤ 1):=by
    induction l using List.reverseRecOn with
    | nil =>
      intro a ha;have t:= (List.mem_replicate.mp (show a∈List.replicate m (0:ℝ) from ha)).2
      simp [t]
    | append_singleton l x ih =>
      intro a ha
      have ih':=ih h.sub
      have z:=h x (by simp)
      have xp : 0≤ x:=by rcases z with h|h <;>linarith
      have t:=top_mono hm l xp
      have old:=ih' _ (base hm l).1
      rcases next hm l x ha with rfl|⟨o,_⟩
      · rcases z with rfl|rfl
        · simpa using (show (top m l=0 ∨ u≤ top m l) ∧ (top m (l++[0])<1-e → top m l≤ 1)
             from ⟨old.1,fun b=>old.2 (t.trans_lt b)⟩)
        have tp:=tpos hm (h.sub.pos up.le)
        refine ⟨Or.inr (by linarith),?_⟩
        intro b
        rcases cases' with eq|eq
        · linarith
        rcases old.1 with a|a <;>linarith
      exact ⟨(ih' a o).1,fun b=>(ih' a o).2 (t.trans_lt b)⟩
  by_contra! lt
  obtain ⟨l,h,_⟩:=entry hm p
  have w:=total_lt 1 l (fun a ha=>(shape _ s a (by rw [h];simp [ha])).2 lt)
  have total':=total hm p
  have len:=size m p
  rw [h,List.sum_cons] at total'
  rw [h,List.length_cons] at len
  have y:=(congrArg Nat.cast len : ((l.length+1:ℕ):ℝ)=(m:ℝ))
  push_cast at y;linarith
theorem sse (hm : 1≤ m) (p : Row) : 2*p.sum-(m:ℝ)≤ energy m p:=by
  let l:=loads m p
  have h:=List.sum_le_sum (l:=l) (f:=fun a=>2*a-1) (g:=fun a=>a^2) (by intro i _;nlinarith [sq_nonneg (i-1)])
  have e (r : Row) : (r.map (fun a=>2*a-1)).sum=2*r.sum-r.length:=by
    induction r <;>simp_all;ring
  rw [e,show l.sum=p.sum from total hm _,show l.length=m from size m _] at h
  exact h

theorem increase (hm : 1≤ m) (p : Row) (h : Pos r) :
    energy m p +2*top m p*r.sum+J r≤ energy m (p++r):=by
  have t (z : Row) (a : Pos z) : top m p≤ top m (p++z):=by
    induction z using List.reverseRecOn with
    | nil=>simp
    | append_singleton z x ih=>
      rw [←List.append_assoc]
      exact (ih (fun y hy=>a _ (List.mem_append_left _ hy))).trans (top_mono hm _ (a _ (by simp)))
  induction r using List.reverseRecOn with
  | nil=>simp [J]
  | append_singleton r x ih=>
    have ph : Pos r:=fun y hy=>h _ (List.mem_append_left _ hy)
    have a:=update hm (p++r) x (fun z=>z^2)
    change energy m _=energy m _+_-_ at a
    rw [←List.append_assoc,a,J_cat,show J [x]=x^2 by simp [J],List.sum_append,List.sum_singleton]
    nlinarith only [ih ph,mul_le_mul_of_nonneg_right (t r ph) (h x (by simp))]
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {p r : Row} {v u L : ℝ}
def clipped (v : ℝ) (p : Row):=(p.map (fun a=>min a v)).sum
def cash (v : ℝ) (p : Row):=(p.map (fun a=>a*max a v)).sum
theorem clip_cat (v : ℝ) (p r : Row) :
    clipped v (p++r)=clipped v p+clipped v r:=by simp [clipped]
theorem clip_pos (v : ℝ) (vp : 0≤ v) (h : Pos p) : 0≤ clipped v p:=
  List.sum_nonneg (by intro a ha;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha;exact le_min (h _ hx) vp)
theorem clip_le (v : ℝ) (p : Row) : clipped v p≤ p.sum:=by
  simpa [clipped] using (List.sum_le_sum (l:=p) (f:=fun a=>min a v) (g:=id) (fun a _=>min_le_left ..))

theorem cap_start (hm : 1≤ m) (h : Pos p) (vp : 0<v)
    (lt : clipped v p < (m:ℝ)*v) : top m p<v:=by
  have sub : clipped v (loads m p)≤ clipped v p:=by
    induction p using List.reverseRecOn with
    | nil=>simp [clipped,loads,min_eq_left vp.le]
    | append_singleton p x ih=>
      have a : Pos p:=fun y hy=>h _ (List.mem_append_left _ hy)
      have g:=update hm p x (fun a=>min a v)
      change clipped v (loads m _)=clipped v (loads m _)+_-_ at g
      rw [g,clip_cat,show clipped v [x]=min x v by simp [clipped]]
      have t:=tpos hm a
      have xp:=h x (by simp)
      rw [clip_cat,show clipped v [x]=min x v by simp [clipped]] at lt
      have i:=ih a (by linarith [le_min xp vp.le])
      simp only [min_def] <;>split_ifs <;>linarith
  by_contra! no
  have e : clipped v (loads m p)=(m:ℝ)*v:=by
    conv=>rhs;rw [←size m p]
    unfold clipped
    rw [←constant]
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun a ha=>min_eq_right (no.trans ((base hm _).2 a ha))
  exact lt.not_ge (e.ge.trans sub)

theorem flow (hm : 1≤ m) (h : Pos p) (g : Pos r) (vp : 0<v)
    (cap : clipped v (p++r)≤ (m:ℝ)*v) (W : ℝ) (wv : v≤ W)
    (hr : ∀ x∈r,x≤ W-v) :
    cash W (loads m (p++r))≤ cash W (loads m p)+W*r.sum:=by
  induction r using List.reverseRecOn with
  | nil=>simp
  | append_singleton r x ih=>
    have r0 : Pos r:=fun y hy=>g _ (List.mem_append_left _ hy)
    have pr : Pos (p++r):=by
      intro a ha;rcases List.mem_append.mp ha with u|u
      · exact h a u
      exact r0 a u
    rw [←List.append_assoc,clip_cat,show clipped v [x]=min x v by simp [clipped]] at cap
    have xp:=g x (by simp)
    have t:=ih r0 (by linarith [le_min xp vp.le]) (fun y hy=>hr _ (List.mem_append_left _ hy))
    have z:=update hm (p++r) x (fun a=>a*max a W)
    change cash W (loads m _)=cash W (loads m _)+_-_ at z
    rw [←List.append_assoc,z,List.sum_append,List.sum_singleton]
    rcases xp.eq_or_lt with a|a
    · subst x;simpa using t
    have y:=cap_start hm pr vp (by linarith [lt_min a vp])
    rw [max_eq_right (by linarith [hr x (by simp)] : top m (p++r)+x≤ W),
      max_eq_right (y.le.trans wv)]
    linarith

theorem long_zero (hm : 1≤ m) (a : typeL L p) (vp : 0<v) (l : v≤ L) (cap : clipped v p≤ (m:ℝ)*v)
    (W : ℝ) (w : W≤ L) : cash W (loads m p)=L*p.sum ∧ ∀ y∈loads m p,y=0 ∨ y=L:=by
  induction p using List.reverseRecOn with
  | nil=>simp [cash,loads]
  | append_singleton p x ih=>
    rw [clip_cat,show clipped v [x]=min x v by simp [clipped]] at cap
    have xp:=(a.pos (vp.le.trans l)) x (by simp)
    obtain ⟨b,c⟩:=ih a.sub (by linarith [le_min xp vp.le])
    have f:=a x (by simp)
    have kz : x≠0 → top m p=0:=by
      intro ne
      have lt:=cap_start hm (a.sub.pos (vp.le.trans l)) vp (by linarith [lt_min (xp.lt_of_ne (Ne.symm ne)) vp])
      exact (c _ (base hm p).1).resolve_right (by linarith)
    constructor
    · have z:=update hm p x (fun y=>y*max y W)
      change cash W (loads m _)=cash W (loads m _)+_-_ at z
      rw [z,b,List.sum_append,List.sum_singleton]
      rcases f with h|h
      · simp [h]
      rw [kz (by linarith),h,zero_add,max_eq_left w];ring
    intro y hy
    rcases next hm p x hy with rfl|⟨s,_⟩
    · by_cases e : x=0
      · rw [e,add_zero];exact c _ (base hm p).1
      rw [kz e,zero_add];exact f
    exact c y s
end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

variable {q : ℝ} {b : Fin n → ℝ}
def packet (b : Fin n → ℝ) (S : Ω n):=List.ofFn (trial b S)
def bank (q v : ℝ) (p : Row):=cash v p+(2*q-1)*J p

theorem reverse_cost (hm : 1≤ m) (b : Fin n → ℝ) (q : ℝ) :
    2*bernoulli_mean_weight_list_cost m n q (fun j=>b j.rev)=
      avg q (fun S=>actual m q (packet b S).reverse):=by
  rw [cost_avg hm,avg,avg]
  let e : Equiv.Perm (Fin n):=Fin.revPerm
  rw [←Equiv.sum_comp e.finsetCongr]
  apply sum_congr rfl
  intro S _
  have h : mass q (e.finsetCongr S)=mass q S:=by
    change mass q (S.map e.toEmbedding)=_;simp [mass]
  rw [h]
  congr 2
  unfold packet
  apply List.ext_getElem (by simp)
  intro i a b'
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  change (if (⟨i,_⟩:Fin n)∈S.map e.toEmbedding then b _ else 0)=_
  simp only [mem_map_equiv]
  have z : e.symm (⟨i,by simpa using a⟩:Fin n)=(⟨i,by simpa using a⟩:Fin n).rev:=rfl
  simp only [z]
  have g : (⟨i,by simpa using a⟩:Fin n).rev =
      ⟨(List.ofFn (trial b S)).length-1-i,by simp;omega⟩:=by ext;simp [Fin.rev];omega
  unfold trial;rw [g];rfl

theorem second (q : ℝ) (b : Fin n → ℝ) (i : Fin n) :
    avg q (fun S=>(trial b S i)^2)=q*(b i)^2:=by
  have e:=fresh q i (fun _=>(b i)^2) (by intros;rfl)
  rw [avg_const] at e
  refine Eq.trans ?_ e
  congr 1;funext S;unfold trial bit;split <;>simp

theorem trialP (hb : ∀ j,0<b j) (S : Ω n) (i : Fin n) : 0≤ trial b S i:=by
  unfold trial;split <;>simp [(hb _).le]

theorem relax (hm : 1≤ m) (hq : q∈Set.Ioc (0:ℝ) 1) (hb : ∀ j,0<b j)
    (v : Ω n → ℝ) (vp : ∀ S,0<v S) (cap : ∀ S,clipped (v S) (packet b S)≤ (m:ℝ)*v S) :
    0≤ bernoulli_mean_weight_water_filling_lp m n q b ∧
    2*bernoulli_mean_weight_water_filling_lp m n q b≤ avg q (fun S=>bank q (v S) (packet b S)):=by
  let H (T : Ω n):=avg q (fun S=>water_filling_g m (fun j=>if j∈T then trial b S j else 0))
  let c (i : Fin n):=q*(2*q-1)*(b i)^2
  let G (S : Ω n) (i : Fin n):=trial b S i * max (trial b S i) (v S)
  let g (i : Fin n):=avg q (fun S=>G S i)
  let F (C : Fin n → ℝ) (i : Fin n):=q*b i*C i
  let A:= {z : ℝ | ∃ C : Fin n → ℝ,(∀ T : Ω n,(q*(2*q-1)*(∑ i∈T,(b i)^2)+H T)/2≤ 
      ∑ i∈T,F C i) ∧ z=∑ i,F C i}
  change 0≤ sInf A ∧ 2*sInf A≤ _
  have qp : q∈Set.Icc (0:ℝ) 1:=⟨hq.1.le,hq.2⟩
  have low : ∀ z∈A,0≤ z:=by
    rintro _ ⟨C,hC,rfl⟩
    apply sum_nonneg
    intro i _
    have k : q*(b i)^2≤ H {i}:=by
      rw [←second]
      apply cmp qp
      intro S
      let x:=fun j=>if j∈({i}:Ω n) then trial b S j else 0
      have nn : ∀ j,0≤ x j:=by intro j;unfold x;split;exact trialP hb S j;exact le_rfl
      have t:=water_filling_selected_jobs_dual_bound m n hm x nn {i} (by simpa using hm) 0 le_rfl
      simpa [x,max_eq_left (trialP hb S i)] using t
    have y:=hC {i}
    rw [sum_singleton,sum_singleton] at y
    linarith only [k,y,sq_nonneg (q*b i)]
  refine ⟨Real.sInf_nonneg low,?_⟩
  let C (i : Fin n):=((c i+g i)/2)/(q*b i)
  have eq (i) : F C i=(c i+g i)/2:=mul_div_cancel₀ _ (mul_pos hq.1 (hb i)).ne'
  have mem : ∑ i,F C i∈A:=by
    refine ⟨C,?_,rfl⟩
    intro T
    have e : H T≤ ∑ i∈T,g i:=by
      unfold g
      rw [←swap q T G]
      apply cmp qp
      intro S
      apply water_filling_energy_le_capped_volume_charges _ (trialP hb S) _ (vp S)
      simpa [clipped,packet,List.map_ofFn,List.sum_ofFn,Function.comp_def] using cap S
    simp_rw [eq]
    rw [←sum_div,sum_add_distrib]
    unfold c;rw [←mul_sum]
    linarith only [e]
  have t:=csInf_le (show BddBelow A from ⟨0,low⟩) mem
  refine (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤ 2)).trans_eq ?_
  have cost (S) : cash (v S) (packet b S)=∑ i,G S i:=by simp [cash,packet,List.map_ofFn,List.sum_ofFn,G]
  have sq (S) : J (packet b S)=∑ i,(trial b S i)^2:=by simp [J,packet,List.map_ofFn,List.sum_ofFn]
  simp only [eq,bank,cost,sq]
  rw [plus,factor,swap,swap,←sum_div,sum_add_distrib]
  simp_rw [second]
  unfold c g
  rw [←mul_sum,←mul_sum];ring
end
end BatchSharp

theorem bernoulli_mean_weight_water_filling_lp_le_capped_volume_charges {m n : ℕ}
    (hm : 1 ≤ m) (q : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) 1) (b : Fin n → ℝ) (hb : ∀ j,0<b j)
    (v : Finset (Fin n) → ℝ) (vp : ∀ S,0<v S)
    (cap : ∀ S, ∑ j : Fin n, min (if j ∈ S then b j else 0) (v S) ≤ (m:ℝ)*v S) :
    0 ≤ bernoulli_mean_weight_water_filling_lp m n q b ∧
    2*bernoulli_mean_weight_water_filling_lp m n q b ≤
      ∑ S : Finset (Fin n), (q^S.card*(1-q)^(n-S.card)) *
        (let p := fun j => if j ∈ S then b j else 0
         (∑ j : Fin n,p j*max (p j) (v S)) + (2*q-1)*(∑ j : Fin n,(p j)^2)) := by
  have t:=BatchSharp.relax hm hq hb v vp (by
    intro S
    simpa [BatchSharp.clipped,BatchSharp.packet,BatchSharp.trial,List.sum_ofFn,List.map_ofFn,Function.comp_def] using cap S)
  simpa [BatchSharp.avg,BatchSharp.mass,BatchSharp.bank,BatchSharp.cash,BatchSharp.packet,
    BatchSharp.trial,BatchSharp.J,List.sum_ofFn,List.map_ofFn,Function.comp_def] using t
