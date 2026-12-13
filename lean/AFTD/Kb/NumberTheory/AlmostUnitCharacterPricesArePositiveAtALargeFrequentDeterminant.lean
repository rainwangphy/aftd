import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Delta

/-!
# almost_unit_character_prices_are_positive_at_a_large_frequent_determinant

Topic: elementary_number_theory   Node: e59b2b0d7b86

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. This auxiliary step concerns sequences with no a priori support bound.

For every rational δ greater than zero there exist a positive rational tolerance ε and a radius threshold with the following property. In a sufficiently large integer square of radius m, suppose a minimal zero-sum multiset S has length at least 4m²−2m and two sites whose multiplicities and absolute determinant are all at least δm². Suppose integer prices are congruent to a linear form modulo their total W with 0<W≤4m², and the sum of absolute deviations from one over all occurrences is at most εm². Every occurring price is then strictly positive.
-/

namespace HighPos
open Multiset
set_option maxHeartbeats 1900000
set_option maxRecDepth 11000
private abbrev Site := ℤ×ℤ
private structure Setup (S : Multiset Site) (r : Site → ℤ) (W m u v : ℤ) : Prop where
  atom : multiset_is_minimal_zero_sum S
  mp : 0< m
  box : ∀ p∈S, -m≤p.1 ∧ p.1≤ m ∧ -m≤p.2 ∧ p.2≤ m
  total : (S.map r).sum=W
  lin : ∀ p∈S,W∣r p-(u*p.1+v*p.2)
  full : 2*m^2<W

private def err (r : Site → ℤ) (p : Site) := |r p-1|
private def errorSum (S : Multiset Site) (r : Site → ℤ) := (S.map (err r)).sum
private def tie (S : Multiset Site) (r : Site → ℤ) (a : Site) := a∈S ∧ r a=1
private def thick (S : Multiset Site) (r : Site → ℤ) (t : ℤ) (a : Site) :=
  tie S r a ∧ t≤S.count a
private def area (a b c : Site) := davenport_det (b-a) (c-a)
private def side (a b p : Site) := davenport_det p b + davenport_det a p
private def z (r : Site → ℤ) (W : ℤ) (a b p : Site) := (r p*davenport_det a b-side a b p)/W
variable {S : Multiset Site} {r : Site → ℤ} {W m u v : ℤ}

private theorem cycle (a b c : Site) : area b c a=area a b c:=by simp [area,davenport_det];ring
private theorem back (a b c : Site) : area b a c= -area a b c:=by simp [area,davenport_det];ring

private theorem eval (h : Setup S r W m u v) {a b : Site} (ha : tie S r a) (hb : tie S r b)
    {p : Site} (hp : p∈S) :
    W*z r W a b p=r p*davenport_det a b-side a b p:=by
  have dv (q) (hq : tie S r q) : W∣1-(u*q.1+v*q.2):=by
    rw [←hq.2];exact h.lin q hq.1
  have e : W∣r p*davenport_det a b-side a b p:=by
    have id : r p*davenport_det a b-side a b p=
        (r p-(u*p.1+v*p.2))*davenport_det a b-
        (1-(u*a.1+v*a.2))*davenport_det p b-
        (1-(u*b.1+v*b.2))*davenport_det a p:=by
      unfold side davenport_det;ring
    rw [id];exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left (h.lin _ hp) _) (dvd_mul_of_dvd_left (dv _ ha) _))
      (dvd_mul_of_dvd_left (dv _ hb) _)
  unfold z
  exact Int.mul_ediv_cancel' e

private theorem calc_z (h : Setup S r W m u v) {a b : Site} (ha : tie S r a) (hb : tie S r b)
    {p : Site} (hp : p∈S) :
    W*z r W a b p=(r p-1)*davenport_det a b+area a b p:=by
  rw [eval h ha hb hp]
  simp [area,side,davenport_det];ring

private theorem cap (h : Setup S r W m u v) {a b p : Site} (ha : a∈S) (hb : b∈S) (hp : p∈S) :
    |area a b p|≤4*m^2:=by
  exact integer_square_triangle_determinant_bound m h.mp.le a b p (h.box _ ha) (h.box _ hb) (h.box _ hp)

private theorem slim (h : Setup S r W m u v) {a b : Site} (ha : a∈S) (hb : b∈S) :
    |davenport_det a b|≤W:=by
  have f (p) (hp : p∈S) : |p.1|≤ m ∧ |p.2|≤ m:=by
    have s:=h.box _ hp;exact ⟨abs_le.mpr ⟨s.1,s.2.1⟩,abs_le.mpr s.2.2⟩
  have x:=mul_le_mul (f a ha).1 (f b hb).2 (abs_nonneg _) h.mp.le
  have y:=mul_le_mul (f a ha).2 (f b hb).1 (abs_nonneg _) h.mp.le
  unfold davenport_det
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [x,y,h.full]

private theorem wpos (h : Setup S r W m u v) : 0<W:=lt_of_le_of_lt (by positivity) h.full

private theorem costs (h : Setup S r W m u v) {a b : Site} (ha : tie S r a) (hb : tie S r b)
    {p : Site} (hp : p∈S) : |z r W a b p|≤err r p+1:=by
  have e:=calc_z h ha hb hp
  have l:=abs_add_le ((r p-1)*davenport_det a b) (area a b p)
  rw [←e,abs_mul,abs_mul,abs_of_pos (wpos h)] at l
  have k:=mul_le_mul_of_nonneg_left (slim h ha.1 hb.1) (abs_nonneg (r p-1))
  unfold err
  have t : |z r W a b p|< |r p-1|+2:=by
    apply lt_of_mul_lt_mul_left _ (wpos h).le
    linarith only [l,k,cap h ha.1 hb.1 hp,h.full]
  omega

private theorem unit (h : Setup S r W m u v) {a b p : Site} (ha : tie S r a) (hb : tie S r b)
    (hp : tie S r p) : -1≤z r W a b p ∧ z r W a b p≤1:=by
  have e:=costs h ha hb hp.1
  simpa only [err,hp.2,sub_self,abs_zero,zero_add,abs_le] using e

private theorem sum_z (h : Setup S r W m u v) {a b : Site} (ha : tie S r a) (hb : tie S r b) :
    (S.map (z r W a b)).sum=davenport_det a b:=by
  have e (T) (ts : T≤S) :
      W*(T.map (z r W a b)).sum=(T.map r).sum*davenport_det a b-side a b T.sum:=by
    induction T using Multiset.induction_on with
    | empty => simp [side,davenport_det]
    | @cons p T ih =>
      have plus : side a b (p+T.sum)=side a b p+side a b T.sum:=by simp [side,davenport_det];ring
      rw [map_cons,map_cons,sum_cons,sum_cons,sum_cons,plus,mul_add,eval h ha hb (mem_of_le ts (mem_cons_self ..)),
        ih (le_trans (le_cons_self ..) ts)]
      ring
  have l:=e S le_rfl
  rw [h.total,h.atom.2.1,show side a b 0=0 by simp [side,davenport_det],sub_zero] at l
  exact mul_left_cancel₀ (wpos h).ne' l

private theorem coordinates (h : Setup S r W m u v) {a b c : Site} (ha : tie S r a)
    (hb : tie S r b) (hc : tie S r c) (e : area a b c=W) {p : Site} (hp : p∈S) :
    r p=z r W b c p+z r W c a p+z r W a b p ∧
    p.1=z r W b c p*a.1+z r W c a p*b.1+z r W a b p*c.1 ∧
    p.2=z r W b c p*a.2+z r W c a p*b.2+z r W a b p*c.2:=by
  have x:=eval h hb hc hp
  have y:=eval h hc ha hp
  have t:=eval h ha hb hp
  simp only [area,side,davenport_det,Prod.fst_sub,Prod.snd_sub] at x y t e
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (wpos h).ne'
  · linear_combination -x-y-t-r p*e
  · linear_combination -a.1*x-b.1*y-c.1*t-p.1*e
  · linear_combination -a.2*x-b.2*y-c.2*t-p.2*e
end HighPos

namespace HighPos
open Multiset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {S : Multiset Site} {r : Site → ℤ} {W m u v : ℤ}

private def delta (c p : Site) : ℤ:=if p=c then 1 else 0
private theorem dsum (c : Site) (T : Multiset Site) : (T.map (delta c)).sum=T.count c:=by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons p T ih =>
    rw [map_cons,sum_cons,ih,count_cons];unfold delta
    by_cases e : p=c
    · subst p;simp [add_comm]
    simp [e,Ne.symm e]

private theorem sumLe (T : Multiset Site) (f g : Site → ℤ) (ok : ∀ p∈T,f p≤g p) :
    (T.map f).sum≤(T.map g).sum:=by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons p T ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons]
    exact add_le_add (ok p (mem_cons_self ..)) (ih (fun q hq=>ok q (mem_cons_of_mem hq)))

private theorem en (S : Multiset Site) (r : Site → ℤ) : 0≤errorSum S r:=by
  induction S using Multiset.induction_on with
  | empty => simp [errorSum]
  | cons p S ih =>
    unfold errorSum at *
    rw [map_cons,sum_cons];exact add_nonneg (abs_nonneg _) ih

private theorem occ (S : Multiset Site) (r : Site → ℤ) (a : Site) (bad : r a≠1) :
    (S.count a:ℤ)≤errorSum S r:=by
  rw [←dsum];apply sumLe;intro p _
  unfold err delta;split
  · rename_i e;subst p;simp only [abs_eq_max_neg];omega
  exact abs_nonneg _

private theorem mass (S : Multiset Site) (r : Site → ℤ) (a : Site) (L : ℤ)
    (h : errorSum S r<L) (many : L≤S.count a) : thick S r L a:=by
  have non:=en S r
  exact ⟨⟨count_pos.mp (by omega),by by_contra bad;have:=occ S r a bad;omega⟩,many⟩

private theorem target (h : Setup S r W m u v) {a b : Site} (ha : tie S r a)
    (hb : tie S r b) (d : 3*errorSum S r<davenport_det a b) :
    ∃ c,tie S r c ∧ area a b c=W:=by
  by_contra! bad
  have e : (S.map (z r W a b)).sum≤(S.map (fun p=>3*err r p)).sum:=by
    apply sumLe;intro p hp
    by_cases u : r p=1
    · have t : tie S r p:=⟨hp,u⟩
      have l:=unit h ha hb t
      have ne : z r W a b p≠1:=by
        intro f;have s:=calc_z h ha hb hp;rw [u,f] at s
        exact bad p t (by linarith only [s])
      have : 0≤err r p:=abs_nonneg _;omega
    have c:=costs h ha hb hp
    have l : 1≤err r p:=by unfold err;rw [abs_eq_max_neg];omega
    have:=abs_le.mp c;omega
  have mm (T : Multiset Site) : (T.map (fun p=>3*err r p)).sum=3*errorSum T r:=by
    induction T using Multiset.induction_on with
    | empty => simp [errorSum]
    | cons p T ih =>
      unfold errorSum at *
      rw [map_cons,map_cons,sum_cons,sum_cons,ih,mul_add]
  rw [sum_z h ha hb,mm] at e;omega

private theorem plenty (h : Setup S r W m u v) {a b : Site} (ha : tie S r a)
    (hb : tie S r b) (L : ℤ) (l : errorSum S r<L)
    (d : 3*errorSum S r+3*L≤davenport_det a b) :
    ∃ c,thick S r L c ∧ area a b c=W:=by
  have ep:=en S r
  obtain ⟨c,hc,eq⟩:=target h ha hb (by omega)
  let f:=c+(a-b)
  let g:=c+(b-a)
  have e : (S.map (z r W a b)).sum≤
      (S.map (fun p=>3*err r p+delta c p+delta f p+delta g p)).sum:=by
    apply sumLe;intro p hp
    have non (q) : 0≤delta q p:=by unfold delta;split <;> norm_num
    have cp:=costs h ha hb hp
    have el : 0≤err r p:=abs_nonneg _
    by_cases good : err r p=0
    · have rp : r p=1:=by simpa [err,sub_eq_zero] using good
      by_cases y : z r W a b p=1
      · obtain ⟨s,u,v⟩:=coordinates h ha hb hc eq hp
        have x:=unit h hb hc (show tie S r p from ⟨hp,rp⟩)
        have equal : p=c ∨ p=f ∨ p=g:=by
          have l : z r W b c p=0 ∨ z r W b c p=1 ∨ z r W b c p= -1:=by omega
          rcases l with t|t|t
          · have w : z r W c a p=0:=by omega
            rw [t,w,y] at u v
            left;exact Prod.ext (by simpa using u) (by simpa using v)
          · have w : z r W c a p= -1:=by omega
            rw [t,w,y] at u v
            right;left;ext <;> simp only [f,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> linarith
          have w : z r W c a p=1:=by omega
          rw [t,w,y] at u v
          right;right;ext <;> simp only [g,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> linarith
        rcases equal with E|E|E
        · have h : delta c p=1:=if_pos E
          linarith only [h,y,el,non f,non g]
        · have h : delta f p=1:=if_pos E
          linarith only [h,y,el,non c,non g]
        · have h : delta g p=1:=if_pos E
          linarith only [h,y,el,non c,non f]
      linarith only [show z r W a b p≤0 by have:=abs_le.mp cp;omega,non c,non f,non g,el]
    linarith only [(abs_le.mp cp).2,show 1≤err r p by omega,non c,non f,non g]
  have tot (T : Multiset Site) :
      (T.map (fun p=>3*err r p+delta c p+delta f p+delta g p)).sum=
       3*errorSum T r+(T.map (delta c)).sum+(T.map (delta f)).sum+(T.map (delta g)).sum:=by
    induction T using Multiset.induction_on with
    | empty => simp [errorSum]
    | cons p T ih =>
      unfold errorSum at *
      simp only [map_cons,sum_cons,ih];ring
  rw [sum_z h ha hb,tot,dsum,dsum,dsum] at e
  have mm : L≤(S.count c:ℤ) ∨ L≤(S.count f:ℤ) ∨ L≤(S.count g:ℤ):=by omega
  rcases mm with k|k|k
  · exact ⟨c,mass S r c L l k,eq⟩
  · refine ⟨f,mass S r f L l k,?_⟩
    rw [←eq];simp [f,area,davenport_det];ring
  · refine ⟨g,mass S r g L l k,?_⟩
    rw [←eq];simp [g,area,davenport_det];ring
end HighPos

namespace HighPos
open Multiset
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000
variable {S : Multiset Site} {r : Site → ℤ} {W m u v : ℤ}

private theorem across (h : Setup S r W m u v) {a b c q : Site} (ha : tie S r a)
    (hb : tie S r b) (hc : tie S r c) (eq : area a b c=W)
    (hq : q∈S) (neg : r q≤0) (pos : 0<z r W a b q) :
    (S.count c:ℤ)≤S.count (a+b-c)+(4*m^2-W)+3*errorSum S r:=by
  let d:=a+b-c
  have up : davenport_det a b≤4*m^2-W:=by
    by_contra! bad
    have t:=calc_z h ha hb hq
    have t0:=cap h ha.1 hb.1 hc.1
    have dp : 0<davenport_det a b:=by rw [eq] at t0;have:=abs_le.mp t0;omega
    have y:=mul_le_mul_of_nonneg_left (show 1≤z r W a b q by omega) (wpos h).le
    linarith only [t,y,bad,(abs_le.mp (cap h ha.1 hb.1 hq)).2,mul_nonpos_of_nonpos_of_nonneg neg dp.le]
  have zc : z r W a b c=1:=by
    have t:=calc_z h ha hb hc.1
    rw [hc.2,eq] at t
    apply mul_left_cancel₀ (wpos h).ne';linarith only [t]
  have e : (S.map (fun p=>delta c p-delta d p-3*err r p)).sum≤(S.map (z r W a b)).sum:=by
    apply sumLe;intro p hp
    have dc : 0≤delta d p:=by unfold delta;split <;> norm_num
    have ep : 0≤err r p:=abs_nonneg _
    by_cases pc : p=c
    · subst p
      have k : delta c c=1:=by simp [delta]
      omega
    have zz : delta c p=0:=if_neg pc
    have co:=abs_le.mp (costs h ha hb hp)
    by_cases t : err r p=0
    · have rp : r p=1:=by simpa [err,sub_eq_zero] using t
      have gp : tie S r p:=⟨hp,rp⟩
      by_cases y : z r W a b p= -1
      · obtain ⟨s,f,g⟩:=coordinates h ha hb hc eq hp
        have l:=unit h hb hc gp;have k:=unit h hc ha gp
        have x : z r W b c p=1:=by omega
        have u : z r W c a p=1:=by omega
        rw [x,u,y] at f g
        have pd : p=d:=by
          ext <;> simp only [d,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> linarith only [f,g]
        have : delta d p=1:=if_pos pd
        omega
      omega
    omega
  have tot (T : Multiset Site) :
      (T.map (fun p=>delta c p-delta d p-3*err r p)).sum=
       (T.map (delta c)).sum-(T.map (delta d)).sum-3*errorSum T r:=by
    induction T using Multiset.induction_on with
    | empty => simp [errorSum]
    | cons p T ih =>
      unfold errorSum at *
      simp only [map_cons,sum_cons,ih];ring
  rw [sum_z h ha hb,tot,dsum,dsum] at e
  dsimp [d] at e;omega

private theorem small (S : Multiset Site) (r : Site → ℤ) {q : Site} (hq : q∈S) :
    err r q≤errorSum S r:=by
  obtain ⟨T,eq⟩:=exists_cons_of_mem hq
  rw [eq,errorSum,map_cons,sum_cons]
  exact le_add_of_nonneg_right (en T r)

private theorem negative (h : Setup S r W m u v) {a b c q : Site}
    (ha : thick S r (errorSum S r+1) a) (hb : thick S r (errorSum S r+1) b)
    (hc : thick S r (errorSum S r+1) c) (eq : area a b c=W)
    (hq : q∈S) (neg : r q≤0)
    (nx : z r W b c q≤0) (ny : z r W c a q≤0) (nz : z r W a b q≤0) : False:=by
  let x:=(-z r W b c q).toNat
  let y:=(-z r W c a q).toNat
  let t:=(-z r W a b q).toNat
  have hx : (x:ℤ)= -z r W b c q:=Int.toNat_of_nonneg (by omega)
  have hy : (y:ℤ)= -z r W c a q:=Int.toNat_of_nonneg (by omega)
  have ht : (t:ℤ)= -z r W a b q:=Int.toNat_of_nonneg (by omega)
  have qa : q≠a:=by intro e;rw [e,ha.1.2] at neg;omega
  have qb : q≠b:=by intro e;rw [e,hb.1.2] at neg;omega
  have qc : q≠c:=by intro e;rw [e,hc.1.2] at neg;omega
  obtain ⟨s,f,g⟩:=coordinates h ha.1 hb.1 hc.1 eq hq
  let T:=q ::ₘ (replicate x a+replicate y b+replicate t c)
  have lt : (T.card:ℤ)≤errorSum S r:=by
    have l:=(neg_le_abs _).trans (small S r hq)
    change -(r q-1)≤_ at l
    simp only [T,card_cons,card_add,card_replicate,Nat.cast_add,Nat.cast_one]
    omega
  have sub : T≤S:=by
    apply le_iff_count.mpr
    intro p
    by_cases e : p=q
    · subst p
      have l : T.count q=1:=by simp [T,count_replicate,qa,qb,qc,qa.symm,qb.symm,qc.symm]
      rw [l];exact count_pos.mpr hq
    have l:=count_le_card p T
    by_cases ea : p=a
    · subst p;have:=ha.2;omega
    by_cases eb : p=b
    · subst p;have:=hb.2;omega
    by_cases ec : p=c
    · subst p;have:=hc.2;omega
    simp [T,count_replicate,e,Ne.symm e,ea,eb,ec,Ne.symm ea,Ne.symm eb,Ne.symm ec]
  have zero : T.sum=0:=by
    dsimp [T]
    rw [sum_cons,sum_add,sum_add,sum_replicate,sum_replicate,sum_replicate]
    apply Prod.ext <;>
      simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd] <;>
      simp only [nsmul_eq_mul,hx,hy,ht] <;> linarith only [f,g]
  have eqT:=congrArg card (h.atom.2.2 T sub (by simp [T]) zero)
  have:=count_le_card a S
  have:=ha.2
  omega
end HighPos

namespace HighPos
open Multiset
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {S : Multiset Site} {r : Site → ℤ} {W m u v : ℤ}

private theorem turn (h : Setup S r W m u v) {a b c q : Site} {T : ℤ} (te : errorSum S r<T)
    (td : 4*m^2-W+3*errorSum S r≤T) (ha : thick S r (2*T) a)
    (hb : thick S r (2*T) b) (hc : thick S r (2*T) c) (eq : area a b c=W)
    (hq : q∈S) (neg : r q≤0) (pos : 0<z r W a b q) : False:=by
  have sm:=en S r
  let d:=a+b-c
  have dm : T≤(S.count d:ℤ):=by
    have t:=across h ha.1 hb.1 hc.1 eq hq neg pos
    have:=hc.2
    dsimp [d];omega
  have hd:=mass S r d T te dm
  have e : area b a d=W:=by
    rw [←eq];simp [d,area,davenport_det];ring
  have n : z r W b a q≤0:=by
    have k:=calc_z h hb.1 ha.1 hq
    have g:=calc_z h ha.1 hb.1 hq
    rw [back,show davenport_det b a= -davenport_det a b by unfold davenport_det;ring] at k
    have l : z r W b a q= -z r W a b q:=by
      apply mul_left_cancel₀ (wpos h).ne'
      linarith only [k,g]
    omega
  refine negative h (a:=b) (b:=a) (c:=d)
    ⟨hb.1,by have:=hb.2;omega⟩ ⟨ha.1,by have:=ha.2;omega⟩ ⟨hd.1,by omega⟩ e hq neg ?_ ?_ n
  · by_contra! bad
    have t:=across h ha.1 hd.1 hb.1 ((cycle b a d).trans e) hq neg bad
    have he : a+d-b∈S:=count_pos.mp (by have:=hb.2;omega)
    have impossible:=cap h hb.1.1 hc.1.1 he
    have double : area b c (a+d-b)=2*W:=by
      rw [←eq];simp [d,area,davenport_det];ring
    rw [double] at impossible
    linarith only [(abs_le.mp impossible).2,h.full]
  · by_contra! bad
    have t:=across h hd.1 hb.1 ha.1 ((cycle a d b).trans ((cycle b a d).trans e)) hq neg bad
    have he : d+b-a∈S:=count_pos.mp (by have:=ha.2;omega)
    have impossible:=cap h hc.1.1 ha.1.1 he
    have double : area c a (d+b-a)=2*W:=by
      rw [←eq];simp [d,area,davenport_det];ring
    rw [double] at impossible
    linarith only [(abs_le.mp impossible).2,h.full]

private theorem sign (h : Setup S r W m u v) {a b : Site} {T : ℤ} (te : errorSum S r<T)
    (td : 4*m^2-W+3*errorSum S r≤T) (xa : 10*T≤S.count a) (xb : 10*T≤S.count b)
    (large : 10*T≤davenport_det a b) : ∀ q∈S,0<r q:=by
  have sm:=en S r
  have ha:=mass S r a (2*T) (by omega) (by omega)
  have hb:=mass S r b (2*T) (by omega) (by omega)
  obtain ⟨c,hc,e⟩:=plenty h ha.1 hb.1 (2*T) (by omega) (by omega)
  intro q hq
  by_contra! neg
  have g:=(cycle a b c).trans e
  have k:=(cycle b c a).trans g
  refine negative h (a:=a) (b:=b) (c:=c)
    ⟨ha.1,by have:=ha.2;omega⟩ ⟨hb.1,by have:=hb.2;omega⟩ ⟨hc.1,by have:=hc.2;omega⟩ e hq neg
    (le_of_not_gt (turn h te td hb hc ha g hq neg))
    (le_of_not_gt (turn h te td hc ha hb k hq neg))
    (le_of_not_gt (turn h te td ha hb hc e hq neg))

private theorem compare (S : Multiset Site) (r : Site → ℤ) :
    (S.card:ℤ)≤(S.map r).sum+errorSum S r:=by
  induction S using Multiset.induction_on with
  | empty => simp [errorSum]
  | cons p S ih =>
    unfold errorSum at *
    simp only [card_cons,map_cons,sum_cons,Nat.cast_add,Nat.cast_one]
    have e : -(r p-1)≤err r p:=neg_le_abs _
    omega
end HighPos
open HighPos

theorem almost_unit_character_prices_are_positive_at_a_large_frequent_determinant
    (δ : ℚ) (dp : 0<δ) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ m≥N,∀ S : Multiset (ℤ×ℤ),
      multiset_is_minimal_zero_sum S → (∀ p∈S,p∈int_box_two m) → 4*m^2≤S.card+2*m →
      (∃ a∈S,∃ b∈S,δ*(m:ℚ)^2≤S.count a ∧ δ*(m:ℚ)^2≤S.count b ∧
        δ*(m:ℚ)^2≤|(davenport_det a b:ℚ)|) →
      ∀ (W u v : ℤ) (r : ℤ×ℤ → ℤ),0<W → W≤4*(m:ℤ)^2 →
        (∀ p∈S,W ∣ r p - (u*p.1+v*p.2)) → (S.map r).sum=W →
        ((S.map (fun p => |r p-1|)).sum:ℚ)≤ε*(m:ℚ)^2 → ∀ p∈S,0<r p := by
  let ε:=min (δ/100) (1/100:ℚ)
  have ep : 0<ε:=by dsimp [ε];positivity
  obtain ⟨N,n⟩:=exists_nat_gt (1/ε)
  refine ⟨ε,ep,N+1,?_⟩
  rintro m hm S atom box len ⟨a,ha,b,hb,xa,xb,d⟩ W u v r wp wu lin total cap
  let E:=HighPos.errorSum S r
  let T:=2*(m:ℤ)+4*E
  have mp : (0:ℤ)< m:=by omega
  have h : (1:ℚ)/ε<(m:ℚ):=n.trans_le (by exact_mod_cast (by omega : N≤ m))
  have upper : (m:ℚ)<ε*(m:ℚ)^2:=by
    have p : (0:ℚ)< m:=by exact_mod_cast mp
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ ep).mp h) p]
  have e : (E:ℚ)≤ε*(m:ℚ)^2:=cap
  have en : 0≤E:=HighPos.en S r
  have cost:=HighPos.compare S r;rw [total] at cost
  have lo : 4*(m:ℤ)^2≤W+2*m+E:=by
    have l : 4*(m:ℤ)^2≤S.card+2*(m:ℤ):=by exact_mod_cast len
    change (S.card:ℤ)≤W+E at cost
    omega
  have small : 2*(m:ℤ)+E<(m:ℤ)^2:=by
    have l:=mul_le_mul_of_nonneg_right (show ε≤1/100 from min_le_right ..) (sq_nonneg (m:ℚ))
    have y : 2*(m:ℚ)+E<(m:ℚ)^2:=by linarith only [l,upper,e,sq_nonneg (m:ℚ)]
    exact_mod_cast y
  have setup : HighPos.Setup S r W m u v:=by
    refine ⟨atom,mp,?_,total,lin,by omega⟩
    intro p hp
    have y:=box p hp
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at y
    exact ⟨y.1.1,y.1.2,y.2⟩
  have t : 10*(T:ℚ)≤δ*(m:ℚ)^2:=by
    have l:=mul_le_mul_of_nonneg_right (show ε≤δ/100 from min_le_left ..) (sq_nonneg (m:ℚ))
    dsimp only [T];push_cast
    linarith only [e,upper,l,show 0≤δ*(m:ℚ)^2 by positivity]
  have ca : 10*T≤(S.count a:ℤ):=by exact_mod_cast t.trans xa
  have cb : 10*T≤(S.count b:ℤ):=by exact_mod_cast t.trans xb
  have dc : 10*T≤|davenport_det a b|:=by exact_mod_cast t.trans d
  have te : HighPos.errorSum S r<T:=by change E<T;dsimp [T];omega
  have td : 4*(m:ℤ)^2-W+3*HighPos.errorSum S r≤T:=by
    change 4*(m:ℤ)^2-W+3*E≤T;dsimp [T];omega
  rw [abs_eq_max_neg] at dc
  rcases le_max_iff.mp dc with h|h
  · exact HighPos.sign setup te td ca cb h
  · exact HighPos.sign setup te td cb ca (by unfold davenport_det at h ⊢;linarith only [h])
