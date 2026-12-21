import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.Tcs.FlatBinaryFourMeeting
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# flat_binary_slice_incompatibility

Topic: quantum   Node: fe2a3f09dafd

Provenance: helper lemma. OP-4076. Structural step in the six-qubit case for signed flat probes. Uses the binary negative-norm congruence and the previously established compression criterion for the energy gap.

There is no system of arrays satisfying ProbeSpace.ArrayData on a sixteen-point symplectic space.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

abbrev I := Fin 3
abbrev allDiff (i j k : I) := i≠j ∧ i≠k ∧ j≠k
lemma next (i : I) : allDiff i (i+1) (i+2) := by fin_cases i <;> decide
lemma cycle {i j k} (s : allDiff i j k) : allDiff j k i := ⟨s.2.2,s.1.symm,s.2.1.symm⟩
lemma sw {i j k} (s : allDiff i j k) : allDiff i k j := ⟨s.2.1,s.1,s.2.2.symm⟩
lemma otheri : ∀ i j : I, i≠j → ∃ k, allDiff i j k := by decide
lemma all3 : ∀ i j k l, allDiff i j k → l=i ∨ l=j ∨ l=k := by decide
lemma two3 : ∀ i j k, allDiff i j k → j=i+1 ∧ k=i+2 ∨ j=i+2 ∧ k=i+1 := by decide

def prodrow (F : I → I → G → ℤ) (i y : I) := F i (y+1) * F i (y+2)
def PlaneAt (F : I → I → G → ℤ) (i y : I) := support (ft (prodrow F i y))
structure ArrayData (F H : I → I → G → ℤ) : Prop where
  card : Fintype.card G = 16
  sg (i j) : unit (F i j)
  tr (i j x) : ft (F i j) x = -4 * F j i x
  pair (i j k) : j≠k → sparse (F i j * F i k)
  triple (i j k) : allDiff i j k → bent (F i j * F i k * F i i)
  miss (y x) : ¬∀ i, x∈PlaneAt F i y
  magn (y u x) : H y u x=0 ∨ H y u x=1 ∨ H y u x= -1
  link (y u x) : ft (H y u) x = -4 * H u y x
  same (y u j k x) : allDiff u j k →
    (H y u x≠0 ↔ (x∈PlaneAt F j y ↔ x∈PlaneAt F k y))
  mult (y i j k x) : allDiff i j k → H y i x≠0 → H y j x≠0 → H y k x≠0 →
    H y i x * H y j x * H y k x=1

variable {F H : I → I → G → ℤ} (d : ArrayData F H)
namespace ArrayData
include d
lemma eigd (i) : eig 4 (F i i) := d.tr i i
lemma quad (i) : polarq (F i i) := neg_quad d.card (d.eigd i) (d.sg i i)
lemma rowb (i j) : bent (F i j) := by
  intro x
  rw [d.tr]
  rcases d.sg j i x with e|e <;> rw [e] <;> decide
lemma row (i j k) (p : j≠k) : Four (F i j*F i k) := by
  have sp := d.pair i j k p
  have b : bent ((F i j*F i k)*F i i) := by
    by_cases a : i=j
    · subst j
      have z : F i i*F i k*F i i=F i k := by
        ext x
        simp only [Pi.mul_apply]
        rw [mul_right_comm,unit2 (d.sg i i),one_mul]
      rw [z]
      exact d.rowb _ _
    by_cases e : i=k
    · subst k
      have z : F i j*F i i*F i i=F i j := by
        ext x
        simp only [Pi.mul_apply]
        rw [mul_assoc,unit2 (d.sg i i),mul_one]
      rw [z]
      exact d.rowb _ _
    exact d.triple i j k ⟨a,e,p⟩
  obtain ⟨l,g⟩ := sparse_plane d.card sp (d.sg i i) (d.eigd i) b
  exact ⟨sp,l,g⟩
lemma pr (i y) : Four (prodrow F i y) := d.row _ _ _ (next y).2.2
lemma included (i j) : axes (F i i * F i j) ⊆ axes (F j j * F j i) := by
  intro e u
  obtain ⟨w,_,g⟩ := drag (d.sg i i) (d.quad i) (d.sg i j) u
  exact dragged (d.sg j j) (d.quad j) (carry (d.tr i j) g)
lemma eqax (i j) : axes (F i i * F i j)=axes (F j j * F j i) :=
  Subset.antisymm (d.included _ _) (d.included _ _)

def meets (L M : Finset G) := L≠M ∧ ∃ e, e≠0 ∧ e∈L ∧ e∈M
omit d in
lemma meets.symm {L M : Finset G} (h : meets L M) : meets M L := by
  obtain ⟨p,e,k,g,l⟩ := h
  exact ⟨p.symm,e,k,l,g⟩
lemma cross (i j k l : I) (h : allDiff j k l) :
    meets (axes (F i j * F i k)) (axes (F i j * F i l)) := by
  apply intersect d.card (d.row i j k h.1) (d.row i j l h.2.1)
  have e : (F i j*F i k)*(F i j*F i l)=F i k*F i l := by
    funext x
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm,unit2 (d.sg i j),one_mul]
  rw [e]
  exact d.row _ _ _ h.2.2
lemma prax (i y j k) (h : allDiff y j k) :
    axes (prodrow F i y) = axes (F j j * F j k) := by
  have ee : prodrow F i y=F i j*F i k := by
    rcases two3 _ _ _ h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [prodrow,mul_comm]
  rw [ee]
  rcases all3 y j k i h with t|t|t <;> subst i
  · have v := d.cross y y j k h
    have a := d.cross y j y k (sw (cycle h))
    have b := d.cross y k y j (cycle (cycle h))
    rw [mul_comm (F y j) (F y y)] at a
    rw [mul_comm (F y k) (F y j),mul_comm (F y k) (F y y)] at b
    have u := d.cross j j y k (sw (cycle h))
    rw [← d.eqax y j] at u
    have w := d.cross k k y j (cycle (cycle h))
    rw [← d.eqax y k,← d.eqax j k] at w
    have l := (d.row y y j h.1).lag
    have m := (d.row y y k h.2.1).lag
    have n := (d.row y j k h.2.2).lag
    have t := (d.row j j k h.2.2).lag
    obtain ⟨ne,e,en,e1,e2⟩ := v
    have e3 := Lag.meet d.card l m n ne e1 e2 en a.symm.2 b.symm.2
    have e4 := Lag.meet d.card l m t ne e1 e2 en u.symm.2 w.symm.2
    exact Lag.other d.card l m n t en e1 e2 e3 e4 ne a.1.symm b.1.symm u.1.symm w.1.symm
  · rfl
  · rw [mul_comm, d.eqax]
lemma shape :
    ∃ (L : I → Finset G) (e : G), e≠0 ∧ (∀ y, Lag (L y)) ∧
      (∀ y, e∈L y) ∧ Function.Injective L ∧ ∀ i y, axes (prodrow F i y) = L y := by
  let L := fun y => axes (F (y+1) (y+1) * F (y+1) (y+2))
  have eq : ∀ i y, axes (prodrow F i y) = L y := fun i y => d.prax i y _ _ (next y)
  have l (y) : Lag (L y) := by rw [← eq 0]; exact (d.pr _ _).lag
  have j (y u : I) (ne : y≠u) : meets (L y) (L u) := by
    obtain ⟨w,t⟩ := otheri y u ne
    rw [← eq w y,← eq w u,d.prax w y w u (sw t),d.prax w u w y (cycle t)]
    exact d.cross _ _ _ _ (sw (cycle (cycle t)))
  obtain ⟨p,e,k,i1,i2⟩ := j 0 1 (by decide)
  have i3 := Lag.meet d.card (l 0) (l 1) (l 2) p i1 i2 k (j 2 0 (by decide)).2
    (j 2 1 (by decide)).2
  exact ⟨L,e,k,l,fun y => by fin_cases y <;> assumption,
    fun y u h => by by_contra g;exact (j y u g).1 h,eq⟩

end ArrayData

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

variable {e x y : G} {g : G → ℤ}
def half (e : G) (v : ℤ) : Finset G := univ.filter fun w => χ e w=v
lemma hsize (card : Fintype.card G=16) (en : e≠0) {v : ℤ} (hv : v=1 ∨ v= -1) :
    (half e v).card=8 := by
  have t (x : G) : 1+v*χ e x = if χ e x=v then (2:ℤ) else 0 := by
    rcases signs e x with h|h <;> rcases hv with u|u <;> norm_num [h,u]
  have s := sum_congr (s₁:=univ) rfl (fun i _ => t i)
  rw [sum_add_distrib,← mul_sum,ortho,if_neg en,← sum_filter,sum_const,sum_const] at s
  simp only [nsmul_eq_mul,card_univ,card] at s
  unfold half
  omega

lemma const_axis (p : Four f) (a : e∈axes f) (k : x∈support (ft f)) (l : y∈support (ft f)) :
    χ e x=χ e y := by
  obtain ⟨u,h⟩ := (period_support f e).mp a
  rw [h _ k,h _ l]
lemma equal_translates (p : Four f) (q : Four g) (u : axes f=axes g) :
    support (ft f) = support (ft g) ∨ Disjoint (support (ft f)) (support (ft g)) := by
  by_cases w : Disjoint (support (ft f)) (support (ft g))
  · exact Or.inr w
  obtain ⟨x,h,k⟩ := not_disjoint_iff.mp w
  exact Or.inl (by ext z;rw [p.diff h,q.diff k,u])

lemma half_pair (card : Fintype.card G=16) (p : Four f) (q : Four g) (u : axes f=axes g)
    (d : support (ft f) ≠ support (ft g)) (en : e≠0) (a : e∈axes f)
    {v : ℤ} (hv : v=1 ∨ v= -1) (k : ∀ x∈support (ft f), χ e x=v)
    (l : ∀ x∈support (ft g), χ e x=v) (x : G) :
    (x∈support (ft f) ↔ x∈support (ft g)) ↔ χ e x= -v := by
  have di := (equal_translates p q u).resolve_left d
  have he : support (ft f) ∪ support (ft g) = half e v := by
    apply eq_of_subset_of_card_le
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hy with w|w
      · exact k _ w
      · exact l _ w
    rw [card_union_of_disjoint di,p.cardfreq,q.cardfreq,hsize card en hv]
  have w : x∈support (ft f) ∨ x∈support (ft g) ↔ χ e x=v := by
    rw [← mem_union,he];simp [half]
  have ne : χ e x= -v ↔ χ e x≠v := by
    rcases hv with rfl|rfl <;> rcases signs e x with r|r <;> omega
  have a0 : x∈support (ft f) → x∉support (ft g) := fun j => disjoint_left.mp di j
  rw [ne,ne_eq,← w]
  tauto

lemma mult_per {d a b : ℤ} (v : ∀ x, f (x+e)=a*χ e x*f x)
    (w : ∀ x, g (x+e)=b*χ e x*g x) (hh : d=a*b)
    {y : G} (p : y∈support (ft (f*g))) : χ e y=d := by
  have h := ft_shift (f*g) e y
  have s : (fun x => (f*g) (x+e)) = fun x => d*(f*g) x := by
    funext x
    rw [Pi.mul_apply,Pi.mul_apply,v,w,hh]
    rcases signs e x with r|r <;> rw [r] <;> ring
  rw [s,cs y e] at h
  apply mul_right_cancel₀ (show ft (f*g) y≠0 from (mem_filter.mp p).2)
  rw [← h,ft,ft,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma transport {w : G → ℤ} {d : ℤ} (h : ∀ x, ft f x= -4*w x)
    (p : ∀ x, f x≠0 → χ e x=d) (x : G) : w (x+e)=d*w x := by
  have t : ft f (x+e) = d*ft f x := by
    rw [ft,ft,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases u : f y=0
    · simp [u]
    rw [cl,p _ u]
    ring
  rw [h,h] at t
  linarith

variable {F H : I → I → G → ℤ}
namespace ArrayData
variable (d : ArrayData F H)
include d
lemma prEq {y j k : I} (s : allDiff y j k) (i : I) :
    prodrow F i y=F i j*F i k := by
  rcases two3 _ _ _ s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [prodrow,mul_comm]

lemma chars {L : I → Finset G} (el : ∀ y,e∈L y)
    (ax : ∀ i y,axes (prodrow F i y)=L y) :
    ∃ D : I → I → ℤ, (∀ i j, D i j=D j i) ∧
      ∀ i y j k, allDiff y j k → ∀ x∈PlaneAt F i y, χ e x=D i j*D i k := by
  have h (i j) : ∃ v, ∀ x, F i j (x+e)=v*χ e x*F i j x := by
    by_cases ne : i=j
    · subst j; exact ⟨_,fun x => twist (d.sg i i) (d.quad i) x e⟩
    obtain ⟨k,t⟩ := otheri i j ne
    have u : e∈axes (F i i * F i j) := by
      rw [← d.prEq (cycle (cycle t)) i,ax]; exact el _
    obtain ⟨w,_,p⟩ := drag (d.sg i i) (d.quad i) (d.sg i j) u
    exact ⟨w,p⟩
  choose D hD using h
  refine ⟨D,fun i j => ?_,fun i y j k s x hx => ?_⟩
  · have a := carry (d.tr i j) (hD i j) 0
    rw [hD,cz,mul_one,mul_one] at a
    exact (mul_right_cancel₀ (by rcases d.sg j i 0 with u|u <;> omega) a).symm
  · unfold PlaneAt at hx
    rw [d.prEq s] at hx
    exact mult_per (hD i j) (hD i k) rfl hx

lemma obstruct {L : I → Finset G} (ll : ∀ y,Lag (L y)) (en : e≠0) (el : ∀ y,e∈L y)
    (ax : ∀ i y,axes (prodrow F i y)=L y)
    {y u i j : I} (s : allDiff u i j)
    {a b : ℤ} (p : ∀ x∈PlaneAt F i y,χ e x=a)
    (q : ∀ x∈PlaneAt F j y,χ e x=b) (ne : a≠b) :
    ∃ n∈L y, n≠0 ∧ n≠e ∧ ∃ t : ℤ, (t=1 ∨ t= -1) ∧
      ∀ x, H y u x≠0 ↔ χ n x=t := by
  obtain ⟨x,hx⟩ := (d.pr i y).exists_freq
  obtain ⟨z,hz⟩ := (d.pr j y).exists_freq
  obtain ⟨n,hn,n0,me⟩ := (ll y).hue (el y) en (x+z)
  have ex : χ n x=χ n z := by
    rw [cr] at me
    rcases signs n x with l|l <;> rw [l] at me ⊢ <;> omega
  have dif : n≠e := by
    intro r; subst n
    rw [p _ hx,q _ hz] at ex
    contradiction
  have dist : PlaneAt F i y ≠ PlaneAt F j y := by
    intro h
    have a1 : x∈PlaneAt F j y := h ▸ (show x∈PlaneAt F i y from hx)
    exact ne ((p _ hx).symm.trans (q _ a1))
  refine ⟨n,hn,n0,dif,-χ n x,by rcases signs n x with l|l <;> omega,fun w => ?_⟩
  rw [d.same _ _ _ _ _ s]
  exact half_pair d.card (d.pr i y) (d.pr j y) ((ax i y).trans (ax j y).symm)
    dist n0 (by rwa [ax]) (signs n x)
    (fun _ h => const_axis (d.pr i y) (by rwa [ax]) h hx)
    (fun _ h => (const_axis (d.pr j y) (by rwa [ax]) h hz).trans ex.symm) w
end ArrayData

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

variable {e x : G} {F H : I → I → G → ℤ}
namespace ArrayData
variable (d : ArrayData F H)
include d
lemma compatible {L : I → Finset G} (ll : ∀ y,Lag (L y)) (en : e≠0) (el : ∀ y,e∈L y)
    (li : Function.Injective L) (ax : ∀ i y,axes (prodrow F i y)=L y)
    {D : I → I → ℤ} (ds : ∀ i j, D i j=D j i)
    (dc : ∀ i y j k, allDiff y j k → ∀ x∈PlaneAt F i y, χ e x=D i j*D i k)
    {y u : I} (ne : y≠u) (i j k l : I) (h : allDiff u i j) (g : allDiff y k l) :
    D i k * D i l = D j k * D j l := by
  have z : ∀ i j, D i j=1 ∨ D i j= -1 := by
    intro a b
    obtain ⟨x,hx⟩ := (d.pr a (b+2)).exists_freq
    have t := dc a _ _ _ (next (b+2)) x hx
    rw [show b+2+1=b by fin_cases b <;> decide] at t
    have t' := signs e x
    rw [t] at t'
    have e1 : IsUnit (D a b*D a (b+2+2)) := by
      rcases t' with r|r <;> rw [r] <;> simp
    exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left e1)
  by_contra bad
  have rev : D k i*D k j≠D l i*D l j := by
    rw [ds k i,ds k j,ds l i,ds l j]
    rcases z i k with a|a <;> rcases z i l with b|b <;>
      rcases z j k with c|c <;> rcases z j l with d|d <;>
      rw [a,b,c,d] at bad ⊢ <;> norm_num at *
  obtain ⟨s,ps,s0,se,a,as',hs⟩ := d.obstruct ll en el ax h (dc i y k l g) (dc j y k l g) bad
  obtain ⟨t,pt,t0,te,b,bs,ht⟩ := d.obstruct ll en el ax g (dc k u i j h) (dc l u i j h) rev
  have st := Lag.negative d.card (ll y) (ll u) (li.ne ne) (el y) (el u) en ps pt s0 se t0 te
  obtain ⟨x,hx⟩ : ∃ x, χ t x=b := by
    rcases bs with rfl|rfl
    · exact ⟨0,cz _⟩
    exact away t0
  have h1 := transport (d.link y u) (e:=s) (d:=a) (fun x => (hs x).mp) x
  have t1 : H u y (x+s)≠0 := by
    rw [h1]
    exact mul_ne_zero (by omega) ((ht x).mpr hx)
  have t2 := (ht _).mp t1
  rw [cr,hx,cs t s,st] at t2
  omega

lemma aligned {L : I → Finset G} (ll : ∀ y,Lag (L y)) (en : e≠0) (el : ∀ y,e∈L y)
    (li : Function.Injective L) (ax : ∀ i y,axes (prodrow F i y)=L y)
    (y : I) : ∃ a : ℤ, (a=1 ∨ a= -1) ∧ ∀ i, ∀ x∈PlaneAt F i y, χ e x=a := by
  obtain ⟨D,ds,dc⟩ := d.chars el ax
  obtain ⟨x,hx⟩ := (d.pr y y).exists_freq
  refine ⟨χ e x,signs _ _,fun i w hw => ?_⟩
  rw [dc y _ _ _ (next y) x hx,dc i _ _ _ (next y) w hw]
  by_cases a : i=y
  · rw [a]
  obtain ⟨u,q⟩ := otheri i y a
  exact d.compatible ll en el li ax ds dc q.2.2 _ _ _ _ (cycle (cycle q)) (next y)

omit d in
def full (H : I → I → G → ℤ) (y u : I) := ∀ x, H y u x≠0
lemma all_iff (y u j k : I) (s : allDiff u j k) :
    full H y u ↔ PlaneAt F j y = PlaneAt F k y := by
  simp only [full,d.same y u j k _ s,Finset.ext_iff]
lemma half_or {L : Finset G} {y : I} (el : e∈L) (en : e≠0)
    (ax : ∀ i,axes (prodrow F i y)=L) {a : ℤ} (v : a=1 ∨ a= -1)
    (g : ∀ i, ∀ x∈PlaneAt F i y, χ e x=a)
    (u : I) (ne : ¬full H y u) (x : G) : H y u x≠0 ↔ χ e x= -a := by
  have t := next u
  rw [d.all_iff _ _ _ _ t] at ne
  rw [d.same _ _ _ _ _ t]
  exact half_pair d.card (d.pr (u+1) y) (d.pr (u+2) y) ((ax _).trans (ax _).symm)
    ne en (by rwa [ax]) v (g _) (g _) _

lemma unique {L : Finset G} {y : I} (el : e∈L) (en : e≠0)
    (ax : ∀ i,axes (prodrow F i y)=L) {a : ℤ} (v : a=1 ∨ a= -1)
    (g : ∀ i, ∀ x∈PlaneAt F i y, χ e x=a) : ∃! u, full H y u := by
  have ex : ∃ u, full H y u := by
    by_contra! h
    obtain ⟨x,hx⟩ := (d.pr 0 y).exists_freq
    have m := g 0 x hx
    have u (i : I) : H y i x=0 := by
      by_contra ne
      have k := (d.half_or el en ax v g i (h i) x).mp ne
      omega
    have t (i j k : I) (s : allDiff i j k) :
        ¬(x∈PlaneAt F j y ↔ x∈PlaneAt F k y) := by
      rw [← d.same y i _ _ x s,u i]; simp
    have t1 := t 0 1 2 (by decide)
    have t2 := t 1 2 0 (by decide)
    have t3 := t 2 0 1 (by decide)
    tauto
  obtain ⟨u,hu⟩ := ex
  refine ⟨u,hu,fun v hv => ?_⟩
  by_contra ne
  obtain ⟨i,w⟩ := otheri v u ne
  obtain ⟨x,hx⟩ := (d.pr i y).exists_freq
  apply d.miss y x
  have t1 := (d.same _ _ _ _ x w).mp (hv x)
  have t2 := (d.same _ _ _ _ x (cycle w)).mp (hu x)
  intro j
  rcases all3 _ _ _ j w with rfl|rfl|rfl
  · exact t2.mp hx
  · exact t1.mpr hx
  · exact hx

lemma reversed (i j : I) (w : full H i j) : full H j i := by
  have t := pars (H i j)
  have s (x : G) : H i j x^2=1 := by
    rcases (d.magn i j x).resolve_left (w x) with e|e <;> rw [e] <;> decide
  simp only [d.link,s,mul_pow,sum_const,nsmul_eq_mul,card_univ,d.card,mul_one,← mul_sum] at t
  have z (x : G) : 0≤1-H j i x^2 := by
    rcases d.magn j i x with e|e|e <;> rw [e] <;> decide
  intro x a
  have k := single_le_sum (s:=univ) (f:=fun x => 1-H j i x^2) (fun y _ => z y) (mem_univ x)
  rw [sum_sub_distrib,sum_const,card_univ,d.card,a] at k
  norm_num at t k
  omega

lemma point (g : ∀ i, ∃! j, full H i j) : ∃ i, full H i i := by
  choose p hp hu using g
  have v (i) : p (p i)=i := (hu (p i) _ (d.reversed _ _ (hp i))).symm
  have fix (i) (h : p i=i) : ∃ i, full H i i := ⟨i,by simpa only [h] using hp i⟩
  by_cases t : p 0=0
  · exact fix _ t
  obtain ⟨j,dj⟩ := otheri (p 0) 0 t
  apply fix j
  rcases all3 _ _ _ (p j) dj with e|e|e
  · exact False.elim (dj.2.2 ((v j).symm.trans ((congrArg p e).trans (v 0))).symm)
  · exact False.elim (dj.2.1 ((congrArg p e).symm.trans (v j)))
  · exact e
end ArrayData

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

variable {a b : G}
lemma half_trace (ab : χ a b= -1) (f : G → ℤ) (t : Bool) :
    let v := SignedChart.val t
    4*(∑ y : Face a b, f ((y:G)+tag b t)) =
      ft f 0 + ft f b + v*ft f a + v*ft f (b+a) := by
  intro v
  have p (x : Face a b) : χ a (x:G)=1 := (near x).1
  have q (x : Face a b) : χ b (x:G)=1 := (near x).2
  simp only [ft,quad_sum ab,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases t <;> simp only [v,SignedChart.val,tag,Bool.false_eq_true,if_false,if_true,
    add_zero,cl,cr,p,q,diag,ab,(cs b a).trans ab,zc] <;> ring

lemma four_bits {s t u v : ℤ} (h1 : s=1 ∨ s= -1) (h2 : t=1 ∨ t= -1)
    (h3 : u=1 ∨ u= -1) (h4 : v=1 ∨ v= -1) (p : s*t*u*v= -1) :
    s+t+u+v=2 ∨ s+t+u+v= -2 := by
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;>
    rcases h4 with rfl|rfl <;> first | decide | omega

lemma twist_sum (card : Fintype.card G=16) (ab : χ a b= -1) (t : Bool)
    (j : unit f) (hf : eig 4 f) :
    (∑ y : Face a b, f ((y:G)+tag b t))=2 ∨ (∑ y : Face a b, f ((y:G)+tag b t))= -2 := by
  have p := neg_quad card hf j b a
  rw [cs,ab] at p
  have e := half_trace ab f t
  dsimp only at e
  simp only [hf _] at e
  cases t
  · have h := four_bits (j 0) (j b) (j a) (j _) p
    norm_num [SignedChart.val] at e
    omega
  · have h := four_bits (j 0) (j b)
      (show -f a=1 ∨ -f a= -1 by have := j a;omega)
      (show -f (b+a)=1 ∨ -f (b+a)= -1 by have := j (b+a);omega)
      (by rw [mul_neg,mul_neg,neg_mul,neg_neg,p])
    norm_num [SignedChart.val] at e
    omega

lemma part_sum {g : G → ℤ} (ab : χ a b= -1) (t : Bool)
    (h : ∀ x, ft f x = -4*g x) (sg : ∀ x, g x=0 ∨ g x=1 ∨ g x= -1)
    (p : ∀ x, f x≠0 ↔ χ a x=SignedChart.val t)
    {v : ℤ} (hv : v=1 ∨ v= -1) (q : ∀ x, g x≠0 ↔ χ a x=v) :
    (∑ y : Face a b, f ((y:G)+tag b t))=2 ∨ (∑ y : Face a b, f ((y:G)+tag b t))= -2 := by
  have i := transport h (fun x => (p x).mp) 0
  have j := transport h (fun x => (p x).mp) b
  have e := half_trace ab f t
  rw [zero_add] at i
  dsimp only at e
  simp only [h,i,j] at e
  have z0 := q 0
  have z1 := q b
  rw [cz] at z0
  rw [ab] at z1
  have s0 := sg 0
  have s1 := sg b
  cases t <;> norm_num [SignedChart.val] at e <;> omega

lemma roll {f g j : G → ℤ} (ab : χ a b= -1) (t : Bool)
    (sj : unit j) (jf : eig 4 j) (card : Fintype.card G=16)
    (qf : (∑ y : Face a b, f ((y:G)+tag b t))=2 ∨ (∑ y : Face a b, f ((y:G)+tag b t))= -2)
    (qg : (∑ y : Face a b, g ((y:G)+tag b t))=2 ∨ (∑ y : Face a b, g ((y:G)+tag b t))= -2)
    (q : ∀ x, χ a x=SignedChart.val t → (f x=1 ∨ f x= -1) ∧ (g x=1 ∨ g x= -1) ∧
      j x*f x*g x=1) : False := by
  have eq := twist_sum card ab t sj jf
  have h (x : Face a b) :
      4 ∣ j ((x:G)+tag b t)+f ((x:G)+tag b t)+g ((x:G)+tag b t)+1 := by
    obtain ⟨p,r,u⟩ := q ((x:G)+tag b t) (by
      cases t <;> simp [SignedChart.val,tag,cr,ab,(near x).1])
    rcases sj ((x:G)+tag b t) with e|e <;> rcases p with p|p <;>
      rcases r with r|r <;> rw [e,p,r] at u ⊢ <;> first | decide | norm_num at u
  have d := dvd_sum (s:=univ) (fun x _ => h x)
  have c := face_size ab
  have s : Fintype.card (Face a b)=4 := by omega
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,s] at d
  omega

namespace ArrayData
open SignedChart
lemma cancel {F H : I → I → G → ℤ} (d : ArrayData F H) : False := by
  obtain ⟨L,e,en,ll,el,li,ax⟩ := d.shape
  choose v hv hg using d.aligned ll en el li ax
  have u (y) := d.unique (el y) en (fun i => ax i y) (hv y) (hg y)
  obtain ⟨y,w⟩ := d.point u
  have hf : unit (H y y) := fun x => (d.magn _ _ x).resolve_left (w x)
  have h : eig 4 (H y y) := d.link _ _
  obtain ⟨b,ab⟩ := away en
  let t := flipBit (-v y)
  have tt : val t= -v y := bit_sign (by have := hv y;omega)
  have other (i : I) (ne : i≠y) : (∀ x, H y i x≠0 ↔ χ e x=val t) ∧
      ((∑ z : Face e b, H y i ((z:G)+tag b t))=2 ∨ (∑ z : Face e b, H y i ((z:G)+tag b t))= -2) := by
    have k : ¬full H y i := fun p => ne ((u y).unique p w)
    have k' : ¬full H i y := fun p => k (d.reversed _ _ p)
    have c (x) : H y i x≠0 ↔ χ e x=val t := by
      rw [tt];exact d.half_or (el y) en (fun j => ax j y) (hv y) (hg y) i k x
    exact ⟨c,part_sum ab t (d.link _ _) (d.magn _ _) c (v:= -v i) (by have := hv i;omega)
      (d.half_or (el i) en (fun j => ax j i) (hv i) (hg i) y k')⟩
  have p := other (y+1) (next y).1.symm
  have s := other (y+2) (next y).2.1.symm
  apply roll ab t hf h d.card p.2 s.2
  intro x z
  have r := (p.1 x).mpr z
  have q := (s.1 x).mpr z
  exact ⟨(d.magn _ _ _).resolve_left r,(d.magn _ _ _).resolve_left q,
    d.mult _ _ _ _ x (next y) (w x) r q⟩
end ArrayData

end
end ProbeSpace

open ProbeSpace in
theorem flat_binary_slice_incompatibility {G : Type} [AddCommGroup G] [Polar G] [Fintype G]
    {F H : I → I → G → ℤ} (d : ArrayData F H) : False := by
  exact d.cancel
