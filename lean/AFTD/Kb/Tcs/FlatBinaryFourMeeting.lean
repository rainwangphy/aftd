import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# flat_binary_four_meeting

Topic: quantum   Node: f5134c8cf373

Provenance: helper lemma. OP-4076. Structural step in the six-qubit case for signed flat probes. Uses the binary negative-norm congruence and the previously established compression criterion for the energy gap.

If two sign functions and their product on a sixteen-point symplectic space each satisfy ProbeSpace.Four, their planes of periods up to sign are distinct and meet at a nonzero point.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

def unit (f : G → ℤ) := ∀ x, f x=1 ∨ f x= -1
def bent (f : G → ℤ) := ∀ x, ft f x=4 ∨ ft f x= -4
def plane (a b : G) := a≠0 ∧ b≠0 ∧ a≠b ∧ χ a b = 1
def span2 (a b : G) : Finset G := {0,a,b,a+b}
def support (f : G → ℤ) : Finset G := univ.filter fun x => f x≠0
def polarq (f : G → ℤ) := ∀ x y, f 0 * f x * f y * f (x+y)=χ x y
lemma unit2 (h : unit f) (x : G) : f x*f x=1 := by rcases h x with e|e <;> rw [e] <;> decide
lemma orthsum (s : Finset G) (w : G → ℤ)
    (eq : ∀ y, w y = if y ∈ s then 4 else 0) : ∑ y,w y = 4*(s.card:ℤ) := by
  simp [eq,← sum_filter]
  <;> ring
variable {a b : G}
lemma size2 (h : a≠0) (k : b≠0) (l : a≠b) : (span2 a b).card=4 := by
  simp [span2,h,k,l,Ne.symm h,Ne.symm k,Ne.symm l,eq_comm]
lemma sum2 (f : G → ℤ) (h : a≠0) (k : b≠0) (l : a≠b) :
    ∑ x ∈ span2 a b, f x = f 0 + f a + f b + f (a+b) := by
  have e : a≠a+b := by simpa [eq_comm] using k
  have d : b≠a+b := by simpa [eq_comm] using h
  have t : (0:G)≠a+b := by simpa [eq_comm] using l.symm
  simp [span2,l,Ne.symm h,Ne.symm k,e,d,t]
  <;> ring

variable (card : Fintype.card G=16)
include card
lemma plane_test (h : plane a b) (z : G) :
    z ∈ span2 a b ↔ χ a z=1 ∧ χ b z=1 := by
  obtain ⟨ha,hb,ab,p⟩ := h
  let s := univ.filter fun y => χ a y=1 ∧ χ b y=1
  have e : (∑ y, (1+χ a y+χ b y+χ (a+b) y)) = 4*(s.card:ℤ) := by
    refine orthsum s _ fun y => ?_
    rw [cl]
    rcases signs a y with q|q <;> rcases signs b y with r|r <;> norm_num [s,q,r]
  have l : a+b≠0 := by simpa
  simp only [sum_add_distrib,ortho,if_neg ha,if_neg hb,if_neg l,sum_const,card_univ,
    nsmul_eq_mul,mul_one,card] at e
  have se : span2 a b ⊆ s := by
    intro x hx
    simp only [span2,mem_insert,mem_singleton] at hx
    have rr := (cs b a).trans p
    rcases hx with e|e|e|e <;> subst x <;> simp [s,cr,p,(cs b a).trans p]
  have g := size2 ha hb ab
  rw [eq_of_subset_of_card_le se (by omega)]
  simp [s]

lemma on_plane (hf : eig 4 f) (h : plane a b) : f 0+f a+f b+f (a+b)=0 := by
  have p (y : G) : χ 0 y * f y + χ a y * f y + χ b y * f y + χ (a+b) y * f y =
      if y∈span2 a b then 4*f y else 0 := by
    rw [if_congr (plane_test card h y) rfl rfl,zc,cl]
    rcases signs a y with q|q <;> rcases signs b y with r|r <;> norm_num [q,r] <;> ring
  have w := sum_congr (s₁:=univ) rfl (fun y _ => p y)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← ft,← ft,← ft,← ft,
    hf,hf,hf,hf,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,
    sum2 _ h.1 h.2.1 h.2.2.1] at w
  linarith

lemma neg_quad (hf : eig 4 f) (hu : unit f) : polarq f := by
  intro x
  by_cases hx : x=0
  · intro y
    rw [hx,zero_add,zc,unit2 hu,one_mul,unit2 hu]
  let v := fun y => f 0*f x*f y*f (x+y) - χ x y
  have e (y : G) : 0 ≤ v y := by
    by_cases z : y=0
    · simp only [v,z,add_zero,cz]
      rcases hu 0 with i|i <;> rcases hu x with j|j <;> norm_num [i,j]
    by_cases l : x=y
    · subst y
      simp only [v,two,diag]
      rcases hu 0 with i|i <;> rcases hu x with j|j <;> norm_num [i,j]
    have s := fun q => on_plane card hf (a:=x) (b:=y) ⟨hx,z,l,q⟩
    unfold v
    rcases hu 0 with i|i <;> rcases hu x with j|j <;> rcases hu y with k|k <;>
      rcases hu (x+y) with m|m <;> rcases signs x y with d|d <;>
      norm_num [i,j,k,m,d] at s <;> norm_num [i,j,k,m,d]
  have u : (∑ y, f y * f (x+y))=0 := by
    rw [convolution hf]
    simpa only [sq,unit2 hu,mul_one,ortho,if_neg hx]
  have p : (∑ y, v y)=0 := by
    unfold v
    simp only [sum_sub_distrib,mul_assoc,← mul_sum,u,ortho,if_neg hx,mul_zero,sub_zero]
  intro y
  have j := single_le_sum (s:=univ) (f:=v) (fun i _ => e i) (mem_univ y)
  rw [p] at j
  exact sub_eq_zero.mp (le_antisymm j (e y))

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

def sparse (f : G → ℤ) := unit f ∧ ∀ x, ft f x=0 ∨ ft f x=8 ∨ ft f x= -8
def Period (f : G → ℤ) (e : G) :=
  ∃ d : ℤ, ∀ x, f (x+e)=d*f x
def axes (f : G → ℤ) : Finset G := univ.filter (Period f)
def Lag (L : Finset G) := ∃ a b, plane a b ∧ L=span2 a b

lemma transpose_ft (f g : G → ℤ) : ∑ x, f x * ft g x = ∑ x, ft f x * g x := by
  simp only [ft,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [cs]
  ring
lemma pars (f : G → ℤ) : ∑ x, ft f x ^ 2 = (Fintype.card G:ℤ) * ∑ x, f x ^ 2 := by
  simp only [sq]
  rw [transpose_ft]
  simp only [ft_twice,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma prod_ft (f g : G → ℤ) (x : G) :
    (Fintype.card G:ℤ) * ft (f*g) x = ∑ y, ft f y * ft g (x+y) := by
  have e (y : G) : ft g (x+y)=ft (fun i => χ x i * g i) y := by
    exact sum_congr rfl fun _ _ => by rw [cl]; ring
  simp_rw [e]
  rw [transpose_ft (ft f) (fun i => χ x i * g i)]
  simp only [ft_twice]
  simp only [ft,mul_sum,Pi.mul_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma period_support (f : G → ℤ) (e : G) :
    e ∈ axes f ↔ ∃ d, ∀ y∈support (ft f), χ e y=d := by
  simp only [axes,mem_filter,mem_univ,true_and,Period,support]
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d,fun y hy => mul_right_cancel₀ hy ?_⟩
    rw [cs,← ft_shift]
    simp only [ft,h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · rintro ⟨d,h⟩
    refine ⟨d,fun y => ?_⟩
    have c : (0:ℤ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
    apply mul_left_cancel₀ c.ne'
    rw [mul_left_comm _ d,← ft_twice,← ft_twice]
    conv_lhs => rw [ft]
    conv_rhs => rw [ft,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases p : ft f z=0
    · rw [p,mul_zero,mul_zero,mul_zero]
    rw [cl,h z p]
    ring

lemma prod4 {a b c d : ℤ}
    (h1 : a=8 ∨ a= -8) (h2 : b=8 ∨ b= -8) (h3 : c=8 ∨ c= -8)
    (h4 : d=8 ∨ d= -8) (h : a+b+c+d=16 ∨ a+b+c+d= -16) :
    a*b*c*d = -4096 := by
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
    rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;> first | decide | omega
lemma mul8 {a b : ℤ} (ha : a=8 ∨ a= -8) (hb : b=1 ∨ b= -1) : a*b=8 ∨ a*b= -8 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
lemma rearrange (a b c d i j k l : ℤ) :
    a*i*(b*j)*(c*k)*(d*l) = a*b*c*d*(i*j*k*l) := by ring
lemma translate_polar {g : G → ℤ} (hg : unit g) (hp : polarq g) (p q r : G) :
    g p * g q * g r * g (p+q+r) = χ (p+q) (p+r) := by
  have t : g (p+q) = g 0*g p*g q*χ p q := by
    rw [← hp,show g 0*g p*g q*(g 0*g p*g q*g (p+q)) =
      (g 0*g 0)*(g p*g p)*(g q*g q)*g (p+q) by ring,unit2 hg,unit2 hg,unit2 hg,
      one_mul,one_mul,one_mul]
  have k := hp (p+q) r
  rw [t,show g 0*(g 0*g p*g q*χ p q)*g r*g (p+q+r) =
    g 0*g 0*(g p*g q*g r*g (p+q+r))*χ p q by ring,unit2 hg,one_mul] at k
  rw [cr,cl p q p,diag,one_mul,cs q p,← k,mul_left_comm, c2, mul_one]

variable (card : Fintype.card G=16)
include card
lemma sparse_plane (hf : sparse f) {g : G → ℤ} (hg : unit g) (he : eig 4 g)
    (hb : bent (f*g)) : Lag (axes f) ∧ ∃ p : G, ∀ y, y∈support (ft f) ↔ y+p∈axes f := by
  let P := support (ft f)
  have k : P.card=4 := by
    have u := pars f
    have e (x : G) : ft f x ^2=if x∈P then (64:ℤ) else 0 := by
      rcases hf.2 x with h|h|h <;> norm_num [P,support,h]
    simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter,sq,unit2 hf.1,sum_const,
      nsmul_eq_mul,card_univ,card] at u
    omega
  obtain ⟨p,q,r,s,pq,pr,ps,qr,qs,rs,u⟩ := card_eq_four.mp k
  have sum (w : G → ℤ) : ∑ i, ft f i * w i =
      ft f p*w p+ft f q*w q+ft f r*w r+ft f s*w s := by
    have e : ∑ i, ft f i*w i=∑ i∈P, ft f i*w i := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro i _ c
      simp [P,support] at c
      rw [c,zero_mul]
    rw [e,u]
    simp [pq,pr,ps,qr,qs,rs]
    <;> ring
  have v (x : G) (h : x∈P) : ft f x=8 ∨ ft f x= -8 :=
    (hf.2 x).resolve_left (mem_filter.mp h).2
  have vp := v p (by simp [u])
  have vq := v q (by simp [u])
  have vr := v r (by simp [u])
  have vs := v s (by simp [u])
  have prod (w : G → ℤ) (hw : unit w)
      (h : ∑ i, ft f i*w i=16 ∨ ∑ i,ft f i*w i= -16) :
      ft f p*ft f q*ft f r*ft f s*(w p*w q*w r*w s)= -4096 := by
    rw [sum] at h
    rw [← rearrange]
    exact prod4 (mul8 vp (hw _)) (mul8 vq (hw _)) (mul8 vr (hw _)) (mul8 vs (hw _)) h
  have prodχ (x : G) := prod (χ x) (fun i => signs _ _) (by
    have e := ft_twice f x
    rw [card] at e
    rw [ft] at e
    simp_rw [mul_comm (ft f _) (χ x _)]
    rcases hf.1 x with j|j <;> rw [j] at e <;> omega)
  have zero : ft f p*ft f q*ft f r*ft f s = -4096 := by simpa using prodχ 0
  have st : p+q+r+s=0 := by
    apply Polar.inj
    intro y
    have e := prodχ y
    rw [zero] at e
    rw [cs,cr,cr,cr]
    omega
  have l : s=p+q+r := (addz.mp st).symm
  have pg := prod g hg (by
    have e := prod_ft f g 0
    rw [card] at e
    simp only [zero_add,he _,mul_left_comm (ft f _) (-4:ℤ),← mul_sum] at e
    rcases hb 0 with j|j <;> rw [j] at e <;> omega)
  rw [zero,l,translate_polar hg (neg_quad card he hg)] at pg
  have a : plane (p+q) (p+r) := ⟨by simpa,by simpa,by simpa,by omega⟩
  have eq : P={p,q,r,p+q+r} := by rw [u,l]
  have ee : axes f=span2 (p+q) (p+r) := by
    ext x
    rw [plane_test card a,period_support,show support (ft f)=_ from eq]
    constructor
    · rintro ⟨d,j⟩
      have t := j p (by simp)
      rw [cl,cl,cs p x,cs q x,cs r x,j q (by simp),j r (by simp),t]
      simpa [t] using And.intro (c2 x p) (c2 x p)
    · rintro ⟨e1,e2⟩
      have j1 : χ x q=χ x p := by
        rw [cl,cs p x,cs q x] at e1
        rcases signs x p with j|j <;> rw [j] at e1 ⊢ <;> omega
      have j2 : χ x r=χ x p := by
        rw [cl,cs p x,cs r x] at e2
        rcases signs x p with j|j <;> rw [j] at e2 ⊢ <;> omega
      refine ⟨χ x p,fun y hy => ?_⟩
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl <;> simp [cr,j1,j2]
  refine ⟨⟨_,_,a,ee⟩,p,fun y => ?_⟩
  rw [ee,show support (ft f)=_ from eq]
  have shift (x : G) : y+p=x ↔ y=x+p :=
    ⟨by rintro rfl;simp,by rintro rfl;simp⟩
  simp only [span2,mem_insert,mem_singleton,shift,zero_add,
    show p+q+p=q by rw [add_comm p q,dup'],
    show p+r+p=r by rw [add_comm p r,dup'],
    show p+q+(p+r)+p=p+q+r by rw [add_add_add_comm,two,zero_add,add_comm _ p,add_assoc]]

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

variable {L M : Finset G} {x y e : G} {g : G → ℤ}
lemma Lag.size (l : Lag L) : L.card=4 := by
  obtain ⟨a,b,t,rfl⟩ := l
  exact size2 t.1 t.2.1 t.2.2.1
lemma Lag.zero (l : Lag L) : (0:G)∈L := by
  obtain ⟨a,b,t,rfl⟩ := l
  simp [span2]
lemma Lag.add (l : Lag L) (a : x∈L) (b : y∈L) : x+y ∈ L := by
  obtain ⟨s,t,p,rfl⟩ := l
  simp only [span2,mem_insert,mem_singleton] at a b ⊢
  rcases a with z|z|z|z <;> subst x <;> rcases b with h|h|h|h <;> subst y <;>
    simp [add_comm t s,show s+t+s=t by rw [add_comm s t,dup'],show t+(s+t)=s by rw [add_comm t,dup']]
lemma Lag.isotr (l : Lag L) (a : x∈L) (b : y∈L) : χ x y=1 := by
  obtain ⟨s,t,p,rfl⟩ := l
  simp only [span2,mem_insert,mem_singleton] at a b
  have g := p.2.2.2
  rcases a with z|z|z|z <;> subst x <;> rcases b with h|h|h|h <;> subst y <;>
    simp [cr,cl,g,(cs t s).trans g]

lemma Lag.generate (l : Lag L) (a : x∈L) (b : y∈L)
    (h : x≠0) (k : y≠0) (d : x≠y) : L=span2 x y := by
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [l.size,size2 h k d])
  intro u hu
  simp only [span2,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact l.zero
  · exact a
  · exact b
  · exact l.add a b
lemma Lag.only (l : Lag L) (m : Lag M) (d : L≠M) (a : e∈L) (b : e∈M) (h : e≠0)
    (i : x∈L) (j : x∈M) : x=0 ∨ x=e := by
  by_contra! v
  exact d ((l.generate i a v.1 h v.2).trans (m.generate j b v.1 h v.2).symm)
lemma Lag.extra (l : Lag L) (e : G) : ∃ x∈L, x≠0 ∧ x≠e := by
  by_contra! h
  have k : L ⊆ {0,e} := by
    intro x hx
    by_cases y : x=0
    · simp [y]
    simp [h _ hx y]
  have t := card_le_card k
  have p := l.size
  have q := card_insert_le (0:G) {e}
  simp only [card_singleton] at q
  omega
lemma Lag.test (card : Fintype.card G=16) (l : Lag L) (x : G) :
    x∈L ↔ ∀ a∈L, χ a x=1 := by
  refine ⟨fun u _ w => l.isotr w u,?_⟩
  obtain ⟨a,b,p,rfl⟩ := l
  intro h
  exact (plane_test card p x).mpr ⟨h _ (by simp [span2]),h _ (by simp [span2])⟩
lemma Lag.negative (card : Fintype.card G=16) (l : Lag L) (m : Lag M) (d : L≠M)
    (a : e∈L) (b : e∈M) (h : e≠0) (i : x∈L) (j : y∈M)
    (x0 : x≠0) (x1 : x≠e) (y0 : y≠0) (y1 : y≠e) : χ x y= -1 := by
  refine (signs _ _).resolve_left fun z => ?_
  have yl : y∈L := by
    rw [l.generate i a x0 h x1,plane_test card ⟨x0,h,x1,l.isotr i a⟩]
    exact ⟨z,m.isotr b j⟩
  exact (l.only m d a b h yl j).elim y0 y1

structure Four (f : G → ℤ) : Prop where
  sp : sparse f
  lag : Lag (axes f)
  coset : ∃ p, ∀ y, y∈support (ft f) ↔ y+p∈axes f

lemma Four.freq (p : Four f) (y : G) (h : y∈support (ft f)) : ft f y=8 ∨ ft f y= -8 :=
  (p.sp.2 y).resolve_left (mem_filter.mp h).2

lemma Four.exists_freq (p : Four f) : ∃ y, y∈support (ft f) := by
  obtain ⟨x,h⟩ := p.coset
  exact ⟨x,(h x).mpr (by rw [two]; exact p.lag.zero)⟩
lemma Four.diff (p : Four f) (a : x∈support (ft f)) (y : G) :
    y∈support (ft f) ↔ y+x∈axes f := by
  obtain ⟨s,h⟩ := p.coset
  have k := (h x).mp a
  rw [h]
  constructor
  · intro w
    have u := p.lag.add w k
    rwa [add_add_add_comm,two,add_zero] at u
  · intro w
    have u := p.lag.add w k
    rwa [← add_assoc,dup'] at u
lemma Four.cardfreq (p : Four f) : (support (ft f)).card=4 := by
  obtain ⟨x,h⟩ := p.coset
  rw [← p.lag.size]
  exact card_bij' (fun y _ => y+x) (fun y _ => y+x)
    (fun i hi => (h _).mp hi) (fun i hi => (h _).mpr (by rwa [dup']))
    (fun _ _ => dup' _ _) (fun _ _ => dup' _ _)

lemma Four.sum16 (card : Fintype.card G=16) (p : Four f) :
    (∑ i,ft f i)=16 ∨ (∑ i,ft f i)= -16 := by
  have e := ft_twice f 0
  rw [ft] at e
  simp only [zc,one_mul,card] at e
  rcases p.sp.1 0 with h|h <;> rw [h] at e <;> omega

lemma intersect (card : Fintype.card G=16) (p : Four f) (q : Four g)
    (r : Four (f*g)) : (axes f≠axes g) ∧ ∃ x, x≠0 ∧ x∈axes f ∧ x∈axes g := by
  obtain ⟨x,hx⟩ := r.exists_freq
  have w := r.freq x hx
  have s := prod_ft f g x
  rw [card] at s
  let u := fun i => ft f i * ft g (x+i)
  have uu : (∑ i, u i)=128 ∨ (∑ i,u i)= -128 := by
    change 16*ft (f*g) x = ∑ i, u i at s
    omega
  obtain ⟨i,hi⟩ : ∃ i,u i≠0 := by
    by_contra! h
    simp [h] at uu
  obtain ⟨ip,iq⟩ := mul_ne_zero_iff.mp hi
  have ip' : i∈support (ft f) := by simp [support,ip]
  have iq' : x+i∈support (ft g) := by simp [support,iq]
  let P := support (ft f)
  have tt (j : G) : x+j∈support (ft g) ↔ j+i∈axes g := by
    rw [q.diff iq',add_add_add_comm,two,zero_add]
  constructor
  · intro e
    have ss (j : G) : x+j∈support (ft g) ↔ j∈P := by rw [tt,← e,← p.diff ip']
    have z (j : G) (hj : j∉P) : ft f j=0 ∧ ft g (x+j)=0 := by
      have v := mt (ss j).mp hj
      simp [support,P] at hj v
      exact ⟨hj,v⟩
    have div : 256 ∣ ∑ j∈P, (u j + 8*ft f j + 8*ft g (x+j) + 64) := by
      apply dvd_sum
      intro j hj
      unfold u
      rcases p.freq j hj with a|a <;> rcases q.freq _ ((ss j).mpr hj) with b|b <;>
        rw [a,b] <;> decide
    have eq1 : ∑ j∈P,u j=∑ j,u j := sum_subset (subset_univ _) fun j _ hj =>
      by simp [u,(z j hj).1]
    have eq2 : ∑ j∈P,ft f j=∑ j,ft f j := sum_subset (subset_univ _) fun j _ hj => (z j hj).1
    have eq3 : ∑ j∈P,ft g (x+j)=∑ j,ft g j := by
      rw [sum_subset (subset_univ _) (fun j _ hj => (z j hj).2)]
      simp_rw [add_comm x]
      exact shift _ _
    have pc : P.card=4 := p.cardfreq
    simp only [sum_add_distrib,← mul_sum,eq1,eq2,eq3,sum_const,nsmul_eq_mul,pc] at div
    have a := p.sum16 card
    have b := q.sum16 card
    omega
  · by_contra! k
    have ez (j : G) (_ : j∈univ) (hj : j≠i) : u j=0 := by
      by_contra l
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp l
      exact k (j+i) (by simpa) ((p.diff ip' _).mp (by simp [support,a]))
        ((tt j).mp (by simp [support,b]))
    rw [sum_eq_single i ez (by simp)] at uu
    unfold u at uu
    rcases p.freq i ip' with a|a <;> rcases q.freq _ iq' with b|b <;>
      rw [a,b] at uu <;> omega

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

variable {L M N T : Finset G} {e x y : G} {g : G → ℤ}
lemma Lag.of_two (l : Lag L) (m : Lag M)
    (a : x∈L) (b : x∈M) (c : y∈L) (d : y∈M)
    (h : x≠0) (k : y≠0) (p : x≠y) : L=M :=
  (l.generate a c h k p).trans (m.generate b d h k p).symm
lemma Lag.hue (l : Lag L) (u : e ∈ L) (en : e≠0) (x : G) :
    ∃ z∈L, z≠0 ∧ χ z x=1 := by
  rcases signs e x with q|q
  · exact ⟨_,u,en,q⟩
  obtain ⟨w,h,k,y⟩ := l.extra e
  rcases signs w x with j|j
  · exact ⟨_,h,k,j⟩
  exact ⟨_,l.add h u,by simpa,by rw [cl,q,j];decide⟩
lemma Lag.meet (card : Fintype.card G=16) (l : Lag L) (m : Lag M)
    (n : Lag N) (d : L≠M) (a : e∈L) (b : e∈M) (h : e≠0)
    (e1 : ∃ u, u≠0 ∧ u∈N ∧ u∈L) (e2 : ∃ u, u≠0 ∧ u∈N ∧ u∈M) : e∈N := by
  by_contra z
  obtain ⟨u,p,u1,u2⟩ := e1
  obtain ⟨w,q,w1,w2⟩ := e2
  have ne : u≠e := by rintro rfl;contradiction
  have ne' : w≠e := by rintro rfl;contradiction
  have k := Lag.negative card l m d a b h u2 w2 p ne q ne'
  rw [n.isotr u1 w1] at k
  contradiction
lemma Lag.other (card : Fintype.card G=16) (l : Lag L) (m : Lag M) (n : Lag N)
    (t : Lag T) (h : e≠0) (a : e∈L) (b : e∈M) (c : e∈N) (z : e∈T)
    (lm : L≠M) (nl : N≠L) (nm : N≠M) (tl : T≠L) (tm : T≠M) : N=T := by
  by_contra d
  obtain ⟨u,i,u0,ue⟩ := l.extra e
  obtain ⟨v,j,v0,ve⟩ := m.extra e
  obtain ⟨w,k,w0,we⟩ := n.extra e
  obtain ⟨y,q,y0,ye⟩ := t.extra e
  have v1 := Lag.negative card n l nl c a h k i w0 we u0 ue
  have v2 := Lag.negative card n m nm c b h k j w0 we v0 ve
  have v3 := Lag.negative card t l tl z a h q i y0 ye u0 ue
  have v4 := Lag.negative card t m tm z b h q j y0 ye v0 ve
  have u' : w+y∈L := by
    rw [l.generate i a u0 h ue,plane_test card ⟨u0,h,ue,l.isotr i a⟩]
    rw [cs u,cs e,cl,cl,v1,v3,n.isotr k c,t.isotr q z]
    decide
  have v' : w+y∈M := by
    rw [m.generate j b v0 h ve,plane_test card ⟨v0,h,ve,m.isotr j b⟩]
    rw [cs v,cs e,cl,cl,v2,v4,n.isotr k c,t.isotr q z]
    decide
  have wy := Lag.negative card n t d c z h k q w0 we y0 ye
  rcases l.only m lm a b h u' v' with e1|e1
  · rw [addz.mp e1,diag] at wy
    contradiction
  · have p := n.isotr k c
    rw [← e1,cr,diag,one_mul,wy] at p
    contradiction

lemma sgnmul (hf : unit f) (hg : unit g) : unit (f*g) := by
  intro x
  rw [Pi.mul_apply]
  rcases hf x with h|h <;> rcases hg x with k|k <;> rw [h,k] <;> decide

lemma twist (hf : unit f) (hq : polarq f) (x e : G) :
    f (x+e)=f 0*f e*χ e x*f x := by
  rw [cs,← hq]
  conv_rhs => rw [show f 0*f e*(f 0*f x*f e*f (x+e))*f x =
    (f 0*f 0)*(f e*f e)*(f x*f x)*f (x+e) by ring]
  rw [unit2 hf,unit2 hf,unit2 hf,one_mul,one_mul,one_mul]

lemma drag {j : G → ℤ} (hj : unit j) (jq : polarq j) (hf : unit f)
    (a : e∈axes (j*f)) :
    ∃ d : ℤ, (d=1 ∨ d= -1) ∧ ∀ x, f (x+e)=d*χ e x*f x := by
  obtain ⟨d,h⟩ := (mem_filter.mp a).2
  simp only [Pi.mul_apply,twist hj jq _ e] at h
  have dh : d=1 ∨ d= -1 := by
    have t := h 0
    rcases hj 0 with i|i <;> rcases hj e with j'|j' <;> rcases hf 0 with l|l <;>
      rcases hf e with k|k <;> rw [zero_add,i,j',l,k,cz] at t <;> omega
  refine ⟨d*(j 0*j e),?_,fun x => ?_⟩
  · rcases hj 0 with i|i <;> rcases hj e with t|t <;> rcases dh with k|k <;>
      rw [i,t,k] <;> decide
  have z := h x
  calc
    f (x+e) = (j 0*j e*χ e x*j x)*(j 0*j e*χ e x*j x*f (x+e)) := by
      have v : (j 0*j e*χ e x*j x)*(j 0*j e*χ e x*j x) = 1 := by
        rw [show (j 0*j e*χ e x*j x)*(j 0*j e*χ e x*j x) =
          (j 0*j 0)*(j e*j e)*(χ e x*χ e x)*(j x*j x) by ring,
          unit2 hj,unit2 hj,c2,unit2 hj,one_mul,one_mul,one_mul]
      rw [← mul_assoc,v,one_mul]
    _ = _ := by
      rw [z,show j 0*j e*χ e x*j x*(d*(j x*f x)) =
        d*(j 0*j e)*χ e x*f x*(j x*j x) by ring,unit2 hj,mul_one]

lemma carry {d : ℤ} (h : ∀ x, ft f x= -4*g x)
    (v : ∀ x, f (x+e)=d*χ e x*f x) (x : G) : g (x+e)=d*χ e x*g x := by
  have w := ft_shift f e (x+e)
  rw [cl,diag,mul_one,h,cs x e] at w
  have t : ft (fun y => f (y+e)) (x+e) = d*ft f x := by
    rw [ft,ft,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [v,cl]
    rcases signs e y with a|a <;> rw [a] <;> ring
  rw [t,h] at w
  rcases signs e x with a|a <;> rw [a] at w ⊢ <;> linarith

lemma dragged {j : G → ℤ} (hj : unit j) (jq : polarq j) {d : ℤ}
    (v : ∀ x, f (x+e)=d*χ e x*f x) : e∈axes (j*f) := by
  refine mem_filter.mpr ⟨mem_univ _,d*(j 0*j e),fun x => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,v,twist hj jq]
  rcases signs e x with w|w <;> rw [w] <;> ring

end
end ProbeSpace

open ProbeSpace in
theorem flat_binary_four_meeting {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}
    {g : G → ℤ} (card : Fintype.card G=16) (p : Four f) (q : Four g)
    (r : Four (f*g)) : (axes f≠axes g) ∧ ∃ x, x≠0 ∧ x∈axes f ∧ x∈axes g := by
  exact intersect card p q r
