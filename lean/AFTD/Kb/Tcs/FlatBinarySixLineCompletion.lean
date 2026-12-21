import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.Tcs.FlatBinaryFourMeeting
import AFTD.Kb.Tcs.FlatBinarySliceIncompatibility
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Weight

/-!
# flat_binary_six_line_completion

Topic: quantum   Node: ab80d90966e5

Provenance: original. Related work: OP-4076. Binary symplectic formulation associated with the flat Pauli criterion of arXiv:2610.36076, Theorem 2. Compare the constructions in arXiv:1909.07954.

For any G : Type with instances AddCommGroup G, ProbeSpace.Polar G and Fintype G, let f : G → ℤ satisfy ProbeSpace.Net 64 7 f and ProbeSpace.Thin f. These say that f has symplectic Fourier transform −64f, equals −7 at zero and takes values zero or one elsewhere. Write χ for ProbeSpace.χ, the given alternating sign pairing. Take a,b,c in G with f a=1, f b=1, f (b+a)=1 and χ a b=1. Suppose χ a c=1, χ b c=1 and c differs from each of 0, a, b and b+a. If 2 ≤ f c + f (c+a) + (f (c+b) + f (c+b+a)), then f c=1 and f (c+a)=1 and f (c+b)=1 and f (c+b+a)=1.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

open SignedChart
abbrev Mask := Bool × Bool × Bool
def m0 : Mask := (false,false,false)
def m3 : Mask := (true,true,true)
def s1 (i : I) : Mask := (decide (i=0),decide (i=1),decide (i=2))
def s2 (i : I) : Mask := (decide (i≠0),decide (i≠1),decide (i≠2))
def bit (a b : Mask) :=
  val (a.1 && b.1)*val (a.2.1 && b.2.1)*val (a.2.2 && b.2.2)
def wgt (a : Mask) : ℤ :=
  (if a.1 then 1 else 0) + (if a.2.1 then 1 else 0) + if a.2.2 then 1 else 0
def read (w : Mask → ℤ) (a : Mask) : ℤ := ∑ t, bit a t*w t
lemma bit_pm : ∀ x y, bit x y=1 ∨ bit x y= -1 := by decide
lemma bit_card : ∀ i, s1 i≠m0 ∧ s2 i≠m0 ∧ wgt (s1 i)=1 ∧ wgt (s2 i)=2 := by decide
lemma bit_flip : ∀ i j k, allDiff i j k → ∀ x, bit (s1 j) x * bit (s1 k) x=bit (s2 i) x := by decide
lemma bit_all : ∀ i j k, allDiff i j k → ∀ x,
    bit (s1 j) x * bit (s1 k) x * bit (s1 i) x=bit m3 x := by decide
lemma bit_prod : ∀ i j k, allDiff i j k → ∀ x,
    bit (s2 i) x * bit (s2 j) x * bit (s2 k) x=1 := by decide
lemma bit_split : ∀ x y, x≠y → ∃ i, bit (s1 i) x+bit (s1 i) y=0 := by decide
lemma agree : ∀ i j k, allDiff i j k → ∀ x y,
    (bit (s2 i) x + bit (s2 i) y ≠0 ↔
      (bit (s1 j) x + bit (s1 j) y ≠0 ↔ bit (s1 k) x + bit (s1 k) y ≠0)) := by
  intro i j k h x y
  rw [← bit_flip _ _ _ h,← bit_flip _ _ _ h]
  rcases bit_pm (s1 j) x with a|a <;> rcases bit_pm (s1 j) y with b|b <;>
    rcases bit_pm (s1 k) x with c|c <;> rcases bit_pm (s1 k) y with d|d <;>
      rw [a,b,c,d] <;> decide

structure Layers (u : Mask → Mask → G → ℤ) : Prop where
  size : Fintype.card G=16
  cross (i j x) : ft (u i j) x = -4*u j i x
  weights (i) (hi : i≠m0) (x) : ∃ w : Mask → ℤ, (∀ y, w y=0 ∨ w y=1) ∧
    (∑ y,w y)=wgt i ∧ ∀ j,u i j x=read w j

def row1 (u : Mask → Mask → G → ℤ) (i j : I) := u (s1 i) (s1 j)
def row2 (u : Mask → Mask → G → ℤ) (i j : I) := fun x => u (s2 i) (s2 j) x / 2

lemma bits {w : Mask → ℤ} (a : ∀ x,w x=0 ∨ w x=1) :
    ∃ S : Finset Mask, (∑ x,w x)=(S.card:ℤ) ∧ ∀ y, read w y = ∑ x∈S, bit y x := by
  have h (x) : w x=if w x=1 then 1 else 0 := by rcases a x with e|e <;> simp [e]
  refine ⟨univ.filter (fun x => w x=1),?_,fun y => ?_⟩
  · rw [sum_congr rfl (fun x _ => h x),← sum_filter]
    simp
  · rw [read,sum_filter]
    exact sum_congr rfl fun x _ => by rcases a x with e|e <;> simp [e]

namespace Layers
variable {u : Mask → Mask → G → ℤ} (h : Layers u)
include h
lemma one (i : I) (x : G) : ∃ t, ∀ y, u (s1 i) y x=bit y t := by
  obtain ⟨w,a,k,r⟩ := h.weights _ (bit_card i).1 x
  obtain ⟨S,p,z⟩ := bits a
  rw [p,(bit_card i).2.2.1] at k
  obtain ⟨t,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
  exact ⟨t,fun y => by simp [r,z]⟩
lemma pair (i : I) (x : G) : ∃ s t, s≠t ∧ ∀ y, u (s2 i) y x=bit y s+bit y t := by
  obtain ⟨w,a,k,r⟩ := h.weights _ (bit_card i).2.1 x
  obtain ⟨S,p,z⟩ := bits a
  rw [p,(bit_card i).2.2.2] at k
  obtain ⟨s,t,ne,rfl⟩ := card_eq_two.mp (show S.card=2 by omega)
  exact ⟨s,t,ne,fun y => by simp [r,z,ne]⟩
lemma odd (i : Mask) (x : G) : 1≤(u m3 i x)^2 := by
  obtain ⟨w,a,k,r⟩ := h.weights m3 (by decide) x
  have g : 2 ∣ ∑ y, (w y-bit i y*w y) := by
    apply dvd_sum
    intro y _
    rcases bit_pm i y with e|e <;> rw [e] <;> ring_nf <;> omega
  rw [sum_sub_distrib,k,← read,← r] at g
  rw [show wgt m3=3 by decide] at g
  rcases show u m3 i x≤ -1 ∨ 1 ≤ u m3 i x from by omega with z|z <;> nlinarith
lemma triple (i : I) (x : G) : u m3 (s1 i) x=1 ∨ u m3 (s1 i) x= -1 := by
  have hz (z : G) : u (s1 i) m3 z^2=1 := by
    obtain ⟨t,r⟩ := h.one i z
    rw [r]; rcases bit_pm m3 t with e|e <;> rw [e] <;> decide
  have p := pars (u (s1 i) m3)
  simp only [h.cross,hz,mul_pow,sum_const,card_univ,h.size,nsmul_eq_mul,← mul_sum] at p
  have v := single_le_sum (s:=univ) (f:=fun z => u m3 (s1 i) z ^ 2 - 1)
    (fun z _ => sub_nonneg.mpr (h.odd (s1 i) z)) (mem_univ x)
  rw [sum_sub_distrib,sum_const,card_univ,h.size] at v
  norm_num at p v
  have g := h.odd (s1 i) x
  rcases show u m3 (s1 i) x≤0 ∨ 0≤u m3 (s1 i) x from le_total _ _ with w|w
  · right; nlinarith
  · left; nlinarith

lemma mulrow (i y j k : I) (r : allDiff y j k) :
    row1 u i j*row1 u i k=u (s1 i) (s2 y) := by
  funext x
  obtain ⟨t,p⟩ := h.one i x
  rw [Pi.mul_apply,row1,row1,p,p,p,bit_flip _ _ _ r]

lemma plane_at (i y : I) (x : G) :
    x∈PlaneAt (row1 u) i y ↔ u (s2 y) (s1 i) x ≠0 := by
  simp [PlaneAt,support,prodrow,h.mulrow _ _ _ _ (next y),h.cross]
lemma row2_scale (i j : I) (x : G) : u (s2 i) (s2 j) x=2*row2 u i j x := by
  obtain ⟨s,t,_,r⟩ := h.pair i x
  unfold row2
  rw [r]
  rcases bit_pm (s2 j) s with e|e <;> rcases bit_pm (s2 j) t with g|g <;> omega

lemma data : ArrayData (row1 u) (row2 u) := by
  refine ⟨h.size,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j x
    obtain ⟨t,p⟩ := h.one i x
    rw [row1,p];exact bit_pm _ _
  · exact fun _ _ _ => h.cross _ _ _
  · intro i j k ne
    obtain ⟨y,r⟩ := otheri j k ne
    rw [h.mulrow i y j k (cycle (cycle r))]
    constructor
    · intro x
      obtain ⟨t,p⟩ := h.one i x
      rw [p];exact bit_pm _ _
    · intro x
      obtain ⟨s,t,_,p⟩ := h.pair y x
      rw [h.cross,p]
      rcases bit_pm (s1 i) s with a|a <;> rcases bit_pm (s1 i) t with b|b <;> omega
  · intro i j k r
    have z : row1 u i j*row1 u i k*row1 u i i=u (s1 i) m3 := by
      funext x
      obtain ⟨t,p⟩ := h.one i x
      simp only [Pi.mul_apply,row1,p,bit_all _ _ _ r]
    intro x
    rw [z,h.cross]
    have := h.triple i x
    omega
  · intro i x w
    obtain ⟨s,t,ne,p⟩ := h.pair i x
    obtain ⟨j,g⟩ := bit_split _ _ ne
    exact (h.plane_at j i x).mp (w j) ((p _).trans g)
  · intro i j x
    obtain ⟨s,t,_,r⟩ := h.pair i x
    unfold row2
    rw [r]
    rcases bit_pm (s2 j) s with e|e <;> rcases bit_pm (s2 j) t with g|g <;> omega
  · intro i j x
    have e := h.cross (s2 i) (s2 j) x
    rw [ft] at e
    simp only [h.row2_scale,mul_left_comm (χ x _) (2:ℤ),← mul_sum] at e
    unfold ft
    linarith only [e]
  · intro y i j k x r
    obtain ⟨s,t,_,p⟩ := h.pair y x
    rw [h.plane_at,h.plane_at,show row2 u y i x≠0 ↔ u (s2 y) (s2 i) x≠0 by
      rw [h.row2_scale];omega,p,p,p]
    exact agree _ _ _ r _ _
  · intro y i j k x r a b c
    obtain ⟨s,t,_,p⟩ := h.pair y x
    have eq (l : I) (ne : row2 u y l x ≠ 0) : row2 u y l x=bit (s2 l) s := by
      have v := p (s2 l)
      rw [h.row2_scale] at v
      rcases bit_pm (s2 l) s with q|q <;> rcases bit_pm (s2 l) t with z|z <;> omega
    rw [eq i a,eq j b,eq k c,bit_prod _ _ _ r]
end Layers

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

open SignedChart
lemma split3 {a b c : G} (an : a≠0) (bn : b≠0) (ab : a≠b)
    (cn : c≠0) (ca : c≠a) (cb : c≠b) (cab : c≠a+b) :
    ∃ q, χ a q= -1 ∧ χ b q=1 ∧ χ c q=1 := by
  by_contra! h
  have ac : a+c≠0 := by rw [Ne,addz]; exact ca.symm
  have bc : b+c≠0 := by rw [Ne,addz]; exact cb.symm
  have abc : a+b+c≠0 := by rw [Ne,addz]; exact cab.symm
  have t (q : G) : (1:ℤ)+χ b q+χ c q+χ (b+c) q-χ a q-χ (a+b) q-χ (a+c) q-χ (a+b+c) q=0 := by
    simp only [cl]
    rcases signs a q with e|e <;> rcases signs b q with i|i <;> rcases signs c q with j|j <;>
      first | exact (h q e i j).elim | rw [e,i,j];decide
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => t i)
  have abn : a+b≠0 := by simpa
  simp only [sum_add_distrib,sum_sub_distrib,ortho,if_neg an,if_neg bn,if_neg cn,
    if_neg abn,if_neg ac,if_neg bc,if_neg abc,sum_const,nsmul_eq_mul,mul_one,mul_zero,
    card_univ] at eq
  have z := Fintype.card_pos (α:=G)
  omega

lemma net_size (h : Net 32 6 f) : Fintype.card G=1024 := by
  have g := ft_twice f 0
  have t : ft (ft f) 0= -32 * ft f 0 := by
    rw [ft,ft]
    simp only [h.1 _,zc,one_mul,mul_sum]
  rw [t,h.1,h.2.1] at g
  omega

lemma read_zero (w : Mask → ℤ) : read w m0 = ∑ i, w i := by simp [read,m0,bit,SignedChart.val]
def base (i : Mask) : ℤ :=
  if i=m0 then -6 else if i=s1 0 ∨ i=s1 1 ∨ i=s1 2 then 2 else 0
lemma base_eval : ∀ i, read base i= -4*wgt i := by
  decide
lemma wave_eval {a q : G} [Polar (Face a q)] {b r : Face a q} [Polar (Face b r)] {c s : Face b r}
    (i j : Mask) (x : Face c s) (f : G → ℤ) :
    wave c s (wave b r (wave a q f i.1 j.1) i.2.1 j.2.1) i.2.2 j.2.2 x =
      read (fun l => f (lift a q (l.1,i.1,lift b r (l.2.1,i.2.1,
        lift c s (l.2.2,i.2.2,x))))) j := by
  simp only [wave,read,Fintype.sum_prod_type,Fintype.sum_bool,lift,tag,bit,
    Bool.and_true,Bool.and_false,show SignedChart.val false=1 from rfl,
    Bool.false_eq_true,if_false,if_true,add_zero]
  simp only [add_right_comm _ a (if i.1 then q else 0),
    add_right_comm _ b (if i.2.1 then r else 0), add_right_comm _ c (if i.2.2 then s else 0)]
  ring

lemma frame {W : Type} [AddCommGroup W] [Polar W] [Fintype W]
    (h : Net 32 6 f) (lt : ∀ x, x≠0 → f x≤2) (t : AtMostThree f)
    (size : Fintype.card W=16) (L : Mask → W → Mask → G)
    (inj : ∀ i j x y p q,L i x p=L j y q → i=j ∧ x=y ∧ p=q)
    (lz : L m0 0 m0=0) (le : ∀ i, f (L m0 0 (s1 i))=2)
    (u : Mask → Mask → W → ℤ)
    (form : ∀ i j x,u i j x=read (fun p => f (L i x p)) j)
    (cross : ∀ i j x,ft (u i j) x= -4*u j i x) : False := by
  have ne (i x p) (a : i≠m0 ∨ x≠0 ∨ p≠m0) : L i x p≠0 := by
    rw [← lz]
    intro e
    have := inj _ _ _ _ _ _ e
    tauto
  have g (x p) : (if x=0 then base p else 0) ≤ f (L m0 x p) := by
    by_cases z : x=0
    · subst x
      by_cases y : p=m0
      · subst p;simp [base,lz,h.2.1]
      have d := h.2.2 _ (ne m0 0 p (Or.inr (Or.inr y)))
      simp only [base,↓reduceIte,if_neg y]
      split_ifs with r
      · rcases r with rfl|rfl|rfl <;> rw [le]
      exact d
    rw [if_neg z]
    exact h.2.2 _ (ne _ _ _ (Or.inr (Or.inl z)))
  have ge (x : W) : (∑ p, if x=0 then base p else 0)=0 := by
    have e := base_eval m0
    rw [read_zero] at e
    by_cases v : x=0
    · simpa [v,wgt,m0] using e
    simp [v]
  have nn (x : W) : 0≤u m0 m0 x := by
    rw [form,read_zero,← ge x]
    exact sum_le_sum fun p _ => g x p
  have total : ∑ x, u m0 m0 x=0 := by
    have p := cross m0 m0 0
    simp only [ft,zc,one_mul] at p
    have k := sum_nonneg (s:=univ) (f:=u m0 m0) fun x _ => nn x
    linarith [nn 0]
  have eq (x p) : f (L m0 x p) = if x=0 then base p else 0 := by
    have a := single_le_sum (s:=univ) (f:=u m0 m0) (fun i _ => nn i) (mem_univ x)
    rw [total,form,read_zero] at a
    have b := single_le_sum (s:=univ)
      (f:=fun k => f (L m0 x k) - if x=0 then base k else 0)
      (fun k _ => sub_nonneg.mpr (g x k)) (mem_univ p)
    rw [sum_sub_distrib,ge] at b
    linarith [g x p]
  have coeff (i x) : u m0 i x=if x=0 then -4*wgt i else 0 := by
    rw [form]
    simp_rw [eq]
    split_ifs
    · exact base_eval _
    simp [read]
  have weight (i x) : u i m0 x=wgt i := by
    have e := cross m0 i x
    simp only [ft,coeff,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,cz,one_mul] at e
    omega
  have hp {i j : I} (a : s1 i≠s1 j) : L m0 0 (s1 i)≠L m0 0 (s1 j) :=
    fun e => a (inj _ _ _ _ _ _ e).2.2
  have hh : Layers u := by
    refine ⟨size,cross,fun i hi x => ⟨fun y => f (L i x y),fun y => ?_,?_,fun j => form _ _ _⟩⟩
    · have k (j) : L m0 0 (s1 j)≠L i x y := fun e => hi (inj _ _ _ _ _ _ e).1.symm
      have z := t _ _ _ _ (hp (i:=0) (j:=1) (by decide)) (hp (j:=2) (by decide)) (k _)
        (hp (by decide)) (k _) (k _) (le 0) (le 1) (le 2)
      have p := ne i x y (Or.inl hi)
      have b := lt _ p
      have d := h.2.2 _ p
      change f (L i x y)=0 ∨ f (L i x y)=1
      omega
    · have v := weight i x
      rw [form,read_zero] at v
      exact v
  exact hh.data.cancel

end
end ProbeSpace

open ProbeSpace in
theorem flat_six_qubit_no_star : NoStars := by
  classical
  rintro G _ _ _ f h lt t ⟨a,b,c,an,bn,ab,cn,ca,cb,cab,o,r,s,k,l,m,_⟩
  obtain ⟨p,ap,bp,cp⟩ := split3 an bn ab cn ca cb cab
  letI := inside ap
  let y : Face a p := ⟨b,o,(cs _ _).trans bp⟩
  let z : Face a p := ⟨c,r,(cs _ _).trans cp⟩
  have yn : y≠0 := fun e => bn (congrArg Subtype.val e)
  have zy : y≠z := fun e => cb (congrArg Subtype.val e.symm)
  obtain ⟨q,yq,zq⟩ := separating yn zy
  letI := inside yq
  let w : Face y q := ⟨z,s,(cs _ _).trans zq⟩
  have wn : w≠0 := fun e => cn (congrArg (fun u : Face y q => ((u:Face a p):G)) e)
  obtain ⟨r',wr⟩ := away wn
  letI := inside wr
  let W := Face w r'
  have wc : Fintype.card (Face w r')=16 := by
    have u := net_size h
    have v := face_size ap
    have j := face_size yq
    have i := face_size wr
    omega
  let L := fun (i : Mask) (x : Face w r') (j : Mask) =>
    lift a p (j.1,i.1,lift y q (j.2.1,i.2.1,lift w r' (j.2.2,i.2.2,x)))
  let U := fun (i j : Mask) =>
    wave w r' (wave y q (wave a p f i.1 j.1) i.2.1 j.2.1) i.2.2 j.2.2
  apply frame h lt t wc L _ _ _ U _ _
  · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ u v ⟨l,m,n⟩ ⟨l',m',n'⟩ e
    have v1 := (cut ap).injective (show cut ap (_,_,_)=cut ap (_,_,_) from e)
    simp only [Prod.mk.injEq] at v1
    have v2 := (cut yq).injective v1.2.2
    simp only [Prod.mk.injEq] at v2
    have v3 := (cut wr).injective v2.2.2
    simp only [Prod.mk.injEq] at v3
    simp only [Prod.mk.injEq]
    exact ⟨⟨v1.2.1,v2.2.1,v3.2.1⟩,v3.2.2,v1.1,v2.1,v3.1⟩
  · simp [L,lift,tag,m0]
  · intro i
    fin_cases i <;> simp [L,lift,tag,m0,s1,w,z,y,k,l,m]
  · intro i j x
    exact wave_eval _ _ _ _
  · intro i j
    have e1 := interchange (n:=16) h.1 ap i.1 j.1
    have e2 := interchange (n:=8) e1 yq i.2.1 j.2.1
    exact interchange (n:=4) e2 wr i.2.2 j.2.2

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

lemma no_projected_star (ns : NoStars) (h : Net 64 7 f) (lt : Thin f) :
    ¬HasStar f := by
  rintro ⟨a,b,e,ab,o⟩
  letI := inside ab
  have m : Net 32 (7-f a) (down a b f) := fold h ab
  rw [e] at m
  exact ns _ _ m (down_thin h lt ab) (three h lt e ab) o

lemma hood_count (h : Net 64 7 f) (lt : Thin f) {a : G} (ha : f a=1) :
    (hood f a).card=7 := by
  have an : a≠0 := by intro e; simp [e,h.2.1] at ha
  have p (x : G) : pile f 7 x=if f x=1 then 1 else 0 := by
    by_cases z : x=0
    · simp [z,pile_zero h,h.2.1]
    rw [pile_off z]
    have a := lt _ z
    have b := h.2.2 _ z
    split_ifs <;> omega
  have t (x : G) : (if x∈hood f a then (1:ℤ) else 0) =
      pile f 7 x * pile f 7 (a+x) + if x=a then 1 else 0 := by
    by_cases z : x=a
    · simp [z,hood,ha,pile_zero h]
    simp [hood,p,z,Ne.symm z,add_comm a x]
    <;> split_ifs <;> first | rfl | omega | simp_all
  have s := sum_congr (s₁:=univ) rfl (fun i _ => t i)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_add_distrib,hits h lt a an,ha,
    sum_ite_eq',if_pos (mem_univ _)] at s
  simp only [nsmul_eq_mul,mul_one] at s
  omega

end
end ProbeSpace

open ProbeSpace in
theorem flat_binary_six_line_completion {G : Type} [AddCommGroup G] [Polar G] [Fintype G]
    {f : G → ℤ} (h : Net 64 7 f) (lt : Thin f) {a b : G} (ha : f a=1)
    (hb : f b=1) (hba : f (b+a)=1) (ab : χ a b=1)
    (c : G) (ac : χ a c=1) (bc : χ b c=1)
    (h0 : c≠0) (h1 : c≠a) (h2 : c≠b) (h3 : c≠b+a)
    (mass : 2 ≤ f c + f (c+a) + (f (c+b) + f (c+b+a))) :
    f c=1 ∧ f (c+a)=1 ∧ f (c+b)=1 ∧ f (c+b+a)=1 := by
  exact four h lt (no_projected_star flat_six_qubit_no_star h lt) ha hb hba ab
    c ac bc h0 h1 h2 h3 mass
