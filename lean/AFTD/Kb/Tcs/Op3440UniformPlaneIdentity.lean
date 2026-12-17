import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440SameSiteProbeZero
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.G

/-!
# op3440_uniform_plane_identity

Topic: graphs   Node: 6153a15003a0

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Campaign session 9. From the parity calculation for covers with four free ends and two marked tracks in 65494–97. Use the binary kernel of op3440_same_site_probe_zero on a graph with a new site inserted in both marked steps.

On a finite quartic incidence system with each track at two sites and at least three sites, normalize all complementary pairs to zero at a fixed port. The joint binary moment of any two tracks i,j equals the parity of even words c vanishing on the entire root star whose radical has dimension two and is detected injectively at i,j. Here the radical consists of even words zero at the fixed port whose product with c is again even at every star.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace OP3440.Plane
open Finset Shade PortParity
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {I : V → Finset E} {r : V} {p : E}

def blank (I : V → Finset E) (r : V) (p : E) (x : W I r p) := ∀ e ∈ I r, x.val e=0

lemma mem_symm (x c : W I r p) : c ∈ rad I r p x ↔ x ∈ rad I r p c := by
  change prodMap I r p x c = 0 ↔ prodMap I r p c x = 0
  have e : prodMap I r p x c = prodMap I r p c x := by
    funext i
    change bd I (x.val*c.val) i.val = bd I (c.val*x.val) i.val
    rw [mul_comm]
  rw [e]

lemma double (x : W I r p) : x+x=0 := by
  exact Subtype.ext (funext fun i => two_add (x.val i))

lemma rootLine (h : Seam.Reg I) (hp : p ∈ I r) (x c : W I r p)
    (hc : c ∈ rad I r p x) (nx : ¬blank I r p x) :
    blank I r p c ∨ blank I r p (c+x) := by
  have ee : ((I r).erase p).card=3 := by rw [card_erase_of_mem hp,h.four]
  obtain ⟨a,b,d,ab,ad,bd',es⟩ := card_eq_three.mp ee
  have whole : I r = insert p {a,b,d} := by rw [←es,insert_erase hp]
  have diff (e) (he : e ∈ ({a,b,d} : Finset E)) : p ≠ e := by
    rw [←es] at he
    exact Ne.symm (mem_erase.mp he).1
  have pa := diff a (by simp)
  have pb := diff b (by simp)
  have pd := diff d (by simp)
  have sum3 (f : E → K) (f0 : f p=0) (f1 : bd I f r=0) : f a+f b+f d=0 := by
    simpa [bd,whole,pa,pb,pd,ab,ad,bd',f0,add_assoc] using f1
  have ch (v : W I r p) : blank I r p v ↔ v.val a=0 ∧ v.val b=0 ∧ v.val d=0 := by
    simp [blank,whole,(word I r p v).1]
  have ax := sum3 x.val (word I r p x).1 (away I r h.tw _ (word I r p x).2 r)
  have ac := sum3 c.val (word I r p c).1 (away I r h.tw _ (word I r p c).2 r)
  have axc := sum3 (x.val*c.val) (by simp [(word I r p x).1])
    (away I r h.tw _ (fun i => congrFun (show prodMap I r p x c = 0 from hc) i) r)
  rw [ch] at nx
  rw [ch,ch]
  simp only [Submodule.coe_add,Pi.add_apply]
  simp only [Pi.mul_apply] at axc
  by_contra bad
  have check : ∀ a b d u v w : K, ¬ (a+b+d=0 ∧ u+v+w=0 ∧
      a*u+b*v+d*w=0 ∧ ¬(a=0 ∧ b=0 ∧ d=0) ∧
      ¬ ((u=0 ∧ v=0 ∧ w=0) ∨ (u+a=0 ∧ v+b=0 ∧ w+d=0))) := by
    decide +kernel
  exact check (x.val a) (x.val b) (x.val d) (c.val a) (c.val b) (c.val d) ⟨ax,ac,axc,nx,bad⟩

lemma noBlank (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V) (hp : p ∈ I r)
    (x : W I r p) (ne : x≠0) :
    (∀ c ∈ rad I r p x, blank I r p c → c=0) ↔ size I r p x=2 := by
  have he := countE I h.four h.tw
  constructor
  · intro t
    have nx : ¬blank I r p x := fun b => ne (t x (sq I r p x) b)
    let u : rad I r p x := ⟨x,sq I r p x⟩
    have une : (0 : rad I r p x) ≠ u := fun q => ne (congrArg Subtype.val q.symm)
    have cover : (univ : Finset (rad I r p x)) = {0,u} := by
      symm
      apply eq_univ_of_forall
      intro c
      rw [mem_insert,mem_singleton]
      rcases rootLine h hp x c.val c.property nx with z|z
      · exact .inl (Subtype.ext (t _ c.property z))
      have a := t _ ((rad I r p x).add_mem c.property (sq I r p x)) z
      exact .inr (Subtype.ext (add_right_cancel (a.trans (double x).symm)))
    unfold size
    rw [←card_univ,cover,card_pair une]
  intro two c hc b
  have hv : van I r p x c.val :=
    ⟨(word I r p c).1,(word I r p c).2,fun i => congrFun (show prodMap I r p x c=0 from hc) i⟩
  rcases (small I r p hn he x two).2 _ hv with u|u
  · exact Subtype.ext u
  obtain ⟨e,he'⟩ := card_pos.mp (show 0<(atColor I (col I r p x) r true).card by
    rw [degree I r p h.four h.tw hn he x two];decide)
  obtain ⟨hi,ht⟩ := mem_filter.mp he'
  exact (zero_ne_one ((b e hi).symm.trans ((congrFun u e).trans ((col_one _ _ _ _ _).mp ht)))).elim

lemma left (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V) (hp : p ∈ I r)
    (x : W I r p) (i j : E) :
    (∑ c : W I r p, if c ∈ rad I r p x ∧ blank I r p c then x.val i*x.val j else 0) =
    if size I r p x=2 then x.val i*x.val j else 0 := by
  by_cases nx : x=0
  · subst x;simp
  by_cases b : size I r p x=2
  · rw [if_pos b]
    rw [sum_eq_single_of_mem (0 : W I r p) (mem_univ _)]
    · simp [blank]
    intro c _ ne
    exact if_neg fun k => ne ((noBlank h hn hp x nx).mpr b c k.1 k.2)
  rw [if_neg b]
  have t := mt (noBlank h hn hp x nx).mp b
  push Not at t
  obtain ⟨c,hc,hb,nc⟩ := t
  apply sum_involution (fun y _ => y+c)
  · intro y _
    have e : y+c ∈ rad I r p x ↔ y ∈ rad I r p x := by
      constructor
      · intro a
        simpa only [add_assoc,double,add_zero] using (rad I r p x).add_mem a hc
      exact fun a => (rad I r p x).add_mem a hc
    have f : blank I r p (y+c) ↔ blank I r p y := by
      constructor <;> intro z e he
      · simpa [hb e he] using z e he
      simp [hb e he,z e he]
    rw [e,f,two_add]
  · exact fun y _ _ e => nc (add_left_cancel (e.trans (add_zero y).symm))
  · exact fun _ _ => mem_univ _
  intro y _
  rw [add_assoc,double,add_zero]


lemma four_le (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V) (c : W I r p)
    (z : blank I r p c) : 4 ≤ size I r p c := by
  have n := away_card r
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Away r) by omega)
  have nt : LinearMap.range (prodMap I r p c) ≠ ⊤ := by
    intro eq
    let t (i : Away r) : K := if i=a then 1 else 0
    obtain ⟨x,q⟩ : ∃ x, prodMap I r p c x=t := by
      change t ∈ LinearMap.range (prodMap I r p c)
      rw [eq]; trivial
    have zz := away I a.val h.tw (c.val*x.val) (by
      intro i
      by_cases e : i.val=r
      · rw [e]
        exact sum_eq_zero (fun b hb => by simp [z b hb])
      have neq : (⟨i.val,e⟩ : Away r) ≠ a := fun u => i.property (congrArg Subtype.val u)
      exact (congrFun q ⟨i.val,e⟩).trans (if_neg neq)) a.val
    exact zero_ne_one (zz.symm.trans ((congrFun q a).trans (if_pos rfl)))
  have hi := Submodule.finrank_lt nt
  rw [Module.finrank_pi] at hi
  have le := big I r p (countE I h.four h.tw)
  have sum := LinearMap.finrank_range_add_finrank_ker (prodMap I r p c)
  have rk : 2 ≤ Module.finrank K (rad I r p c) := by unfold rad;omega
  unfold size
  rw [Q3798Fourier.count]
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rk

def test (I : V → Finset E) (r : V) (p i j : E) (c : W I r p) :=
  blank I r p c ∧ size I r p c=4 ∧
  ∀ y ∈ rad I r p c, y.val i=0 → y.val j=0 → y=0

lemma right (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V) (c : W I r p) (i j : E) :
    (∑ x : W I r p, if c ∈ rad I r p x ∧ blank I r p c then x.val i*x.val j else 0) =
    if test I r p i j c then 1 else 0 := by
  by_cases z : blank I r p c
  swap
  · simp [test,z]
  let R := rad I r p c
  let a (x : R) : K × K := (x.val.val i,x.val.val j)
  let f (t : K × K) := t.1*t.2
  have res :
      (∑ x : W I r p, if c ∈ rad I r p x ∧ blank I r p c then x.val i*x.val j else 0) =
      ∑ x : R, f (a x) := by
    rw [←sum_filter]
    symm
    apply sum_bij (fun x _ => x.val)
    · exact fun x _ => mem_filter.mpr ⟨mem_univ _,(mem_symm x.val c).mpr x.property,z⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro x hx
      exact ⟨⟨x,(mem_symm x c).mp (mem_filter.mp hx).2.1⟩,mem_univ _,rfl⟩
    exact fun _ _ => rfl
  rw [res]
  by_cases k : ∀ y ∈ rad I r p c, y.val i=0 → y.val j=0 → y=0
  · have inj : Function.Injective a := by
      intro u v e
      have hi : u.val.val i=v.val.val i := congrArg Prod.fst e
      have hj : u.val.val j=v.val.val j := congrArg Prod.snd e
      have eq := k (u.val+v.val) (R.add_mem u.property v.property)
        (by simp [hi,two_add]) (by simp [hj,two_add])
      exact Subtype.ext (add_right_cancel (eq.trans (double v.val).symm))
    have card : Fintype.card (K × K) = 4 := by simp [K]
    have l : Fintype.card R = 4 :=
      le_antisymm ((Fintype.card_le_of_injective a inj).trans_eq card) (four_le h hn c z)
    have bij := (Fintype.bijective_iff_injective_and_card a).mpr ⟨inj,l.trans card.symm⟩
    rw [if_pos (show test I r p i j c from ⟨z,l,k⟩)]
    refine (Fintype.sum_bijective a bij (fun x => f (a x)) f (fun _ => rfl)).trans ?_
    exact (by decide +kernel : (∑ t : K × K, t.1*t.2)=1)
  rw [if_neg (fun e : test I r p i j c => k e.2.2)]
  push Not at k
  obtain ⟨u,hu,hi,hj,ne⟩ := k
  let w : R := ⟨u,hu⟩
  have nw : w≠0 := fun e => ne (congrArg Subtype.val e)
  apply sum_involution (fun x _ => x+w)
  · intro x _
    have q : a (x+w)=a x := by simp [a,w,hi,hj]
    rw [q,two_add]
  · exact fun y _ _ e => nw (add_left_cancel (e.trans (add_zero y).symm))
  · exact fun _ _ => mem_univ _
  intro x _
  rw [add_assoc,show w+w=0 from Subtype.ext (double u),add_zero]

lemma translate (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V) (hp : p ∈ I r) (i j : E) :
    (∑ A ∈ Seam.family I p, Seam.bit (A i) * Seam.bit (A j)) =
    ∑ x : W I r p, if size I r p x=2 then x.val i*x.val j else 0 := by
  symm
  rw [←sum_filter]
  have he := countE I h.four h.tw
  apply sum_bij (fun x _ => col I r p x)
  · intro x hx
    have t := (mem_filter.mp hx).2
    have zero := (col_zero I r p x p).mpr (word I r p x).1
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(atColor I (col I r p x) r true).card by
      rw [degree I r p h.four h.tw hn he x t];decide)
    have tr := (mem_filter.mp hb).2
    let q (d : Bool) := if d then b else p
    have v : Shade.pair I r q (col I r p x) :=
      ⟨⟨by intro d;cases d;exact zero;exact tr,degree I r p h.four h.tw hn he x t⟩,
       inject I r p h.tw hn he x t r q rfl ((col_one _ _ _ _ _).mp tr)⟩
    exact Seam.fam.mpr ⟨((Seam.pair_iff h.tw r q).mp v).1,zero⟩
  · exact fun _ _ _ _ e => col_inj I r p e
  · intro A hA
    obtain ⟨g,z⟩ := Seam.fam.mp hA
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(atColor I A r true).card by rw [g.deg];decide)
    let q (d : Bool) := if d then b else p
    have v := (Seam.pair_iff (A:=A) h.tw r q).mpr ⟨g,by
      intro d;cases d;exact z;exact (mem_filter.mp hb).2⟩
    obtain ⟨x,eq⟩ := lift_pair I r p A (q:=q) rfl v
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,converse I r p h.tw x q rfl (eq.symm ▸ v)⟩,eq⟩
  intro x _
  have e (a : E) : Seam.bit (col I r p x a)=x.val a :=
    (by decide : ∀ b : K, (if decide (b=1) then (1:K) else 0)=b) (x.val a)
  rw [e,e]

end
end OP3440.Plane

open Finset OP3440.PortParity in
open scoped Classical in
theorem op3440_uniform_plane_identity {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (I : V → Finset E) (h : OP3440.Seam.Reg I)
    (hn : 3 ≤ Fintype.card V) (r : V) (p : E) (hp : p ∈ I r) (i j : E) :
    (∑ A ∈ OP3440.Seam.family I p, OP3440.Seam.bit (A i) * OP3440.Seam.bit (A j)) =
    ∑ c : W I r p, if (∀ e ∈ I r, c.val e=0) ∧ size I r p c=4 ∧
      (∀ y ∈ rad I r p c, y.val i=0 → y.val j=0 → y=0) then (1:ZMod 2) else 0 := by
  rw [OP3440.Plane.translate h hn hp i j]
  simp_rw [←OP3440.Plane.left h hn hp _ i j]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [OP3440.Plane.right h hn c i j]
  unfold OP3440.Plane.test OP3440.Plane.blank
  split <;> rfl
