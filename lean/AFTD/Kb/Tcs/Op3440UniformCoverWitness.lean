import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440UniformPlaneIdentity
import AFTD.Kb.Tcs.Op3440SameSiteProbeZero
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# op3440_uniform_cover_witness

Topic: graphs   Node: 41f4c5e997fb

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Campaign session 9. Graph interpretation of op3440_uniform_plane_identity. The root can be a shared subdivision point of two selected steps.

On a quartic incidence system with each track at two sites, fix a port p of a root r. If the normalized joint moment of i,j is nonzero then opening r yields a Hamiltonian cycle in one color and two paths covering the remaining sites in the other. Their label L separates the two paths, is zero on the cycle and at p, and one marker is on the cycle while the other is on the path avoiding p. Connectivity is expressed by propagation of binary labels on each part.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
namespace OP3440.Uniform
open Finset PortParity Shade Plane
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {I : V → Finset E} {r : V} {p i j : E}

def inc (I : V → Finset E) (e : E) := univ.filter fun v => e ∈ I v
def unitK {X : Type*} [DecidableEq X] (i : X) (v : X) : K := if v=i then 1 else 0
def drop (I : V → Finset E) (c : W I r p) (q : E) :
    (E → K) →ₗ[K] ((V → K) × K) where
  toFun f := (bd I ((1+c.val)*f),f p+f q)
  map_add' f g := by
    apply Prod.ext
    · ext; simp [bd,mul_add,sum_add_distrib]
    · simp [add_add_add_comm]
  map_smul' a f := by
    apply Prod.ext
    · ext; simp [bd,mul_sum,mul_left_comm]
    · simp [mul_add]

lemma sep (h : Seam.Reg I) (hp : p ∈ I r) {c : W I r p} (z : blank I r p c)
    (none : ∀ y : W I r p, y ∈ rad I r p c → c.val*y.val=0 → blank I r p y)
    {q : E} (hq : q ∈ I r) :
    ∃ A : V → K, A r=0 ∧ ∀ e, c.val e=0 →
      ∑ v ∈ inc I e, A v = unitK e p + unitK e q := by
  let B := drop I c q
  have bad : ((0,1) : (V → K) × K) ∉ LinearMap.range B := by
    rintro ⟨f,hf⟩
    have zz : bd I ((1+c.val)*f)=0 := congrArg Prod.fst hf
    have oo : f p+f q=1 := congrArg Prod.snd hf
    let a := (1+c.val)*f+f p • (1+c.val)
    have ap : a p=0 := by simp [a,z p hp,two_add]
    have aq : a q=1 := by simpa [a,z q hq,add_comm] using oo
    have all (v) : bd I (1+c.val) v=0 := by
      have t := away I r h.tw c.val (word I r p c).2 v
      unfold bd at *
      rw [show (∑ e ∈ I v, (1+c.val) e) = (∑ _e ∈ I v, (1:K)) + ∑ e ∈ I v, c.val e by
        simp [sum_add_distrib],t,add_zero,sum_const,h.four]
      decide
    have ay (v) : bd I a v=0 := by
      change bd I ((1+c.val)*f+f p • (1+c.val)) v = 0
      have u := congrFun zz v
      have w := all v
      simp only [bd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ←mul_sum, Pi.zero_apply] at u w ⊢
      rw [u,w,mul_zero,add_zero]
    have mul : c.val*a=0 := by
      ext e
      have t : c.val e=0 ∨ c.val e=1 :=
        (by decide : ∀ w : K, w=0 ∨ w=1) _
      rcases t with t|t <;> simp [a,t,two_add]
    let y : W I r p := ⟨a,show checkMap I r p a=0 from Prod.ext ap (funext fun v => ay v.val)⟩
    have mem : y ∈ rad I r p c := by
      change prodMap I r p c y=0
      funext v
      change bd I (c.val*a) v.val=0
      rw [mul];simp [bd]
    exact zero_ne_one ((none y mem mul _ hq).symm.trans aq)
  obtain ⟨F,ne,ker⟩ := Submodule.exists_le_ker_of_notMem bad
  have one : F (0,1)=1 := by
    rcases (by decide : ∀ a : K, a=0 ∨ a=1) (F (0,1)) with t|t
    · exact (ne t).elim
    exact t
  let f (v : V) := F (unitK v,0)
  refine ⟨fun v => f v+f r,two_add _,?_⟩
  intro e ce
  have u : B (unitK e) = (∑ v ∈ inc I e, (unitK v,(0:K))) +
      (unitK e p+unitK e q) • ((0,1) : (V → K) × K) := by
    apply Prod.ext
    · funext v
      change bd I ((1+c.val)*unitK e) v = _
      have l : bd I ((1+c.val)*unitK e) v = if e ∈ I v then 1 else 0 := by
        simp [bd,unitK,mul_ite,ce]
      rw [l]
      simp [Prod.fst_sum,Finset.sum_apply,unitK,inc]
    change unitK e p+unitK e q = _
    simp [Prod.snd_sum]
  have eq : F (B (unitK e))=0 := ker (LinearMap.mem_range_self B _)
  rw [u,map_add,map_sum,map_smul,one,smul_eq_mul,mul_one] at eq
  rw [sum_add_distrib,sum_const,show (inc I e).card=2 from h.tw e,two_nsmul,two_add,add_zero]
  exact add_right_cancel (eq.trans (two_add _).symm)


lemma escape (h : Seam.Reg I) (hp : p ∈ I r) {c : W I r p} (z : blank I r p c) :
    ∃ y : W I r p, y ∈ rad I r p c ∧ c.val*y.val=0 ∧ ¬blank I r p y := by
  by_contra! none
  have ee : ((I r).erase p).card=3 := by rw [card_erase_of_mem hp,h.four]
  obtain ⟨a,b,d,ab,_,_,t⟩ := card_eq_three.mp ee
  have aa := mem_erase.mp (show a ∈ (I r).erase p by simp [t])
  have bb := mem_erase.mp (show b ∈ (I r).erase p by simp [t])
  obtain ⟨A,Ar,Ae⟩ := sep h hp z none aa.2
  obtain ⟨B,Br,Be⟩ := sep h hp z none bb.2
  let L (e) := (1+c.val e) * (∑ v ∈ inc I e, A v*B v)
  have one (e : E) : L e = unitK p e := by
    unfold L
    by_cases ec : c.val e = 0
    swap
    · have ne : p≠e := fun l => ec (l ▸ z p hp)
      have w := (by decide : ∀ x : K, x=0 ∨ x=1) (c.val e)
      simp [w.resolve_left ec,two_add,unitK,Ne.symm ne]
    rw [ec,add_zero,one_mul]
    have u := Ae e ec
    have v := Be e ec
    by_cases er : e ∈ I r
    · have ir : r ∈ inc I e := mem_filter.mpr ⟨mem_univ _,er⟩
      obtain ⟨s,hs⟩ := card_eq_one.mp (show ((inc I e).erase r).card=1 by
        rw [card_erase_of_mem ir,show (inc I e).card=2 from h.tw e])
      rw [←add_sum_erase _ _ ir,hs,sum_singleton] at u v ⊢
      rw [Ar,zero_add] at u
      rw [Br,zero_add] at v
      rw [Ar,zero_mul,zero_add,u,v]
      by_cases pe : p=e
      · subst e;simp [unitK,aa.1,bb.1]
      by_cases ae : a=e
      · subst e;simp [unitK,pe,Ne.symm pe,Ne.symm ab]
      simp [unitK,pe,Ne.symm pe,ae]
    have pe : p≠e := fun l => er (l ▸ hp)
    have ae : a≠e := fun l => er (l ▸ aa.2)
    have be : b≠e := fun l => er (l ▸ bb.2)
    obtain ⟨x,y,xy,es⟩ := card_eq_two.mp (show (inc I e).card=2 from h.tw e)
    simp [es,xy,unitK,pe,ae,be,Ne.symm pe] at u v ⊢
    rw [show A x=A y from add_right_cancel (u.trans (two_add _).symm),
      show B x=B y from add_right_cancel (v.trans (two_add _).symm),two_add]
  have zero : ∑ e, L e=0 := by
    simp only [L,inc,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    rw [←sum_filter,show univ.filter (fun e => e ∈ I v)=I v by simp,←sum_mul,
      sum_add_distrib,show (∑ e ∈ I v, c.val e)=0 from away I r h.tw c.val (word I r p c).2 v,
      add_zero,sum_const,h.four,show (4:ℕ) • (1:K)=0 by decide,zero_mul]
  simp [one,unitK] at zero

lemma degree (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V) {c : W I r p}
    (test : Plane.test I r p i j c) (v : V) (vr : v≠r) (d : Bool) :
    (atColor I (col I r p c) v d).card=2 := by
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v,r} : Finset V).card < (univ : Finset V).card by rw [card_pair vr,card_univ];omega)
  simp only [mem_insert,mem_singleton,not_or] at hw
  let a : Away r := ⟨w,hw.2⟩
  let B (x : W I r p) : (Away a → K) × K × K :=
    (fun b => prodMap I r p c x b.val,x.val i,x.val j)
  have inj : Function.Injective B := by
    intro x y eq
    have t : B (x+y)=0 := by
      have h : B (x+y)=B x+B y := by unfold B; rw [map_add];rfl
      rw [h,eq]
      apply Prod.ext
      · exact funext fun b => two_add _
      exact Prod.ext (two_add _) (two_add _)
    have van : ∀ u, bd I (c.val*(x+y).val) u=0 := by
      apply away I w h.tw
      intro b
      by_cases e : b.val=r
      · rw [e]
        exact sum_eq_zero fun u hu => by simp [test.1 u hu]
      let l : Away a := ⟨⟨b.val,e⟩,fun f => b.property (congrArg Subtype.val f)⟩
      exact congrFun (congrArg Prod.fst t) l
    have mem : x+y ∈ rad I r p c :=
      show prodMap I r p c (x+y)=0 from funext fun b => van b.val
    exact add_right_cancel ((test.2.2 _ mem (congrArg (Prod.fst ∘ Prod.snd) t)
      (congrArg (Prod.snd ∘ Prod.snd) t)).trans (double y).symm)
  have ce : Fintype.card (W I r p) = Fintype.card ((Away a → K) × K × K) := by
    apply le_antisymm (Fintype.card_le_of_injective B inj)
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,show Fintype.card K=2 by simp [K],
       Q3798Fourier.count (W I r p)]
    have t : Fintype.card (Away a)+2=Fintype.card V := by
      have j := away_card a
      have k := away_card r
      omega
    rw [←show (2:ℕ)^2=2*2 by decide,←Nat.pow_add,t]
    exact Nat.pow_le_pow_right (by decide) (big I r p (countE I h.four h.tw))
  obtain ⟨x,tx⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,ce⟩).2 (fun _ => 1,0,0)
  let l : Away a := ⟨⟨v,vr⟩,fun f => hw.1 (congrArg Subtype.val f.symm)⟩
  have tr : bd I (c.val*x.val) v=1 := congrFun (congrArg Prod.fst tx) l
  rw [productSum] at tr
  have fl := away I r h.tw x.val (word I r p x).2 v
  rw [bothSum I (col I r p c),tr] at fl
  have pos (k : Bool) : 0 < (atColor I (col I r p c) v k).card := by
    by_contra! n
    have g := card_eq_zero.mp (Nat.eq_zero_of_le_zero n)
    cases k
    · simp [g] at fl
    simp [g] at tr
  have s : (atColor I (col I r p c) v false).card + (atColor I (col I r p c) v true).card = 4 := by
    rw [←h.four v,add_comm]
    simpa [atColor] using card_filter_add_card_filter_not (s:=I v) (fun e => col I r p c e=true)
  have even : Even (atColor I (col I r p c) v true).card := by
    rw [←ZMod.natCast_eq_zero_iff_even]
    have z := away I r h.tw c.val (word I r p c).2 v
    have g := productSum I r p c 1 v
    rw [mul_one,z] at g
    simpa [K] using g.symm
  have t1 := pos true
  have t0 := pos false
  rcases even with ⟨k,e⟩
  cases d <;> omega


lemma read (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V)
    {c : W I r p} (test : Plane.test I r p i j c)
    {y : W I r p} (mem : y ∈ rad I r p c) (dis : c.val*y.val=0) (ny : ¬blank I r p y)
    (x : W I r p) (hx : x ∈ rad I r p c) (e f : E)
    (ce : col I r p c e=col I r p c f) (ye : y.val e=y.val f) :
    x.val e=x.val f := by
  have av := away_card r
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (Away r) by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (atColor I (col I r p c) v.val true).card by
    rw [degree h hn test v.val v.property];decide)
  have t1 := (col_one _ _ _ _ _).mp (mem_filter.mp ht).2
  unfold blank at ny
  push Not at ny
  obtain ⟨q,hq,nq⟩ := ny
  have q1 : y.val q=1 := ((by decide : ∀ k : K, k=0 ∨ k=1) _).resolve_left nq
  have t0 : y.val t=0 := by simpa [t1] using congrFun dis t
  let S := rad I r p c
  let w (u : K × K) : S := ⟨u.1 • c + u.2 • y,
    S.add_mem (S.smul_mem _ (sq I r p c)) (S.smul_mem _ mem)⟩
  have inj : Function.Injective w := by
    intro a b eq
    apply Prod.ext
    · simpa [w,t0,t1] using congrArg (fun x : S => x.val.val t) eq
    simpa [w,test.1 q hq,q1] using congrArg (fun x : S => x.val.val q) eq
  have eq : Fintype.card (K × K)=Fintype.card S := by
    rw [show Fintype.card S=4 from test.2.1];simp [K]
  obtain ⟨u,hu⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩).2 ⟨x,hx⟩
  have eqc : c.val e=c.val f := by
    cases cf : col I r p c f
    · exact ((col_zero _ _ _ _ _).mp (ce.trans cf)).trans ((col_zero _ _ _ _ _).mp cf).symm
    exact ((col_one _ _ _ _ _).mp (ce.trans cf)).trans ((col_one _ _ _ _ _).mp cf).symm
  have ee : u.1 • c+u.2 • y=x := congrArg Subtype.val hu
  rw [←ee]
  simp [ye,eqc]

lemma onStar (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V)
    {c : W I r p} (test : Plane.test I r p i j c)
    {y : W I r p} (mem : y ∈ rad I r p c)
    (v : V) (vr : v≠r) : Seam.Meets I (col I r p c) y.val v := by
  intro a ha b hb same
  by_cases ne : a=b
  · subst b;rfl
  have es : atColor I (col I r p c) v (col I r p c b)={a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨ha,same⟩,mem_filter.mpr ⟨hb,rfl⟩⟩
    rw [degree h hn test _ vr,card_pair ne]
  have tr : bd I (c.val*y.val) v=0 := congrFun (show prodMap I r p c y=0 from mem) ⟨v,vr⟩
  rw [productSum] at tr
  have fl := (word I r p y).2 ⟨v,vr⟩
  change bd I y.val v=0 at fl
  rw [bothSum I (col I r p c),tr,add_zero] at fl
  have z : (∑ e ∈ atColor I (col I r p c) v (col I r p c b), y.val e)=0 := by
    cases col I r p c b
    · exact fl
    exact tr
  rw [es,sum_pair ne] at z
  exact add_right_cancel (z.trans (two_add _).symm)

lemma fromStar (h : Seam.Reg I) (hn : 3 ≤ Fintype.card V)
    {c : W I r p} (test : Plane.test I r p i j c)
    (B : E → K) (m : ∀ v, v≠r → Seam.Meets I (col I r p c) B v) :
    ∃ x : W I r p, x ∈ rad I r p c ∧ ∀ e, x.val e=B e+B p := by
  let f (e) := B e+B p
  have z (v : Away r) (d) : ∑ e ∈ atColor I (col I r p c) v.val d, f e=0 := by
    obtain ⟨a,b,ab,es⟩ := card_eq_two.mp (degree h hn test v.val v.property d)
    have ha := mem_filter.mp (show a ∈ atColor I (col I r p c) v.val d by rw [es];simp)
    have hb := mem_filter.mp (show b ∈ atColor I (col I r p c) v.val d by rw [es];simp)
    have e : f a=f b := by
      unfold f
      rw [m v.val v.property _ ha.1 _ hb.1 (ha.2.trans hb.2.symm)]
    rw [es,sum_pair ab,e,two_add]
  let x : W I r p := ⟨f,show checkMap I r p f=0 from Prod.ext (two_add _) (funext fun v => by
    change bd I f v.val=0
    rw [bothSum I (col I r p c),z v,z v,add_zero])⟩
  refine ⟨x,?_,fun _ => rfl⟩
  change prodMap I r p c x=0
  funext v
  change bd I (c.val*f) v.val=0
  rw [productSum,z v]

end
end OP3440.Uniform

open Finset OP3440 OP3440.Shade OP3440.PortParity OP3440.Plane in
theorem op3440_uniform_cover_witness {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (I : V → Finset E) (h : Seam.Reg I)
    (hn : 3 ≤ Fintype.card V) (r : V) (p : E) (hp : p ∈ I r) (i j : E)
    (odd : (∑ A ∈ Seam.family I p, Seam.bit (A i) * Seam.bit (A j)) ≠ 0) :
    ∃ (A : E → Bool) (L : E → ZMod 2),
      (∀ e ∈ I r, A e=false) ∧ L p=0 ∧ ((I r).filter fun e => L e=1).card=2 ∧
      (∀ v, v≠r → ∀ d, (atColor I A v d).card=2) ∧
      (∀ e, A e=true → L e=0) ∧
      (∀ v, v≠r → Seam.Meets I A L v) ∧
      (∀ B : E → ZMod 2, (∀ v, v≠r → Seam.Meets I A B v) →
        ∀ e f, A e=A f → L e=L f → B e=B f) ∧
      ((A i=true ∧ L j=1) ∨ (A j=true ∧ L i=1)) := by
  classical
  rw [op3440_uniform_plane_identity I h hn r p hp i j] at odd
  obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero odd
  have test : Plane.test I r p i j c := by
    split at hc
    · assumption
    contradiction
  obtain ⟨y,mem,dis,ny⟩ := Uniform.escape h hp test.1
  refine ⟨col I r p c,y.val,fun e he => (col_zero _ _ _ _ _).mpr (test.1 e he),
    (word I r p y).1,?_,Uniform.degree h hn test,?_,Uniform.onStar h hn test mem,?_,?_⟩
  · have even : Even ((I r).filter fun e => y.val e=1).card := by
      rw [←ZMod.natCast_eq_zero_iff_even]
      have z := away I r h.tw y.val (word I r p y).2 r
      have g := productSum I r p y 1 r
      rw [mul_one,z] at g
      simpa [atColor,col,K] using g.symm
    have lt := card_lt_card (show ((I r).filter fun e => y.val e=1) ⊂ I r from
      ⟨filter_subset _ _,fun sub => zero_ne_one ((word I r p y).1.symm.trans (mem_filter.mp (sub hp)).2)⟩)
    rw [h.four] at lt
    unfold blank at ny
    push Not at ny
    obtain ⟨e,he,n⟩ := ny
    have pos := card_pos.mpr (show ((I r).filter fun e => y.val e=1).Nonempty from
      ⟨e,mem_filter.mpr ⟨he,((by decide : ∀ k : K, k=0 ∨ k=1) _).resolve_left n⟩⟩)
    rcases even with ⟨k,eq⟩
    omega
  · intro e he
    simpa [(col_one _ _ _ _ _).mp he] using congrFun dis e
  · intro B hB e f a b
    obtain ⟨x,hx,eq⟩ := Uniform.fromStar h hn test B hB
    have s := Uniform.read h hn test mem dis ny x hx e f a b
    rw [eq,eq] at s
    exact add_right_cancel s
  have ne : c≠0 := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Away r) by
      have e := away_card r;omega)
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(atColor I (col I r p c) v.val true).card by
      rw [Uniform.degree h hn test _ v.property];decide)
    have ct := (col_one _ _ _ _ _).mp (mem_filter.mp he).2
    intro u; simp [u] at ct
  have yn : y≠0 := by
    intro u;apply ny;rw [u];intro e _;rfl
  have bit (w : K) : w=0 ∨ w=1 := (by decide : ∀ t : K, t=0 ∨ t=1) w
  have cdet : c.val i=1 ∨ c.val j=1 := by
    by_contra! n
    exact ne (test.2.2 _ (sq I r p c) ((bit _).resolve_right n.1) ((bit _).resolve_right n.2))
  have ydet : y.val i=1 ∨ y.val j=1 := by
    by_contra! n
    exact yn (test.2.2 _ mem ((bit _).resolve_right n.1) ((bit _).resolve_right n.2))
  rcases cdet with ci|cj
  · exact .inl ⟨(col_one _ _ _ _ _).mpr ci,ydet.resolve_left fun u => by
      have a := congrFun dis i; simp [u,ci] at a⟩
  exact .inr ⟨(col_one _ _ _ _ _).mpr cj,ydet.resolve_right fun u => by
    have a := congrFun dis j; simp [u,cj] at a⟩
