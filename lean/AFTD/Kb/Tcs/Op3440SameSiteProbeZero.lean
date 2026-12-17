import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# op3440_same_site_probe_zero

Topic: graphs   Node: 958557d75d63

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1, campaign session 8. Same-cycle form of the incident-edge parity theorem in Cycles and edge colourings, Theorem 2.1, https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5. Needed on both capped sides of the cut. To show even total unoriented count use quartic_alternating_zero_count on even binary edge vectors zero on one chosen track, with local intersection products at all but one site. Then op3440_pinned_tour_parity makes all three transition counts even.

Consider a finite incidence system with at least three sites and four incident tracks per site, in which every track occurs at two sites. Given incident pins at a root and any further track incident there, the number of complementary Hamiltonian pairs respecting the pins and giving that track the color of the true pin is even. The encoding is the injective binary matrix of op3440_pinned_tour_parity.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 4500
namespace OP3440.PortParity
open Finset Shade Trace
open scoped Classical
noncomputable section
abbrev K := ZMod 2
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (I : V → Finset E) (r : V) (p : E)
abbrev Away (r : V) := {i : V // i ≠ r}

def bd (I : V → Finset E) (f : E → K) (v : V) := ∑ e ∈ I v, f e

omit [DecidableEq V] in
lemma total (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2) (f : E → K) :
    ∑ v, bd I f v = 0 := by
  have g (v : V) : bd I f v=∑ e, if e∈I v then f e else 0 := by
    rw [←sum_filter];simp [bd]
  simp_rw [g]
  rw [sum_comm]
  exact sum_eq_zero fun e _ => by rw [←sum_filter,sum_const,tw,two_nsmul,two_add]

lemma away (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2) (f : E → K)
    (h : ∀ i : Away r, bd I f i.val=0) : ∀ v, bd I f v=0 := by
  intro v
  by_cases e : v=r
  · subst v
    have t := total I tw f
    rw [←add_sum_erase _ _ (mem_univ r),sum_eq_zero (fun i hi => h ⟨i,(mem_erase.mp hi).1⟩),add_zero] at t
    exact t
  exact h ⟨v,e⟩

def checkMap : (E → K) →ₗ[K] (K × (Away r → K)) where
  toFun f := (f p,fun i => bd I f i.val)
  map_add' f g := by ext <;> simp [bd,sum_add_distrib]
  map_smul' c f := by ext <;> simp [bd,mul_sum]

abbrev W := LinearMap.ker (checkMap I r p)
omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma word (x : W I r p) : x.val p=0 ∧ ∀ i : Away r, bd I x.val i.val=0 := by
  have h : checkMap I r p x.val=0 := x.property
  exact ⟨congrArg Prod.fst h,fun i => congrFun (congrArg Prod.snd h) i⟩

omit [DecidableEq V] in
lemma countE (reg : ∀ v, (I v).card=4)
    (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2) :
    Fintype.card E = 2 * Fintype.card V := by
  have t : ∑ v : V, (I v).card = ∑ e : E, (univ.filter (fun v => e∈I v)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by rw [←sum_filter]; simp
  simp [reg,tw] at t
  omega

lemma away_card : Fintype.card (Away r)+1=Fintype.card V := by
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨r⟩)
  have i : Fintype.card (Away r)=Fintype.card V-1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun v : V => v=r)
  omega

omit [DecidableEq E] in
lemma big (hc : Fintype.card E=2*Fintype.card V) :
    Fintype.card V ≤ Module.finrank K (W I r p) := by
  have a := LinearMap.finrank_range_add_finrank_ker (checkMap I r p)
  have b := Submodule.finrank_le (LinearMap.range (checkMap I r p))
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at b
  rw [Module.finrank_pi] at a
  have t := away_card r
  unfold W
  omega

def prodMap (x : W I r p) : (W I r p) →ₗ[K] (Away r → K) where
  toFun y i := bd I (x.val*y.val) i.val
  map_add' y z := by ext;simp [bd,mul_add,sum_add_distrib]
  map_smul' c y := by ext;simp [bd,mul_sum,mul_left_comm]

abbrev rad (x : W I r p) := LinearMap.ker (prodMap I r p x)
def size (x : W I r p) := Fintype.card (rad I r p x)

lemma sq (x : W I r p) : x ∈ rad I r p x := by
  show prodMap I r p x x=0
  have h : x.val*x.val=x.val := funext fun e => (by decide : ∀ v : K, v*v=v) _
  funext i
  change bd I (x.val*x.val) i.val=0
  rw [h]
  exact (word I r p x).2 i

lemma many (hn : 3 ≤ Fintype.card V) (hc : Fintype.card E=2*Fintype.card V) :
    4 ∣ ∑ x : W I r p, size I r p x := by
  let L := Away r → K
  let h (l : L) (x y : W I r p) := ∑ i, l i * prodMap I r p x y i
  have sym (l : L) (x y : W I r p) : h l x y=h l y x := by
    unfold h
    apply sum_congr rfl
    intro i _
    change l i * bd I (x.val*y.val) i.val=l i * bd I (y.val*x.val) i.val
    rw [mul_comm x.val]
  let B (l : L) := LinearMap.mk₂ K (h l)
    (by intro x y z; rw [sym,sym l x,sym l y];simp [h,mul_add,sum_add_distrib])
    (by intro c x y; rw [sym,sym l x];simp [h,mul_sum,mul_left_comm])
    (by intro x y z;simp [h,mul_add,sum_add_distrib])
    (by intro c x y;simp [h,mul_sum,mul_left_comm])
  have eq (l : L) (x y : W I r p) : B l x y=h l x y := rfl
  have m := big I r p hc
  have t : Module.finrank K L<Module.finrank K (W I r p) := by
    unfold L
    rw [Module.finrank_pi]
    have := away_card r
    omega
  have a := quartic_alternating_zero_count B
    (by
      intro l k x y
      rw [eq,eq,eq]
      unfold h
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i _ => add_mul (l i) (k i) _) sym
    (by intro l x;have e : prodMap I r p x x=0 := sq I r p x;simp [eq,h,e]) (hn.trans m) t
  have test (x y : W I r p) : (∀ l, B l x y=0) ↔ y ∈ rad I r p x := by
    change _ ↔ prodMap I r p x y=0
    constructor
    · intro f
      funext i
      simpa [eq,h] using f (fun j => if j=i then 1 else 0)
    intro f l
    simp [eq,h,f]
  have s (x : W I r p) : size I r p x = ∑ y, if ∀ l, B l x y=0 then 1 else 0 := by
    unfold size
    simp_rw [test]
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    exact Fintype.card_subtype _
  simpa only [s] using a


def col (x : W I r p) (e : E) := decide (x.val e=1)
omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma col_one (x : W I r p) (e : E) : col I r p x e=true ↔ x.val e=1 := by simp [col]
omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma col_zero (x : W I r p) (e : E) : col I r p x e=false ↔ x.val e=0 := by
  unfold col
  exact (by decide : ∀ z : K, decide (z=1)=false ↔ z=0) _

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma productSum (x : W I r p) (f : E → K) (v : V) :
    bd I (x.val*f) v = ∑ e ∈ atColor I (col I r p x) v true, f e := by
  rw [atColor,sum_filter]
  exact sum_congr rfl fun e _ => (by decide : ∀ a b : K, a*b=
      if decide (a=1)=true then b else 0) _ _

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma bothSum (A : E → Bool) (f : E → K) (v : V) :
    bd I f v = (∑ e ∈ atColor I A v false, f e) + ∑ e ∈ atColor I A v true, f e := by
  rw [atColor,atColor,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  cases A e <;> simp

def van (x : W I r p) (f : E → K) :=
  f p=0 ∧ (∀ i : Away r, bd I f i.val=0) ∧ (∀ i : Away r, bd I (x.val*f) i.val=0)

lemma van_iff (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2)
    (x : W I r p) (f : E → K) (a : V) (q : Bool → E) (hp : q false=p) :
    matrix I a q (col I r p x) f=0 ↔ van I r p x f ∧ f (q true)=0 := by
  rw [zero_eq]
  constructor
  · rintro ⟨h,b⟩
    have z := away I a tw f (fun i => by rw [bothSum I (col I r p x),h _ i.property,h _ i.property,add_zero])
    have zz := away I a tw (x.val*f) (fun i => by rw [productSum,h _ i.property])
    exact ⟨⟨hp ▸ b false,fun i => z _,fun i => zz _⟩,b true⟩
  rintro ⟨⟨b,h,g⟩,d⟩
  refine ⟨?_,by intro u;cases u;exact hp.symm ▸ b;exact d⟩
  intro v _ e
  have z := away I r tw f h v
  have zz := away I r tw (x.val*f) g v
  rw [productSum] at zz
  rw [bothSum I (col I r p x),zz,add_zero] at z
  cases e
  · exact z
  exact zz

lemma small (hn : 3 ≤ Fintype.card V) (hc : Fintype.card E=2*Fintype.card V)
    (x : W I r p) (two : size I r p x=2) :
    x ≠ 0 ∧ ∀ f, van I r p x f → f=0 ∨ f=x.val := by
  have ne : x≠0 := by
    intro h
    subst x
    have z : (rad I r p 0 : Submodule K (W I r p))=⊤ := by
      ext y
      simp only [Submodule.mem_top,iff_true]
      show prodMap I r p 0 y=0
      ext;simp [prodMap,bd]
    have t := big I r p hc
    unfold size at two
    rw [Q3798Fourier.count,z,finrank_top] at two
    have e : Module.finrank K (W I r p)=1 := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) (two.trans (pow_one _).symm)
    omega
  refine ⟨ne,?_⟩
  let y : rad I r p x := ⟨x,sq I r p x⟩
  have nz : y≠0 := fun t => ne (congrArg Subtype.val t)
  have eq : ({0,y} : Finset (rad I r p x))=univ := by
    apply eq_univ_of_card
    rw [card_pair (Ne.symm nz)]
    exact two.symm
  rintro f ⟨z,h,g⟩
  let a : W I r p := ⟨f,show checkMap I r p f=0 from Prod.ext z (funext h)⟩
  let u : rad I r p x := ⟨a,show prodMap I r p x a=0 from funext g⟩
  have e : u∈({0,y} : Finset (rad I r p x)) := eq.symm ▸ mem_univ u
  rw [mem_insert,mem_singleton] at e
  exact e.imp (fun t => congrArg (fun a : rad I r p x => a.val.val) t)
    (fun t => congrArg (fun a : rad I r p x => a.val.val) t)

lemma inject (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2)
    (hn : 3 ≤ Fintype.card V) (hc : Fintype.card E=2*Fintype.card V)
    (x : W I r p) (two : size I r p x=2)
    (a : V) (q : Bool → E) (hp : q false=p) (h : x.val (q true)=1) :
    Function.Injective (matrix I a q (col I r p x)) := by
  apply (kernel _ _ _ _).mpr
  intro f hf
  rw [van_iff I r p tw x f a q hp] at hf
  rcases (small I r p hn hc x two).2 f hf.1 with z|z
  · exact z
  exact (one_ne_zero (h.symm.trans ((congrFun z.symm _).trans hf.2))).elim


lemma converse (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2)
    (x : W I r p) (q : Bool → E) (hp : q false=p)
    (h : Shade.pair I r q (col I r p x)) : size I r p x=2 := by
  let u : rad I r p x := ⟨x,sq I r p x⟩
  have one : x.val (q true)=1 := (col_one _ _ _ _ _).mp (h.1.1 true)
  have ne : u≠0 := by
    intro z
    have z' : x.val (q true)=0 := congrArg (fun y : rad I r p x => y.val.val (q true)) z
    exact one_ne_zero (one.symm.trans z')
  have aux (y : rad I r p x) (e : y.val.val (q true)=0) : y=0 := by
    apply Subtype.ext
    apply Subtype.ext
    apply (kernel _ _ _ _).mp h.2
    rw [van_iff I r p tw x _ r q hp]
    have g : prodMap I r p x y.val=0 := y.property
    exact ⟨⟨(word I r p y.val).1,(word I r p y.val).2,fun i => congrFun g i⟩,e⟩
  have eq : (univ : Finset (rad I r p x))={0,u} := by
    refine Finset.Subset.antisymm ?_ (subset_univ _)
    intro y _
    rw [mem_insert,mem_singleton]
    rcases (show ∀ a:K,a=0 ∨ a=1 by decide) (y.val.val (q true)) with hy|hy
    · exact .inl (aux _ hy)
    right
    have t : y-u=0 := aux _ (by change y.val.val (q true)-x.val (q true)=0;rw [hy,one,sub_self])
    exact sub_eq_zero.mp t
  unfold size
  rw [←card_univ,eq,card_pair (Ne.symm ne)]

lemma degree (reg : ∀ v, (I v).card=4) (tw : ∀ e, (univ.filter fun v => e ∈ I v).card=2)
    (hn : 3 ≤ Fintype.card V) (hc : Fintype.card E=2*Fintype.card V)
    (x : W I r p) (two : size I r p x=2) (v : V) (d : Bool) :
    (atColor I (col I r p x) v d).card=2 := by
  obtain ⟨t,ht⟩ : ∃ t, x.val t=1 := by
    by_contra! h
    apply (small I r p hn hc x two).1
    exact Subtype.ext (funext fun t => (col_zero I r p x t).mp (by simp [col,h t]))
  let q (b : Bool) := if b then t else p
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset V).card < (univ : Finset V).card by simp;omega)
  have av : v≠a := Ne.symm (by simpa using ha)
  have h := inject I r p tw hn hc x two a q rfl ht
  have eq : Fintype.card (E → K) = Fintype.card (Index a → K) := by
    have g := away_card a
    rw [Fintype.card_fun,Fintype.card_fun]
    congr 1
    simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    unfold Away at g
    omega
  obtain ⟨B,hB⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,eq⟩).2 (rhs a)
  have pos (j : Bool) : 0 < (atColor I (col I r p x) v j).card := by
    apply card_pos.mpr
    have HH : (∑ e ∈ atColor I (col I r p x) v j, B e)=1 :=
      congrFun hB (.inl (⟨v,av⟩,j))
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at HH
    exact zero_ne_one HH
  have c : (atColor I (col I r p x) v false).card + (atColor I (col I r p x) v true).card = 4 := by
    rw [←reg v,add_comm]
    simpa [atColor] using card_filter_add_card_filter_not (s:=I v) (fun e => col I r p x e=true)
  have even : Even (atColor I (col I r p x) v true).card := by
    rw [←ZMod.natCast_eq_zero_iff_even]
    have a := away I r tw x.val (word I r p x).2 v
    have g := productSum I r p x 1 v
    rw [mul_one,a] at g
    simpa [K] using g.symm
  have p0 := pos false
  have p1 := pos true
  rcases even with ⟨k,e⟩
  cases d <;> omega


lemma half (hn : 3 ≤ Fintype.card V) (hc : Fintype.card E=2*Fintype.card V) :
    (∑ x : W I r p, if size I r p x=2 then (1 : K) else 0)=0 := by
  have scale (x : W I r p) : ∃ k : ℕ, size I r p x =
      2*(if size I r p x=2 then 1 else 0)+4*k := by
    split
    · next e => exact ⟨0,by omega⟩
    next e =>
      have hi : 2 ≤ Module.finrank K (rad I r p x) := by
        by_contra! bad
        have y := Q3798Fourier.count (rad I r p x)
        change size I r p x=2^Module.finrank K (rad I r p x) at y
        have z : Module.finrank K (rad I r p x)=0 := by
          by_contra h
          rw [show Module.finrank K (rad I r p x)=1 by omega] at y
          exact e y
        have ex : x=0 := by
          have sub : Subsingleton (rad I r p x) := (Fintype.card_le_one_iff_subsingleton.mp
            (le_of_eq (show Fintype.card (rad I r p x)=1 by rw [Q3798Fourier.count,z,pow_zero])))
          exact congrArg Subtype.val (Subsingleton.elim (⟨x,sq I r p x⟩ : rad I r p x) 0)
        subst x
        have zero : (rad I r p 0 : Submodule K (W I r p))=⊤ := by
          ext y
          simp only [Submodule.mem_top,iff_true]
          show prodMap I r p 0 y=0
          ext;simp [prodMap,bd]
        rw [zero,finrank_top] at z
        have := big I r p hc
        omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
      refine ⟨2^k,?_⟩
      unfold size
      rw [Q3798Fourier.count,hk,pow_add,mul_zero,zero_add]
      rfl
  choose k hk using scale
  have h := many I r p hn hc
  rw [sum_congr rfl (fun x _ => hk x)] at h
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h
  have g : (2 : ℕ) ∣ ∑ x : W I r p, if size I r p x=2 then 1 else 0 := by omega
  rw [←ZMod.natCast_eq_zero_iff] at g
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using g

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma col_inj : Function.Injective (col I r p) := by
  intro x y h
  apply Subtype.ext
  funext e
  have t := congrFun h e
  unfold col at t
  exact (by decide : ∀ a b : K, decide (a=1)=decide (b=1) → a=b) _ _ t

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma lift_pair (A : E → Bool) {q : Bool → E} (hp : q false=p)
    (h : Shade.pair I r q A) : ∃ x, col I r p x=A := by
  let f (e : E) : K := if A e then 1 else 0
  have bp : f p=0 := by unfold f;rw [←hp,h.1.1];rfl
  have sum (i : Away r) : bd I f i.val=0 := by
    change (∑ e ∈ I i.val, if A e=true then (1:K) else 0)=0
    rw [←sum_filter,sum_const,show ((I i.val).filter fun e => A e=true).card=2 from h.1.2 _ _,
      two_nsmul,two_add]
  refine ⟨⟨f,show checkMap I r p f=0 from Prod.ext bp (funext sum)⟩,?_⟩
  funext e
  change decide (f e=1)=A e
  unfold f
  cases A e <;> decide

end
end OP3440.PortParity

open Finset OP3440.Trace in
theorem op3440_same_site_probe_zero {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hn : 3 ≤ Fintype.card V)
    (I : V → Finset E) (reg : ∀ v, (I v).card = 4)
    (twice : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (r : V) (q : Bool → E) (hq : ∀ d, q d ∈ I r) (e : E) (he : e ∈ I r) :
    probe I r q (q false) e = 0 := by
  classical
  have hc := OP3440.PortParity.countE I reg twice
  have even (u : Bool → E) (hu : ∀ d, u d ∈ I r) :
      (∑ A, if OP3440.Shade.pair I r u A then (1 : ZMod 2) else 0)=0 :=
    op3440_pinned_tour_parity (by omega) hc I twice r u hu
  by_cases ep : e=q false
  · simp [probe,ep]
  by_cases eq : e=q true
  · subst e
    unfold probe
    refine Eq.trans ?_ (even q hq)
    refine sum_congr rfl fun A _ => ?_
    by_cases h : OP3440.Shade.pair I r q A
    · simp [h,h.1.1]
    simp [h]
  by_cases ne : q true=q false
  · have t (A) : ¬ OP3440.Shade.pair I r q A := by
      intro h
      have z := h.1.1 true
      rw [ne,h.1.1] at z
      contradiction
    simp [probe,t]
  let p := q false
  let u : Bool → E := fun d => if d then e else p
  have hu (d) : u d ∈ I r := by cases d;exact hq false;exact he
  let f (A : E → Bool) : ZMod 2 :=
    if OP3440.Shade.pair I r q A ∨ OP3440.Shade.pair I r u A then 1 else 0
  have total : ∑ A, f A=0 := by
    let S := univ.image (OP3440.PortParity.col I r p)
    rw [←sum_subset (subset_univ S) ?_]
    · unfold S
      rw [sum_image (OP3440.PortParity.col_inj I r p).injOn]
      refine Eq.trans (sum_congr rfl ?_) (OP3440.PortParity.half I r p hn hc)
      intro x _
      have equiv : (OP3440.Shade.pair I r q (OP3440.PortParity.col I r p x) ∨
          OP3440.Shade.pair I r u (OP3440.PortParity.col I r p x)) ↔
          OP3440.PortParity.size I r p x=2 := by
        constructor
        · rintro (h|h)
          · exact OP3440.PortParity.converse I r p twice x q rfl h
          exact OP3440.PortParity.converse I r p twice x u rfl h
        intro h
        let A := OP3440.PortParity.col I r p x
        have pf : A p=false := (OP3440.PortParity.col_zero _ _ _ _ _).mpr
          (OP3440.PortParity.word I r p x).1
        have deg := OP3440.PortParity.degree I r p reg twice hn hc x h
        have ok (w : Bool → E) (zero : w false=p) (one : A (w true)=true) :
            OP3440.Shade.pair I r w A := by
          refine ⟨⟨?_,deg⟩,OP3440.PortParity.inject I r p twice hn hc x h r w zero
            ((OP3440.PortParity.col_one I r p x _).mp one)⟩
          intro b
          cases b
          · rw [zero,pf]
          exact one
        by_cases hh : A (q true)=true
        · exact .inl (ok q rfl hh)
        by_cases he' : A e=true
        · exact .inr (ok u rfl he')
        have s : ({e,q true,p} : Finset E) ⊆ OP3440.Shade.atColor I A r false := by
          rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
          exact ⟨mem_filter.mpr ⟨he,Bool.eq_false_of_not_eq_true he'⟩,
            mem_filter.mpr ⟨hq true,Bool.eq_false_of_not_eq_true hh⟩,mem_filter.mpr ⟨hq false,pf⟩⟩
        have le := card_le_card s
        change e≠p at ep
        rw [card_insert_of_notMem (by simp [ep,eq]),card_pair ne] at le
        exact (by have d : (OP3440.Shade.atColor I A r false).card=2 := deg _ _;omega : False).elim
      unfold f
      simp only [equiv]
    intro A _ h
    apply if_neg
    rintro (h'|h')
    · obtain ⟨x,hx⟩ := OP3440.PortParity.lift_pair I r p A (q:=q) rfl h'
      exact h (mem_image.mpr ⟨x,mem_univ _,hx⟩)
    obtain ⟨x,hx⟩ := OP3440.PortParity.lift_pair I r p A (q:=u) rfl h'
    exact h (mem_image.mpr ⟨x,mem_univ _,hx⟩)
  have same (A : E → Bool) (h : OP3440.Shade.pair I r q A) :
      OP3440.Shade.pair I r u A ↔ A e≠A p := by
    have z : A p=false := h.1.1 false
    constructor
    · intro g
      have o : A e=true := g.1.1 true
      simp [o,z]
    intro h'
    obtain ⟨x,rfl⟩ := OP3440.PortParity.lift_pair I r p A (q:=q) rfl h
    have g := OP3440.PortParity.converse I r p twice x q rfl h
    have o : OP3440.PortParity.col I r p x e=true :=
      Bool.eq_true_of_not_eq_false (fun he' => h' (he'.trans z.symm))
    refine ⟨⟨?_,h.1.2⟩,OP3440.PortParity.inject I r p twice hn hc x g r u rfl
      ((OP3440.PortParity.col_one I r p x _).mp o)⟩
    intro d
    cases d;exact z;exact o
  calc
    _ = (∑ A, f A) + (∑ A, if OP3440.Shade.pair I r q A then (1:ZMod 2) else 0) +
         ∑ A, if OP3440.Shade.pair I r u A then (1:ZMod 2) else 0 := by
      rw [probe,←sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun A _ => ?_
      by_cases a : OP3440.Shade.pair I r q A
      · have t := same A a
        unfold p at t
        by_cases b : OP3440.Shade.pair I r u A
        · simp [f,a,b,t.mp b,OP3440.Shade.two_add]
        simp [f,a,b,mt t.mpr b,OP3440.Shade.two_add]
      by_cases b : OP3440.Shade.pair I r u A <;> simp [a,b,f,OP3440.Shade.two_add]
    _ = 0 := by rw [total,even q hq,even u hu,zero_add,zero_add]
