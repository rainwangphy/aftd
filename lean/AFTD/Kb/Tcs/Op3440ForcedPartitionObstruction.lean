import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440UniformCoverWitness
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440UniformPlaneIdentity
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440SameSiteProbeZero
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.Delta

/-!
# op3440_forced_partition_obstruction

Topic: graphs   Node: 01befacab231

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Campaign session 9, a necessary obstruction for op3440_positive_rank_simple_forced.

Given two cyclic orders on at least three sites with positive binary moment rank at z, let x and y have opposite colors in every valid complementary decomposition and admit no turn at the link (x,y). There are tracks i,j and a fixed partition b of the sites for which an odd number of ordered pairs of Boolean track labels describe the following decomposition. The true tracks of the first label form a Hamilton cycle and have second label false. The remaining tracks form two circuits spanning the parts of b, carrying the part as their second label. The false part contains tracks x,i and the true part contains tracks y,j. Connectivity means every binary label locally constant on incident tracks of each first color is constant within each of the three classes.
-/

set_option maxHeartbeats 4200000
set_option maxRecDepth 5000
namespace OP3440.OpenPair
open Finset Shade Seam Net
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {I : V → Finset E} {s : E → Bool → V} {x y : E}

abbrev J (I : V → Finset E) (s : E → Bool → V) (x y : E) := incidence I s x y
abbrev root (V : Type*) : V ⊕ Unit := .inr ()
abbrev pin (x y : E) : New x y := .inl x

structure Setup (I : V → Finset E) (s : E → Bool → V) (x y : E) : Prop where
  t : Reg I
  n : 3 ≤ Fintype.card V
  hs : Ends I s
  ne : x ≠ y
  opp : ∀ A, Good I A → A x ≠ A y
  stuck : ∀ H, ¬ Flag.Turn I {(x,y)} Prod.fst Prod.snd H

lemma port (I : V → Finset E) (s : E → Bool → V) (x y : E) :
    pin x y ∈ J I s x y (root V) := (fresh _ _).mpr (.inl rfl)

lemma factor {T : Type*} (B : New x y → T)
    (u : ∀ f ∈ J I s x y (root V), ∀ g ∈ J I s x y (root V), back f=back g → B f=B g) :
    ∃ A, B=A ∘ back := by
  refine ⟨fun e => B (.inl e),funext fun f => ?_⟩
  rcases f with e|e
  · rfl
  have h : e.val=x ∨ e.val=y := by simpa only [mem_insert,mem_singleton] using e.property
  exact u (.inr e) ((fresh _ _).mpr h) (.inl e.val) ((fresh _ _).mpr h) rfl

variable (h : Setup I s x y)
include h

lemma divide (p : Bool → E) :
    Divide I (J I s x y) p (fun d => .inl (p d)) (fun _ => x) (fun _ => y) back :=
  single_divide h.hs h.ne (fun _ => rfl)

lemma newReg : Reg (J I s x y) := by
  have D := divide h (fun _ => x)
  refine ⟨?_,new_ends h.hs⟩
  rintro (v|v)
  · rw [←card_image_of_injOn (D.inj v),D.image,h.t.four]
  exact D.four v

lemma split (F : New x y → Bool) (deg : ∀ d, (atColor (J I s x y) F (root V) d).card=2) :
    (∃ A, F=A ∘ back) ∨
    ∀ e, e=x ∨ e=y → ∀ d, ∃ f ∈ J I s x y (root V), back f=e ∧ F f=d := by
  by_cases k : ∀ e, e=x ∨ e=y → ∀ d, ∃ f ∈ J I s x y (root V), back f=e ∧ F f=d
  · exact .inr k
  push Not at k
  obtain ⟨e,he,d,bad⟩ := k
  have eq : (J I s x y (root V)).filter (fun f => back f=e)=
      atColor (J I s x y) F (root V) (!d) := by
    apply eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨hf,t⟩ := mem_filter.mp hf
      have neq := bad f hf t
      exact mem_filter.mpr ⟨hf,by cases d <;> cases ef : F f <;> simp [ef] at neq ⊢⟩
    rw [deg,(divide h (fun _ => x)).double () e he]
  have iff (f) (hf : f ∈ J I s x y (root V)) : back f=e ↔ F f=(!d) := by
    have u := Finset.ext_iff.mp eq f
    simpa [atColor,hf] using u
  left
  apply factor (I:=I) (s:=s)
  intro f hf g hg b
  have a := (iff f hf).symm.trans ((by rw [b] : back f=e ↔ back g=e).trans (iff g hg))
  cases d <;> cases ef : F f <;> cases eg : F g <;> simp [ef,eg] at a ⊢

lemma straight {F : New x y → Bool} (g : Good (J I s x y) F) : ∃ A, F=A ∘ back := by
  rcases split h F (g.deg _) with part|both
  · exact part
  have D := divide h (fun _ => x)
  let H (v : V) (e : E) : Bool := decide (∃ f ∈ J I s x y (.inl v), back f=e ∧ F f=true)
  have atV (v) (f) (hf : f ∈ J I s x y (.inl v)) : H v (back f)=F f := by
    apply Bool.eq_iff_iff.mpr
    simp only [H,decide_eq_true_eq]
    exact ⟨by rintro ⟨a,ha,b,c⟩; rwa [←D.inj v ha hf b],fun c => ⟨f,hf,rfl,c⟩⟩
  have deg (v d) : (atColor I (H v) v d).card=2 := by
    rw [←orig_count D]
    exact (congrArg Finset.card (filter_congr fun f hf =>
      show H v (back f)=d ↔ F f=d by rw [atV v f hf])).trans (g.deg _ _)
  have used (e) : Flag.used {(x,y)} Prod.fst Prod.snd e ↔ e=x ∨ e=y := by simp [Flag.used]
  have source (f : New x y) : f ∈ J I s x y (.inl (s (back f) (Net.side f))) := by
    apply (old _ _).mpr
    exact ⟨(h.hs.mem _ _).mpr (by cases Net.side f <;> simp),fun _ => rfl⟩
  exfalso
  apply h.stuck H
  refine ⟨deg,?_,?_,?_⟩
  · intro e he v w ev ew
    have a (u) (eu : e ∈ I u) : H u e=F (.inl e) :=
      atV u (.inl e) ((old _ _).mpr ⟨eu,fun t => (he ((used e).mpr t)).elim⟩)
    exact (a v ev).trans (a w ew).symm
  · intro e he d
    obtain ⟨f,_,rfl,t⟩ := both e ((used _).mp he) d
    exact ⟨_,((old _ _).mp (source f)).1,(atV _ _ (source f)).trans t⟩
  intro d Z c _
  let B (f : New x y) := if F f=d then Z (s (back f) (Net.side f)) else 0
  have val (f) (fd : F f=d) (v) (hf : f ∈ J I s x y (.inl v)) : B f=Z v := by
    unfold B
    rw [if_pos fd]
    by_cases e : back f=x ∨ back f=y
    · rw [((old _ _).mp hf).2 e]
    exact c _ (mt (used _).mp e) _ _ ((old _ _).mp (source f)).1 ((old _ _).mp hf).1
      ((atV _ _ (source f)).trans fd)
  have loc : ∀ v, v ≠ root V → Meets (J I s x y) F B v := by
    rintro (v|⟨⟩) nv
    · intro f hf a ha eq
      by_cases ad : F a=d
      · exact (val f (eq.trans ad) v hf).trans (val a ad v ha).symm
      simp [B,eq,ad]
    exact (nv rfl).elim
  have get (v) : ∃ f ∈ J I s x y (.inl v), F f=d :=
    let ⟨f,hf⟩ := card_pos.mp (show 0<(atColor (J I s x y) F (.inl v) d).card by
      rw [g.deg];decide)
    ⟨f,mem_filter.mp hf⟩
  intro v w
  obtain ⟨a,ha,e⟩ := get v
  obtain ⟨b,hb,f⟩ := get w
  exact (val a e v ha).symm.trans ((g.away (newReg h).tw _ B loc a b (e.trans f.symm)).trans
    (val b f w hb))

lemma moment_lift (i j : E) :
    (∑ A ∈ family I x, Seam.bit (A i)*Seam.bit (A j)) =
    ∑ F ∈ family (J I s x y) (pin x y), Seam.bit (F (.inl i))*Seam.bit (F (.inl j)) := by
  have t := newReg h
  let p (d : Bool) := if d then y else x
  have D := divide h p
  have v (A : E → Bool) : A ∈ family I x ↔ A ∘ back ∈ family (J I s x y) (pin x y) := by
    rw [fam,fam]
    have k (A : E → Bool) (nx : A x=false) (ny : A y=true) : ∀ d, A (p d)=d := by
      intro d;cases d;exact nx;exact ny
    constructor
    · rintro ⟨g,ax⟩
      have ne := h.opp A g
      have ay : A y=true := by cases e : A y;exact (ne (ax.trans e.symm)).elim;rfl
      let v := (pair_iff h.t.tw (s x false) p).mpr ⟨g,k A ax ay⟩
      exact ⟨((pair_iff t.tw _ _).mp ((project D A).mpr ⟨v,fun _ _ => ne⟩)).1,ax⟩
    rintro ⟨g,ax⟩
    refine ⟨⟨fun v d => (orig_count D A v d).symm.trans (g.deg _ _),?_⟩,ax⟩
    intro B mb e f eq
    have m : ∀ u, u≠root V → Meets (J I s x y) (A ∘ back) (B ∘ back) u := by
      rintro (u|⟨⟩) nr
      · exact fun a ha b hb z => mb u _ ((old _ _).mp ha).1 _ ((old _ _).mp hb).1 z
      exact (nr rfl).elim
    exact g.away t.tw _ _ m (.inl e) (.inl f) eq
  apply sum_bij (fun A _ => A ∘ back)
  · exact fun A hA => (v A).mp hA
  · exact fun A _ B _ e => funext fun i => congrFun e (.inl i)
  · intro F hF
    obtain ⟨A,rfl⟩ := straight h (fam.mp hF).1
    exact ⟨A,(v _).mpr hF,rfl⟩
  exact fun _ _ => rfl


omit h in
lemma bit_inj : Function.Injective Seam.bit := by intro a b;cases a <;> cases b <;> simp [Seam.bit]

structure Cover (I : V → Finset E) (x y : E) (A L : E → Bool) : Prop where
  ax : A x=false
  ay : A y=false
  lx : L x=false
  ly : L y=true
  dis : ∀ e, A e=true → L e=false
  deg : ∀ v d, (atColor I A v d).card=2
  meet : ∀ v, Meets I A (Seam.bit ∘ L) v
  conn : ∀ B, (∀ v, Meets I A B v) → ∀ e f, A e=A f → L e=L f → B e=B f

omit h in
lemma Cover.unique {A L R : E → Bool} (c : Cover I x y A L) (d : Cover I x y A R) : L=R := by
  funext e
  cases a : A e
  · cases l : L e
    · have eq : R e=R x := bit_inj (c.conn _ d.meet _ _ (a.trans c.ax.symm) (l.trans c.lx.symm))
      exact (eq.trans d.lx).symm
    have eq : R e=R y := bit_inj (c.conn _ d.meet _ _ (a.trans c.ay.symm) (l.trans c.ly.symm))
    exact (eq.trans d.ly).symm
  exact (c.dis e a).trans (d.dis e a).symm

open PortParity hiding K
open Plane hiding left right
abbrev Words (I : V → Finset E) (s : E → Bool → V) (x y : E) :=
  W (J I s x y) (root V) (pin x y)
abbrev sees (I : V → Finset E) (s : E → Bool → V) (x y i j : E) (c : Words I s x y) :=
  Plane.test (J I s x y) (root V) (pin x y) (.inl i) (.inl j) c
abbrev strong (A L : E → Bool) (i j : E) :=
  (A i=true ∧ L j=true) ∨ (A j=true ∧ L i=true)

lemma newN : 3 ≤ Fintype.card (V ⊕ Unit) := by
  rw [Fintype.card_sum]
  exact h.n.trans (Nat.le_add_right ..)

lemma pull {A : E → Bool} {B : E → ZMod 2} (m : ∀ v, Meets I A B v) :
    ∀ v, v≠root V → Meets (J I s x y) (A ∘ back) (B ∘ back) v := by
  rintro (v|⟨⟩) nv
  · exact fun f hf g hg a => m v _ ((old _ _).mp hf).1 _ ((old _ _).mp hg).1 a
  exact (nv rfl).elim

lemma decode (i j : E) {c : Words I s x y} (test : sees I s x y i j c) :
    ∃ A L, Cover I x y A L ∧ strong A L i j ∧ col (J I s x y) (root V) (pin x y) c=A ∘ back := by
  let T := J I s x y
  let C := col T (root V) (pin x y) c
  have ca (f) (hf : f ∈ T (root V)) : C f=false := (col_zero _ _ _ _ _).mpr (test.1 f hf)
  obtain ⟨A,eq⟩ := factor (I:=I) (s:=s) C (fun _ hf _ hg _ => (ca _ hf).trans (ca _ hg).symm)
  have ea (e) (u : e=x ∨ e=y) : A e=false := by
    have t := ca (.inl e) ((fresh _ _).mpr u)
    rw [eq] at t;exact t
  obtain ⟨w,mem,dis,nw⟩ := OP3440.Uniform.escape (newReg h) (port I s x y) test.1
  have deg (v d) : (atColor I A v d).card=2 := by
    rw [←orig_count (divide h (fun _ => x)),←eq]
    exact OP3440.Uniform.degree (newReg h) (newN h) test _ (by simp [root]) d
  have single (f g : New x y) (u : A (back f)=A (back g)) (z : w.val f=w.val g)
      (B) (m : ∀ v, Meets I A B v) : B (back f)=B (back g) := by
    have t := pull h m
    rw [←eq] at t
    obtain ⟨b,hb,eb⟩ := OP3440.Uniform.fromStar (newReg h) (newN h) test _ t
    have ce : C f=C g := by rw [eq];exact u
    have a := OP3440.Uniform.read (newReg h) (newN h) test mem dis nw b hb f g ce z
    rw [eb,eb] at a
    exact add_right_cancel a
  have same : ∀ f ∈ T (root V), ∀ g ∈ T (root V), back f=back g → w.val f=w.val g := by
    intro f hf a ha b
    by_contra ne
    have u : A (back f)=false := ea _ ((fresh _ _).mp hf)
    have good : Good I A := by
      refine ⟨deg,?_⟩
      intro B m e g eg
      by_cases fall : A e=false
      · have join (k : E) (ek : A k=false) : B k=B (back f) := by
          by_cases q : w.val (.inl k)=w.val f
          · exact single (.inl k) f (ek.trans u.symm) q B m
          have r : w.val (.inl k)=w.val a := by
            have v : ∀ l m n : ZMod 2, ¬(l≠m ∧ m≠n ∧ l≠n) := by decide +kernel
            exact Classical.byContradiction fun r => v _ _ _ ⟨q,ne,r⟩
          rw [b]
          exact single (.inl k) a (ek.trans (b ▸ u).symm) r B m
        exact (join _ fall).trans (join _ (eg.symm.trans fall)).symm
      have zero (k) (ek : A k≠false) : w.val (.inl k)=0 := by
        have t : C (.inl k)=true := by rw [eq];exact Bool.eq_true_of_not_eq_false ek
        simpa [(col_one _ _ _ _ _).mp t] using congrFun dis (.inl k)
      exact single (.inl e) (.inl g) eg
        ((zero _ fall).trans (zero _ (eg ▸ fall)).symm) B m
    exact h.opp A good ((ea x (.inl rfl)).trans (ea y (.inr rfl)).symm)
  obtain ⟨D,dw⟩ := factor (I:=I) (s:=s) w.val same
  let L (e : E) := decide (D e=1)
  have val (f : New x y) : Seam.bit (L (back f))=w.val f := by
    rw [dw]
    exact (by decide : ∀ a : ZMod 2, Seam.bit (decide (a=1))=a) (D (back f))
  have lx : L x=false := bit_inj ((val (.inl x)).trans (word _ _ _ w).1)
  have ly : L y=true := by
    by_contra! no
    apply nw
    intro f hf
    rw [←val]
    rcases (fresh _ _).mp hf with e|e
    · rw [e,lx];rfl
    rw [e,Bool.eq_false_of_not_eq_true no];rfl
  have sep (e) (a : A e=true) : L e=false := by
    have ct : C (.inl e)=true := by rw [eq];exact a
    have z : w.val (.inl e)=0 := by simpa [(col_one _ _ _ _ _).mp ct] using congrFun dis (.inl e)
    exact bit_inj ((val (.inl e)).trans z)
  have meet (v) : Meets I A (Seam.bit ∘ L) v := by
    intro e he a ha b
    obtain ⟨f,hf,rfl⟩ := lift_old h.hs x y v he
    obtain ⟨g,hg,rfl⟩ := lift_old h.hs x y v ha
    simp only [Function.comp_apply,val]
    have ce : C f=C g := by rw [eq];exact b
    exact OP3440.Uniform.onStar (newReg h) (newN h) test mem (.inl v) (by simp [root]) f hf g hg ce
  have conn (B) (m : ∀ v, Meets I A B v) (e g) (ag : A e=A g) (lg : L e=L g) : B e=B g :=
    single (.inl e) (.inl g) ag ((val (.inl e)).symm.trans ((congrArg Seam.bit lg).trans (val (.inl g)))) B m
  refine ⟨A,L,⟨ea _ (.inl rfl),ea _ (.inr rfl),lx,ly,sep,deg,meet,conn⟩,?_,eq⟩
  have ne : c≠0 := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V from Nat.lt_of_lt_of_le (by decide) h.n)
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(atColor I A v true).card by rw [deg];decide)
    have ct : C (.inl e)=true := by rw [eq];exact (mem_filter.mp he).2
    have t := (col_one _ _ _ _ _).mp ct
    intro q; simp [q] at t
  have ca0 (e : E) (u : A e ≠ true) : c.val (.inl e)=0 :=
    (col_zero _ _ _ _ _).mp (show C (.inl e)=false by rw [eq];exact Bool.eq_false_of_not_eq_true u)
  have cv : A i=true ∨ A j=true := by
    by_contra! n
    exact ne (test.2.2 _ (sq _ _ _ c) (ca0 i n.1) (ca0 j n.2))
  have la0 (e : E) (u : L e ≠ true) : w.val (.inl e)=0 := by
    rw [←val];change Seam.bit (L e)=0;rw [Bool.eq_false_of_not_eq_true u];rfl
  have lv : L i=true ∨ L j=true := by
    by_contra! n
    apply nw
    rw [test.2.2 _ mem (la0 i n.1) (la0 j n.2)]
    intro f _;rfl
  rcases cv with u|u
  · exact .inl ⟨u,lv.resolve_left (by simp [sep i u])⟩
  exact .inr ⟨u,lv.resolve_right (by simp [sep j u])⟩


lemma descend {A L : E → Bool} (u : Cover I x y A L) (w : New x y → ZMod 2)
    (m : ∀ v, Meets (J I s x y) (A ∘ back) w (.inl v)) :
    ∃ B : E → ZMod 2, w=B ∘ back ∧ (∀ v, Meets I A B v) := by
  let T := J I s x y
  let C : New x y → Bool := A ∘ back
  let R := root V
  have D := divide h (fun _ => x)
  have same : ∀ f ∈ T R, ∀ g ∈ T R, back f=back g → w f=w g := by
    intro f hf g hg eq
    by_cases ne : f=g
    · rw [ne]
    let U (e : New x y) := if L (back e)=L (back f) ∧ C e=false then w e else 0
    have z : bd T U R=0 := by
      apply away T R (newReg h).tw U
      rintro ⟨v|⟨⟩,nv⟩
      swap
      · exact (nv rfl).elim
      have localZero (d : Bool) : ∑ e ∈ atColor T C (.inl v) d, U e=0 := by
        obtain ⟨i,j,ij,es⟩ := card_eq_two.mp ((orig_count D A v d).trans (u.deg v d))
        have a := mem_filter.mp (show i ∈ atColor T C (.inl v) d by rw [es];simp)
        have b := mem_filter.mp (show j ∈ atColor T C (.inl v) d by rw [es];simp)
        have c : C i=C j := a.2.trans b.2.symm
        have l : L (back i)=L (back j) := bit_inj
          (u.meet v _ ((old _ _).mp a.1).1 _ ((old _ _).mp b.1).1 c)
        have k : U i=U j := by unfold U;rw [c,l,m v i a.1 j b.1 c]
        rw [es,sum_pair ij,k,two_add]
      change bd T U (.inl v)=0
      rw [bothSum T C,localZero,localZero,add_zero]
    have pair : ((T R).filter fun e => back e=back f) = {f,g} := by
      symm
      apply eq_of_subset_of_card_le
      · rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨hf,rfl⟩,mem_filter.mpr ⟨hg,eq.symm⟩⟩
      rw [D.double () _ ((fresh _ _).mp hf),card_pair ne]
    have q : bd T U R = w f+w g := by
      unfold bd
      calc
        _ = ∑ e ∈ T R, if back e=back f then w e else 0 := by
          apply sum_congr rfl
          intro e he
          unfold U C
          rcases (fresh _ _).mp he with a|a <;> rcases (fresh _ _).mp hf with b|b <;>
            simp [a,b,u.ax,u.ay,u.lx,u.ly,h.ne,h.ne.symm]
        _ = _ := by rw [←sum_filter,pair,sum_pair ne]
    exact add_right_cancel (q.symm.trans (z.trans (two_add _).symm))
  obtain ⟨B,wb⟩ := factor (I:=I) (s:=s) w same
  refine ⟨B,wb,?_⟩
  rw [wb] at m
  intro v e he f hf a
  obtain ⟨i,hi,rfl⟩ := lift_old h.hs x y v he
  obtain ⟨j,hj,rfl⟩ := lift_old h.hs x y v hf
  exact m v i hi j hj a

lemma encode {A L : E → Bool} (u : Cover I x y A L) (i j : E) (b : strong A L i j) :
    ∃ c : Words I s x y, sees I s x y i j c ∧ col (J I s x y) (root V) (pin x y) c=A ∘ back := by
  let T := J I s x y
  let C : New x y → Bool := A ∘ back
  let f := Seam.bit ∘ C
  let R := root V
  let p := pin x y
  have deg (v d) : (atColor T C (.inl v) d).card=2 :=
    (orig_count (divide h (fun _ => x)) A v d).trans (u.deg v d)
  have ev : ∀ v : Away R, bd T f v.val=0 := by
    rintro ⟨v|⟨⟩,nv⟩
    · change bd T f (.inl v)=0
      have e : bd T f (.inl v)=∑ _a ∈ atColor T C (.inl v) true, (1:ZMod 2) := by
        rw [atColor,sum_filter];rfl
      rw [e,sum_const,deg,two_nsmul,two_add]
    exact (nv rfl).elim
  have fp : f p=0 := by change Seam.bit (A x)=0;rw [u.ax];rfl
  let c : Words I s x y := ⟨f,show checkMap T R p f=0 from Prod.ext fp (funext ev)⟩
  have ca : col T R p c=C := by
    funext e
    exact (by decide : ∀ a : Bool, decide (Seam.bit a=1)=a) (C e)
  have zero : blank T R p c := by
    intro e he
    apply (col_zero _ _ _ _ _).mp
    rw [ca];change A (back e)=false
    rcases (fresh _ _).mp he with k|k
    · rw [k,u.ax]
    rw [k,u.ay]
  have detect (w : Words I s x y) (mw : w ∈ rad T R p c)
      (wi : w.val (.inl i)=0) (wj : w.val (.inl j)=0) : w=0 := by
    have m (v) : Meets T C w.val (.inl v) := by
      intro a ha d hd eq
      by_cases ne : a=d
      · rw [ne]
      have es : atColor T C (.inl v) (C d)={a,d} := by
        symm
        apply eq_of_subset_of_card_le
        · rw [insert_subset_iff,singleton_subset_iff]
          exact ⟨mem_filter.mpr ⟨ha,eq⟩,mem_filter.mpr ⟨hd,rfl⟩⟩
        rw [deg,card_pair ne]
      let l : Away R := ⟨.inl v,by simp [R,root]⟩
      have tr : bd T (c.val*w.val) (.inl v)=0 :=
        congrFun (show prodMap T R p c w=0 from mw) l
      rw [productSum,ca] at tr
      have fl : bd T w.val (.inl v)=0 := (word _ _ _ w).2 l
      rw [bothSum T C _,tr,add_zero] at fl
      have z : (∑ e ∈ atColor T C (.inl v) (C d), w.val e)=0 := by
        cases C d
        · exact fl
        exact tr
      rw [es,sum_pair ne] at z
      exact add_right_cancel (z.trans (two_add _).symm)
    obtain ⟨B,wb,mb⟩ := descend h u w.val m
    have bx : B x=0 := (congrFun wb p).symm.trans (word _ _ _ w).1
    have bi : B i=0 := (congrFun wb (.inl i)).symm.trans wi
    have bj : B j=0 := (congrFun wb (.inl j)).symm.trans wj
    have complete (e a d : E) (aa : A a=true) (ld : L d=true) (ba : B a=0) (bd : B d=0) :
        B e=0 := by
      cases ae : A e
      · cases le : L e
        · exact (u.conn B mb _ _ (ae.trans u.ax.symm) (le.trans u.lx.symm)).trans bx
        have ad : A d=false := by cases a : A d; rfl; exact (Bool.false_ne_true ((u.dis _ a).symm.trans ld)).elim
        exact (u.conn B mb _ _ (ae.trans ad.symm) (le.trans ld.symm)).trans bd
      exact (u.conn B mb _ _ (ae.trans aa.symm) ((u.dis _ ae).trans (u.dis _ aa).symm)).trans ba
    apply Subtype.ext
    funext a
    rw [wb]
    rcases b with k|k
    · exact complete _ _ _ k.1 k.2 bi bj
    exact complete _ _ _ k.1 k.2 bj bi
  refine ⟨c,⟨zero,?_,detect⟩,ca⟩
  let S := rad T R p c
  let read (w : S) : ZMod 2 × ZMod 2 := (w.val.val (.inl i),w.val.val (.inl j))
  have inj : Function.Injective read := by
    intro a d e
    have t : a.val.val (.inl i)=d.val.val (.inl i) := congrArg Prod.fst e
    have v : a.val.val (.inl j)=d.val.val (.inl j) := congrArg Prod.snd e
    have z := detect _ (S.add_mem a.property d.property) (by simp [t,two_add]) (by simp [v,two_add])
    exact Subtype.ext (add_right_cancel (z.trans (double _).symm))
  exact le_antisymm ((Fintype.card_le_of_injective read inj).trans_eq (by simp))
    (four_le (newReg h) (newN h) c zero)


def allCovers (I : V → Finset E) (x y : E) :=
  univ.filter fun D : (E → Bool) × (E → Bool) => Cover I x y D.1 D.2

lemma wedge (i j : E) :
    (∑ A ∈ family I x, Seam.bit (A i)*Seam.bit (A j)) =
    ∑ D ∈ allCovers I x y, (Seam.bit (D.1 i)*Seam.bit (D.2 j)+Seam.bit (D.1 j)*Seam.bit (D.2 i)) := by
  let T := J I s x y
  let p := pin x y
  let R := root V
  rw [moment_lift h,op3440_uniform_plane_identity _ (newReg h) (newN h) _ _ (port I s x y)]
  let U := univ.filter (sees I s x y i j)
  have key : (∑ _c ∈ U, (1:ZMod 2)) =
      ∑ D ∈ allCovers I x y, (Seam.bit (D.1 i)*Seam.bit (D.2 j)+Seam.bit (D.1 j)*Seam.bit (D.2 i)) := by
    have e (D : (E → Bool) × (E → Bool)) (m : D ∈ allCovers I x y) :
        Seam.bit (D.1 i)*Seam.bit (D.2 j)+Seam.bit (D.1 j)*Seam.bit (D.2 i)=
        if strong D.1 D.2 i j then 1 else 0 := by
      have a := (mem_filter.mp m).2.dis i
      have b := (mem_filter.mp m).2.dis j
      unfold strong
      cases ei : D.1 i <;> cases ej : D.1 j <;> cases li : D.2 i <;> cases lj : D.2 j <;>
        simp [ei,ej,li,lj,Seam.bit] at a b ⊢
    rw [sum_congr rfl e,←sum_filter]
    have witnesses (c : Words I s x y) (hc : c ∈ U) :=
      decode h i j (c:=c) (mem_filter.mp hc).2
    choose! A L prop using witnesses
    apply sum_bij (fun c _ => (A c,L c))
    · intro c m
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(prop c m).1⟩,(prop c m).2.1⟩
    · intro c hc d hd u
      apply col_inj T R p
      rw [(prop c hc).2.2,(prop d hd).2.2,show A c=A d from congrArg Prod.fst u]
    · rintro ⟨a,l⟩ m
      obtain ⟨m,b⟩ := mem_filter.mp m
      obtain ⟨c,t,ca⟩ := encode h (mem_filter.mp m).2 i j b
      have hu : c ∈ U := mem_filter.mpr ⟨mem_univ _,t⟩
      have eq : A c=a := funext fun e => congrFun ((prop c hu).2.2.symm.trans ca) (.inl e)
      subst a
      exact ⟨c,hu,Prod.ext rfl ((prop c hu).1.unique (mem_filter.mp m).2)⟩
    exact fun _ _ => rfl
  refine Eq.trans ?_ key
  rw [show U=univ.filter (sees I s x y i j) from rfl,sum_filter]
  apply sum_congr rfl
  intro c _
  unfold sees Plane.test Plane.blank
  split <;> rfl

omit h in
lemma bicross {I : V → Finset E} {x y : E} (i j : E) :
    (∑ D ∈ allCovers I x y, (Seam.bit (D.1 i)*Seam.bit (D.2 j)+Seam.bit (D.1 j)*Seam.bit (D.2 i))) =
    (∑ D ∈ allCovers I x y, Seam.bit (D.2 i)) + (∑ D ∈ allCovers I x y, Seam.bit (D.2 j)) +
    (∑ D ∈ allCovers I x y, Seam.bit (!(D.1 i) && !(D.2 i))*Seam.bit (D.2 j)) +
    (∑ D ∈ allCovers I x y, Seam.bit (!(D.1 j) && !(D.2 j))*Seam.bit (D.2 i)) := by
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun D h => ?_
  have a := (mem_filter.mp h).2.dis i
  have b := (mem_filter.mp h).2.dis j
  cases ei : D.1 i <;> cases ej : D.1 j <;> cases li : D.2 i <;> cases lj : D.2 j <;>
    simp [ei,ej,li,lj,Seam.bit,two_add] at a b ⊢

lemma someCross (r : V) (q : Bool → E) (e z : E) (non : Trace.probe I r q z e≠0) :
    ∃ i j, (∑ D ∈ allCovers I x y, Seam.bit (!(D.1 i) && !(D.2 i))*Seam.bit (D.2 j)) ≠ 0 := by
  by_contra! zero
  apply non
  rw [moment h.t r q x]
  simp only [Seam.delta,add_mul,mul_add,sum_add_distrib]
  simp_rw [wedge h,bicross,zero,add_zero]
  generalize (∑ D ∈ allCovers I x y, Seam.bit (D.2 (q false))) = a
  generalize (∑ D ∈ allCovers I x y, Seam.bit (D.2 (q true))) = b
  generalize (∑ D ∈ allCovers I x y, Seam.bit (D.2 e)) = c
  generalize (∑ D ∈ allCovers I x y, Seam.bit (D.2 z)) = d
  revert a b c d
  decide +kernel

omit h in
lemma Cover.tag {A L : E → Bool} (u : Cover I x y A L) :
    ∃! b : V → Bool, ∀ v, ∀ e ∈ I v, A e=false → L e=b v := by
  choose f g using fun v => card_pos.mp (show 0<(atColor I A v false).card by rw [u.deg];decide)
  refine ⟨fun v => L (f v),?_,?_⟩
  · intro v e he a
    obtain ⟨hm,hk⟩ := mem_filter.mp (g v)
    exact bit_inj (u.meet _ _ he _ hm (a.trans hk.symm))
  intro b z
  funext v
  obtain ⟨hm,hk⟩ := mem_filter.mp (g v)
  exact (z v (f v) hm hk).symm

end
end OP3440.OpenPair

open Finset OP3440 OP3440.Shade OP3440.Cord OP3440.Trace in
open scoped Classical in
theorem op3440_forced_partition_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (s : Bool → V → V) (ho : Orders s)
    (z : Bool × V) (hr : 0 < dimension s z)
    (x y : Bool × V) (forced : ∀ A, Sig.valid s A → A x ≠ A y)
    (stuck : ∀ H, ¬ Flag.Turn (stars s) {(x,y)} Prod.fst Prod.snd H) :
    ∃ (i j : Bool × V) (b : V → Bool),
      ¬Even ((univ.filter fun D : (Bool × V → Bool) × (Bool × V → Bool) =>
        D.1 x=false ∧ D.1 y=false ∧ D.2 x=false ∧ D.2 y=true ∧
        (∀ e, D.1 e=true → D.2 e=false) ∧
        (∀ v d, (atColor (stars s) D.1 v d).card=2) ∧
        (∀ v, ∀ e ∈ stars s v, D.1 e=false → D.2 e=b v) ∧
        (∀ B : Bool × V → ZMod 2, (∀ v, Seam.Meets (stars s) D.1 B v) →
          ∀ e f, D.1 e=D.1 f → D.2 e=D.2 f → B e=B f) ∧
        D.1 i=false ∧ D.2 i=false ∧ D.2 j=true).card) := by
  obtain ⟨r,q,e,_,nz⟩ := Seam.exists_probe hr
  have t := Seam.regular ho
  have opp (A) (g : Seam.Good (stars s) A) : A x≠A y := by
    choose p hp using fun d => card_pos.mp (show 0<(atColor (stars s) A r d).card by rw [g.deg];decide)
    exact forced A ⟨r,p,fun d => (mem_filter.mp (hp d)).1,(Seam.pair_iff t.tw r p).mpr
      ⟨g,fun d => (mem_filter.mp (hp d)).2⟩⟩
  have ne : x≠y := fun u => opp Prod.fst ((Seam.pair_iff t.tw r _).mp (original ho r)).1
    (congrArg Prod.fst u)
  obtain ⟨a,ha⟩ := Net.ends_of t.tw
  have h : OpenPair.Setup (stars s) a x y := ⟨t,hn,ha,ne,opp,stuck⟩
  obtain ⟨i,j,cross⟩ := OpenPair.someCross h r q e z nz
  let U := OpenPair.allCovers (stars s) x y
  let tag (D : (Bool × V → Bool) × (Bool × V → Bool)) (b : V → Bool) :=
    ∀ v, ∀ e ∈ stars s v, D.1 e=false → D.2 e=b v
  let P (D : (Bool × V → Bool) × (Bool × V → Bool)) :=
    D.1 i=false ∧ D.2 i=false ∧ D.2 j=true
  have qn : (∑ b : V → Bool, ∑ D ∈ U, if tag D b ∧ P D then (1:ZMod 2) else 0) ≠ 0 := by
    rw [sum_comm]
    refine mt (fun v => Eq.trans ?_ v) cross
    apply sum_congr rfl
    intro D hD
    obtain ⟨b,u,un⟩ := (mem_filter.mp hD).2.tag
    rw [sum_eq_single_of_mem b (mem_univ _)]
    · have hb : tag D b := u
      simp only [hb,true_and,P]
      cases D.1 i <;> cases D.2 i <;> cases D.2 j <;> decide
    exact fun l _ ne => if_neg fun v => ne (un l v.1)
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero qn
  refine ⟨i,j,b,?_⟩
  have key (D : (Bool × V → Bool) × (Bool × V → Bool)) (a : tag D b)
      (d : ∀ e, D.1 e=true → D.2 e=false) :
      ∀ v, Seam.Meets (stars s) D.1 (Seam.bit ∘ D.2) v := by
    intro v e he f hf eq
    apply congrArg Seam.bit
    cases k : D.1 f
    · exact (a v e he (eq.trans k)).trans (a v f hf k).symm
    exact (d e (eq.trans k)).trans (d f k).symm
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hb
  rw [←ZMod.natCast_eq_zero_iff_even]
  refine mt (fun a => Eq.trans ?_ a) hb
  apply congrArg (fun H : Finset ((Bool × V → Bool) × (Bool × V → Bool)) => (H.card : ZMod 2))
  ext D
  simp only [U,OpenPair.allCovers,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨c,t,p⟩
    exact ⟨c.ax,c.ay,c.lx,c.ly,c.dis,c.deg,t,c.conn,p⟩
  rintro ⟨ax,ay,lx,ly,d,g,t,c,p⟩
  exact ⟨⟨ax,ay,lx,ly,d,g,key D t d,c⟩,t,p⟩
