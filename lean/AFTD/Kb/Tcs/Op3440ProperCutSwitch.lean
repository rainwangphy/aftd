import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440SameSiteProbeZero
import AFTD.Kb.Tcs.Op3440CutMoment
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.M

/-!
# op3440_proper_cut_switch

Topic: graphs   Node: 0e269050bd36

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1, campaign session 8. Factor a nonzero probe across the cut by contracting each opposite side to a site. Choose a reference port and normalize its color to false. Local types specify the other port colored false. Type zero pairs the two proposed switched tracks. Use op3440_cut_moment to obtain local colorings of distinct nonzero types. Match the two unchanged ports and both changed tracks turn. Experiments 64778 and 64781.

Take two cyclic orders on the same finite set of sites, retaining a distinct track for each successor step. Assume positive binary rank in op3440_incident_parity_space. Split the sites into two parts of size at least two with exactly four tracks across the split. Any two distinct crossing tracks admit a single switch as in op3440_switching_incidence_test.
-/

namespace OP3440.Seam
open Finset Shade Trace
open scoped Classical
noncomputable section
abbrev K := ZMod 2
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {I : V → Finset E} {A : E → Bool} {x y : E}

def Meets (I : V → Finset E) (A : E → Bool) (B : E → K) (v : V) :=
  ∀ e ∈ I v, ∀ f ∈ I v, A e = A f → B e = B f

structure Good (I : V → Finset E) (A : E → Bool) : Prop where
  deg : ∀ v d, (atColor I A v d).card = 2
  conn : ∀ B : E → K, (∀ v, Meets I A B v) → ∀ e f, A e = A f → B e = B f

structure Reg (I : V → Finset E) : Prop where
  four : ∀ v, (I v).card = 4
  tw : ∀ e, (univ.filter fun v => e ∈ I v).card = 2

lemma Good.away (h : Good I A) (tw : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (r : V) (B : E → K) (hr : ∀ v, v ≠ r → Meets I A B v) :
    ∀ e f, A e = A f → B e = B f := by
  apply h.conn
  intro v
  by_cases ne : v ≠ r
  · exact hr _ ne
  obtain rfl := not_ne_iff.mp ne
  intro e he f hf ef
  by_cases eq : e=f
  · rw [eq]
  have z := Flag.total_zero tw A (A f) B
  have van (u) (hu : u ∈ univ.erase v) : ∑ i ∈ atColor I A u (A f), B i = 0 := by
    obtain ⟨i,j,ij,r⟩ := card_eq_two.mp (h.deg u (A f))
    have hi := mem_filter.mp (show i ∈ atColor I A u (A f) by rw [r]; simp)
    have hj := mem_filter.mp (show j ∈ atColor I A u (A f) by rw [r]; simp)
    rw [r,sum_pair ij,hr u (mem_erase.mp hu).1 _ hi.1 _ hj.1 (hi.2.trans hj.2.symm),two_add]
  have rs : atColor I A v (A f) = {e,f} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨he,ef⟩,mem_filter.mpr ⟨hf,rfl⟩⟩
    rw [h.deg,card_pair eq]
  rw [←add_sum_erase _ _ (mem_univ v),sum_eq_zero van,add_zero,rs,sum_pair eq] at z
  exact add_right_cancel (z.trans (two_add _).symm)

lemma Good.neg (h : Good I A) : Good I (fun e => !(A e)) := by
  refine ⟨?_,fun B hb e f ef => h.conn B ?_ e f (by simpa using ef)⟩
  · intro v d
    convert h.deg v (!d) using 2
    ext e
    simp only [atColor,mem_filter]; cases A e <;> cases d <;> simp
  intro v e he f hf eq
  exact hb v _ he _ hf (congrArg Bool.not eq)

lemma pair_iff (tw : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (r : V) (q : Bool → E) : Shade.pair I r q A ↔ Good I A ∧ ∀ d, A (q d) = d := by
  constructor
  · intro h
    refine ⟨⟨h.1.2,?_⟩,h.1.1⟩
    intro B hb e f ef
    have t := (tied_iff h.1).mp h.2 B (fun v _ => hb v)
    exact (t e).trans (by rw [ef];exact (t f).symm)
  · rintro ⟨h,p⟩
    have a : balanced I q A := ⟨p,h.deg⟩
    exact ⟨a,(tied_iff a).mpr fun B hb e => h.away tw r B hb _ _ (p _).symm⟩

def family (I : V → Finset E) (x : E) := univ.filter fun A => Good I A ∧ A x = false
lemma fam : A ∈ family I x ↔ Good I A ∧ A x = false := by simp [family]

def bit (d : Bool) : K := if d then 1 else 0
def delta (i j : E) (A : E → Bool) := bit (A i) + bit (A j)
def norm (x : E) (A : E → Bool) := if A x then fun e => !(A e) else A

lemma normal (x : E) (h : Good I A) : norm x A ∈ family I x := by
  rw [fam]
  cases hx : A x <;> simp [norm,hx,h,h.neg]

lemma delta_norm (x e f : E) : delta e f (norm x A) = delta e f A := by
  unfold delta norm
  cases A x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases A e <;> cases A f <;> decide

lemma normalized (tw : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (r : V) (q : Bool → E) (x : E) (F : (E → Bool) → K)
    (hf : ∀ A u, F (norm u A) = F A) :
    (∑ A, if Shade.pair I r q A then F A else 0) =
      ∑ A ∈ family I x, delta (q false) (q true) A * F A := by
  let S := univ.filter fun A => Shade.pair I r q A
  let T := (family I x).filter fun A => A (q false) ≠ A (q true)
  have rr : ∑ A ∈ family I x, delta (q false) (q true) A * F A = ∑ A ∈ T, F A := by
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    unfold delta
    cases A (q false) <;> cases A (q true) <;> simp [bit,two_add]
  rw [rr,←sum_filter]
  apply sum_bij' (fun A _ => norm x A) (fun A _ => norm (q false) A)
  · intro A ha
    obtain ⟨h,p⟩ := (pair_iff tw r q).mp (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨normal x h,by unfold norm; split <;> simp [p]⟩
  · intro A ha
    obtain ⟨h,n⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_univ _,(pair_iff tw r q).mpr ⟨(fam.mp (normal (q false) (fam.mp h).1)).1,?_⟩⟩
    intro d
    cases d <;> unfold norm <;> cases h0 : A (q false) <;> cases h1 : A (q true) <;> simp_all
  · intro A ha
    have p := ((pair_iff tw r q).mp (mem_filter.mp ha).2).2
    cases h : A x <;> simp [norm,h,p]
  · intro A ha
    have p := (fam.mp (mem_filter.mp ha).1).2
    cases h : A (q false) <;> simp [norm,h,p]
  · exact fun A _ => (hf A x).symm

lemma mean (t : Reg I) (hn : 3 ≤ Fintype.card V) (x e : E) :
    ∑ A ∈ family I x, bit (A e) = 0 := by
  let B (e : E) := ∑ A ∈ family I x, bit (A e)
  have m (v) : Meets I (fun _ => false) B v := by
    intro i hi j hj _
    let q : Bool → E := fun d => if d then j else i
    have s := op3440_pinned_tour_parity (by omega) (PortParity.countE I t.four t.tw)
      I t.tw v q (by intro d;cases d;exact hi;exact hj)
    rw [normalized t.tw v q x (fun _ => 1) (by simp)] at s
    simp only [mul_one,delta,q,↓reduceIte,Bool.false_eq_true,sum_add_distrib] at s
    exact add_right_cancel (s.trans (two_add (B j)).symm)
  by_cases h : (family I x).Nonempty
  · obtain ⟨A,hA⟩ := h
    have hA' := (fam.mp hA).1
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ.filter fun v => e ∈ I v).card by rw [t.tw];decide)
    have all (f : E) : ∃ i ∈ I v, B f = B i := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (atColor I A v (A f)).card by rw [hA'.deg];decide)
      exact ⟨i,(mem_filter.mp hi).1,hA'.conn B (fun u i hi j hj _ => m u i hi j hj rfl)
        f i (mem_filter.mp hi).2.symm⟩
    obtain ⟨i,hi,ei⟩ := all x
    exact ((m v e (mem_filter.mp hv).2 i hi rfl).trans ei.symm).trans
      (sum_eq_zero fun D hD => by simp [(fam.mp hD).2,bit])
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]

lemma moment (t : Reg I) (r : V) (q : Bool → E) (x z e : E) :
    probe I r q z e = ∑ A ∈ family I x, delta (q false) (q true) A * delta e z A := by
  rw [←normalized t.tw r q x _ (fun _ _ => delta_norm ..)]
  unfold probe
  refine sum_congr rfl fun A _ => ?_
  by_cases h : Shade.pair I r q A
  · simp only [h,true_and,↓reduceIte,delta]
    cases A e <;> cases A z <;> decide
  simp [h]

structure Frame (S : Finset E) where
  root : E
  arm : Fin 3 → E
  inj : Function.Injective arm
  sep : ∀ i, arm i ≠ root
  mem : ∀ e, e ∈ S ↔ e = root ∨ ∃ i, e = arm i

variable {S : Finset E}
lemma frame (hx : x ∈ S) (hy : y ∈ S) (n : x ≠ y) (four : S.card=4) :
    ∃ F : Frame S, F.root=x ∧ F.arm 0=y := by
  have ym : y ∈ S.erase x := mem_erase.mpr ⟨n.symm,hy⟩
  have c : ((S.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem ym,card_erase_of_mem hx,four]
  obtain ⟨u,v,uv,h⟩ := card_eq_two.mp c
  have aux (e) : (e ≠ y ∧ e ≠ x ∧ e ∈ S) ↔ e=u ∨ e=v := by
    simpa using Finset.ext_iff.mp h e
  obtain ⟨uy,ux,_⟩ := (aux u).mpr (.inl rfl)
  obtain ⟨vy,vx,_⟩ := (aux v).mpr (.inr rfl)
  let a : Fin 3 → E := ![y,u,v]
  refine ⟨⟨x,a,?_,?_,?_⟩,rfl,rfl⟩
  · intro i j ij
    fin_cases i <;> fin_cases j <;> simp_all [a,Ne.symm uy,Ne.symm vy,Ne.symm uv]
  · intro i
    fin_cases i
    exact n.symm
    exact ux
    exact vx
  · intro e
    simp only [Fin.exists_fin_succ,Fin.exists_fin_zero,a,Matrix.cons_val_zero,
      Matrix.cons_val_succ,or_false]
    specialize aux e
    grind

lemma Frame.base (F : Frame S) : F.root ∈ S := (F.mem _).mpr (.inl rfl)
lemma Frame.atArm (F : Frame S) (i) : F.arm i ∈ S := (F.mem _).mpr (.inr ⟨i,rfl⟩)

def kind (F : Frame S) (A : E → Bool) : Fin 3 :=
  if h : ∃ i, A (F.arm i)=false then h.choose else 0

lemma kind_iff {r : V} (F : Frame (I r)) (h : A ∈ family I F.root) (i) :
    kind F A = i ↔ A (F.arm i) = false := by
  have c := (fam.mp h).1.deg r false
  have root : F.root ∈ atColor I A r false := mem_filter.mpr ⟨F.base,(fam.mp h).2⟩
  have one : ((atColor I A r false).erase F.root).card=1 := by rw [card_erase_of_mem root,c]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < ((atColor I A r false).erase F.root).card by omega)
  obtain ⟨ne,hf⟩ := mem_erase.mp he
  obtain ⟨j,rfl⟩ := ((F.mem e).mp (mem_filter.mp hf).1).resolve_left ne
  have p : ∃ i, A (F.arm i)=false := ⟨j,(mem_filter.mp hf).2⟩
  unfold kind
  rw [dif_pos p]
  constructor
  · rintro rfl; exact p.choose_spec
  intro hi
  exact F.inj ((card_le_one.mp one.le) _ (mem_erase.mpr ⟨F.sep _,mem_filter.mpr
    ⟨F.atArm _,p.choose_spec⟩⟩) _ (mem_erase.mpr ⟨F.sep _,mem_filter.mpr ⟨F.atArm _,hi⟩⟩))

lemma even_kind (t : Reg I) (hn : 3 ≤ Fintype.card V) (r : V) (F : Frame (I r)) (i : Fin 3) :
    (∑ A ∈ family I F.root, if kind F A = i then (1 : K) else 0) = 0 := by
  obtain ⟨j,k,h⟩ := (by decide : ∀ i : Fin 3, ∃ j k : Fin 3,
    ∀ a : Fin 3, a=i ↔ a ≠ j ∧ a ≠ k) i
  let q : Bool → E := fun d => if d then F.arm j else F.root
  have p := op3440_same_site_probe_zero hn I t.four t.tw r q
    (by intro d;cases d;exact F.base;exact F.atArm j) (F.arm k) (F.atArm k)
  rw [moment t r q F.root] at p
  refine Eq.trans (sum_congr rfl ?_) p
  intro A ha
  simp only [h (kind F A), ne_eq, kind_iff F ha]
  simp only [delta,q,Bool.false_eq_true,↓reduceIte,(fam.mp ha).2]
  cases A (F.arm j) <;> cases A (F.arm k) <;> decide

variable {b : V → Bool} {d : Bool}
def side (I : V → Finset E) (b : V → Bool) (d : Bool) : Finset E :=
  univ.filter fun e => ∃ v, b v = d ∧ e ∈ I v
def ports (I : V → Finset E) (b : V → Bool) := side I b false ∩ side I b true
abbrev Half (b : V → Bool) (d : Bool) := Option {v // b v = d}

lemma touch {e : E} : e ∈ side I b d ↔ ∃ v, b v = d ∧ e ∈ I v := by simp [side]
lemma crosses {e : E} : e ∈ ports I b ↔ ∀ d, e ∈ side I b d := by
  simp [ports,Bool.forall_bool]

def cap (I : V → Finset E) (b : V → Bool) (d : Bool) : Half b d → Finset ↥(side I b d)
  | none => (ports I b).subtype (· ∈ side I b d)
  | some v => (I v.val).subtype (· ∈ side I b d)

lemma top {e : ↥(side I b d)} : e ∈ cap I b d none ↔ e.val ∈ ports I b := by
  simp [cap]
lemma old {e : ↥(side I b d)} {v : {v // b v = d}} :
    e ∈ cap I b d (some v) ↔ e.val ∈ I v.val := by simp [cap]

lemma exists_inc (t : Reg I) (e) : ∃ v, e ∈ I v := by
  obtain ⟨v,h⟩ := card_pos.mp (show 0 < (univ.filter fun v => e ∈ I v).card by rw [t.tw];decide)
  exact ⟨v,(mem_filter.mp h).2⟩

lemma cap_twice (t : Reg I) (e : ↥(side I b d)) :
    (univ.filter fun v => e ∈ cap I b d v).card = 2 := by
  obtain ⟨u,v,uv,h⟩ := card_eq_two.mp (t.tw e.val)
  have eq (w) : e.val ∈ I w ↔ w=u ∨ w=v := by simpa using Finset.ext_iff.mp h w
  have p : e.val ∈ ports I b ↔ b u ≠ b v := by
    simp only [crosses,touch,eq,Bool.forall_bool,and_or_left,exists_or,exists_eq_right]
    cases b u <;> cases b v <;> decide
  have m : b u = d ∨ b v = d := by
    simpa only [touch,eq,and_or_left,exists_or,exists_eq_right] using e.property
  rw [card_eq_two]
  by_cases a : b u = d
  · by_cases c : b v = d
    · refine ⟨some ⟨u,a⟩,some ⟨v,c⟩,by simp [uv],?_⟩
      ext w
      cases w <;> simp [top,old,p,a,c,eq,Subtype.ext_iff]
    · refine ⟨some ⟨u,a⟩,none,by simp,?_⟩
      ext w
      cases w with
      | none => simp [top,p,a,Ne.symm c]
      | some w =>
        have n : w.val ≠ v := fun h => c (h ▸ w.property)
        simp [old,eq,Subtype.ext_iff,n]
  · have c := m.resolve_left a
    refine ⟨none,some ⟨v,c⟩,by simp,?_⟩
    ext w
    cases w with
    | none => simp [top,p,c,a]
    | some w =>
      have n : w.val ≠ u := fun h => a (h ▸ w.property)
      simp [old,eq,Subtype.ext_iff,n]

lemma cap_reg (t : Reg I) (four : (ports I b).card=4) (d) : Reg (cap I b d) := by
  refine ⟨?_,cap_twice t⟩
  rintro (_|v)
  · rw [cap,card_subtype,filter_true_of_mem (fun _ he => crosses.mp he d),four]
  rw [cap,card_subtype,filter_true_of_mem (fun _ he => touch.mpr ⟨_,v.property,he⟩),t.four]

def part (I : V → Finset E) (b : V → Bool) (d) (A : E → Bool) (e : ↥(side I b d)) := A e.val

lemma card_old {D : ↥(side I b d) → Bool} (v : V) (hv : b v=d) (c : Bool)
    (eq : ∀ e (he : e ∈ side I b d), e ∈ I v → D ⟨e,he⟩ = A e) :
    (atColor (cap I b d) D (some ⟨v,hv⟩) c).card = (atColor I A v c).card := by
  apply card_bij fun e _ => e.val
  · intro e he
    obtain ⟨m,q⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨old.mp m,(eq e.val e.property (old.mp m)).symm.trans q⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro e he
  obtain ⟨m,q⟩ := mem_filter.mp he
  have p := touch.mpr (show ∃ w, b w=d ∧ e ∈ I w from ⟨v,hv,m⟩)
  exact ⟨⟨e,p⟩,mem_filter.mpr ⟨old.mpr m,(eq e p m).trans q⟩,rfl⟩

lemma same_side {e : E} (he : e ∉ ports I b) (hd : e ∈ side I b d)
    {u : V} (hu : e ∈ I u) : b u=d := by
  by_contra n
  apply he
  rw [crosses]
  intro a
  by_cases ha : a=d
  · rwa [ha]
  exact touch.mpr ⟨u,by cases a <;> cases d <;> grind,hu⟩

lemma Good.bridge (g : Good I A) (t : Reg I)
    (inh : ∀ d, ∃ v, b v=d) (c : Bool) : ∃ e ∈ ports I b, A e=c := by
  by_contra! n
  choose v hv using inh
  have on (d) : ∃ e ∈ I (v d), A e=c := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (atColor I A (v d) c).card by rw [g.deg];decide)
    exact ⟨e,mem_filter.mp he⟩
  choose e he hc using on
  choose u hu using exists_inc t
  let B (i : E) := if A i=c then bit (b (u i)) else 0
  have loc (w i) (m : i ∈ I w) (hi : A i=c) : B i=bit (b w) := by
    have eq := same_side (fun p => n i p hi) (touch.mpr ⟨_,rfl,m⟩) (hu i) (b := b)
    simp [B,hi,eq]
  have M (w) : Meets I A B w := by
    intro i h j k p
    by_cases t : A i=c
    · rw [loc w i h t,loc w j k (p.symm.trans t)]
    simp [B,←p,t]
  have zz := g.conn B M _ _ ((hc false).trans (hc true).symm)
  rw [loc _ _ (he _) (hc _),loc _ _ (he true) (hc _),hv,hv] at zz
  exact (by decide : bit false ≠ bit true) zz

lemma card_both {s : Finset E} (a : E → Bool) (c : Bool) :
    (s.filter fun e => a e=c).card + (s.filter fun e => a e=(!c)).card = s.card := by
  convert card_filter_add_card_filter_not (s:=s) (fun e => a e=c) using 3
  ext e
  cases c <;> cases h : a e <;> simp [h]

lemma Good.capped (g : Good I A) (t : Reg I) (four : (ports I b).card=4)
    (inh : ∀ d, ∃ v, b v=d) (d) : Good (cap I b d) (part I b d A) := by
  let J := cap I b d
  let D := part I b d A
  have regs := cap_reg t four d
  have other (v : Half b d) (ne : v ≠ none) (c) : (atColor J D v c).card=2 := by
    obtain (_|v) := v
    · contradiction
    exact (card_old (A:=A) v.val v.property c (fun _ _ _ => rfl)).trans (g.deg _ _)
  have port (c) : ∃ e ∈ J none, D e=c := by
    obtain ⟨e,he,hc⟩ := g.bridge t inh c
    exact ⟨⟨e,crosses.mp he d⟩,top.mpr he,hc⟩
  have low (c) : 2 ≤ (atColor J D none c).card := by
    obtain ⟨e,he,hc⟩ := port c
    have pos := card_pos.mpr (show (atColor J D none c).Nonempty from ⟨e,mem_filter.mpr ⟨he,hc⟩⟩)
    have z := Flag.total_zero regs.tw D c (fun _ => 1)
    have away (v) (hv : v ∈ univ.erase (none : Half b d)) :
        ∑ _i ∈ atColor J D v c, (1 : K) = 0 := by
      rw [sum_const,other _ (mem_erase.mp hv).1,two_nsmul,two_add]
    rw [←add_sum_erase _ _ (mem_univ none),sum_eq_zero away,add_zero,sum_const] at z
    by_contra! q
    rw [show (atColor J D none c).card = 1 by omega,one_nsmul] at z
    contradiction
  refine ⟨?_,?_⟩
  · intro v c
    by_cases hv : v=none
    · subst v
      have k : (atColor J D none c).card+(atColor J D none (!c)).card=4 :=
        (card_both D c).trans (regs.four _)
      have hp := low c
      have hq := low (!c)
      change (atColor J D none c).card=2
      omega
    exact other _ hv _
  intro B hB
  choose p hp pc using port
  let F (e : E) := if h : e ∈ side I b d then B ⟨e,h⟩ else B (p (A e))
  have out (v) (hv : b v ≠ d) (i) (hi : i ∈ I v) : F i=B (p (A i)) := by
    unfold F
    split
    next h =>
      have pp : i ∈ ports I b := by_contra fun hn => hv (same_side hn h hi)
      exact hB none _ (top.mpr pp) _ (hp _) (pc _).symm
    rfl
  have all (v) : Meets I A F v := by
    intro i hi j hj h
    by_cases hv : b v=d
    · have a : i ∈ side I b d := touch.mpr ⟨_,hv,hi⟩
      have u : j ∈ side I b d := touch.mpr ⟨_,hv,hj⟩
      rw [show F i=B ⟨i,a⟩ by simp [F,a],show F j=B ⟨j,u⟩ by simp [F,u]]
      exact hB (some ⟨v,hv⟩) _ (old.mpr hi) _ (old.mpr hj) h
    rw [out _ hv _ hi,out _ hv _ hj,h]
  intro i j h
  simpa [F,i.property,j.property] using g.conn F all i.val j.val h

def liftF (F : Frame (ports I b)) (d) : Frame (cap I b d none) where
  root := ⟨F.root,crosses.mp F.base d⟩
  arm i := ⟨F.arm i,crosses.mp (F.atArm i) d⟩
  inj _ _ h := F.inj (congrArg Subtype.val h)
  sep i h := F.sep i (congrArg Subtype.val h)
  mem e := by simp only [top,F.mem,Subtype.ext_iff]

def readSide {I : V → Finset E} {b : V → Bool} {d}
    (D : ↥(side I b d) → Bool) (e : E) :=
  if h : e ∈ side I b d then D ⟨e,h⟩ else false

lemma read_mem (D : ↥(side I b d) → Bool) {e} (he : e ∈ side I b d) :
    readSide D e = D ⟨e,he⟩ := dif_pos he
lemma read_at (D : ↥(side I b d) → Bool) (e : ↥(side I b d)) :
    readSide D e.val = D e := read_mem _ e.property

def block (F : Frame (ports I b)) (d) := family (cap I b d) (liftF F d).root

variable {F : Frame (ports I b)} {D : ↥(side I b d) → Bool}
lemma block_root (h : D ∈ block F d) : readSide D F.root=false :=
  (read_mem D (crosses.mp F.base d)).trans (fam.mp h).2
lemma block_arm (h : D ∈ block F d) (i) :
    kind (liftF F d) D=i ↔ readSide D (F.arm i)=false := by
  rw [read_mem D (crosses.mp (F.atArm i) d)]
  exact kind_iff _ h i

variable {L : ↥(side I b false) → Bool} {R : ↥(side I b true) → Bool}
def stitch (L : ↥(side I b false) → Bool) (R : ↥(side I b true) → Bool) (e : E) :=
  if e ∈ side I b false then readSide L e else readSide R e

lemma parts_eq (t : Reg I) {B : E → Bool}
    (l : part I b false A = part I b false B)
    (r : part I b true A = part I b true B) : A=B := by
  funext e
  obtain ⟨v,hv⟩ := exists_inc t e
  cases h : b v
  · exact congrFun l ⟨e,touch.mpr ⟨v,h,hv⟩⟩
  exact congrFun r ⟨e,touch.mpr ⟨v,h,hv⟩⟩

lemma part_stitch (l : L ∈ block F false) (r : R ∈ block F true)
    (eq : kind (liftF F false) L = kind (liftF F true) R) :
    part I b false (stitch L R) = L ∧ part I b true (stitch L R) = R := by
  constructor
  · funext e
    simp [part,stitch,e.property,read_at]
  funext e
  change stitch L R e.val = R e
  rw [←read_at R e]
  unfold stitch
  split
  next he =>
    have p := (F.mem e.val).mp (mem_inter.mpr ⟨he,e.property⟩)
    rcases p with h|⟨i,h⟩
    · rw [h,block_root l,block_root r]
    rw [h]
    have z : readSide L (F.arm i)=false ↔ readSide R (F.arm i)=false := by
      rw [←block_arm l,←block_arm r,eq]
    exact Bool.eq_iff_iff.mpr (by grind)
  rfl

lemma good_of_parts (t : Reg I)
    (g : ∀ d, Good (cap I b d) (part I b d A)) : Good I A := by
  refine ⟨?_,?_⟩
  · intro v c
    rw [←card_old (D:=part I b (b v) A) v rfl c (fun _ _ _ => rfl)]
    exact (g _).deg _ _
  intro B hm e f ef
  have same (d) (i j : E) (hi : i ∈ side I b d) (hj : j ∈ side I b d) (eq : A i=A j) :
      B i=B j := by
    refine (g d).away (cap_twice t) none (fun a => B a.val) ?_ ⟨i,hi⟩ ⟨j,hj⟩ eq
    rintro (_|v) h
    · contradiction
    intro x hx y hy xy
    exact hm v.val _ (old.mp hx) _ (old.mp hy) xy
  obtain ⟨u,hu⟩ := exists_inc t e
  obtain ⟨v,hv⟩ := exists_inc t f
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (atColor (cap I b false)
    (part I b false A) none (A f)).card by rw [(g _).deg];decide)
  have ep := crosses.mp (top.mp (mem_filter.mp hp).1)
  have pc : A p.val=A f := (mem_filter.mp hp).2
  exact (same (b u) _ _ (touch.mpr ⟨u,rfl,hu⟩) (ep _) (ef.trans pc.symm)).trans
    (same (b v) _ _ (ep _) (touch.mpr ⟨v,rfl,hv⟩) pc)

lemma factor (t : Reg I) (four : (ports I b).card=4) (inh : ∀ d, ∃ v, b v=d)
    (F : Frame (ports I b)) (f : (E → Bool) → K) :
    (∑ A ∈ family I F.root, f A) =
    ∑ L ∈ block F false, ∑ R ∈ block F true,
      if kind (liftF F false) L=kind (liftF F true) R then f (stitch L R) else 0 := by
  let T := block F false ×ˢ block F true
  let P (u : (↥(side I b false) → Bool) × (↥(side I b true) → Bool)) :=
    kind (liftF F false) u.1=kind (liftF F true) u.2
  have eq : (∑ u ∈ T.filter P, f (stitch u.1 u.2)) =
      ∑ L ∈ block F false, ∑ R ∈ block F true,
        if kind (liftF F false) L=kind (liftF F true) R then f (stitch L R) else 0 := by
    rw [sum_filter,sum_product]
  rw [←eq]
  apply sum_bij (fun A _ => (part I b false A,part I b true A))
  · intro A hA
    have p (d) : part I b d A ∈ block F d := fam.mpr
      ⟨(fam.mp hA).1.capped t four inh d,(fam.mp hA).2⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨p _,p _⟩,?_⟩
    unfold P
    dsimp only
    rw [kind_iff _ (p _)]
    exact (kind_iff _ (p true) _).mp rfl
  · intro A _ B _ eq
    exact parts_eq t (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · rintro ⟨L,R⟩ hu
    obtain ⟨h,eq⟩ := mem_filter.mp hu
    obtain ⟨l,r⟩ := mem_product.mp h
    obtain ⟨u,v⟩ := part_stitch l r eq
    refine ⟨stitch L R,fam.mpr ⟨good_of_parts (b:=b) t ?_,?_⟩,Prod.ext u v⟩
    · rintro (_|_)
      · rw [u];exact (fam.mp l).1
      rw [v];exact (fam.mp r).1
    exact (congrFun u (liftF F false).root).trans (fam.mp l).2
  intro A _
  congr 1
  funext e
  obtain ⟨v,hv⟩ := exists_inc t e
  unfold stitch
  split
  next h => rw [read_mem _ h];rfl
  next h =>
    have m : e ∈ side I b true :=
      touch.mpr ⟨v,by cases hn : b v;exact False.elim (h (touch.mpr ⟨v,hn,hv⟩));rfl,hv⟩
    rw [read_mem _ m];rfl

def term {I : V → Finset E} {b : V → Bool} (d) (e : E) (D : ↥(side I b d) → Bool) : K :=
  if e ∈ side I b false ↔ d=false then bit (readSide D e) else 0
def diffAt {I : V → Finset E} {b : V → Bool} (d) (e f : E) (D : ↥(side I b d) → Bool) :=
  term d e D + term d f D
lemma delta_split (e f : E) :
    delta e f (stitch L R) = diffAt false e f L + diffAt true e f R := by
  have a (i : E) : bit (stitch L R i) = term false i L + term true i R := by
    by_cases h : i ∈ side I b false <;> simp [term,h,stitch]
  rw [delta,a,a,diffAt,diffAt]
  ac_rfl
lemma zero_term (t : Reg I) (four : (ports I b).card=4) (hn : 3 ≤ Fintype.card (Half b d))
    (F : Frame (ports I b)) (e : E) : ∑ D ∈ block F d, term d e D = 0 := by
  by_cases h : e ∈ side I b false ↔ d=false
  · by_cases m : e ∈ side I b d
    · simp only [term,if_pos h,read_mem _ m]
      exact mean (cap_reg t four d) hn _ ⟨e,m⟩
    simp [term,readSide,m,bit]
  simp [term,h]
lemma zero_diff (t : Reg I) (four : (ports I b).card=4) (hn : 3 ≤ Fintype.card (Half b d))
    (F : Frame (ports I b)) (e f : E) : ∑ D ∈ block F d, diffAt d e f D = 0 := by
  unfold diffAt
  rw [sum_add_distrib,zero_term t four hn,zero_term t four hn,add_zero]

lemma distinct (t : Reg I) (four : (ports I b).card=4)
    (size : ∀ d, 2 ≤ (univ.filter fun v => b v = d).card)
    (F : Frame (ports I b)) {r : V} {q : Bool → E} {z e : E} (nz : probe I r q z e ≠ 0) :
    ∃ L ∈ block F false, ∃ R ∈ block F true, kind (liftF F false) L ≠ 0 ∧
      kind (liftF F true) R ≠ 0 ∧ kind (liftF F false) L ≠ kind (liftF F true) R := by
  have hn (d) : 3 ≤ Fintype.card (Half b d) := by
    unfold Half; rw [Fintype.card_option,Fintype.card_subtype];exact Nat.succ_le_succ (size d)
  have inh (d) : ∃ v, b v=d := by
    obtain ⟨v,h⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (size d))
    exact ⟨v,(mem_filter.mp h).2⟩
  rw [moment t r q F.root,factor t four inh] at nz
  simp only [delta_split] at nz
  exact op3440_cut_moment _ _ _ _ _ _ _ _
    (even_kind (cap_reg t four false) (hn _) none (liftF F false))
    (even_kind (cap_reg t four true) (hn _) none (liftF F true))
    (zero_diff t four (hn false) F (q false) (q true)) (zero_diff t four (hn false) F e z)
    (zero_diff t four (hn true) F (q false) (q true)) (zero_diff t four (hn true) F e z) nz

lemma lone (t : Reg I) {e} (hp : e ∈ ports I b) {u v}
    (hu : e ∈ I u) (hv : e ∈ I v) (eq : b u=b v) : u=v := by
  obtain ⟨w,hw,h⟩ := touch.mp (crosses.mp hp (!(b v)))
  obtain ⟨i,j,_,ij⟩ := card_eq_two.mp (t.tw e)
  have p (a) : e ∈ I a ↔ a=i ∨ a=j := by simpa using Finset.ext_iff.mp ij a
  have n : b w ≠ b v := by rw [hw]; simp
  grind

lemma within (t : Reg I) (g : Good (cap I b d) D) (c : Bool) (Z : V → K)
    (hz : ∀ e, e ∉ ports I b → ∀ u v, b u=d → b v=d → e ∈ I u → e ∈ I v →
      readSide D e = c → Z u=Z v) :
    ∀ u v, b u=d → b v=d → Z u=Z v := by
  have touchD (e : ↥(side I b d)) : ∃ v, b v=d ∧ e.val ∈ I v := touch.mp e.property
  choose f hf inc using touchD
  let B (e : ↥(side I b d)) := if D e=c then Z (f e) else 0
  have same (e : ↥(side I b d)) (u) (bu : b u=d) (hu : e.val ∈ I u) (ec : D e=c) :
      B e = Z u := by
    rw [show B e = Z (f e) by simp [B,ec]]
    by_cases p : e.val ∈ ports I b
    · rw [lone t p (inc e) hu ((hf _).trans bu.symm)]
    exact hz _ p _ _ (hf _) bu (inc _) hu ((read_at _ _).trans ec)
  have m (v : Half b d) (hv : v ≠ none) : Meets (cap I b d) D B v := by
    obtain (_|v) := v
    · contradiction
    intro e he f hf ef
    by_cases ec : D e=c
    · rw [same _ _ v.property (old.mp he) ec,
        same _ _ v.property (old.mp hf) (ef.symm.trans ec)]
    simp [B,←ef,ec]
  have get (u) (hu : b u=d) : ∃ e, B e = Z u ∧ D e=c := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (atColor (cap I b d) D (some ⟨u,hu⟩) c).card
      by rw [g.deg];decide)
    obtain ⟨he,ec⟩ := mem_filter.mp he
    exact ⟨e,same e u hu (old.mp he) ec,ec⟩
  intro u v hu hv
  obtain ⟨e,eu,ec⟩ := get u hu
  obtain ⟨f,fv,fc⟩ := get v hv
  exact eu.symm.trans ((g.away (cap_twice t) none B m e f (ec.trans fc.symm)).trans fv)

lemma turn (t : Reg I) (l : Good (cap I b false) L) (r : Good (cap I b true) R)
    (hp : x ∈ ports I b) (hq : y ∈ ports I b)
    (dis : ∀ e ∈ ports I b, readSide L e ≠ readSide R e ↔ e=x ∨ e=y)
    (stay : ∀ c, ∃ e ∈ ports I b, readSide L e=c ∧ readSide R e=c) :
    ∃ H, Flag.Turn I {(x,y)} Prod.fst Prod.snd H := by
  let H (v : V) (e : E) := if b v then readSide R e else readSide L e
  have used (e : E) : Flag.used {(x,y)} Prod.fst Prod.snd e ↔ e=x ∨ e=y := by
    simp [Flag.used]
  have safe (e : E) (ne : e ∉ ports I b) : ¬Flag.used {(x,y)} Prod.fst Prod.snd e := by
    rw [used];rintro (rfl|rfl) <;> contradiction
  refine ⟨H,?_,?_,?_,?_⟩
  · intro v c
    cases hv : b v
    · rw [←card_old (D:=L) _ hv _ (by intro e he _;simp [H,hv,read_mem L he])]
      exact l.deg _ _
    rw [←card_old (D:=R) _ hv _ (by intro e he _;simp [H,hv,read_mem R he])]
    exact r.deg _ _
  · intro e h v w hv hw
    by_cases p : e ∈ ports I b
    · have eq := not_not.mp (mt (dis _ p).mp (mt (used _).mpr h))
      simp [H,eq]
    have eq := same_side (b:=b) p (touch.mpr ⟨_,rfl,hw⟩) hv
    rw [show H v e = H w e by simp [H,eq]]
  · intro e h c
    have p : e ∈ ports I b := by_contra fun hn => safe e hn h
    have ne := (dis _ p).mpr ((used _).mp h)
    by_cases ec : readSide L e=c
    · obtain ⟨v,hv,he⟩ := touch.mp (crosses.mp p false)
      exact ⟨v,he,by simp [H,hv,ec]⟩
    obtain ⟨v,hv,he⟩ := touch.mp (crosses.mp p true)
    have a : readSide R e=c := (by decide : ∀ x y z : Bool, x ≠ y → x ≠ z → y=z) _ _ _ ne ec
    exact ⟨v,he,by simp [H,hv,a]⟩
  intro c Z hz _
  have lc := within t l c Z (by
    intro e n u v hu hv a g q
    exact hz _ (safe _ n) _ _ a g (by simp [H,hu,q]))
  have rc := within t r c Z (by
    intro e n u v hu hv a g q
    exact hz _ (safe _ n) _ _ a g (by simp [H,hu,q]))
  obtain ⟨e,p,el,er⟩ := stay c
  obtain ⟨u,hu,eu⟩ := touch.mp (crosses.mp p false)
  obtain ⟨v,hv,ev⟩ := touch.mp (crosses.mp p true)
  have n := mt ((dis _ p).mpr) (not_not.mpr (el.trans er.symm))
  have eq := hz _ (mt (used _).mp n) _ _ eu ev (by simp [H,hu,el])
  have all (w) : Z w = Z u := by
    cases hw : b w
    · exact lc _ _ hw hu
    exact (rc _ _ hw hv).trans eq.symm
  exact fun i j => (all i).trans (all j).symm

lemma switch (t : Reg I) (l : L ∈ block F false) (r : R ∈ block F true)
    (ln : kind (liftF F false) L ≠ 0) (rn : kind (liftF F true) R ≠ 0)
    (ne : kind (liftF F false) L ≠ kind (liftF F true) R) :
    ∃ H, Flag.Turn I {(F.root,F.arm 0)} Prod.fst Prod.snd H := by
  let i := kind (liftF F false) L
  let j := kind (liftF F true) R
  let D (e : ↥(side I b true)) := !(R e)
  have neg (e) (he : e ∈ ports I b) : readSide D e = (!(readSide R e)) := by
    rw [read_mem D (crosses.mp he _),read_mem R (crosses.mp he _)]
  have left (k) : readSide L (F.arm k) = decide (i ≠ k) := by
    have p : i=k ↔ readSide L (F.arm k)=false := block_arm l _
    grind
  have right (k) : readSide D (F.arm k) = decide (j=k) := by
    have p : j=k ↔ readSide R (F.arm k)=false := block_arm r _
    rw [neg _ (F.atArm _)]
    grind
  change i ≠ 0 at ln
  change j ≠ 0 at rn
  change i ≠ j at ne
  apply turn (L:=L) (R:=D) t (fam.mp l).1 (fam.mp r).1.neg F.base (F.atArm _)
  · intro e he
    rcases (F.mem e).mp he with h|⟨k,h⟩
    · rw [h,neg _ F.base,block_root l,block_root r];simp
    rw [h,left,right]
    simp only [F.sep,F.inj.eq_iff,false_or]
    exact (by decide : ∀ i j k : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
      ((decide (i ≠ k)) ≠ (decide (j=k)) ↔ k=0)) i j k ln rn ne
  · rintro (_|_)
    · exact ⟨F.arm i,F.atArm _,by simp [left],by simp [right,ne.symm]⟩
    exact ⟨F.arm j,F.atArm _,by simp [left,ne],by simp [right]⟩

open Cord

lemma exists_probe {s : Bool → V → V} {z : Bool × V} (hr : 0 < dimension s z) :
    ∃ r q e, (∀ c, q c ∈ stars s r) ∧ probe (stars s) r q z e ≠ 0 := by
  by_contra! h
  have van : space (stars s) z = ⊥ := by
    apply bot_unique
    rw [space,Submodule.span_le]
    rintro _ ⟨r,q,hq,rfl⟩
    exact (Submodule.mem_bot _).mpr (funext fun e => h r q e hq)
  have nh : Nontrivial (space (stars s) z) := Module.finrank_pos_iff.mp hr
  rw [van] at nh
  exact not_nontrivial _ nh

lemma regular {s : Bool → V → V} (ho : Orders s) : Reg (stars s) := by
  refine ⟨?_,twice ho⟩
  intro v
  rw [←card_both (s:=stars s v) Prod.fst false]
  exact congrArg₂ (·+·) ((original ho v).1.2 v false) ((original ho v).1.2 v true)

lemma ports_iff {s : Bool → V → V} {e : Bool × V} :
    e ∈ ports (stars s) b ↔ b e.2 ≠ b (s e.1 e.2) := by
  have m (d) : e ∈ side (stars s) b d ↔ b e.2=d ∨ b (s e.1 e.2)=d := by
    rw [touch]; simp only [inc]; grind
  simp only [crosses,m,Bool.forall_bool]
  cases b e.2 <;> cases b (s e.1 e.2) <;> decide

end
end OP3440.Seam

open Finset OP3440.Cord OP3440.Trace in
theorem op3440_proper_cut_switch {V : Type*} [Fintype V] [DecidableEq V]
    (s : Bool → V → V) (ho : Orders s) (z : Bool × V) (hr : 0 < dimension s z)
    (b : V → Bool) (size : ∀ d, 2 ≤ (univ.filter fun v => b v = d).card)
    (four : (univ.filter fun e : Bool × V => b e.2 ≠ b (s e.1 e.2)).card = 4)
    (x y : Bool × V) (ne : x ≠ y)
    (hx : b x.2 ≠ b (s x.1 x.2)) (hy : b y.2 ≠ b (s y.1 y.2)) :
    ∃ H, OP3440.Flag.Turn (stars s) {(x,y)} Prod.fst Prod.snd H := by
  classical
  have eq : OP3440.Seam.ports (stars s) b =
      univ.filter fun e : Bool × V => b e.2 ≠ b (s e.1 e.2) := by
    ext; simp [OP3440.Seam.ports_iff]
  rw [←eq] at four
  obtain ⟨F,fx,fy⟩ := OP3440.Seam.frame (OP3440.Seam.ports_iff.mpr hx)
    (OP3440.Seam.ports_iff.mpr hy) ne four
  obtain ⟨r,q,e,_,nz⟩ := OP3440.Seam.exists_probe hr
  have t := OP3440.Seam.regular ho
  obtain ⟨L,l,R,r,ln,rn,h⟩ := OP3440.Seam.distinct t four size F nz
  rw [←fx,←fy]
  exact OP3440.Seam.switch t l r ln rn h
