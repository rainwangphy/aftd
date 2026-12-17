import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440SameSiteProbeZero
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Bit

/-!
# op3440_positive_rank_cut_chain

Topic: graphs   Node: 226db4cc33d4

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Campaign session 9. Structure of the proper cuts in the positive rank component approach. Use the factorization of op3440_proper_cut_switch at every cut. A nonzero probe can be taken between two incident differences. If these stars lie on the same side, type parity on the other side cancels it. Crossing cuts forbid a common type on both caps, incompatible with the distinct type lemma.

On a set of at least three sites take two cyclic orders and keep all their successor steps as distinct undirected tracks. Suppose the binary parity space of complementary Hamiltonian pairs has positive dimension. There are two different sites u and v separated by every four-track cut with at least two sites on each side, and the sides of these cuts containing u are linearly ordered by inclusion.
-/

namespace OP3440.Chain
open Finset Shade Trace Seam Cord
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {I : V → Finset E} {s : Bool → V → V} {z : Bool × V}
    {b c : V → Bool} {r v : V} {q : Bool → E} {e f : E}

structure Proper (I : V → Finset E) (b : V → Bool) : Prop where
  size : ∀ d, 2 ≤ (univ.filter fun v => b v=d).card
  four : (ports I b).card=4

lemma Proper.inh (h : Proper I b) (d) : ∃ v, b v=d := by
  obtain ⟨v,h⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (h.size d))
  exact ⟨v,(mem_filter.mp h).2⟩

lemma Proper.reverse (h : Proper I b) : Proper I (fun v => !(b v)) := by
  constructor
  · intro d
    convert h.size (!d) using 2
    ext v;cases d <;> cases he : b v <;> simp [he]
  convert h.four using 2
  ext i
  have neg (v) (d : Bool) : (!(b v))=d ↔ b v=(!d) := by cases d <;> cases b v <;> decide
  simp only [ports,mem_inter,touch,neg,Bool.not_true,Bool.not_false]
  exact and_comm

lemma Proper.of_order (size : ∀ d, 2 ≤ (univ.filter fun v => b v=d).card)
    (four : (univ.filter fun e : Bool × V => b e.2 ≠ b (s e.1 e.2)).card = 4) :
    Proper (stars s) b := by
  refine ⟨size,?_⟩
  convert four using 2
  ext; simp [ports_iff]

lemma incident (ho : Orders s) (hr : 0 < dimension s z) :
    ∃ r v q e f, (∀ d, q d ∈ stars s r) ∧ e ∈ stars s v ∧ f ∈ stars s v ∧
      probe (stars s) r q e f ≠ 0 := by
  obtain ⟨r,q,e,hq,nz⟩ := exists_probe hr
  by_contra! h
  let B := probe (stars s) r q z
  have atv (v i j) (hi : i ∈ stars s v) (hj : j ∈ stars s v) : B i=B j := by
    exact add_right_cancel (((Trace.diff _ r q z i j).trans (h r v q i j hq hi hj)).trans
      (two_add (B j)).symm)
  have g := ((pair_iff (twice ho) r _).mp (original ho r)).1
  have all (x : Bool × V) : B x = B (false,r) := by
    have a := g.conn B (fun v i hi j hj _ => atv v i j hi hj) x (x.1,r) rfl
    exact a.trans (atv r _ _ (first _ _ _) (first _ _ _))
  apply nz
  change B e = 0
  rw [all,←all z]
  simp [B,probe]

lemma one_side (t : Reg I) (h : Proper I b)
    (hq : ∀ d, q d ∈ I r) (he : e ∈ I v) (hf : f ∈ I v)
    (br : b r=false) (bv : b v=false) : probe I r q e f = 0 := by
  have four := h.four
  obtain ⟨x,y,_,_,ne,_,_,_,_,_,p⟩ := card_eq_four.mp four
  obtain ⟨F,_,_⟩ := frame (show x ∈ ports I b by rw [p];simp)
    (show y ∈ ports I b by rw [p];simp) ne four
  have hn : 3 ≤ Fintype.card (Half b true) := by
    unfold Half; rw [Fintype.card_option,Fintype.card_subtype]
    exact Nat.succ_le_succ (h.size _)
  rw [moment t r q F.root,factor t four h.inh]
  apply sum_eq_zero
  intro L hl
  have even := even_kind (cap_reg t four true) hn none (liftF F true) (kind (liftF F false) L)
  let m := Seam.delta (q false) (q true) (readSide L) * Seam.delta f e (readSide L)
  have z : (∑ R ∈ block F true,
      if kind (liftF F true) R=kind (liftF F false) L then (1:K) else 0) * m = 0 := by
    unfold block; rw [even,zero_mul]
  rw [sum_mul] at z
  refine Eq.trans (sum_congr rfl ?_) z
  intro R _
  have eq (i w) (hw : b w=false) (hi : i ∈ I w) : stitch L R i = readSide L i :=
    if_pos (touch.mpr ⟨w,hw,hi⟩)
  simp only [ite_mul,one_mul,zero_mul,m,Seam.delta,eq _ _ br (hq false),eq _ _ br (hq true),
    eq _ _ bv he,eq _ _ bv hf,eq_comm]

lemma separates (t : Reg I) (h : Proper I b)
    (hq : ∀ d, q d ∈ I r) (he : e ∈ I v) (hf : f ∈ I v)
    (nz : probe I r q e f ≠ 0) : b r ≠ b v := by
  intro eq
  cases a : b v
  · exact nz (one_side t h hq he hf (eq.trans a) a)
  exact nz (one_side t h.reverse hq he hf (by simp [eq,a]) (by simp [a]))

def overlap (b c : V → Bool) := ∀ d a, ∃ u, b u=d ∧ c u=a

lemma crossing (t : Reg I) (o : overlap b c) (d a : Bool)
    {D : ↥(side I b d) → Bool} (g : Good (cap I b d) D) :
    ∃ i ∈ ports I c, i ∉ ports I b ∧ i ∈ side I b d ∧ readSide D i=a := by
  by_contra! h
  obtain ⟨u,bu,cu⟩ := o d false
  obtain ⟨v,bv,cv⟩ := o d true
  have zz := within t g a (fun w => Seam.bit (c w)) (by
    intro i n j k bj bk ij ik ia
    by_cases p : i ∈ ports I c
    · exact False.elim (h i p n (touch.mpr ⟨_,bj,ij⟩) ia)
    exact congrArg Seam.bit (same_side (b:=c) p (touch.mpr ⟨_,rfl,ik⟩) ij)) u v bu bv
  rw [cu,cv] at zz
  exact (by decide : Seam.bit false ≠ Seam.bit true) zz

lemma crossing_all (t : Reg I) (hc : Proper I c) (o : overlap b c)
    (D : ∀ d, ↥(side I b d) → Bool) (g : ∀ d, Good (cap I b d) (D d)) :
    (∀ i ∈ ports I c, i ∉ ports I b) ∧
    ∀ d i j, i ∈ ports I c → j ∈ ports I c → i ∈ side I b d → j ∈ side I b d →
      readSide (D d) i = readSide (D d) j → i=j := by
  choose k m n p a using fun d r => crossing t o d r (g d)
  let f (y : Bool × Bool) := k y.1 y.2
  have unique (i : E) (d) (h : i ∈ side I b d) (y : Bool × Bool)
      (eq : k y.1 y.2 = i) : d=y.1 := by
    obtain ⟨v,bv,hv⟩ := touch.mp h
    exact bv.symm.trans (same_side (n _ _) (p _ _) (by rwa [eq]))
  have inj : Function.Injective f := by
    rintro ⟨d,u⟩ ⟨e,v⟩ eq
    have de : d=e := unique _ d (p d u) (e,v) eq.symm
    subst e
    have h : k d u=k d v := eq
    exact Prod.ext rfl ((a d u).symm.trans ((congrArg (readSide (D d)) h).trans (a d v)))
  have eq : univ.image f = ports I c := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨y,_,rfl⟩ := mem_image.mp hi
      exact m _ _
    rw [card_image_of_injective _ inj,hc.four,card_univ]
    decide
  have get (i) (hi : i ∈ ports I c) : ∃ y : Bool × Bool, k y.1 y.2=i := by
    rw [←eq] at hi
    obtain ⟨y,_,h⟩ := mem_image.mp hi
    exact ⟨y,h⟩
  have locate (d i) (hi : i ∈ ports I c) (hd : i ∈ side I b d) :
      k d (readSide (D d) i) = i := by
    obtain ⟨⟨u,v⟩,h⟩ := get i hi
    have du : d=u := unique i d hd (u,v) h
    change k u v=i at h
    subst u;subst i
    rw [a]
  constructor
  · intro i hi
    obtain ⟨y,rfl⟩ := get i hi
    exact n _ _
  intro d i j hi hj di dj eq
  exact (locate d i hi di).symm.trans (by rw [eq,locate d j hj dj])

lemma external (t : Reg I) (hc : Proper I c) (o : overlap b c)
    (D : ∀ d, ↥(side I b d) → Bool) (g : ∀ d, Good (cap I b d) (D d))
    (d a w : Bool) : ∃ i ∈ ports I b, i ∈ side I c a ∧ readSide (D d) i=w := by
  by_contra! h
  obtain ⟨p,mp,np,dp,wp⟩ := crossing t o d w (g d)
  obtain ⟨v,cv,pv⟩ := touch.mp (crosses.mp mp (!a))
  have bv := same_side np dp pv
  have uniq := (crossing_all t hc o D g).2 d
  let B (i : ↥(side I b d)) : K :=
    if D d i = w ∧ i.val ∈ side I c a then 1 else 0
  have outside (i : ↥(side I b d)) (u : V) (hu : b u=d) (iu : i.val ∈ I u)
      (cu : c u ≠ a) (ne : u ≠ v) : B i=0 := by
    apply if_neg
    rintro ⟨wi,mi⟩
    have cp : i.val ∈ ports I c := by_contra fun n => cu (same_side n mi iu)
    have ip := uniq _ _ cp mp i.property dp (((read_at _ _).trans wi).trans wp.symm)
    apply ne
    rw [ip] at iu
    exact lone t mp iu pv (by rw [cv];cases a <;> simp_all only [Bool.not_false,Bool.not_true,
      Bool.not_eq_true,Bool.not_eq_false])
  have noneB (i : ↥(side I b d)) (hi : i ∈ cap I b d none) : B i=0 :=
    if_neg fun e => h _ (top.mp hi) e.2 ((read_at _ _).trans e.1)
  have mt (u : Half b d) (ne : u ≠ some ⟨v,bv⟩) :
      Meets (cap I b d) (D d) B u := by
    intro i hi j hj q
    cases u with
    | none => rw [noneB i hi,noneB j hj]
    | some u =>
      have uv : u.val ≠ v := fun h => ne (congrArg some (Subtype.ext h))
      by_cases cu : c u.val=a
      · have l : i.val ∈ side I c a := touch.mpr ⟨_,cu,old.mp hi⟩
        have r : j.val ∈ side I c a := touch.mpr ⟨_,cu,old.mp hj⟩
        simp [B,l,r,q]
      rw [outside i _ u.property (old.mp hi) cu uv,outside j _ u.property (old.mp hj) cu uv]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (atColor (cap I b d) (D d) none w).card by
    rw [(g d).deg];decide)
  have color : D d ⟨p,dp⟩=w := (read_mem _ dp).symm.trans wp
  have eq := (g d).away (cap_twice t) _ B mt ⟨p,dp⟩ i (color.trans (mem_filter.mp hi).2.symm)
  rw [noneB i (mem_filter.mp hi).1,show B ⟨p,dp⟩=1 from if_pos ⟨color,crosses.mp mp a⟩] at eq
  contradiction

lemma no_overlap (ho : Orders s) (hr : 0 < dimension s z)
    (hb : Proper (stars s) b) (hc : Proper (stars s) c) : ¬overlap b c := by
  intro o
  have t := regular ho
  obtain ⟨r,q,e,_,nz⟩ := exists_probe hr
  have valid := ((pair_iff t.tw r _).mp (original ho r)).1
  let O := fun d => part (stars s) b d Prod.fst
  have go (d) : Good (cap (stars s) b d) (O d) := valid.capped t hb.four hb.inh d
  obtain ⟨x,hx,cx,_⟩ := external t hc o O go false false false
  obtain ⟨y,hy,cy,_⟩ := external t hc o O go false true false
  have dis (i) (p : i ∈ ports (stars s) b) : i ∉ ports (stars s) c :=
    fun a => (crossing_all t hc o O go).1 i a p
  have unique (i) (p : i ∈ ports (stars s) b)
      (u : i ∈ side (stars s) c false) (v : i ∈ side (stars s) c true) : False :=
    dis i p (mem_inter.mpr ⟨u,v⟩)
  have ne : x ≠ y := fun eq => unique x hx cx (eq.symm ▸ cy)
  obtain ⟨F,hx',hy'⟩ := frame hx hy ne hb.four
  obtain ⟨L,l,R,r,ln,rn,ne⟩ := distinct t hb.four hb.size F nz
  let D : ∀ d, ↥(side (stars s) b d) → Bool := fun d => Bool.rec L R d
  have g (d) : Good (cap (stars s) b d) (D d) := by
    cases d;exact (fam.mp l).1;exact (fam.mp r).1
  have source : F.root ∉ side (stars s) c true := by rw [hx'];exact unique x hx cx
  have target : F.arm 0 ∉ side (stars s) c false := by rw [hy'];exact fun h => unique y hy h cy
  have locate (d) (a : D d ∈ block F d) (w : Bool) (i) (p : i ∈ ports (stars s) b)
      (h : readSide (D d) i=w) :
      i=F.root ∨ (∃ k, i=F.arm k ∧ (kind (liftF F d) (D d)=k ↔ w=false)) := by
    rcases (F.mem _).mp p with h|⟨k,m⟩
    · exact .inl h
    exact .inr ⟨k,m,by rw [block_arm a,←m,h]⟩
  have ext (d) (a : D d ∈ block F d) :
      F.arm (kind (liftF F d) (D d)) ∈ side (stars s) c true := by
    obtain ⟨i,p,ci,m⟩ := external t hc o D g d true false
    rcases locate d a _ i p m with h|⟨k,j,q⟩
    · exact False.elim (source (h ▸ ci))
    rw [q.mpr rfl,←j];exact ci
  obtain ⟨i,pi,ci,mi⟩ := external t hc o D g false false true
  rcases locate false l _ _ pi mi with h|⟨k,m,_⟩
  · rw [h,show readSide (D false) F.root=false from block_root l] at mi;contradiction
  rw [m] at ci
  have k0 : k ≠ 0 := fun e => target (e ▸ ci)
  have kl : k ≠ kind (liftF F false) L := fun e =>
    unique _ (F.atArm k) ci (e.symm ▸ ext false l)
  have kr : k ≠ kind (liftF F true) R := fun e =>
    unique _ (F.atArm k) ci (e.symm ▸ ext true r)
  exact (by decide : ∀ i j k : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → k ≠ 0 → k ≠ i → k ≠ j → False)
    _ _ _ ln rn ne k0 kl kr

end
end OP3440.Chain

open Finset OP3440.Cord OP3440.Trace in
theorem op3440_positive_rank_cut_chain {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (s : Bool → V → V) (ho : Orders s) (z : Bool × V) (hr : 0 < dimension s z) :
    let cut := fun b : V → Bool =>
      (∀ d, 2 ≤ (univ.filter fun v => b v=d).card) ∧
      (univ.filter fun e : Bool × V => b e.2 ≠ b (s e.1 e.2)).card=4
    ∃ u v : V, u ≠ v ∧ (∀ b, cut b → b u ≠ b v) ∧
      ∀ b c, cut b → cut c →
        (∀ w, b w=b u → c w=c u) ∨ (∀ w, c w=c u → b w=b u) := by
  classical
  intro cut
  obtain ⟨r,v,q,e,f,hq,he,hf,nz⟩ := OP3440.Chain.incident ho hr
  have rv : r ≠ v := by
    intro eq
    subst v
    apply nz
    have n1 := op3440_same_site_probe_zero (I:=stars s) (r:=r) (q:=q)
    have a := n1 hn (OP3440.Seam.regular ho).four (twice ho) hq e he
    have b := n1 hn (OP3440.Seam.regular ho).four (twice ho) hq f hf
    rw [←OP3440.Trace.diff _ _ _ (q false),a,b,add_zero]
  have sep (b) (hb : cut b) : b r ≠ b v :=
    OP3440.Chain.separates (OP3440.Seam.regular ho)
      (OP3440.Chain.Proper.of_order hb.1 hb.2) hq he hf nz
  refine ⟨r,v,rv,sep,?_⟩
  intro b c hb hc
  by_contra! h
  obtain ⟨⟨x,bx,cx⟩,⟨y,cy,by'⟩⟩ := h
  apply OP3440.Chain.no_overlap ho hr (OP3440.Chain.Proper.of_order hb.1 hb.2)
    (OP3440.Chain.Proper.of_order hc.1 hc.2)
  have two : ∀ i j k : Bool, i ≠ j → i ≠ k → j=k := by decide
  intro i j
  by_cases a : b r=i
  · by_cases d : c r=j
    · exact ⟨r,a,d⟩
    exact ⟨x,bx.trans a,two _ _ _ (Ne.symm cx) d⟩
  by_cases d : c r=j
  · exact ⟨y,two _ _ _ (Ne.symm by') a,cy.trans d⟩
  exact ⟨v,two _ _ _ (sep b hb) a,two _ _ _ (sep c hc) d⟩
