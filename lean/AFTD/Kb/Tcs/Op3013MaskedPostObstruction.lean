import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013AffinePostObstruction
import AFTD.Kb.Tcs.Op3013PostJumpPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_masked_post_obstruction

Topic: automata   Node: e1c519dbc90e

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3219, affine.md. Experiments 86837, 86838 and 86839 with dfa_blank_stream.

For each fixed grid and slope bound of the affine post obstruction and each r there is a constant B. For every K≥1, finite set of sites C and L≥B(|C|+1)K, consider excess e=tL and any r masks with displacement within K of e. Each mask tests any finite set of nominal positions for a pulse and any finite set for a miss. A binary stream can simultaneously defeat every affine probe and every two-visit probe with A,A+e,W+e in C, with every mask either inactive or matching the same test at some q both before and after displacement. There is a pulse in every interval of length B(|C|+1)K but no pulse within K of the grid points or C. This concerns specified timing tests. It leaves open arbitrary factors and masks after variable synchronizations.
-/

namespace GateWidth.TestPlan
open GateWidth.Sieve GateWidth.PulsePacking GateWidth.Sieve.ArrayPlan
set_option maxHeartbeats 1800000

/-- Uniform packet bounds suffice. The pulses no longer have to be on the odd sites. -/
structure Screen {s : Size} (b : ArrayPlan s) (K : ℕ) (F : ℕ → Prop) : Prop where
  kp : 1 ≤ K
  small : K ≤ s.K
  inside : ∀ z, F z → ∀ i c, b.loc i c → s.openAt z c (b.H i)
  zero : ∀ a, ∃ v, a ≤ v ∧ v+2*K ≤ a+2*s.K ∧ ∀ j < K, ¬F (v+2*j)
  pulse : ∀ a, ∃ v, a ≤ v ∧ v+2*K ≤ a+2*s.K ∧ ∀ j < K,
    (∀ i c, b.loc i c → s.openAt (↑(v+2*j)) c (b.H i)) → F (v+2*j)

namespace Screen
variable {s : Size} {b : ArrayPlan s} {K : ℕ} {F : ℕ → Prop}
    {l r : ℕ} {i : b.Row} {c : ℤ}

/-- A scan that is allowed to skip isolated occurrences. -/
def takes (_a : Screen b K F) (l r : ℕ) : Prop := l ≤ r ∧ permitted F K l r

variable {a : Screen b K F}

lemma dark (h : a.takes l r) (miss : ¬ F r) : (r:ℤ)-l ≤ s.err := by
  obtain ⟨v,lo,hi,z⟩ := a.zero l
  unfold Size.err
  by_contra! long
  apply h.2 v lo (by omega)
  exact fun j hj => iff_of_false (z j hj) miss

lemma oddPacket (h : a.takes l r) (hit : F r) {u : ℕ}
    (lo : l ≤ u) (hi : u+2*s.K ≤ r) :
    ∃ z : ℕ, u ≤ z ∧ z ≤ u+2*s.K ∧
      ∃ (j : b.Row) (y : ℤ), b.loc j y ∧ ¬s.openAt z y (b.H j) := by
  by_contra none
  obtain ⟨v,vl,vh,p⟩ := a.pulse u
  apply h.2 v (by omega) (by omega)
  intro k hk
  refine ⟨fun _ => hit, fun _ => p k hk ?_⟩
  intro j y hy
  by_contra bad
  exact none ⟨v+2*k,by omega,by omega,j,y,hy,bad⟩

lemma packetLong (h : a.takes l r) (long : s.err < (r:ℤ)-l) :
    ∃ (j : b.Row) (y : ℤ), b.loc j y ∧ s.near r y (b.H j) ∧ s.delay l r y (b.H j) := by
  have hit : F r := by
    by_contra miss
    exact long.not_ge (dark h miss)
  have kp := s.kp
  have ee : s.err=10*(s.K:ℤ) := by unfold Size.err; omega
  obtain ⟨z,zl,zh,j,y,hy,hole⟩ :=
    oddPacket h hit (u:=r-2*s.K) (by omega) (by omega)
  have openR := a.inside _ hit j y hy
  unfold Size.openAt at hole openR
  have lower : y+s.D*b.H j ≤ (r:ℤ) := by omega
  have upper : (r:ℤ) ≤ y+s.D*b.H j+s.err := by omega
  have dh := Size.dh (b.large j)
  have hp := Size.hp (b.large j)
  have ep := s.ep
  refine ⟨j,y,hy,packetNear (b:=b) (i:=j) (by omega) upper,?_,lower,upper⟩
  by_contra! early
  let u := (y-b.H j-2*(s.K:ℤ)).toNat
  have eu : (u:ℤ) = y-b.H j-2*(s.K:ℤ) := by unfold u; omega
  obtain ⟨v,vl,vh,k,w,hw,bad⟩ := oddPacket h hit (u:=u) (by omega) (by omega)
  have ny : s.near v y (b.H j) := packetNear (b:=b) (i:=j) (by omega) (by omega)
  have nw : s.near v w (b.H k) := by
    unfold Size.openAt at bad
    exact packetNear (b:=b) (i:=k) (by omega) (by omega)
  obtain ⟨eqk,eqw⟩ := packetUnique hy hw ny nw
  subst k
  subst w
  exact bad (Or.inl (by omega))

lemma coarse (h : a.takes l r) : s.bound l r (b.H b.zero) := by
  by_cases long : s.err < (r:ℤ)-l
  · obtain ⟨j,y,_,_,d⟩ := packetLong h long
    have bound := packetBound (b.large j) d
    have dp : 0 ≤ 2*s.D := by have := s.dp; omega
    unfold Size.bound at bound ⊢
    exact bound.trans (mul_le_mul_of_nonneg_left (b.top j) dp)
  exact packetShort (b.large b.zero) (le_of_not_gt long)

lemma localBound (h : a.takes l r) (close : s.near r (b.a i) (b.H b.zero)) :
    s.bound l r (b.H i) := by
  by_cases long : s.err < (r:ℤ)-l
  · obtain ⟨j,y,hy,ny,d⟩ := packetLong h long
    have side : |(r:ℤ)-b.a i| ≤ 2*s.radius (b.H b.zero) := by
      unfold Size.near at close
      have := abs_nonneg ((r:ℤ)-b.a i)
      omega
    have eqj := packetRow side (nearPacketRow hy ny)
    subst j
    exact packetBound (b.large i) d
  exact packetShort (b.large i) (le_of_not_gt long)

lemma focus (h : a.takes l r) (hc : b.loc i c) (close : s.near r c (b.H i))
    (long : s.err < (r:ℤ)-l) : s.delay l r c (b.H i) := by
  obtain ⟨j,y,hy,ny,d⟩ := packetLong h long
  obtain ⟨eqj,eqy⟩ := packetUnique hc hy close ny
  subst j
  subst y
  exact d

end Screen
namespace Screen
variable {s : Size} {b : ArrayPlan s} {K : ℕ} {F : ℕ → Prop} {g : Probe}
  {e P R : ℕ} {i l f : b.Row} {p r : ℤ}

lemma toHop (a : Screen b K F) {l t : ℕ} {bit : Bool}
    (one : scan (fun z => (F z ↔ bit=true)) l t) : a.takes l t := by
  refine ⟨one.1,?_⟩
  intro u lo hi hits
  have kp := a.kp
  have eq := hits 0 (by omega)
  simp only [mul_zero,add_zero] at eq
  exact one.2.2 u lo (by omega) (eq.trans one.2.1)

structure Trial (a : Screen b K F) (e : ℕ) (g : Probe) (P R : ℕ) : Prop where
  aw : g.A < g.W
  one : scan (fun z => (F z ↔ g.pol=true)) g.A P
  two : scan (fun z => (F z ↔ g.pol=true)) (P+g.δ) R
  diff : R-(P+g.δ) ≠ P-g.A
  cap : R ≤ g.A+e
  three : a.takes (R+(g.W-g.A)) (g.W+e)

variable {a : Screen b K F}
variable {x u v q : ℤ}
lemma restrict (tr : Trial a e g P R) (sc : Schedule b e g i l f p r)
    (t : Times e g P R x u v q) :
    u ≤ 2*s.D*b.H l ∧ v ≤ 2*s.D*b.H f ∧
      s.near P (b.a i) (b.H i) := by
  have h₁ := toHop a tr.one
  have h₂ := toHop a tr.two
  have h₃ := tr.three
  have aw := tr.aw
  have hP := coarse h₁
  have hR := coarse h₂
  have hT := coarse h₃
  unfold Size.bound at hP hR hT
  push_cast [Nat.cast_sub aw.le] at hP hR hT
  obtain ⟨xq,uq,vq,eq,xn,un,vn,sum⟩ := t
  have qn : 0 ≤ q := by omega
  have qs : q ≤ 6*s.D*b.H b.zero := by linarith only [hP,hR,hT,xq,uq,vq,sum]
  have sl := sc.fit
  have fl := sc.final
  rw [eq] at sl fl
  have ctr := sc.center
  have ep := s.ep
  have cl : s.near R (b.a l) (b.H b.zero) := by
    exact Size.reachWindow (b.large _) sc.pg sc.rm qn qs sl (by rw [abs_le]; omega)
  have cf : s.near (↑(g.W+e) : ℤ) (b.a f) (b.H b.zero) := by
    unfold Size.near
    push_cast
    exact Size.reaches (b.large _) qn qs fl (by rw [abs_le]; omega)
  have rr := localBound h₂ cl
  have tt := localBound h₃ cf
  unfold Size.bound at rr tt
  push_cast [Nat.cast_sub aw.le] at rr tt
  have ru : u ≤ 2*s.D*b.H l := by omega
  have tv : v ≤ 2*s.D*b.H f := by omega
  have ep' := s.ep
  have hk := Size.dh (b.large l)
  have dd := mul_le_mul_of_nonneg_left sc.sizes (show 0 ≤ s.D by have := s.dp; omega)
  have oo := Size.falls (b.large l) sc.prior
  have dl := mul_le_mul_of_nonneg_left oo.le (show 0 ≤ s.D by have := s.dp; omega)
  have side : s.near P (b.a i) (b.H b.zero) := by
    exact Size.reachWindow (b.large _) sc.pg sc.rm qn qs sl (by rw [abs_le]; omega)
  have bd := localBound h₁ side
  unfold Size.bound at bd
  have qz : q ≤ 6*s.D*b.H i := by linarith only [xq,sum,bd,ru,tv,dd,dl]
  exact ⟨ru,tv,Size.reachWindow (b.large _) sc.pg sc.rm qn qz sl (by rw [abs_le]; omega)⟩

lemma tailDelay (tr : Trial a e g P R) (t : Times e g P R x u v q)
    {c : ℤ} (hc : b.loc l c) (near : |(g.W:ℤ)+e-c| ≤ s.radius (b.H l))
    (lg : s.err < v) :
    s.delay (R+((g.W:ℤ)-g.A)) (g.W+e) c (b.H l) := by
  have aw := tr.aw
  have veq := t.veq
  have hf := focus tr.three hc (by unfold Size.near; push_cast; exact near) (by omega)
  push_cast [Nat.cast_sub aw.le] at hf
  exact hf

lemma darkStart (tr : Trial a e g P R) (sc : Schedule b e g i l f p r)
    (t : Times e g P R x u v q)
    (us : u ≤ 2*s.D*b.H l) (vs : v ≤ 2*s.D*b.H f) (short : x ≤ s.err) : False := by
  have ap := tr.one.1
  have pr := tr.two.1
  have aw := tr.aw
  have d := tr.diff
  have ep := s.ep
  have ctr := sc.center
  have ht := b.large l
  have ht' := b.large f
  have hd := Size.dh ht
  have he := Size.big ht
  have dd := mul_le_mul_of_nonneg_left sc.sizes (show 0 ≤ s.D by have := s.dp; omega)
  have h := t.qeq
  have sl := sc.fit
  rw [h] at sl
  have qpos : 0 ≤ q := by have := t.sum; have := t.xn; have := t.un; have := t.vn; omega
  have qb : q ≤ 5*s.D*b.H l := by have := t.sum; linarith
  have inn := Size.central ht sc.prior sc.pg sc.rm sl qpos qb
  have no : ¬F g.A := by
    intro hit
    have := a.inside _ hit i _ (b.main i)
    have dh := Size.dh (b.large i)
    unfold Size.openAt at *
    omega
  have pn : ¬g.pol=true := by
    intro pol
    have bit := tr.one.2.1.mpr pol
    have tip := a.inside _ bit i _ (b.main i)
    have dd' := Size.dh (b.large i)
    have fa := sc.prior
    have xq := t.xeq
    have inside : |(P:ℤ)-b.a i| ≤ s.radius (b.H l) :=
      Size.reachWindow ht sc.pg sc.rm qpos (by linarith) sl (by rw [abs_le]; omega)
    unfold Size.far at fa
    unfold Size.openAt at tip
    have := abs_le.mp inside
    omega
  have eq : P=g.A := by
    by_contra ne
    exact tr.one.2.2 g.A le_rfl (by omega) ⟨fun on => False.elim (no on),fun a => False.elim (pn a)⟩
  have pre : F (P+g.δ) := by
    by_contra miss
    exact tr.two.2.2 _ le_rfl (by omega)
      ⟨fun yes => False.elim (miss yes),fun a => False.elim (pn a)⟩
  have bit := a.inside _ pre l _ (b.main l)
  push_cast at bit
  have hit : s.openAt ((P:ℤ)+g.δ-b.a l) 0 (b.H l) := by
    unfold Size.openAt at *
    omega
  have delay : u ≤ s.err := by
    have dark₂ := dark (toHop a tr.two) (fun a => pn (tr.two.2.1.mp a))
    have := t.ueq
    omega
  have tt := t
  obtain ⟨xq,uq,vq,qe,xn,un,vn,sum⟩ := t
  have qt := Size.few ht qpos sc.pg sc.rm sl hit (by omega)
  rcases sc.last with ⟨same,wd⟩ | later
  · subst f
    have close : |(g.W:ℤ)+e-b.a l| ≤ s.radius (b.H l) :=
      Size.reachWindow ht sc.pg sc.rm qpos (by linarith) sl (by rw [abs_le]; omega)
    have zone := tailDelay tr tt (b.main l) close (by omega)
    unfold Size.delay at zone
    have fit : |(p+r)*((g.A:ℤ)-b.a i)-r*((P:ℤ)+g.δ-b.a l)| ≤ s.M*s.err := by
      rw [show (P:ℤ)+g.δ-b.a l=(g.A:ℤ)-b.a i-q by omega]
      rw [show (p+r)*((g.A:ℤ)-b.a i)-r*((g.A:ℤ)-b.a i-q)=p*(g.A-b.a i)+r*q by ring]
      exact sl
    exact Size.missImpossible ht sc.pg sc.pm sc.rm hit fit
      (by omega) (by omega) (by omega) (by omega)
  · have pl := Size.project sc.pg sc.rm qpos sl
    have hlow := Size.dh ht'
    have e' := Size.big ht'
    have qsmall : q ≤ 5*s.D*b.H f := by linarith
    have inside : |(P:ℤ)+g.δ-b.a l| ≤ s.radius (b.H f) :=
      Size.reachWindow ht' sc.pg sc.rm qpos (by linarith) sl (by rw [abs_le]; omega)
    unfold Size.far at later
    unfold Size.openAt at hit
    have := abs_le.mp inside
    omega

lemma brightStart (tr : Trial a e g P R) (sc : Schedule b e g i l f p r)
    (t : Times e g P R x u v q)
    (us : u ≤ 2*s.D*b.H l) (vs : v ≤ 2*s.D*b.H f) (close : s.near P (b.a i) (b.H i))
    (long : s.err < x) : False := by
  have aw := tr.aw
  have ep := s.ep
  have ctr := sc.center
  have ht := b.large l
  have hd := Size.dh ht
  have he := Size.big ht
  have dd := mul_le_mul_of_nonneg_left sc.sizes (show 0 ≤ s.D by have := s.dp; omega)
  have sl := sc.fit
  have tt := t
  obtain ⟨xq,uq,vq,qe,xn,un,vn,sum⟩ := t
  rw [qe] at sl
  have h₁ := toHop a tr.one
  have h₂ := toHop a tr.two
  have pg := focus h₁ (b.main i) close (by omega)
  unfold Size.delay at pg
  have yes : F P := by
    by_contra no
    have := dark h₁ no
    omega
  have onR := tr.two.2.1.mpr (tr.one.2.1.mp yes)
  obtain ⟨lt,k,km,est⟩ := Size.secondary (b.large i) sc.pg sc.pm sc.rm
    (show 0 ≤ q by omega)
    (show (P:ℤ)+g.δ-b.a l ≤ (g.A:ℤ)-b.a i by omega) sl (by omega) (by omega)
  let c := b.a l + k*b.H i
  let Z := (g.A:ℤ)+e-c
  let Y := (P:ℤ)+g.δ-c
  have c1 := sc.offsets k km
  have est' : |p*Z-r*Y| ≤ 2*s.M*s.err := by
    rw [show Z=(g.A:ℤ)-b.a i-k*b.H i by unfold Z c; omega,
        show Y=(P:ℤ)+g.δ-b.a l-k*b.H i by unfold Y c; omega]
    exact est
  have span : Z-Y=u+v ∧ Y+u=R-c ∧ Z+((g.W:ℤ)-g.A)=(g.W:ℤ)+e-c := by unfold Z Y; omega
  have len : Z-Y ≤ 4*s.D*b.H l := by linarith only [span.1,us,vs,dd]
  have cl : s.near R c (b.H l) :=
    Size.around ht sc.pg sc.pm sc.rm lt est' (by omega) len (by omega) (by omega)
  have pass : u ≤ s.err := by
    by_contra! bad
    have scan := focus h₂ c1 cl (by omega)
    unfold Size.delay at scan
    unfold Y at *
    unfold c at *
    exact Size.lateImpossible ht sc.pg sc.pm sc.rm lt est' (by omega) (by omega) (by omega)
  have lit : s.openAt ((R:ℤ)-c) 0 (b.H l) := by
    have o := a.inside _ onR l _ c1
    unfold Size.openAt at *
    unfold c at *
    omega
  by_cases late : v ≤ s.err
  · exact Size.shortImpossible ht sc.pg sc.pm sc.rm lt est' lit (by omega) (by omega)
      (Size.tiny ht (by omega) (by omega))
  rcases sc.last with ⟨same,wd⟩ | later
  · subst f
    have ch : |(g.W:ℤ)+e-c| ≤ s.radius (b.H l) :=
      Size.around ht sc.pg sc.pm sc.rm lt est' (by omega) len (by omega) (by omega)
    have scn := tailDelay tr tt c1 ch (by omega)
    unfold Size.delay at scn
    unfold Y at *
    unfold c at *
    exact Size.lateImpossible ht sc.pg sc.pm sc.rm lt est' (by omega) (by omega) (by omega)
  · exact Size.shortImpossible ht sc.pg sc.pm sc.rm lt est' lit (by omega) (by omega)
      (Size.scaled (b.large f) later (by omega))

lemma shield (a : Screen b K F) (sc : Schedule b e g i l f p r) : ¬outcome F K e g := by
  rintro ⟨aw,_,P,R,h₁,h₂,diff,cap,final⟩
  have hh := h₁.1
  have hn := h₂.1
  have tr : Trial a e g P R := ⟨aw,h₁,h₂,diff,cap,by exact ⟨by omega,final⟩⟩
  have ts : Times e g P R ((P:ℤ)-g.A) ((R:ℤ)-((P:ℤ)+g.δ)) ((g.A:ℤ)+e-R) ((e:ℤ)-g.δ) := by
    constructor <;> omega
  obtain ⟨uu,vv,cl⟩ := restrict tr sc ts
  rcases le_or_gt ((P:ℤ)-g.A) s.err with short | long
  · exact darkStart tr sc ts uu vv short
  exact brightStart tr sc ts uu vv cl long


lemma protects (a : Screen b K F) {t N L : ℕ} (tp : 0 < t)
    (row : ℕ → b.Row)
    (base : ∀ i ≤ N, b.a (row i) = (i:ℤ)*L)
    (sep : ∀ i j, i < j → j ≤ N → s.far (b.H (row i)) (b.H (row j)))
    (sites : ∀ i, i+t ≤ N → ∀ k : ℤ, |k| ≤ s.M*s.D →
        b.loc (row (i+t)) (b.a (row (i+t)) + k*b.H (row i))) :
    ∀ g, family K t N L s.M g → ¬outcome F K (t*L) g := by
  intro g test
  obtain ⟨i,j,ij,jn,adj,fin,p,r,pg,pm,rm,fit⟩ := test
  have level : s.far (b.H (row i)) (b.H (row (i+t))) := sep i (i+t) (by omega) (by omega)
  have cmp : j=i ∨ s.far (b.H (row (i+t))) (b.H (row (j+t))) := by
    rcases eq_or_lt_of_le ij with a|a
    · exact Or.inl a.symm
    exact Or.inr (sep _ _ (by omega) jn)
  have me := s.mp
  have ek : (K:ℤ) ≤ s.err := by have := a.small; unfold Size.err; omega
  apply Screen.shield a (i:=row i) (l:=row (i+t)) (f:=row (j+t)) (p:=p) (r:=r)
  constructor
  · rw [base _ (by omega),base i (by omega),Nat.cast_add,Nat.cast_mul]
    ring
  · exact level
  · rcases cmp with h|a
    · subst j; exact le_rfl
    exact (Size.falls (b.large _) a).le
  · rcases cmp with h|a
    · subst j; exact Or.inl ⟨rfl,by have := adj rfl; omega⟩
    exact Or.inr a
  · exact sites i (by omega)
  · exact pg
  · exact pm
  · exact rm
  · rw [base i (by omega)]
    exact fit.trans (mul_le_mul_of_nonneg_left ek (by omega))
  · rw [base _ jn]
    rw [show (g.W:ℤ)+(↑(t*L) : ℤ)-↑(j+t)*↑L=(g.W:ℤ)-↑j*↑L by push_cast; ring]
    exact fin.trans (mul_le_mul_of_nonneg_left (by have := s.ep; omega) (by omega))

end Screen
end GateWidth.TestPlan

namespace GateWidth.TestPlan

private lemma noPacking {ι : Type} [Fintype ι] (r : ℕ)
    (hr : Fintype.card ι ≤ r) (P : ℕ → ι → Prop)
    (all : ∀ d, d ≤ r → ∃ i, P d i)
    (apart : ∀ d e i, d < e → P d i → P e i → False) : False := by
  have existsHit : ∀ j : Fin (r+1), ∃ i, P j.val i :=
    fun j => all j.val (Nat.le_of_lt_succ j.isLt)
  choose f hf using existsHit
  have inj : Function.Injective f := by
    intro j k eq
    have hj := hf j
    rw [eq] at hj
    apply Fin.ext
    exact le_antisymm
      (le_of_not_gt fun h => apart _ _ _ h (hf k) hj)
      (le_of_not_gt fun h => apart _ _ _ h hj (hf k))
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at bound
  omega

lemma choice {ι : Type} (r : ℕ) [Fintype ι] (M : ι → Finset ℕ)
    (U : ℕ → ℕ → Prop) [∀ d, DecidablePred (U d)]
    (nest : ∀ d q, U (d+1) q → U d q) (C : ℕ → ℕ) (mono : Monotone C)
    (hr : Fintype.card ι ≤ r) :
    ∃ d ≤ r, ∀ i, ((M i).filter (U d)).card ≤ C d ∨
      C (d+1) < ((M i).filter (U (d+1))).card := by
  have down (q : ℕ) {d e : ℕ} (de : d ≤ e) : U e q → U d q := by
    induction e, de using Nat.le_induction with
    | base => exact id
    | succ e _ ih => exact fun h => ih (nest e q h)
  by_contra! bad
  refine noPacking r hr (fun d i => C d < ((M i).filter (U d)).card ∧
    ((M i).filter (U (d+1))).card ≤ C (d+1)) bad ?_
  intro d e i lt hd he
  have de : d+1 ≤ e := by omega
  have sub : (M i).filter (U e) ⊆ (M i).filter (U (d+1)) := by
    intro q hq
    obtain ⟨mem, test⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨mem, down q de test⟩
  exact he.1.not_ge ((Finset.card_le_card sub).trans (hd.2.trans (mono de)))

lemma clean (S : Finset ℕ) (a k : ℕ) (_hk : 1 ≤ k) :
    ∃ u, a ≤ u ∧ u + 2*k ≤ a+(S.card+1)*(2*k) ∧
      ∀ z ∈ S, z < u ∨ u+2*k ≤ z := by
  by_contra! bad
  refine noPacking (ι := ↥S) S.card (by simp)
    (fun d z => a+d*(2*k) ≤ z.val ∧ z.val < a+d*(2*k)+2*k) ?_ ?_
  · intro d hd
    have bound := Nat.mul_le_mul_right (2*k) (show d+1 ≤ S.card+1 by omega)
    rw [Nat.add_mul, one_mul] at bound
    obtain ⟨z, mem, lo, hi⟩ := bad (a+d*(2*k)) (by omega) (by omega)
    exact ⟨⟨z, mem⟩, lo, hi⟩
  · intro d e z lt hd he
    have bound := Nat.mul_le_mul_right (2*k) (show d+1 ≤ e by omega)
    rw [Nat.add_mul, one_mul] at bound
    omega

end GateWidth.TestPlan

namespace GateWidth.TestPlan

structure Mask where
  δ : ℕ
  pos : Finset ℕ
  neg : Finset ℕ

def foil (F : ℕ → Prop) (g : Mask) : Prop :=
  ((∃ q ∈ g.pos, F q) ∨ (∃ q ∈ g.neg, ¬F q)) →
  ((∃ q ∈ g.pos, F q ∧ F (q+g.δ)) ∨ (∃ q ∈ g.neg, ¬F q ∧ ¬F (q+g.δ)))

def pinCap (r : ℕ) : ℕ → ℕ
  | 0 => 2
  | d+1 => pinCap r d + 2*(r*pinCap r d)

def quota (r : ℕ) : ℕ := r*pinCap r r

private lemma avoidPair {P X : Finset ℕ} (δ : ℕ) (hp : 2*X.card < P.card) :
    ∃ q ∈ P, q ∉ X ∧ q+δ ∉ X := by
  let W := X.image (fun z => z-δ)
  have hw : W.card ≤ X.card := Finset.card_image_le
  have out : ¬P ⊆ X ∪ W := by
    intro inc
    have h := (Finset.card_le_card inc).trans (Finset.card_union_le X W)
    omega
  obtain ⟨q, hq, no⟩ := Finset.not_subset.mp out
  refine ⟨q, hq, fun h => no (Finset.mem_union.mpr (.inl h)), ?_⟩
  intro hx
  apply no
  refine Finset.mem_union.mpr (.inr ?_)
  exact Finset.mem_image.mpr ⟨q+δ, hx, Nat.add_sub_cancel q δ⟩

private lemma pairCost (u v : ℕ) : ({u,v} : Finset ℕ).card ≤ 2 := by
  simpa using Finset.card_insert_le u ({v} : Finset ℕ)

lemma pin (r : ℕ) (g : Fin r → Mask) (U : ℕ → ℕ → Prop) (V : ℕ → ℕ → Prop)
    (nest : ∀ d q, U (d+1) q → U d q)
    (back : ∀ d ≤ r, ∀ i q, U (d+1) q → V d q ∧ V d (q+(g i).δ)) :
    ∃ d ≤ r, ∃ X Y : Finset ℕ,
      X.card ≤ quota r ∧ Y.card ≤ 2*r ∧ Disjoint X Y ∧
      (∀ q ∈ Y, V d q) ∧ ∀ F : ℕ → Prop, (∀ q, F q → U d q) →
      (∀ q ∈ X, ¬ F q) → (∀ q ∈ Y, F q) → ∀ i, foil F (g i) := by
  classical
  have mono : Monotone (pinCap r) := by
    apply monotone_nat_of_le_succ
    intro d
    rw [pinCap]
    omega
  obtain ⟨d, hd, select⟩ := choice r (fun i => (g i).pos) U nest (pinCap r) mono (by simp)
  have base : 2 ≤ pinCap r d := by
    simpa only [pinCap] using mono (Nat.zero_le d)
  have off (i : Fin r) : ∃ S : Finset ℕ, S.card ≤ pinCap r d ∧
      ((∀ F : ℕ → Prop, (∀ q, F q → U d q) → (∀ q ∈ S, ¬F q) → foil F (g i)) ∨
        pinCap r (d+1) < ((g i).pos.filter (U (d+1))).card) := by
    by_cases hn : (g i).neg.Nonempty
    · obtain ⟨q,hq⟩ := hn
      refine ⟨{q,q+(g i).δ}, (pairCost _ _).trans base, Or.inl ?_⟩
      intro F _ no _
      exact Or.inr ⟨q,hq,no q (by simp),no (q+(g i).δ) (by simp)⟩
    rcases select i with small | large
    · refine ⟨(g i).pos.filter (U d), small, Or.inl ?_⟩
      intro F hF no hit
      rcases hit with ⟨q,hq,on⟩ | ⟨q,hq,_⟩
      · exact False.elim (no q (Finset.mem_filter.mpr ⟨hq,hF q on⟩) on)
      · exact False.elim (hn ⟨q,hq⟩)
    · exact ⟨∅, by simp, Or.inr large⟩
  choose L hL using off
  let X := Finset.univ.biUnion L
  have xl : X.card ≤ r*pinCap r d := by
    simpa [X] using Finset.card_biUnion_le_card_mul Finset.univ L (pinCap r d)
      (fun i _ => (hL i).1)
  have xcost : X.card ≤ quota r := xl.trans (Nat.mul_le_mul_left r (mono hd))
  have room : 2*X.card ≤ pinCap r (d+1) := by
    rw [pinCap]
    omega
  have lit (i : Fin r) : ∃ S : Finset ℕ, S.card ≤ 2 ∧
      (∀ q ∈ S, q ∉ X ∧ V d q) ∧ ∀ F : ℕ → Prop, (∀ q, F q → U d q) →
      (∀ q ∈ X, ¬F q) → (∀ q ∈ S, F q) → foil F (g i) := by
    rcases (hL i).2 with ready | large
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro F hF no _
      exact ready F hF (fun q hq => no q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))
    obtain ⟨q,hq,nx,ny⟩ := avoidPair (g i).δ (room.trans_lt large)
    obtain ⟨mem,good⟩ := Finset.mem_filter.mp hq
    refine ⟨{q,q+(g i).δ}, pairCost _ _, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · subst z
        exact ⟨nx,(back d hd i q good).1⟩
      · subst z
        exact ⟨ny,(back d hd i q good).2⟩
    · intro F _ _ yes _
      exact Or.inl ⟨q,mem,yes q (by simp),yes (q+(g i).δ) (by simp)⟩
  choose R hR using lit
  let Y := Finset.univ.biUnion R
  have ycost : Y.card ≤ 2*r := by
    have h : Y.card ≤ r*2 := by
      simpa [Y] using Finset.card_biUnion_le_card_mul Finset.univ R 2
        (fun i _ => (hR i).1)
    omega
  have good (q : ℕ) (hq : q ∈ Y) : q ∉ X ∧ V d q := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hq
    exact (hR i).2.1 q hi
  refine ⟨d,hd,X,Y,xcost,ycost,?_,fun q hq => (good q hq).2,?_⟩
  · exact Finset.disjoint_left.mpr (fun {q} hx hy => (good q hy).1 hx)
  · intro F hF no yes i
    exact (hR i).2.2 F hF no (fun q hq =>
      yes q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))

end GateWidth.TestPlan

namespace GateWidth.TestPlan
open GateWidth.Sieve GateWidth.PulsePacking GateWidth.Sieve.ArrayPlan
set_option maxHeartbeats 1800000

def away (z y h : ℕ) := z+h < y ∨ y+h < z

def spare (C : Finset ℕ) (e d w z : ℕ) : Prop :=
  ∀ y ∈ C, ∀ j ≤ d, away (z+j*e) y ((d+1)*w)

def clear (N L R z : ℕ) : Prop := ∀ i ≤ N, away z (i*L) R

lemma backSpare {C : Finset ℕ} {e d w z δ : ℕ} (h : spare C e (d+1) w z)
    (lo : e ≤ δ+w) (hi : δ ≤ e+w) : spare C e d w z ∧ spare C e d w (z+δ) := by
  constructor
  · intro y hy j hj
    have a := h y hy j (by omega)
    rw [Nat.add_mul (d+1) 1,one_mul] at a
    unfold away at *
    omega
  intro y hy j hj
  have a := h y hy (j+1) (by omega)
  rw [Nat.add_mul (d+1) 1,one_mul,Nat.add_mul j 1,one_mul] at a
  unfold away at *
  omega

lemma backClear {N L R S z t K δ : ℕ} (h : clear N L S z)
    (lo : t*L ≤ δ+K) (hi : δ ≤ t*L+K) (gap : R+K ≤ S) :
    clear N L R z ∧ clear N L R (z+δ) := by
  constructor
  · intro i ii
    have a := h i ii
    unfold away at *
    omega
  intro i ii
  rcases le_total i t with small|big
  · have a := h 0 (by omega)
    have le := Nat.mul_le_mul_right L small
    rw [zero_mul] at a
    unfold away at *
    omega
  have a := h (i-t) (by omega)
  have eq := Nat.add_mul (i-t) t L
  rw [Nat.sub_add_cancel big] at eq
  unfold away at *
  omega

def chunk (r : ℕ) := (r+1)*(2*(2*r+2))+(quota r + 1)

def unit (r : ℕ) := (r+1)*chunk r

def width (r K : ℕ) := (2*r+2)*(2*K)

lemma reserve (C : Finset ℕ) (K r : ℕ) :
    (C.card*(r+1)+1)*(2*(chunk r*K)) ≤ 2*(unit r*(C.card+1)*K) := by
  have h := Nat.mul_le_mul_right (2*(chunk r*K)) (show C.card*(r+1)+1 ≤ (C.card+1)*(r+1) by
    rw [Nat.add_mul,one_mul]; omega)
  unfold unit
  exact h.trans (by ring_nf; exact le_rfl)

lemma spareRun (C X : Finset ℕ) (e d r K a : ℕ)
    (kp : 1 ≤ K) (dx : d ≤ r) (xs : X.card ≤ quota r) :
    ∃ v, a ≤ v ∧ v+2*K ≤ a+2*(unit r*(C.card+1)*K) ∧ ∀ j < K,
      (v+2*j)%2=1 ∧ (v+2*j) ∉ X ∧ spare C e d (width r K) (v+2*j) := by
  let Z := (C ×ˢ Finset.range (r+1)).image fun p => p.1-p.2*e
  have cz : Z.card ≤ C.card*(r+1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_range]
  let w := width r K
  let p := (r+1)*w
  have eq : 2*(chunk r*K) = 2*p+(quota r+1)*(2*K) := by unfold p w width chunk; ring
  have ck : 1 ≤ chunk r*K := Nat.one_le_iff_ne_zero.mpr (by unfold chunk; positivity)
  obtain ⟨u,au,ub,cleanZ⟩ := clean Z a (chunk r*K) ck
  have hi := (Nat.mul_le_mul_right (2*(chunk r*K)) (Nat.add_le_add_right cz 1)).trans (reserve C K r)
  obtain ⟨l,ll,lh,cleanX⟩ := clean X (u+p) K kp
  have xs' := Nat.mul_le_mul_right (2*K) (Nat.add_le_add_right xs 1)
  let v := l+(1-l%2)
  have vv : l ≤ v ∧ v ≤ l+1 ∧ v%2=1 := by unfold v; omega
  refine ⟨v,by omega,?_,?_⟩
  · have : 0 < p := by unfold p w width; positivity
    omega
  intro j jh
  refine ⟨by omega,?_,?_⟩
  · intro mem
    have := cleanX _ mem
    omega
  intro y hy i ih
  have small : (d+1)*width r K ≤ p := Nat.mul_le_mul_right w (by omega)
  have mem : y-i*e ∈ Z :=
    Finset.mem_image.mpr ⟨(y,i),Finset.mem_product.mpr ⟨hy,Finset.mem_range.mpr (by omega)⟩,rfl⟩
  have := cleanZ _ mem
  unfold away
  omega

lemma forcedFail {F : ℕ → Prop} {e K w : ℕ} {g : Probe}
    (_kp : 1 ≤ K)
    (misses : ∀ a, ∃ v, a ≤ v ∧ v+2*K ≤ a+w ∧ ∀ j < K, ¬F (v+2*j))
    (left : ¬F g.A)
    (back : ∀ z, z ≤ g.A+e → g.A+e ≤ z+w → ¬F z)
    (right : ¬F (g.W+e)) :
    ¬outcome F K e g := by
  rintro ⟨aw,_,P,R,one,two,diff,cap,last⟩
  obtain ⟨v,lo,hi,zeros⟩ := misses (R+(g.W-g.A))
  have age : g.A+e+1 < R+w := by
    by_contra! le
    exact last v lo (by omega) (fun j hj => iff_of_false (zeros j hj) right)
  have pn : g.pol ≠ true := fun yes => back R cap (by omega) (two.2.1.mpr yes)
  have eq : P=g.A := by
    by_contra ne
    have := one.1
    exact one.2.2 _ le_rfl (by omega) (iff_of_false left pn)
  have le := two.1
  have rel : P+g.δ ≤ R-1 := by omega
  exact two.2.2 _ rel (by omega) (iff_of_false (back _ (by omega) (by omega)) pn)

lemma zeros {Y : Finset ℕ} {r K : ℕ} (y : Y.card ≤ 2*r) (kp : 1 ≤ K) (a : ℕ) :
    ∃ v, a ≤ v ∧ v+2*K ≤ a+width r K ∧ ∀ j < K, (v+2*j)%2=0 ∧ v+2*j ∉ Y := by
  obtain ⟨l,al,lh,cl⟩ := clean Y a K kp
  have y' := Nat.mul_le_mul_right (2*K) (Nat.add_le_add_right y 1)
  refine ⟨l+l%2,by omega,?_,?_⟩
  · unfold width
    rw [show 2*r+2 = 2*r+1+1 by omega,Nat.add_mul (2*r+1) 1,one_mul]
    omega
  intro j hj
  refine ⟨by omega,?_⟩
  intro mem
  have := cl _ mem
  omega

end GateWidth.TestPlan

namespace GateWidth.TestPlan
open GateWidth.Sieve GateWidth.PulsePacking
/-- Blanks at the two original sites alone leave the second release uncontrolled. -/
lemma shiftedNecessary (e K : ℕ) (ek : K+3 ≤ e) (kp : 1 ≤ K) :
    let F := fun z => z=e
    (∀ z ≤ K+2, ¬F z) ∧ outcome F K e ⟨1,2,e-1,false⟩ := by
  dsimp only [outcome]
  refine ⟨fun z hz => by omega, by omega, by omega,1,e+1,?_,?_,by omega,by omega,?_⟩
  · refine ⟨le_rfl,?_,fun z lo hi => by omega⟩
    simp; omega
  · refine ⟨by omega,by simp,?_⟩
    intro z lo hi
    simp
    omega
  intro v a b _
  omega
end GateWidth.TestPlan

namespace GateWidth.TestPlan
open GateWidth.Sieve GateWidth.PulsePacking GateWidth.Sieve.ArrayPlan
set_option maxHeartbeats 1800000
variable {s : Size} {b : ArrayPlan s} {L N t K : ℕ}

def vacant (b : ArrayPlan s) (z : ℕ) := ∀ i y, b.loc i y → s.openAt z y (b.H i)

structure Site (b : ArrayPlan s) (t N L : ℕ) where
  row : ℕ → b.Row
  base : ∀ i ≤ N, b.a (row i) = (i:ℤ)*L
  sep : ∀ i j, i < j → j ≤ N → s.far (b.H (row i)) (b.H (row j))
  sites : ∀ i, i+t ≤ N → ∀ k : ℤ, |k| ≤ s.M*s.D →
        b.loc (row (i+t)) (b.a (row (i+t)) + k*b.H (row i))
  allRows : ∀ i, ∃ j ≤ N, b.a i = (j:ℤ)*L
  cap : 2*s.D*b.H b.zero+10 ≤ ((Size.bill s.M s.D N*s.K:ℕ):ℤ)

lemma select (s : Size) (t N L : ℕ) (tp : 0 < t) (lb : Size.bill s.M s.D N*s.K ≤ L) :
    ∃ c : ArrayPlan s, Nonempty (Site c t N L) := by
  obtain ⟨b,row,cap,base,sep,sites⟩ := s.grid t N tp L lb
  let R := {i : b.Row // ∃ j ≤ N, i = row j}
  let f (i : ℕ) : R := ⟨row (min i N),min i N,by omega,rfl⟩
  have eq (i : ℕ) (hi : i ≤ N) : (f i).val = row i := by
    change row (min i N) = row i
    rw [min_eq_left hi]
  have ub (i : R) : b.H i.val ≤ b.H (f 0).val := by
    obtain ⟨j,hj,h⟩ := i.property
    rw [h,eq 0 (by omega)]
    rcases Nat.eq_zero_or_pos j with z|p
    · rw [z]
    exact (Size.falls (b.large _) (sep 0 j p hj)).le
  let c : ArrayPlan s := {
    Row := R
    zero := f 0
    H := fun i => b.H i.val
    a := fun i => b.a i.val
    large := fun i => b.large i.val
    top := ub
    loc := fun i y => b.loc i.val y ∧ |y-b.a i.val| ≤ s.M*s.D*b.H (f 0).val
    main := fun i => ⟨b.main i.val,by
      have p := s.mp
      have q := s.dp
      have h := Size.hp (b.large (f 0).val)
      rw [sub_self,abs_zero]
      positivity⟩
    edge := fun _ _ hy => hy.2
    space := by
      intro i j ij
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (s.rm (b.top _)) (by omega))
        (b.space i.val j.val (fun h => ij (Subtype.ext h)))
    apart := fun i y z hy hz => b.apart i.val y z hy.1 hz.1 }
  refine ⟨c,⟨⟨f,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i hi
    change b.a (f i).val = _
    rw [eq i hi,base i hi]
  · intro i j ij jn
    change s.far (b.H (f i).val) (b.H (f j).val)
    rw [eq i (by omega),eq j jn]
    exact sep i j ij jn
  · intro i hi k hk
    constructor
    · change b.loc (f (i+t)).val (b.a (f (i+t)).val+k*b.H (f i).val)
      rw [eq (i+t) hi,eq i (by omega)]
      exact sites i hi k hk
    change |b.a (f (i+t)).val+k*b.H (f i).val - b.a (f (i+t)).val| ≤ s.M*s.D*b.H (f 0).val
    have nn : 0 ≤ b.H (f i).val := by have := Size.hp (b.large (f i).val); omega
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg nn]
    exact mul_le_mul hk (ub (f i)) nn (by have := abs_nonneg k; omega)
  · intro i
    obtain ⟨j,hj,h⟩ := (show R from i).property
    change ∃ j ≤ N, b.a (show R from i).val = _
    exact ⟨j,hj,by rw [h,base j hj]⟩
  · have := mul_le_mul_of_nonneg_left (b.top (f 0).val)
      (show 0 ≤ 2*s.D by have := s.dp; omega)
    change 2*s.D*b.H (f 0).val+10 ≤ _
    omega

def magnify (M D : ℤ) (N : ℕ) : ℕ := (M.toNat + 2)*Size.bill M D N + 2

lemma Site.far (c : Site b t N L) (z : ℕ) (h : clear N L (magnify s.M s.D N*s.K) z) :
    vacant b z := by
  intro i y hy
  by_contra no
  obtain ⟨j,hj,idj⟩ := c.allRows i
  have edge := abs_le.mp (b.edge i y hy)
  have height := b.top i
  have hh := Size.dh (b.large i)
  have ep := s.dp
  have big := mul_le_mul_of_nonneg_left height (show 0 ≤ s.D by omega)
  have cost := c.cap
  rw [mul_assoc] at cost
  have hp := Size.hp (b.large b.zero)
  have mp := s.mp
  have dl := Size.dh (b.large b.zero)
  have ub : s.D*b.H b.zero ≤ ((Size.bill s.M s.D N*s.K:ℕ):ℤ) := by omega
  have times := mul_le_mul_of_nonneg_left ub (show 0 ≤ s.M by omega)
  rw [← mul_assoc] at times
  have ang : ((magnify s.M s.D N*s.K:ℕ):ℤ) ≥
      s.M*((Size.bill s.M s.D N*s.K:ℕ):ℤ) + ((Size.bill s.M s.D N*s.K:ℕ):ℤ) := by
    unfold magnify
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul]
    push_cast only [Nat.cast_add]
    rw [Nat.cast_mul s.M.toNat,Int.toNat_of_nonneg (by omega),two_mul]
    omega
  have v := h j hj
  unfold away at v
  have equal : (j:ℤ)*L=↑(j*L) := (Nat.cast_mul _ _).symm
  unfold Size.openAt at no
  omega

lemma Site.inner (c : Site b t N L) {z : ℕ} (ok : vacant b z) : clear N L s.K z := by
  intro i hi
  have big := Size.big (b.large (c.row i))
  have growth := Size.dh (b.large (c.row i))
  have hole := ok (c.row i) _ (b.main _)
  rw [c.base i hi,← Nat.cast_mul] at hole
  unfold Size.err at big
  unfold Size.openAt at hole
  unfold away
  omega

lemma Site.dense (c : Site b t N L) {F : ℕ → Prop} (good : Screen b K F) (u : ℕ) :
    ∃ v, u ≤ v ∧ v < u+Size.bill s.M s.D N*s.K ∧ F v := by
  classical
  have cap := c.cap
  rw [mul_assoc] at cap
  have big := Size.big (b.large b.zero)
  have growth := Size.dh (b.large b.zero)
  have kp := good.kp
  have ek : s.err=10*(s.K:ℤ) := by unfold Size.err; rfl
  obtain ⟨v,vl,vh,vp⟩ := good.pulse u
  by_cases yes : vacant b v
  · exact ⟨v,vl,by omega,by simpa using vp 0 kp (by simpa [vacant] using yes)⟩
  unfold vacant at yes
  push Not at yes
  obtain ⟨i,y,hy,bad⟩ := yes
  let a := (y+s.D*b.H i).toNat
  obtain ⟨z,zl,zh,zp⟩ := good.pulse a
  have dh := Size.dh (b.large i)
  have ht := Size.big (b.large i)
  have high := b.top i
  have dd := mul_le_mul_of_nonneg_left high (show 0 ≤ s.D by have := s.dp; omega)
  have gap := (packetScale (b.large b.zero))
  unfold Size.openAt at bad
  have az : y+s.D*b.H i ≤ (z:ℤ) ∧ (z:ℤ) ≤ y+s.D*b.H i+s.err := by unfold a at *; omega
  refine ⟨z,by omega,by omega,?_⟩
  have pulse := zp 0 kp
  simp only [mul_zero,add_zero] at pulse
  apply pulse
  intro j x hx
  by_contra miss
  have close : s.near z y (b.H i) := packetNear (b:=b) (i:=i) (by omega) az.2
  have other : s.near z x (b.H j) := by
    unfold Size.openAt at miss
    exact packetNear (b:=b) (i:=j) (by omega) (by omega)
  obtain ⟨il,cy⟩ := packetUnique hy hx close other
  subst j
  subst x
  exact miss (Or.inr az.1)
end GateWidth.TestPlan

namespace GateWidth.TestPlan
open GateWidth.Sieve GateWidth.PulsePacking
set_option maxHeartbeats 1800000

def blocked (F : ℕ → Prop) (K t N L M : ℕ) (C : Finset ℕ) :=
  ∀ g, family K t N L M g ∨ (g.A ∈ C ∧ g.A+t*L ∈ C ∧ g.W+t*L ∈ C) →
    ¬outcome F K (t*L) g

lemma basic (r m K : ℕ) :
    K ≤ width r K ∧ width r K ≤ unit r*(m+1)*K := by
  have u : 2*(2*r+2) ≤ unit r*(m+1) := by
    have h : 2*(2*r+2) ≤ chunk r := by
      unfold chunk
      rw [Nat.add_mul,one_mul]
      omega
    have j : chunk r ≤ unit r := by unfold unit; rw [Nat.add_mul,one_mul]; omega
    exact h.trans (j.trans (Nat.le_mul_of_pos_right _ (by omega)))
  unfold width
  rw [← Nat.mul_assoc,mul_comm (2*r+2)]
  exact ⟨Nat.le_mul_of_pos_left _ (by omega),Nat.mul_le_mul_right _ u⟩

lemma assemble {r N K t L M d : ℕ} (s : Size) (b : ArrayPlan s)
    (c : Site b t N L) (tp : 0 < t) (kp : 1 ≤ K) (hd : d ≤ r) (mh : s.M = M)
    (C X Y : Finset ℕ) (xc : X.card ≤ quota r) (yc : Y.card ≤ 2*r) (dis : Disjoint X Y)
    (room : unit r*(C.card+1)*K ≤ s.K)
    (good : ∀ z ∈ Y, clear N L (magnify s.M s.D N*s.K) z ∧ spare C (t*L) d (width r K) z) :
    ∃ F : ℕ → Prop, (∀ z ∈ X, ¬F z) ∧ (∀ z ∈ Y, F z) ∧
      (∀ z, F z → clear N L s.K z ∧ spare C (t*L) d (width r K) z) ∧
      (∀ a, ∃ v, a ≤ v ∧ v < a+Size.bill s.M s.D N*s.K ∧ F v) ∧ blocked F K t N L M C := by
  let F := fun z : ℕ => vacant b z ∧ spare C (t*L) d (width r K) z ∧
    z ∉ X ∧ (z%2=1 ∨ z ∈ Y)
  have sm := basic r C.card K
  have zw : ∀ a, ∃ v, a ≤ v ∧ v+2*K ≤ a+width r K ∧ ∀ j < K, ¬F (v+2*j) := by
    intro a
    obtain ⟨v,lo,hi,h⟩ := zeros yc kp a
    refine ⟨v,lo,hi,?_⟩
    intro j hj p
    obtain ⟨even,off⟩ := h j hj
    rcases p.2.2.2 with odd|mem
    · omega
    exact off mem
  have sc : Screen b K F := by
    refine ⟨kp,by omega,fun _ h => h.1,?_,?_⟩
    · intro a
      obtain ⟨v,lo,hi,p⟩ := zw a
      exact ⟨v,lo,by omega,p⟩
    intro a
    obtain ⟨v,lo,hi,h⟩ := spareRun C X (t*L) d r K a kp hd xc
    refine ⟨v,lo,by omega,?_⟩
    intro j hj allowed
    obtain ⟨odd,out,far⟩ := h j hj
    exact ⟨allowed,far,out,Or.inl odd⟩
  refine ⟨F,fun _ h p => p.2.2.1 h,?_,fun _ h => ⟨c.inner h.1,h.2.1⟩,c.dense sc,?_⟩
  · intro q hq
    have g := good q hq
    exact ⟨c.far q g.1,g.2,fun z => Finset.disjoint_left.mp dis z hq,Or.inr hq⟩
  have none {y : ℕ} (hy : y ∈ C) (z : ℕ) (lo : z ≤ y) (hi : y ≤ z+width r K) : ¬F z := by
    intro p
    have x := p.2.1 y hy 0 (Nat.zero_le _)
    rw [zero_mul,add_zero,Nat.add_mul,one_mul] at x
    unfold away at x
    omega
  intro g test
  rcases test with aff|⟨a,ae,we⟩
  · have atGrid := sc.protects tp c.row c.base c.sep c.sites g
    rw [mh] at atGrid
    exact atGrid aff
  exact forcedFail kp zw (none a _ le_rfl (by omega)) (none ae) (none we _ le_rfl (by omega))

def safeSize (r N : ℕ) (M D : ℤ) (d : ℕ) := (magnify M D N+1)^d*unit r

lemma stepSize {r N m K d : ℕ} {M D : ℤ}
    (R : ℕ → ℕ) (eq : ∀ j, R j = safeSize r N M D j * (m+1)*K) :
    unit r*(m+1)*K ≤ R d ∧ magnify M D N * R d + K ≤ R (d+1) := by
  have h : unit r ≤ safeSize r N M D d :=
    Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have z := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (m+1) h)
  have size : unit r*(m+1)*K ≤ R d := by rw [eq d]; exact z
  have sm := basic r m K
  have next : R (d+1) = magnify M D N * R d + R d := by
    rw [eq d,eq (d+1)]
    unfold safeSize
    rw [pow_succ]
    ring
  exact ⟨size,by omega⟩

end GateWidth.TestPlan

open GateWidth.TestPlan in
open GateWidth.Sieve in
theorem op_3013_masked_post_obstruction (t N M r : ℕ) (tp : 0 < t) (mp : 2 ≤ M) :
    ∃ B : ℕ, ∀ K L : ℕ, 1 ≤ K → ∀ C : Finset ℕ, B*(C.card+1)*K ≤ L →
      ∀ g : Fin r → Mask, (∀ i, t*L ≤ (g i).δ+K ∧ (g i).δ ≤ t*L+K) →
      ∃ F : ℕ → Prop, (∀ a, ∃ v, a ≤ v ∧ v < a+B*(C.card+1)*K ∧ F v) ∧
        (∀ z, F z → clear N L K z ∧ ∀ c ∈ C, away z c K) ∧
        (∀ i, foil F (g i)) ∧ blocked F K t N L M C := by
  let D := (8*M)*(2*M).factorial
  have size : 8*M ≤ D := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have div : ∀ j : ℤ, 1 ≤ j → j ≤ 2*(M:ℤ) → j ∣ (D:ℤ) := by
    intro j one cap
    have hd := Nat.dvd_factorial (show 0 < j.toNat by omega) (show j.toNat ≤ 2*M by omega)
    have : (j.toNat:ℤ) ∣ (D:ℤ) := by
      exact_mod_cast (dvd_mul_of_dvd_right hd (8*M) : j.toNat ∣ D)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  let B := Size.bill M D N * safeSize r N M D r
  refine ⟨B,?_⟩
  intro K L kp C lb g budget
  let R := fun j => safeSize r N M D j * (C.card+1)*K
  let A := magnify M D N
  have big : 1 ≤ A := by unfold A magnify; omega
  have step (d : ℕ) : unit r*(C.card+1)*K ≤ R d ∧ A*R d+K ≤ R (d+1) :=
    stepSize (M:=M) (D:=D) (N:=N) R (fun _ => rfl)
  let U := fun d z => clear N L (R d) z ∧ spare C (t*L) d (width r K) z
  let V := fun d z => clear N L (A*R d) z ∧ spare C (t*L) d (width r K) z
  have sm := basic r C.card K
  have back (d i q : ℕ) (lo : t*L ≤ i+K) (hi : i ≤ t*L+K) (a : U (d+1) q) :
      V d q ∧ V d (q+i) := by
    have both := backClear a.1 lo hi (step d).2
    have sp := backSpare a.2 (δ:=i) (by omega) (by omega)
    exact ⟨⟨both.1,sp.1⟩,⟨both.2,sp.2⟩⟩
  have nest (d q : ℕ) (h : U (d+1) q) : U d q := by
    have p := (back d (t*L) q (by omega) (by omega) h).1
    have enough := Nat.le_mul_of_pos_left (R d) big
    refine ⟨?_,p.2⟩
    intro i hi
    have v := p.1 i hi
    unfold away at *
    omega
  obtain ⟨d,hd,X,Y,xc,yc,dis,good,cert⟩ := pin r g U V nest
    (fun j _ i q => back j _ q (budget i).1 (budget i).2)
  have cost : Size.bill M D N * R d ≤ B*(C.card+1)*K := by
    have h : safeSize r N M D d ≤ safeSize r N M D r :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd)
    unfold B R
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  have enough := (step d).1
  let s : Size := ⟨R d,M,D,by omega,by omega,by omega,div⟩
  obtain ⟨b,⟨site⟩⟩ := GateWidth.TestPlan.select s t N L tp (cost.trans lb)
  obtain ⟨F,off,on,support,frequent,guards⟩ :=
    assemble s b site tp kp hd (show s.M = M from rfl) C X Y xc yc dis enough good
  refine ⟨F,?_,?_,cert F support off on,guards⟩
  · intro u
    obtain ⟨v,lo,hi,hit⟩ := frequent u
    exact ⟨v,lo,hi.trans_le (Nat.add_le_add_left cost _),hit⟩
  intro z hz
  have sup : U d z := support z hz
  constructor
  · intro i hi
    have x := sup.1 i hi
    unfold away at *
    omega
  intro y hy
  have x := sup.2 y hy 0 (Nat.zero_le _)
  rw [zero_mul,add_zero,Nat.add_mul,one_mul] at x
  unfold away at *
  omega
