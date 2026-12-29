import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainBandStep

/-!
# balanced_chain_scale_selection

Topic: combinatorics   Node: 1fa81bb6c4aa

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

Given positive integers C,E there is a finite bound M on all eleven positive integer scales in BCWindow.Scale. For any u>0 and any nonnegative nondecreasing functions g, ℓ, q, m(A,·) and w(H,·) bounded respectively by Cu, 8Cu, Cu, 6ACu and (2H+1)Cu, there is a choice under M satisfying the size requirements in Scale.valid and all six bounds on differences in Scale.gaps.
-/

namespace BCWindow

structure Scale where
  K : ℕ
  A : ℕ
  B : ℕ
  L : ℕ
  H : ℕ
  J : ℕ
  P₀ : ℕ
  R : ℕ
  D : ℕ
  A' : ℕ
  B' : ℕ

def Scale.bounded (s : Scale) (M : ℕ) : Prop :=
  s.K ≤ M ∧ s.A ≤ M ∧ s.B ≤ M ∧ s.L ≤ M ∧ s.H ≤ M ∧ s.J ≤ M ∧
  s.P₀ ≤ M ∧ s.R ≤ M ∧ s.D ≤ M ∧ s.A' ≤ M ∧ s.B' ≤ M

def Scale.valid (s : Scale) (C E : ℕ) : Prop :=
  0 < s.K ∧ 0 < s.A ∧ 0 < s.B ∧ 0 < s.L ∧ 0 < s.H ∧ 0 < s.J ∧
  0 < s.P₀ ∧ 0 < s.R ∧ 0 < s.D ∧ 0 < s.A' ∧ 0 < s.B' ∧
  4*s.K ≤ s.L ∧ s.L ≤ s.R ∧ 2*s.R ≤ s.D ∧
  E*C*(2*(s.K+2*s.L)+1)^2*(s.K+2*s.L) ≤ s.H ∧ E*C*(4*s.H+1) ≤ s.J ∧
  E*C*s.L*(s.L+1) ≤ s.A' ∧ E*8*C*(2*s.R)*(s.L+1) ≤ s.B' ∧
  E*289^s.H * (s.J*((2*s.R)*(2*s.R)+(2*s.D+1)*(s.J*(s.P₀*s.L)))*s.J) ≤ s.D*s.R

def Scale.gaps (s : Scale) (E : ℕ) (u : ℝ) (g ℓ q : ℕ → ℝ) (m w : ℕ → ℕ → ℝ) : Prop :=
  g (8*s.D) - g s.K ≤ u/E ∧
  ℓ (2*s.D) - ℓ (s.K/8) ≤ u/E ∧
  q s.A' - q s.A ≤ u/((E:ℝ)*s.K) ∧
  m s.A s.B' - m s.A s.B ≤ u/((E:ℝ)*s.K) ∧
  ℓ (2*s.D) - ℓ s.L ≤ u/((E:ℝ)*s.K*s.A*s.B) ∧
  w s.H (8*s.D) - w s.H s.P₀ ≤ u/E

def potential (b : ℝ) (f : ℕ → ℝ) : Prop :=
  Monotone f ∧ 0 ≤ f 0 ∧ ∀ i, f i ≤ b

namespace Select

structure Data (C : ℕ) where
  u : ℝ
  pos : 0 < u
  g : ℕ → ℝ
  ℓ : ℕ → ℝ
  q : ℕ → ℝ
  m : ℕ → ℕ → ℝ
  w : ℕ → ℕ → ℝ
  cg : potential (C*u) g
  cl : potential (8*(C:ℝ)*u) ℓ
  cq : potential (C*u) q
  cm : ∀ A : ℕ, potential (6*(A:ℝ)*C*u) (m A)
  cw : ∀ H : ℕ, potential ((2*(H:ℝ)+1)*C*u) (w H)

set_option maxHeartbeats 1500000 in
lemma windows (E H J P₀ L : ℕ) (lp : 0 < L) :
    ∃ R D : ℕ, L ≤ R ∧ 2*R ≤ D ∧
      E*289^H * (J*((2*R)*(2*R)+(2*D+1)*(J*(P₀*L)))*J) ≤ D*R := by
  let F := E*289^H*J*J
  let N := J*(P₀*L)
  obtain ⟨R,hr⟩ : ∃ R : ℕ, L + 6*F*N ≤ R := ⟨_,le_rfl⟩
  obtain ⟨D,hd⟩ : ∃ D : ℕ, 2*R + 8*F*R ≤ D := ⟨_,le_rfl⟩
  refine ⟨R,D,by omega,by omega,?_⟩
  have h1 := Nat.mul_le_mul_right R (show 8*F*R ≤ D by omega)
  have h2 := Nat.mul_le_mul_left D (show 6*F*N ≤ R by omega)
  have h3 : 2*D+1 ≤ 3*D := by omega
  have h4 : 2*(F*((2*R)*(2*R)+(2*D+1)*N)) ≤ 2*(D*R) := by
    calc
      _ ≤ 2*(F*((2*R)*(2*R)+(3*D)*N)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left F
          (Nat.add_le_add le_rfl (Nat.mul_le_mul_right N h3)))
      _ = 8*F*R*R + D*(6*F*N) := by ring
      _ ≤ D*R + D*R := Nat.add_le_add h1 h2
      _ = 2*(D*R) := by ring
  calc
    _ = F*((2*R)*(2*R)+(2*D+1)*N) := by dsimp only [F,N]; ring
    _ ≤ D*R := by omega

def cap (C E K L : ℕ) := E*C*(2*(K+2*L)+1)^2*(K+2*L)+1

def leaf (C E K A B L P₀ r : ℕ) : Prop :=
  ∃ s : Scale, s.bounded r ∧ s.valid C E ∧ s.K = K ∧ s.A = A ∧ s.B = B ∧
    s.L = L ∧ s.P₀ = P₀ ∧ s.H = cap C E K L

set_option maxHeartbeats 1500000 in
lemma make_leaf (C E K A B L P₀ t : ℕ) (kp : 0 < K) (ap : 0 < A) (bp : 0 < B)
    (kl : 4*K ≤ L) (pp : 0 < P₀) : ∃ r ≥ t, leaf C E K A B L P₀ r := by
  let H := cap C E K L
  let J := E*C*(4*H+1)+1
  have lp : 0 < L := by omega
  obtain ⟨R,D,lr,rd,bill⟩ := windows E H J P₀ L lp
  let A' := E*C*L*(L+1)+1
  let B' := E*8*C*(2*R)*(L+1)+1
  let s : Scale := ⟨K,A,B,L,H,J,P₀,R,D,A',B'⟩
  have val : s.valid C E :=
    ⟨kp,ap,bp,lp,Nat.succ_pos _,Nat.succ_pos _,pp,lp.trans_le lr,
     show 0 < D by omega,Nat.succ_pos _,Nat.succ_pos _,kl,lr,rd,
     Nat.le_succ _,Nat.le_succ _,Nat.le_succ _,Nat.le_succ _,bill⟩
  let r := t+K+A+B+L+H+J+P₀+R+D+A'+B'
  have bd : s.bounded r := by
    dsimp only [Scale.bounded,s,r]
    repeat' apply And.intro
    all_goals omega
  exact ⟨r,by dsimp only [r]; omega,s,bd,val,rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev Search {C : ℕ} (P : Data C → ℕ → Prop) :=
  BalancedChainBandSearch (fun _ _ => True) P

def Pick {C : ℕ} (l : ℕ) (T : ℝ) (f : Data C → ℕ → ℝ)
    (P : ℕ → Data C → ℕ → Prop) (d : Data C) (r : ℕ) : Prop :=
  ∃ a ≤ r, l ≤ a ∧ f d (8*r) - f d (a/8) ≤ d.u/T ∧ P a d r

set_option maxHeartbeats 1500000 in
lemma pick {C l : ℕ} {T : ℝ} {f : Data C → ℕ → ℝ} {P : ℕ → Data C → ℕ → Prop}
    (W : ℝ) (tp : 0 < T) (bound : ∀ d : Data C, potential (W*d.u) (f d))
    (child : ∀ a, l ≤ a → Search (P a)) : Search (Pick l T f P) := by
  have b : ∀ M (d : Data C), True → 0 < d.u ∧ Monotone (f d) ∧
      0 ≤ f d 0 ∧ f d (8*M) ≤ W*d.u :=
    fun M d _ => ⟨d.pos,(bound d).1,(bound d).2.1,(bound d).2.2 (8*M)⟩
  have h := balanced_chain_band_step (fun _ (_ : Data C) => True)
    (fun _ _ _ _ _ => trivial) (fun a => l ≤ a) (fun a => a/8) (fun r => 8*r)
    (fun _ _ h => Nat.mul_le_mul_left 8 h)
    (fun t => ⟨8*(t+l),by omega,by omega,by omega⟩)
    W T⁻¹ (inv_pos.mpr tp) (fun d => d.u) f b (fun d a r => P a d r) child
  refine balanced_chain_band_mono h ?_
  rintro d r ⟨a,ar,la,gap,res⟩
  refine ⟨a,ar,la,?_,res⟩
  rw [div_eq_mul_inv,mul_comm d.u]
  exact gap

def stages (C E : ℕ) : Data C → ℕ → Prop :=
  Pick (C := C) 16 E (fun d i => d.g i + d.ℓ i) (fun K =>
  Pick (C := C) 1 ((E:ℝ)*K) (fun d => d.q) (fun A =>
  Pick (C := C) 1 ((E:ℝ)*K) (fun d => d.m A) (fun B =>
  Pick (C := C) (4*K) ((E:ℝ)*K*A*B) (fun d => d.ℓ) (fun L =>
  Pick (C := C) 1 E (fun d => d.w (cap C E K L)) (fun P₀ _ r => leaf C E K A B L P₀ r)))))

set_option maxHeartbeats 2000000 in
lemma search (C E : ℕ) (ep : 0 < E) : Search (stages C E) := by
  unfold stages
  refine pick (9*(C:ℝ)) (by positivity) ?_ ?_
  · intro d
    refine ⟨fun i j h => add_le_add (d.cg.1 h) (d.cl.1 h),
      add_nonneg d.cg.2.1 d.cl.2.1,fun i => ?_⟩
    change d.g i + d.ℓ i ≤ 9*(C:ℝ)*d.u
    linarith only [d.cg.2.2 i,d.cl.2.2 i]
  intro K hk
  have kp : 0 < K := by omega
  refine pick C (by positivity) (fun d => d.cq) ?_
  intro A ha
  have ap : 0 < A := ha
  refine pick (6*(A:ℝ)*C) (by positivity) (fun d => d.cm A) ?_
  intro B hb
  have bp : 0 < B := hb
  refine pick (8*(C:ℝ)) (by positivity) (fun d => d.cl) ?_
  intro L hl
  refine pick ((2*(cap C E K L:ℝ)+1)*C) (by positivity)
    (fun d => d.cw (cap C E K L)) ?_
  intro P₀ hp
  apply balanced_chain_band_leaf
  intro t
  obtain ⟨r,tr,h⟩ := make_leaf C E K A B L P₀ t kp ap bp hl hp
  exact ⟨r,tr,fun _ _ => h⟩

set_option maxHeartbeats 2000000 in
lemma realize (C E M r : ℕ) (d : Data C) (rm : r ≤ M) (h : stages C E d r) :
    ∃ s : Scale, s.bounded M ∧ s.valid C E ∧ s.gaps E d.u d.g d.ℓ d.q d.m d.w := by
  rcases h with ⟨K,kr,hk,gk,A,ar,ha,gq,B,br,hb,gm,L,lr,hl,gl,P₀,pr,hp,gw,
    s,bd,val,ke,ae,be,le,pe,he⟩
  subst K A B L P₀
  change d.g (8*r) + d.ℓ (8*r) - (d.g (s.K/8) + d.ℓ (s.K/8)) ≤ d.u/E at gk
  change d.w (cap C E s.K s.L) (8*r) - d.w (cap C E s.K s.L) (s.P₀/8) ≤ d.u/E at gw
  rw [← he] at gw
  obtain ⟨k,a,b,l,hj,j,p,rr,dd,au,bu⟩ := bd
  have bm : s.bounded M :=
    ⟨k.trans rm,a.trans rm,b.trans rm,l.trans rm,hj.trans rm,j.trans rm,p.trans rm,
     rr.trans rm,dd.trans rm,au.trans rm,bu.trans rm⟩
  refine ⟨s,bm,val,?_,?_,?_,?_,?_,?_⟩
  · have h1 := d.cg.1 (show 8*s.D ≤ 8*r by omega)
    have h2 := d.cg.1 (show s.K/8 ≤ s.K by omega)
    have h3 := d.cl.1 (show s.K/8 ≤ 8*r by omega)
    linarith only [h1,h2,h3,gk]
  · have h1 := d.cl.1 (show 2*s.D ≤ 8*r by omega)
    have h2 := d.cg.1 (show s.K/8 ≤ 8*r by omega)
    linarith only [h1,h2,gk]
  · exact (sub_le_sub (d.cq.1 (show s.A' ≤ 8*r by omega))
      (d.cq.1 (show s.A/8 ≤ s.A by omega))).trans gq
  · exact (sub_le_sub ((d.cm s.A).1 (show s.B' ≤ 8*r by omega))
      ((d.cm s.A).1 (show s.B/8 ≤ s.B by omega))).trans gm
  · exact (sub_le_sub (d.cl.1 (show 2*s.D ≤ 8*r by omega))
      (d.cl.1 (show s.L/8 ≤ s.L by omega))).trans gl
  · exact (sub_le_sub ((d.cw s.H).1 (show 8*s.D ≤ 8*r by omega))
      ((d.cw s.H).1 (show s.P₀/8 ≤ s.P₀ by omega))).trans gw

end Select
end BCWindow

open BCWindow in
theorem balanced_chain_scale_selection (C E : ℕ) (_cp : 0 < C) (ep : 0 < E) :
    ∃ M ≥ 1, ∀ u : ℝ, 0 < u → ∀ (g ℓ q : ℕ → ℝ) (m w : ℕ → ℕ → ℝ),
      potential (C*u) g → potential (8*(C:ℝ)*u) ℓ → potential (C*u) q →
      (∀ A : ℕ, potential (6*(A:ℝ)*C*u) (m A)) →
      (∀ H : ℕ, potential ((2*(H:ℝ)+1)*C*u) (w H)) →
      ∃ s : Scale, s.bounded M ∧ s.valid C E ∧ s.gaps E u g ℓ q m w := by
  obtain ⟨M,lb,hm⟩ := Select.search C E ep 1
  refine ⟨M,lb,?_⟩
  intro u pos g ℓ q m w cg cl cq cm cw
  let d : Select.Data C := ⟨u,pos,g,ℓ,q,m,w,cg,cl,cq,cm,cw⟩
  obtain ⟨r,_,rm,h⟩ := hm d trivial
  exact Select.realize C E M r d rm h
