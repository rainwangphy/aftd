import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013NarrowPools
import AFTD.Kb.Tcs.Op3013NarrowLevels
import AFTD.Kb.Tcs.Op3013ThinGroupRule
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_linear_middle_tail_cover

Topic: automata   Node: fb3c49fd0214

Provenance: helper lemma. Remaining comparable lengths in OP-3013, arXiv:2612.05989 Section 5. A step in the short-tail reduction using the two-pass gate.

A positive constant C suffices for all finite alphabets, advancing counters f, natural letter labels t, and d<n to exclude by at most C n admissible languages every word satisfying Ready and the full base-cover path condition, with D positive, terminal label between r and d inclusive, and certified suffix length x=d−r with x<M≤4x for M=n−d−1.
-/

namespace GateWidth.Thin

variable {α : Type} {t : α → ℕ} {f : ℕ → α → ℕ}
variable {w : List α} {n d e r D : ℕ}
set_option maxHeartbeats 2200000

def Marker (t : α → ℕ) (w : List α) (d e y H : ℕ) :=
  ∃ p, ∃ hp : p < w.length, d < p ∧ 1 ≤ t w[p] ∧ y < t w[p]+2*H ∧
    t w[p] ≤ d ∧ p ≤ e+1+y+17*H

lemma base_bounds (u i k H : ℕ) (ui : u ≤ i) (ik : i < u+k) (hh : 1 ≤ H) :
    (base u H = 0 ∨ base u H+2*H ≤ i*H) ∧ i*H ≤ base u H+k*H+3*H := by
  have a : base u H = ((u-2)/2*2)*H := by unfold base; rw [Nat.mul_assoc]
  rw [a]
  constructor
  · by_cases z : (u-2)/2=0
    · left; rw [z]; ring
    right
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right H (by omega)
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right H (by omega)

lemma far_get (M B H k j h v i I u : ℕ)
    (m : d+1+M=n) (lev : Level M B H k j h v) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (rp : 1 ≤ r) (ry : r ≤ i*H) (yr : i*H < r+H)
    (par : I*(2*H)=i*H ∨ I*(2*H)=i*H+H)
    (ui : u ≤ i) (iu : i < u+k^8) (anchor : Marker t w d e (i*H) H)
    (data : FarData f t n d M B (base u H) H k h v w) :
    Tile t w d (i*H) H (e+1+i*H+M) h ∧
    Lattice t w d e (i*H) H h k (8*B) ∧ Lattice t w d e (I*(2*H)) (2*H) v k (8*B) := by
  have hh := lev.hh
  obtain ⟨lo,bnd⟩ := base_bounds _ _ _ _ ui iu hh
  have wr : base u H < r := by omega
  have tight : Tight t w d e (base u H) (arm (k^8) H) H := by
    obtain ⟨p,hp,dp,pt,yt,top,near⟩ := anchor
    unfold arm
    rw [Nat.add_mul]
    exact ⟨p,hp,dp,by omega,top,by omega,by omega⟩
  have fit : i*H+3*H ≤ base u H+extent (k^8) H := by unfold extent; rw [Nat.add_mul]; omega
  have dv : 2*H ∣ base u H := dvd_mul_left _ _
  have dv1 := Nat.dvd_trans lev.hd (dvd_mul_left H 2)
  have dh : h ∣ i*H-base u H :=
    Nat.dvd_sub (Nat.dvd_trans lev.hd (dvd_mul_left _ _)) (Nat.dvd_trans dv1 dv)
  have d2 : v ∣ I*(2*H)-base u H :=
    Nat.dvd_sub (Nat.dvd_trans lev.vd (dvd_mul_left _ _)) (Nat.dvd_trans lev.vd dv)
  have h1 := lev.hl
  have h2 := lev.vl
  refine ⟨data.1 e r D _ ready hw rt td tight wr ry yr (by omega) dh,?_,?_⟩
  · intro a ak
    rw [show e+1+i*H+8*B+8*H+a*(32*H) = e+1+i*H+(8*B+8*H+a*(32*H)) by omega]
    exact data.2.1 a ak e r D _ ready hw rt td tight wr ry yr (by omega) dh
  intro a ak
  rw [show e+1+I*(2*H)+8*B+8*(2*H)+a*(32*(2*H)) =
    e+1+I*(2*H)+(8*B+16*H+a*(64*H)) by ring]
  exact data.2.2 a ak e r D _ ready hw rt td tight wr (by omega) (by omega) (by omega) d2

lemma low_trigger (H k i u : ℕ) (hh : 1 ≤ H) (ui : u ≤ i) (iu : i < u+k)
    (ready : Ready f t w n d e r D) (cap : i*H+18*H ≤ d)
    (anchor : Marker t w d e (i*H) H) :
    ∃ p, trigger t w d (base u H+1) p ∧ p ≤ e+1+i*H+17*H ∧ e+1+i*H ≤ p+(k+4)*H := by
  obtain ⟨a,ha,da,pt,yt,top,near⟩ := anchor
  obtain ⟨lo,bnd⟩ := base_bounds _ _ _ _ ui iu hh
  obtain ⟨p,hp,dp,pa,wp,tp,no⟩ := first_low w t n d e (base u H+1) a ready.letters
    ha da ⟨by omega,by omega⟩
  refine ⟨p,⟨hp,dp,wp,by omega,?_⟩,by omega,by rw [Nat.add_mul]; omega⟩
  intro j hj dj jp h
  exact no j hj dj jp ⟨h.1,by omega⟩

lemma align_params (H k U p : ℕ) (hh : 1 ≤ H) (pp : p < U) (pu : U ≤ p+(k+4)*H) :
    ∃ a, 1 ≤ a ∧ a ≤ 128*H ∧
      ((k=1 ∨ U < p+64*H) ∧ p+a=U ∨
       64*H ≤ a ∧ p+a ≤ U ∧ 64*H ∣ U-(p+a) ∧ 2 ≤ k) := by
  by_cases sm : U < p+64*H
  · exact ⟨U-p,by omega,by omega,Or.inl ⟨Or.inr sm,by omega⟩⟩
  let v := U-p-64*H
  let j := v/(64*H)
  have jk : j*(64*H) ≤ v := Nat.div_mul_le_self v _
  have vj : v < j*(64*H)+64*H := by
    have a := Nat.lt_mul_div_succ v (show 0 < 64*H by omega)
    rwa [Nat.mul_comm,Nat.succ_mul] at a
  have kk : 2 ≤ k := by
    by_contra! no
    have := Nat.mul_le_mul_right H (show k+4 ≤ 5 by omega)
    omega
  unfold v at jk vj
  refine ⟨U-p-j*(64*H),by omega,by omega,Or.inr ⟨by omega,by omega,?_,kk⟩⟩
  exact ⟨j,by rw [Nat.mul_comm (64*H)]; omega⟩

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type} {t : α → ℕ} {f : ℕ → α → ℕ}
variable {w : List α} {n d e r D : ℕ}
set_option maxHeartbeats 3000000

def Previous (t : α → ℕ) (w : List α) (d e H k v I : ℕ) :=
  k=1 ∨ ∃ K, k ≤ 2*K ∧ Lattice t w d e (I*(2*H)) (2*H) v K 0

lemma parent_index (a b J k H : ℕ) (hh : 1 ≤ H) (hk : 1 ≤ k)
    (h : a+b+J*(64*H) ≤ (k+32)*H) : J ≤ k ∧ 2*J ≤ k := by
  have le : 64*J ≤ k+32 := by
    apply Nat.le_of_mul_le_mul_right _ hh
    rw [show 64*J*H=J*(64*H) by ring]
    omega
  omega

lemma advance (M B H k j h v i I : ℕ)
    (m : d+1+M=n) (lev : Level M B H k j h v) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (rp : 1 ≤ r) (ip : 1 ≤ i) (ry : r ≤ i*H) (yr : i*H < r+H)
    (par : I*(2*H)=i*H ∨ I*(2*H)=i*H+H) (half : I=(i+1)/2)
    (low : i*H+16*B ≤ d) (high : d ≤ i*H+2*M)
    (anchor : Marker t w d e (i*H) H) (prior : Previous t w d e H k v I)
    (far : FarPool f t n d M B H k h v w) (near : NearPool f t n d M B H k h v w) :
    Lattice t w d e (i*H) H h k 0 := by
  have hh := lev.hh
  have kp := lev.kp
  have hB : 256*H ≤ B := by
    refine le_trans ?_ lev.span
    have z := Nat.mul_le_mul_right H (show 1 ≤ k^8+68 by omega)
    rw [Nat.mul_assoc 256 (k^8+68)]
    omega
  obtain ⟨z,zi,iz,farD⟩ := far i low high
  obtain ⟨term,child,parent⟩ := far_get M B H k j h v i I z m lev ready hw rt td rp ry yr
    par zi iz anchor farD
  obtain ⟨u,ui,iu,late,pool⟩ := near i low high
  obtain ⟨p,tr,ptime,plag⟩ := low_trigger H k i u hh ui iu ready (by omega) anchor
  have early := late e r D i p ready ry (by omega) ui iu ip tr ptime term
  obtain ⟨a,ha,ha',modes⟩ := align_params H k (e+1+i*H) p hh early plag
  let b := 16*H+(I*(2*H)-i*H)
  have hb : b=16*H ∨ b=17*H := by unfold b; omega
  have eq : e+1+i*H+M=n+D+(i*H-r) := by have := ready.eqn; omega
  rw [eq] at term
  have get := pool e r D i I p a b
  have finish (T : ℕ) (tlim : T ≤ (k+32)*H) (J : ℕ) (jt : a+b+J*(64*H) ≤ T) :
      Tile t w d (I*(2*H)) (2*H) (e+1+i*H+8*B+b+J*(64*H)) v := by
    have jp := (parent_index a b J k H hh kp (jt.trans tlim)).1
    have hpar := parent J jp
    rw [show e+1+I*(2*H)+8*B+8*(2*H)+J*(32*(2*H)) =
        e+1+i*H+8*B+b+J*(64*H) by
          rw [show J*(32*(2*H))=J*(64*H) by ring]; unfold b; omega] at hpar
    exact hpar
  rcases modes with ⟨_,eq⟩|⟨al,ag,dv,kk⟩
  · exact get 0 ready ry (by omega) ui iu ip (by omega) (by omega) (by omega) tr ha ha' hb
      (Or.inl ⟨rfl,eq⟩) term child (finish _ (by omega))
  refine get ((k+32)*H) ready ry (by omega) ui iu ip (by omega) (by omega) (by omega)
    tr ha ha' hb (Or.inr ⟨rfl,al,ag,?_,dv,?_,?_⟩) term child (finish _ le_rfl)
  · rw [Nat.add_mul] at plag ⊢
    omega
  · intro less tile
    obtain ⟨q,hq,lq,uq,tq,dq⟩ := tile.1
    have jump := Nat.le_of_dvd (show 0 < e+1+i*H-(p+a) by omega) dv
    have dp := tr.choose_spec.1
    have bd := (ready.letters q hq).2
    have vl := lev.vl
    omega
  intro J jt
  obtain ⟨K,kK,old⟩ := prior.resolve_left (by omega)
  have jK := (parent_index a b J k H hh kp jt).2
  have site := old J (by omega)
  rw [show e+1+I*(2*H)+0+8*(2*H)+J*(32*(2*H)) =
      e+1+i*H+b+J*(64*H) by
        rw [show J*(32*(2*H))=J*(64*H) by ring]; unfold b; omega] at site
  exact site

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type} {t : α → ℕ} {f : ℕ → α → ℕ}
variable {w : List α} {n d e r D : ℕ}
set_option maxHeartbeats 2200000

def Top (f : ℕ → α → ℕ) (t : α → ℕ) (n d M H : ℕ) (w : List α) :=
  ∀ i, i*H ≤ d → d ≤ i*H+2*M → noLate f t n d (i*H) (i*H+1-H) M w

lemma top_cost (hf : ∀ q a, q+1 ≤ f q a) (hd : d < n) (M H : ℕ)
    (m : d+1+M=n) (hh : 1 ≤ H) (mh : M ≤ 2^49*H) :
    Forces f n d (2000000000000000*n) (Top f t n d M H) := by
  have each (j : ℕ) (_ : j < blockCount M 1 H) :=
    noLate_force f t n d (groupOf d 1 H j*H) (groupOf d 1 H j*H+1-H) M hd
      (by simpa only [groupOf,one_mul,mul_one] using
        le_trans (Nat.mul_le_mul_right H (Nat.sub_le (d/H) j)) (Nat.div_mul_le_self d H)) hf
  refine (Forces.ranged _ _ _ each).mono ?_ ?_
  · have bd : blockCount M 1 H ≤ 2000000000000000 := by
      unfold blockCount
      rw [one_mul]
      have h : 2*M/H < 2000000000000000-1 :=
        (Nat.div_lt_iff_lt_mul hh).mpr (by norm_num at mh ⊢; omega)
      omega
    exact Nat.mul_le_mul bd (by omega)
  intro w a i top near
  obtain ⟨j,jb,lt,gt⟩ := get_group d M H 1 i hh le_rfl top near
  rw [show i=groupOf d 1 H j by omega]
  exact a j jb

def Gather (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ) (w : List α) :=
  ∀ b, b+48 ≤ m →
    FarPool f t n d M (M/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w ∧
    NearPool f t n d M (M/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w

lemma collect (levels : AllLevels) (pool : PoolRule f t n d)
    (M m : ℕ) (mn : d+1+M=n) (mp : 2^m ≤ M) :
    Forces f n d (100000000000000000000*M) (Gather f t n d M m) := by
  let P (b : ℕ) (w : List α) := b+48 ≤ m →
    FarPool f t n d M (M/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w ∧
    NearPool f t n d M (M/512) (2^b) (2^dep m b) (hair m b) (hair m (b+1)) w
  have each (b : ℕ) (_ : b < m+1) : Forces f n d (1000000000000000*fee M m b) (P b) := by
    by_cases ok : b+48 ≤ m
    · exact (pool _ _ _ _ _ _ _ mn (levels _ _ _ mp ok)).mono le_rfl (fun _ h _ => h)
    exact Forces.pure (fun _ h => False.elim (ok h))
  refine (Forces.budget _ _ _ each).mono ?_ (fun _ h b hb => h b (by omega) hb)
  rw [← Finset.mul_sum]
  exact (Nat.mul_le_mul_left 1000000000000000 (fees M m)).trans (le_of_eq (by ring))

lemma descend (levels : AllLevels) (M m : ℕ) (mn : d+1+M=n) (mp : 2^m ≤ M)
    (large : 48 ≤ m) (rp : 1 ≤ r) (ready : Ready f t w n d e r D)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
    (mid : d-r < M ∧ M ≤ 4*(d-r)) (top : Top f t n d M (2^(m-48)) w)
    (oracle : Gather f t n d M m w) :
    Tile t w d r 1 (e+1+r+8) 1 := by
  have hr := ready.hr
  have eqn := ready.eqn
  have all (q b : ℕ) (eq : q+b+48=m) :
      let H := 2^b
      let i := (r-1)/H+1
      Lattice t w d e (i*H) H (hair m b) (2^dep m b) 0 := by
    induction q generalizing b with
    | _ =>
      let H := 2^b
      let i := (r-1)/H+1
      let I := (r-1)/(2*H)+1
      have lev := levels M m b mp (by omega)
      have hh : 1 ≤ H := lev.hh
      obtain ⟨⟨ry,yr⟩,par⟩ := half_ceil r H rp hh
      have hB : 256*H ≤ M/512 := by
        have z := Nat.mul_le_mul_right H (show 1 ≤ (2^dep m b)^8+68 by omega)
        refine le_trans ?_ lev.span
        rw [Nat.mul_assoc 256]
        unfold H at *
        omega
      have ip : 1 ≤ i := Nat.succ_pos _
      have jp : 1 ≤ I := Nat.succ_pos _
      change r ≤ i*H at ry
      change i*H < r+H at yr
      change I*(2*H)=i*H ∨ I*(2*H)=i*H+H at par
      have yy : i*H+16*(M/512) ≤ d := by omega
      have ii : I=(i+1)/2 := by
        unfold I i
        rw [Nat.mul_comm 2 H,← Nat.div_div_eq_div_mul]
        omega
      obtain ⟨far,near⟩ := oracle b (by omega)
      have applyAll := advance M (M/512) H (2^dep m b) (dep m b) (hair m b) (hair m (b+1))
        i I mn lev ready hw rt td rp ip ry yr par ii yy (by omega)
      refine applyAll ?_ ?_ far near
      all_goals first
      | exact Or.inl (by unfold dep; rw [show m-48-b=0 by omega]; simp)
      | (have meq : m-48=b := by omega
         rw [meq] at top
         change Top f t n d M H w at top
         have hy := Nat.mul_le_mul_right H ip
         obtain ⟨p,hp,dp,pt,tp,early,_⟩ := top i (by omega) (by omega) e r D (n+D) ready
           ry hw (by omega) (by omega) (by omega) (by omega) (by omega)
         exact ⟨p,hp,dp,by omega,by omega,by omega,by omega⟩)
      | (rename_i q ih
         have old := ih (b+1) (by omega)
         dsimp only at old
         rw [pow_succ' 2 b] at old
         change Lattice t w d e (I*(2*H)) (2*H) (hair m (b+1)) (2^dep m (b+1)) 0 at old
         first
         | exact Or.inr ⟨2^dep m (b+1),by
             rw [← pow_succ']
             apply Nat.pow_le_pow_right (by decide : 0 < 2)
             unfold dep
             omega,old⟩
         | have anchor := old 0 (Nat.zero_le _)
           obtain ⟨p,hp,le,gt,pt,td'⟩ := anchor.1
           simp only [zero_mul,add_zero] at le gt
           have low := Nat.mul_le_mul_right (2*H) jp
           have vp := lev.vl
           change hair m (b+1) ≤ 2*H at vp
           exact ⟨p,hp,by omega,by omega,by omega,td',by omega⟩)
  have v := all (m-48) 0 (by omega)
  dsimp only at v
  have hit := v 0 (Nat.zero_le _)
  simpa only [hair,Nat.zero_sub,pow_zero,Nat.div_one,Nat.sub_add_cancel rp,Nat.zero_mul,
    Nat.add_zero,Nat.mul_one] using hit

end GateWidth.Thin

theorem op_3013_linear_middle_tail_cover :
    ∃ C : ℕ, 0 < C ∧ ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
      GateWidth.Forces f n d (C*n) (GateWidth.Cycle.Test f t n d
        (fun _ r _ => d-r < n-(d+1) ∧ n-(d+1) ≤ 4*(d-r))) := by
  refine ⟨200000000000000000000,by decide,?_⟩
  intro α _ f t n d hd hf
  let M := n-(d+1)
  let m := Nat.log 2 M
  have mn : d+1+M=n := by unfold M; omega
  have one (r : ℕ) (_ : r < d+1) :=
    GateWidth.noLate_force f t n d r r 8 hd (by omega) hf
  have few (a : ℕ) (_ : a < 2^48) :=
    GateWidth.noLate_force f t n d (d-a) (d-a) M hd (by omega) hf
  have zero := GateWidth.noLate_force f t n d 0 0 M hd (Nat.zero_le _) hf
  have basic := (GateWidth.Forces.ranged _ _ _ one).joint
    ((GateWidth.Forces.ranged _ _ _ few).joint zero)
  have all := GateWidth.Thin.collect op_3013_narrow_levels (op_3013_narrow_pools f t n d hd hf)
  have lateBad {w : List α} {e r D : ℕ} (ready : GateWidth.Ready f t w n d e r D)
      (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d)
      (nl : GateWidth.noLate f t n d r r M w) : False := by
    have eq := ready.eqn
    obtain ⟨_,_,_,_,_,_,_⟩ := nl e r D (n+D) ready le_rfl hw (by omega)
      rt (by omega) (by omega) (by omega)
    omega
  by_cases small : M < 2^48
  · refine basic.mono (by norm_num; omega) ?_
    intro w ok e r D ready _ _ hw rt td mid
    have hr := ready.hr
    apply lateBad ready hw rt td
    simpa only [Nat.sub_sub_self hr] using ok.2.1 (d-r) (by omega)
  have mp : 2^m ≤ M := Nat.pow_log_le_self 2 (by omega)
  have large : 48 ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr
    (Nat.le_of_not_gt small)
  have upper : M ≤ 2^49*2^(m-48) := by
    rw [← pow_add,show 49+(m-48)=m+1 by omega]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have top := GateWidth.Thin.top_cost (t:=t) hf hd M _ mn (Nat.two_pow_pos _) upper
  refine (basic.joint (top.joint (all M m mn mp))).mono (by norm_num; omega) ?_
  intro w o e r D ready _ _ hw rt td mid
  by_cases rp : r=0
  · subst r
    exact lateBad ready hw rt td o.1.2.2
  have hit := GateWidth.Thin.descend op_3013_narrow_levels M m mn mp large (by omega)
    ready hw rt td mid o.2.1 o.2.2
  have eq := ready.eqn
  obtain ⟨q,hq,lo,hi,rt',td'⟩ := hit.1
  obtain ⟨_,_,_,_,_,_,_⟩ := o.1.1 r (Nat.lt_succ_of_le ready.hr) e r D q ready le_rfl
    hq (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
