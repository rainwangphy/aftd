import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BackwardGapCover
import AFTD.Kb.Tcs.Op3013UnanchoredGapRule
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_slope_contraction

Topic: automata   Node: e87b597f8e67

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See the adjacent tie in experiment 85949, the correction in 85952 and backward.md.

At each positive denominator a and interior cut B with X+E+(a+1)(E+1)≤B, B+E≤n and d+2+2(n−X+E)≤n, a family of at most 38(n−X+E+1)+16(E+1) admissible tests enforces a strict contraction. For Ready words with e≤E, d−r≥3, F at n+D and its opposite at n+e, use either polarity G that does not hold at both B−a(e+1) and the next position. There are consecutive G hits s<v in [X,B+2e) whose first hits p,q at or after s−e,v−e satisfy p≤q≤s and a(q−p)<v−s.
-/

namespace GateWidth.Backward
open GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {F : α → Prop} {t : α → ℕ}
variable {n d J e r D p u E a B s v q X z : ℕ} {w : List α}
set_option maxHeartbeats 2400000

lemma noOrdinary (check : probes f F n d J B 1 w)
    (ready : Ready f t w n d e r D) (spare : 1 < d-r)
    (left : d+2+(n-J) ≤ J) (endRoom : J+3 ≤ n)
    (l : First w F J p) (timed : p=J+e) : False := by
  have hf := ready.hf
  let g := Twin.Meter.mk f F n d J 1 3 0
  have ok : g.Ok := by constructor  <;> dsimp [g,Twin.Meter.Z]  <;> first | exact hf | omega
  exact g.pass ok ready spare (g.front ok ready) l (by dsimp [g]; omega)
    (by dsimp [g]; omega) (by dsimp [g]; omega) (check.1 ok)

lemma noLanding (check : probes f F n d J B 1 w)
    (ready : Ready f t w n d e r D) (spare : 1 < d-r)
    (left : d+2+(n-J) ≤ J) (endRoom : J+3 ≤ n)
    (l : First w F J p) (prev : First w F (s+1) u) (timed : u=J+e)
    (old : p ≤ s) (gap : s+1 < u) (fit : B ≤ n-J) (low : s < p+B) (up : p+B ≤ u) : False := by
  have jp := l.le
  have uw := prev.lt
  have hf := ready.hf
  let c := if (u-(p+B))%2 ≠ (p-J)%2 then 1 else if p+B < u then 2 else 0
  have cc : c < 3 := by unfold c; split_ifs  <;> omega
  let δ := B+c-1
  have prop : s < p+δ ∧ p+δ ≤ u ∧ (u-(p+δ))%2≠(p-J)%2 ∧
      1 ≤ δ ∧ d+1+δ ≤ J := by
    unfold δ c
    split_ifs  <;> omega
  have fin : First w F (p+δ) u :=
    ⟨by omega,uw,prev.hit,fun i hi a b => prev.prior i hi (by omega) b⟩
  have init : First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,by intros; omega⟩
  let g := Plan.mk f (fun _ => True) F n d (d+1) J δ ((p-J)%2)
  have ok : g.Ok := by constructor  <;> dsimp [g]  <;> first | exact hf | omega
  have first := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) l
  have chk := check.2 0 (by decide) c cc ((p-J)%2) (by omega)
  rw [Nat.zero_mul,Nat.sub_zero] at chk
  exact g.two ok ready (by dsimp [g]; omega) (by dsimp [g]; omega) l fin rfl
    prop.2.2.1 timed first (chk ok)

lemma quotient_drop {i j : ℕ} (pos : 0 < a) (ij : i < j)
    (hi : p+(B-i)/a > s) (lo : q+(B-j)/a ≤ s) :
    a*(q-p) < j-i := by
  by_cases qp : q ≤ p
  · rw [Nat.sub_eq_zero_of_le qp,Nat.mul_zero]; omega
  have gap : q-p+1+(B-j)/a  ≤  (B-i)/a := by omega
  have h := (Nat.le_div_iff_mul_le pos).mp gap
  have z := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((B-j)/a))
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (q-p)] at h
  rw [Nat.succ_mul] at z
  omega

lemma tie {i : ℕ} (pos : 0 < a) (hi : e < (B-i)/a) (lo : (B-(i+1))/a ≤ e) :
    i=B-a*(e+1) := by
  have h := (Nat.le_div_iff_mul_le pos).mp (show e+1 ≤ (B-i)/a by omega)
  have l := (Nat.div_lt_iff_lt_mul pos).mp (show (B-(i+1))/a < e+1 by omega)
  rw [Nat.mul_comm a]
  have : 0 < (e+1)*a := Nat.mul_pos (Nat.succ_pos e) pos
  omega

def squeeze (F : α → Prop) (w : List α) (B X a e : ℕ) :=
  ∃ s v p q, X ≤ s ∧ s < v ∧ v < B+2*e ∧
    First w F s s ∧ First w F (s+1) v ∧
    First w F (s-e) p ∧ First w F (v-e) q ∧
    p ≤ q ∧ q ≤ s ∧ s < p+(B-(s-e))/a ∧ q+(B-(v-e))/a ≤ v ∧
    (a*(q-p) < v-s ∨ (v=s+1 ∧ p=B-a*(e+1) ∧ q=p+1 ∧ s=p+e))

lemma squeezed (check : probes f F n d (v-e) ((B-(v-e))/a) 1 w)
    (ready : Ready f t w n d e r D) (spare : 1 < d-r) (pos : 0 < a)
    (left : d+2+(n-(v-e)) ≤ v-e) (jn : v-e+3 ≤ n) (bn : B ≤ n)
    (xs : X ≤ s) (es : e ≤ s) (hit : First w F s s) (nextHit : First w F (s+1) v)
    (h₁ : First w F (s-e) p) (h₂ : First w F (v-e) q)
    (early : s < p+(B-(s-e))/a) (late : q+(B-(v-e))/a ≤ v) : squeeze F w B X a e := by
  have sv := nextHit.le
  have pq : p ≤ q := le_of_not_gt fun h => h₁.prior q h₂.lt (by have := h₂.le; omega) h h₂.hit
  have qv : q < v := lt_of_le_of_ne (le_trans (Nat.le_add_right _ _) late)
    (fun eq => noOrdinary check ready spare left jn h₂ (by omega))
  have qs : q ≤ s := le_of_not_gt fun h => nextHit.prior q h₂.lt h qv h₂.hit
  have ps : p ≤ s := by omega
  have je := h₂.le
  have small : s-e < B := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,Nat.zero_div] at early
    omega
  refine ⟨s,v,p,q,xs,by omega,by omega,hit,nextHit,h₁,h₂,pq,qs,early,late,?_⟩
  by_cases low : q+(B-(v-e))/a ≤ s
  · exact Or.inl (by
      have := quotient_drop pos (show s-e < v-e by omega) early low
      rwa [show v-e-(s-e)=v-s by omega] at this)
  have adj : v=s+1 := by
    by_contra bad
    exact noLanding check ready spare left jn h₂ nextHit (by omega) qs (by omega)
      ((Nat.div_le_self _ _).trans (by omega)) (by omega) late
  by_cases eq : p=q
  · left; rw [eq,Nat.sub_self,Nat.mul_zero]; omega
  have l := h₁.le
  have ip : p=s-e := le_antisymm (le_of_not_gt fun h =>
    h₂.prior p h₁.lt (by omega) (by omega) h₁.hit) l
  have iq : q=v-e := by
    have di : (B-(s-e))/a ≤ (B-(v-e))/a+1 := by
      have up := (Nat.div_lt_iff_lt_mul pos).mp (show (B-(v-e))/a < (B-(v-e))/a + 1 by omega)
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [Nat.succ_mul ((B-(v-e))/a+1)]
      omega
    omega
  have atie := tie (B:=B) (i:=s-e) (e:=e) pos (by omega) (by
    rw [show s-e+1=v-e by omega]; omega)
  exact Or.inr ⟨adj,ip.trans atie,by omega,by omega⟩

lemma edge (P : ℕ → Prop) (hu : u < w.length) (fu : F w[u]) (no : ¬P u)
    (uz : u ≤ z) (hz : z < w.length) (fz : F w[z]) (yes : P z) :
    ∃ s v, u ≤ s ∧ v ≤ z ∧ First w F s s ∧ First w F (s+1) v ∧ ¬P s ∧ P v := by
  classical
  let S := (Finset.range (z+1)).filter fun i => (∃ hi : i < w.length, F w[i]) ∧ ¬P i
  have mem (i : ℕ) : i∈S ↔ i < z+1 ∧ (∃ hi : i < w.length, F w[i]) ∧ ¬P i := by
    simp [S]
  have has : u∈S := (mem u).mpr ⟨by omega,⟨hu,fu⟩,no⟩
  have ne : S.Nonempty := ⟨u,has⟩
  let s := S.max' ne
  have us : u ≤ s := Finset.le_max' S u has
  obtain ⟨sz,⟨hs,fs⟩,ns⟩ := (mem s).mp (S.max'_mem ne)
  have sz' : s+1 ≤ z := by
    by_contra! bad
    exact ns (by rwa [show s=z by omega])
  obtain ⟨v,vz,nextHit⟩ := find_first w F (s+1) z sz' hz fz
  refine ⟨s,v,us,vz,⟨le_rfl,hs,fs,by intros; omega⟩,nextHit,ns,?_⟩
  by_contra h
  have vs : v ≤ s := Finset.le_max' S v ((mem v).mpr ⟨by omega,⟨nextHit.lt,nextHit.hit⟩,h⟩)
  have := nextHit.le
  omega

lemma contract (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E a X B : ℕ)
    (pos : 0 < a) (cut : X+E+(a+1)*(E+1) ≤ B) (bn : B ≤ n)
    (room : d+2+2*(n-X+E) ≤ n) :
    Forces f n d ((n-X+E+1)*19) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e ≤ E → 1 < d-r →
      ∀ z, ∀ hz : z < w.length, B+e ≤ z → z+3 ≤ n+e → F w[z] → squeeze F w B X a e) := by
  have rules := Forces.ranged (n-X+E+1) 19
    (fun i => probes f F n d (n-i) ((B-(n-i))/a) 1)
    (fun _ _ => price _ _ _ _ _ _ _)
  refine rules.mono le_rfl ?_
  intro w tests e r D ready small spare z hz bz zn hit
  have tests' (J : ℕ) (xj : X ≤ J+e) (jn : J ≤ n) :
      probes f F n d J ((B-J)/a) 1 w := by
    have h := tests (n-J) (by omega)
    rwa [show n-(n-J)=J by omega] at h
  obtain ⟨u,uz,start⟩ := find_first w F X z (by omega) hz hit
  have xu := start.le
  have early : u < X+e := by
    by_contra! high
    have l : First w F (u-e) u :=
      ⟨by omega,start.lt,start.hit,fun i hi a b => start.prior i hi (by omega) b⟩
    exact noOrdinary (tests' (u-e) (by omega) (by omega)) ready spare (by omega)
      (by omega) l (by omega)
  let P := fun i => ∃ p, First w F (i-e) p ∧ p+(B-(i-e))/a ≤ i
  have neg : ¬P u := by
    rintro ⟨p,l,h⟩
    have ep : e+1 ≤ (B-(u-e))/a := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      have big := Nat.mul_le_mul (show a ≤ a+1 by omega) (show e+1 ≤ E+1 by omega)
      omega
    have := l.le
    omega
  have goal : P z := by
    obtain ⟨p,pz,l⟩ := find_first w F (z-e) z (by omega) hz hit
    exact ⟨p,l,by rw [Nat.sub_eq_zero_of_le (show B ≤ z-e by omega),Nat.zero_div]; omega⟩
  obtain ⟨s,v,us,vz,atS,atV,high,⟨q,afterV,lo⟩⟩ :=
    edge P start.lt start.hit neg uz hz hit goal
  have sv := atV.le
  obtain ⟨p,_,afterS⟩ := find_first w F (s-e) s (by omega) atS.lt atS.hit
  have hi : s < p+(B-(s-e))/a := lt_of_not_ge fun h => high ⟨p,afterS,h⟩
  exact squeezed (tests' (v-e) (by omega) (by omega)) ready spare pos (by omega)
    (by omega) bn (by omega) (by omega) atS atV afterS afterV hi lo

end GateWidth.Backward

open GateWidth GateWidth.Backward GateWidth.Anchor in
theorem op_3013_slope_contraction {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F : α → Prop) (n d E a X B : ℕ)
    (pos : 0 < a) (cut : X+E+(a+1)*(E+1) ≤ B) (bn : B+E ≤ n)
    (room : d+2+2*(n-X+E) ≤ n) :
    Forces f n d (38*(n-X+E+1)+16*(E+1)) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e ≤ E → 3 ≤ d-r →
      ∀ he : n+e < w.length, ¬F w[n+e] →
      ∀ ht : n+D < w.length, F w[n+D] →
      ∀ G : α → Prop, G=F ∨ G=(fun b => ¬F b) →
      (∀ h : B-a*(e+1) < w.length, ∀ h' : B-a*(e+1)+1 < w.length,
        ¬(G w[B-a*(e+1)] ∧ G w[B-a*(e+1)+1])) →
      ∃ s v p q, X ≤ s ∧ s < v ∧ v < B+2*e ∧
        First w G s s ∧ First w G (s+1) v ∧
        First w G (s-e) p ∧ First w G (v-e) q ∧
        p ≤ q ∧ q ≤ s ∧ s < p+(B-(s-e))/a ∧ q+(B-(v-e))/a ≤ v ∧ a*(q-p) < v-s) := by
  let H := fun b => ¬F b
  have both := (Backward.contract f t F n d E a X B pos cut (by omega) room).joint
    (Backward.contract f t H n d E a X B pos cut (by omega) room)
  have init := op_3013_unanchored_gap_rule f t F n d E 1 (by omega) (by omega)
  refine (both.joint init).mono (by omega) ?_
  rintro w ⟨⟨yes,no⟩,early⟩ e r D ready small spare he miss ht hit G hg sep
  obtain ⟨u,p,first,_,gap,_⟩ := early e r D ready small (by omega) he miss ht hit
  have eq := ready.eqn
  have hn : n < w.length := by omega
  have free : H w[n] := first.prior n hn le_rfl (by omega)
  have h : squeeze G w B X a e := by
    rcases hg with rfl | rfl
    · exact yes e r D ready small (by omega) (n+D) ht (by omega) (by omega) hit
    · exact no e r D ready small (by omega) n hn (by omega) (by omega) free
  obtain ⟨s,v,p,q,xs,sv,vb,atS,atV,afterS,afterV,pq,qs,lo,hi,which⟩ := h
  refine ⟨s,v,p,q,xs,sv,vb,atS,atV,afterS,afterV,pq,qs,lo,hi,?_⟩
  rcases which with less | ⟨_,hp,hq,_⟩
  · exact less
  · subst q
    subst p
    exact False.elim (sep afterS.lt afterV.lt ⟨afterS.hit,afterV.hit⟩)
