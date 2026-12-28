import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ReverseTrio
import AFTD.Kb.Tcs.Op3013FoldSchedule
import AFTD.Kb.Tcs.Op3013TimerRealization
import AFTD.Kb.Tcs.Op3013FoldPositions

/-!
# op_3013_three_timer_trail

Topic: automata   Node: 3da9c36061bb

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, the backwards construction on the actual word in the three timer argument. Uses op_3013_reverse_trio.

On a Boolean stream with a hit between R and T and no hit in the last G+m steps before T, three timers satisfying the reverse-trace conditions admit synchronized trajectories on [A,T] ending in the hot phase R mod m. Every site in [A,R) is a hit or cold for at least one timer. Assume A≤R, m and G positive, Cm≥4m and eight times three raised to floor(3(T−A)/G) below m/3.
-/

namespace GateWidth.Fold

open Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {A B K R T G E m p q C : ℕ} {z : ℕ → Bool} {σ : ℕ → ℕ → Bool → ℕ}

structure Trail (σ : ℕ → ℕ → Bool → ℕ) (z : ℕ → Bool) (R T m C L : ℕ)
    (a : ℕ → ℕ → ℕ) : Prop where
  good : ∀ h < 3, ∀ i, L ≤ i → i ≤ T → a h i < C*m
  step : ∀ h < 3, ∀ i, L ≤ i → i < T → a h (i+1) = σ h (a h i) (z i)
  label : ∀ h < 3, ∀ i, L ≤ i → i < T → z i=true →
    ∃ j < 3*m, a h (i+1) = σ h (m+j) true
  charge : ∀ i, L ≤ i → i < R → z i=true ∨ ∃ h < 3, m ≤ a h i
  finalHot : ∀ h < 3, ∀ i, T-m ≤ i → i ≤ T → a h i < m
  finish : ∀ h < 3, a h T=R%m

def possible (σ : ℕ → ℕ → Bool → ℕ) (z : ℕ → Bool) (A R T m G C p : ℕ) : Prop :=
  A ≤ p ∧ p < T-m ∧ z p=true ∧
  ∃ k : ℕ, ∃ x : ℕ → ℕ, ∃ a : ℕ → ℕ → ℕ, k*G + 3*p ≤ 3*T ∧
    (∀ h < 3, x h < 3*m) ∧
    (∀ h < 3, ∀ l < 3, circ m (x h/3) (x l/3)+8 ≤ 8*3^k) ∧
    (∀ h < 3, a h (p+1)=σ h (m+x h) true) ∧ Trail σ z R T m C (p+1) a

lemma moreBlank (σ : ℕ → Bool → ℕ) (m g x : ℕ) :
    afterLabel m σ (g+1) x=σ (afterLabel m σ g x) false := by
  unfold afterLabel
  rw [Function.iterate_succ_apply']

lemma lastPulse (tr : Trio m G C σ) (mp : 0 < m) (ap : A ≤ p) (rp : R ≤ p)
    (gap : p+G+m < T) (zp : z p=true) (free : ∀ i, p < i → i < T → z i=false) :
    possible σ z A R T m G C p := by
  let g := T-(p+1)
  let u := (R+m-g%m)%m
  have um : u < m := Nat.mod_lt _ mp
  have eq : (u+g)%m=R%m := by
    have := Nat.mod_lt g mp
    unfold u
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ g m]
    rw [show R+m-g%m+g%m=R+m by omega, Nat.add_mod_right]
  let a (h i : ℕ) := afterLabel m (σ h) (i-(p+1)) (3*u+1)
  refine ⟨ap,by omega,zp,0,(fun _ => 3*u+1),a,by omega,
    fun _ _ => by change 3*u+1<3*m; omega,?_,?_,?_⟩
  · intro h hh l hl
    simp [circ,Nat.dist]
  · intro h hh
    simp [a,afterLabel]
  refine ⟨fun h hh i _ _ => tr.bound h hh _ _ (by omega),?_,?_,?_,?_,?_⟩
  · intro h hh i l r
    unfold a
    rw [free i l r,show i+1-(p+1)=i-(p+1)+1 by omega,moreBlank]
  · intro h hh i l r hit
    exact False.elim ((by rw [free i l r] at hit; contradiction) : False)
  · intro i l r
    omega
  · intro h hh i l r
    unfold a
    rw [tr.last h hh _ _ (by omega) um]
    exact Nat.mod_lt _ mp
  intro h hh
  unfold a
  rw [tr.last h hh _ _ (by omega) um]
  exact eq

lemma prevPulse (tr : Trio m G C σ) (gp : 0 < G) (big : 8*3^(3*(T-A)/G) < m/3)
    (hp : possible σ z A R T m G C p) (aq : A ≤ q) (qp : q < p) (zq : z q=true)
    (free : ∀ i, q < i → i < p → z i=false) : possible σ z A R T m G C q := by
  obtain ⟨ap,pt,zp,k,y,a,cap,ya,near,atp,ok⟩ := hp
  let g := p-(q+1)
  have small : 8*3^k < m/3 := by
    have le : k ≤ 3*(T-A)/G := (Nat.le_div_iff_mul_le gp).mpr (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) big
  obtain ⟨x,xm,go,dist,h,hh,cold⟩ := tr.back g k y ya near small
  let b (l i : ℕ) := if i ≤ p then afterLabel m (σ l) (i-(q+1)) (x l) else a l i
  refine ⟨aq,by omega,zq,k+(if 3*g<G then 0 else 1),x,b,?_,xm,dist,?_,?_⟩
  · rw [Nat.add_mul]
    unfold g
    split <;> simp <;> omega
  · intro l hl
    simp [b,show q+1 ≤ p by omega,afterLabel]
  have enter (l : ℕ) (hl : l<3) : b l (p+1) = σ l (b l p) true := by
    simp only [b,if_neg (show ¬p+1 ≤ p by omega),if_pos le_rfl]
    exact (atp l hl).trans (go l hl).symm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro l hl i low hi
    unfold b
    split
    · exact tr.bound l hl _ _ (xm l hl)
    exact ok.good l hl _ (by omega) hi
  · intro l hl i low hi
    rcases lt_trichotomy i p with lt|eq|gt
    · simp only [b,if_pos lt.le,if_pos (show i+1 ≤ p by omega),free i low lt,
        show i+1-(q+1)=i-(q+1)+1 by omega,moreBlank]
    · rw [eq,zp,enter l hl]
    simp only [b,if_neg gt.not_ge,if_neg (show ¬i+1≤p by omega)]
    exact ok.step l hl i gt hi
  · intro l hl i low hi hit
    have ip : p ≤ i := by
      by_contra! le
      rw [free i low le] at hit
      contradiction
    simp only [b,if_neg (show ¬i+1≤p by omega)]
    rcases eq_or_lt_of_le ip with eq|lt
    · exact ⟨y l,ya l hl,by rw [←eq]; exact atp l hl⟩
    exact ok.label l hl i lt hi hit
  · intro i low hi
    rcases lt_trichotomy i p with lt|eq|gt
    · right
      refine ⟨h,hh,?_⟩
      rw [show b h i=afterLabel m (σ h) (i-(q+1)) (x h) by simp [b,lt.le]]
      exact cold _ (by unfold g; omega)
    · left
      rw [eq,zp]
    simpa only [b,if_neg gt.not_ge] using ok.charge i gt hi
  · intro l hl i low hi
    simp only [b,if_neg (show ¬i≤p by omega)]
    exact ok.finalHot l hl i low hi
  intro l hl
  simp only [b,if_neg (show ¬T≤p by omega)]
  exact ok.finish l hl

lemma startTrail (tr : Trio m G C σ) (wide : 4*m ≤ C*m)
    (hp : possible σ z A R T m G C p) (first : ∀ i, A ≤ i → i < p → z i=false) :
    ∃ a, Trail σ z R T m C A a := by
  obtain ⟨ap,pt,zp,k,y,a,cap,ya,near,atp,ok⟩ := hp
  let b (l i : ℕ) := if i ≤ p then m+y l else a l i
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · intro h hh i lo hi
    unfold b
    split
    · have := ya h hh
      omega
    exact ok.good h hh i (by omega) hi
  · intro h hh i lo hi
    rcases lt_trichotomy i p with lt|eq|gt
    · simp only [b,if_pos lt.le,if_pos (show i+1 ≤ p by omega),first i lo lt,
        tr.wait h hh _ (ya h hh)]
    · simp only [eq,b,zp,if_pos le_rfl,if_neg (show ¬p+1≤p by omega),atp h hh]
    simp only [b,if_neg gt.not_ge,if_neg (show ¬i+1≤p by omega)]
    exact ok.step h hh i gt hi
  · intro h hh i lo hi hit
    have ip : p ≤ i := by
      by_contra! le
      rw [first i lo le] at hit
      contradiction
    simp only [b,if_neg (show ¬i+1≤p by omega)]
    rcases eq_or_lt_of_le ip with eq|lt
    · exact ⟨y h,ya h hh,by rw [←eq]; exact atp h hh⟩
    exact ok.label h hh i lt hi hit
  · intro i lo hi
    by_cases early : i ≤ p
    · exact Or.inr ⟨0,by decide,by simp [b,early]⟩
    simpa only [b,if_neg early] using ok.charge i (by omega) hi
  · intro l hl i low hi
    simp only [b,if_neg (show ¬i≤p by omega)]
    exact ok.finalHot l hl i low hi
  intro l hl
  simp only [b,if_neg (show ¬T≤p by omega)]
  exact ok.finish l hl

end GateWidth.Fold

open GateWidth.Fold Finset in

theorem op_3013_three_timer_trail (σ : ℕ → ℕ → Bool → ℕ) (z : ℕ → Bool) (A R T m G C : ℕ)
    (tr : Trio m G C σ) (mp : 0 < m) (gp : 0 < G) (wide : 4*m ≤ C*m)
    (big : 8*3^(3*(T-A)/G) < m/3) (ar : A ≤ R)
    (hit : ∃ p, R ≤ p ∧ p < T ∧ z p=true)
    (clean : ∀ i, i < T → T-(G+m) ≤ i → z i=false) :
    ∃ a, Trail σ z R T m C A a := by
  classical
  have can : ∃ p, possible σ z A R T m G C p := by
    let S := (Ico R T).filter (fun i => z i=true)
    have some : S.Nonempty := by
      obtain ⟨p,rp,pt,zp⟩ := hit
      exact ⟨p,mem_filter.mpr ⟨mem_Ico.mpr ⟨rp,pt⟩,zp⟩⟩
    let p := S.max' some
    obtain ⟨mem,hp⟩ := mem_filter.mp (S.max'_mem some)
    obtain ⟨rp,pt⟩ := mem_Ico.mp mem
    have gap : p+G+m<T := by
      by_contra! le
      have last := clean p pt (by omega)
      change z p=true at hp
      rw [hp] at last
      contradiction
    refine ⟨p,lastPulse tr mp (ar.trans rp) rp gap hp ?_⟩
    intro i pi it
    apply Bool.eq_false_iff.mpr
    intro atI
    exact pi.not_ge (S.le_max' i (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,it⟩,atI⟩))
  let p := Nat.find can
  have hp : possible σ z A R T m G C p := Nat.find_spec can
  apply startTrail tr wide hp
  intro i ai ip
  apply Bool.eq_false_iff.mpr
  intro atI
  let S := (Ico A p).filter (fun j => z j=true)
  have some : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨ai,ip⟩,atI⟩⟩
  let q := S.max' some
  obtain ⟨mem,hq⟩ := mem_filter.mp (S.max'_mem some)
  obtain ⟨aq,qp⟩ := mem_Ico.mp mem
  apply Nat.find_min can qp
  apply prevPulse tr gp big hp aq qp hq
  intro j qj jp
  apply Bool.eq_false_iff.mpr
  intro atJ
  exact qj.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jp⟩,atJ⟩))
