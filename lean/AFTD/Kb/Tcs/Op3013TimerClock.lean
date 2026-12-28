import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BlockConcentration
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013ShiftedMasks
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013AlternatingGapConcentration
import AFTD.Kb.Tcs.Op3013ReverseBatches
import AFTD.Kb.Tcs.Op3013PhaseEncodedClock

/-!
# op_3013_timer_clock

Topic: automata   Node: a8a6a759db77

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiments 87618 and 87684. Extension of op_3013_phase_encoded_clock for the three timers with long explicit transients.

Allow cold modes to become hot on a blank and each launch to start in a different trajectory. Assume the later of neighboring launches is cold or agrees with the earlier at shared times. If each launch starts below Lm, finishes hot at residue R mod m and is hot for the last m steps, the price is 2LKB+20(E+1) to force the terminal blank interval and fewer than e hits or cold sites for the first launch. The full number Cm of modes enters only the reserve inequality.
-/

namespace GateWidth.PhaseTest
open GateWidth.Alternate Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {α : Type} {A B K R n d Q H u j i c s p q k m e r D T x E C ρ : ℕ}
    {f : ℕ → α → ℕ} {z : ℕ → Bool} {t : α → ℕ} {b : α → Bool} {w : List α}
    {a : ℕ → ℕ} {σ : ℕ → α → ℕ}


variable {L : ℕ} {c : ℕ → ℕ → ℕ}

structure Coupling (σ : ℕ → α → ℕ) (w : List α) (A B K R T m C L : ℕ)
    (c : ℕ → ℕ → ℕ) : Prop where
  paths : ∀ j < K, Path σ w (A+j*B) T m C (c j)
  launch : ∀ j < K, c j (A+j*B) < L*m
  same : ∀ j < K, ∀ i, A+(j+1)*B ≤ i → i < T → m ≤ c (j+1) i ∨ c (j+1) i=c j i
  finalHot : ∀ j < K, ∀ i, T-m ≤ i → i ≤ T → c j i < m
  finish : ∀ j < K, c j T=R%m

lemma coupledSteps (mp : 0 < m) (mb : m ∣ B) (bp : 0<B) (z : ℕ → Bool) (k i : ℕ)
    (path : Coupling σ w A B K R T m C L c) (kk : k<K) (ti : i ≤ T) :
    value z (c (k+1)) m A B (A+(k+1)*B) i ≤ value z (c k) m A B (A+k*B) i+B := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    specialize ih (by omega)
    by_cases low : i<A+k*B
    · rw [early _ _ _ _ (by rw [Nat.succ_mul]; omega : i+1 ≤ A+(k+1)*B),
        early _ _ _ _ (show i+1≤A+k*B by omega)]
      omega
    have old := keeps (m:=m) bp z (c k) (A:=A) (K:=k) rfl (Nat.le_of_not_gt low)
    by_cases high : i < A+(k+1)*B
    · rw [early _ _ _ _ (show i+1 ≤ A+(k+1)*B by omega)]
      have now := keeps (m:=m) bp z (c k) (A:=A) (K:=k) rfl (show A+k*B ≤ i+1 by omega)
      rw [Nat.succ_mul] at high
      omega
    have step : base A B (value z (c (k+1)) m A B (A+(k+1)*B) i) ≤
        base A B (value z (c k) m A B (A+k*B) i)+B := by
      have le : value z (c (k+1)) m A B (A+(k+1)*B) i - A ≤ value z (c k) m A B (A+k*B) i-A+B := by omega
      have lim := Nat.div_le_div_right (c:=B) le
      rw [Nat.add_div_right _ bp] at lim
      have mm := Nat.mul_le_mul_right B lim
      rw [Nat.succ_mul ((value z (c k) m A B (A+k*B) i-A)/B) B] at mm
      unfold base
      omega
    simp only [value,if_neg high,if_neg low]
    cases z i
    · simp only [Bool.false_eq_true,↓reduceIte]
      rcases path.same k kk i (by omega) ti with cold|same
      · have := Nat.mod_lt (value z (c (k+1)) m A B (A+(k+1)*B) i) mp
        split_ifs <;> omega
      rw [same]
      exact sameStep mp mb ih _
    exact step

lemma coupledCross (mp : 0 < m) (mb : m ∣ B) (bp : 0<B) (eq : R=A+K*B) (lo : R ≤ T)
    (path : Coupling σ w A B K R T m C L c) (many : T+B ≤ R+loss z (c 0) m A T) :
    ∃ j < K, R ≤ value z (c j) m A B (A+j*B) T+B ∧ value z (c j) m A B (A+j*B) T < R := by
  have atK := keeps (m:=m) bp z (c K) eq lo
  have ex : ∃ j, R ≤ value z (c j) m A B (A+j*B) T+B := ⟨K,by rw [← eq]; omega⟩
  let j := Nat.find ex
  have jk : j ≤ K := Nat.find_min' ex (by rw [← eq]; omega)
  have lt : value z (c j) m A B (A+j*B) T < R := by
    by_cases zero : j=0
    · have := account (m:=m) mp bp z (c 0) (by omega : A ≤ T)
      rw [zero,zero_mul,add_zero]
      omega
    have minj : ¬R ≤ value z (c (j-1)) m A B (A+(j-1)*B) T+B :=
      Nat.find_min ex (show j-1<j by omega)
    have bound := coupledSteps mp mb bp z (j-1) T path (by omega) le_rfl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at bound
    omega
  refine ⟨j,?_,Nat.find_spec ex,lt⟩
  by_contra! le
  have same : j=K := by omega
  rw [same,←eq] at lt
  omega

lemma warmSynced (mp : 0 < m) (hotstep : ∀ j x, j < m → b x=false → σ j x=(j+1)%m) (path : Path σ w Q T m C a)
    (qi : Q ≤ T-m) (tm : m ≤ T) (wt : T ≤ w.length)
    (blank : ∀ i, ∀ hi : i<w.length, T-m ≤ i → i<T → b w[i]=false)
    (hot : ∀ i, T-m ≤ i → i ≤ T → a i < m) :
    a T=value (bits b w) a m A B Q T % m := by
  let P := T-m
  have pt : P+m=T := by unfold P; omega
  let v := value (bits b w) a m A B Q
  have useA (i : ℕ) (l : P ≤ i) (h : i<T) :
      a i < m ∧ a (i+1)=(a i+1)%m := by
    exact ⟨hot i l h.le,(path.next _ (by omega) (by omega) h).trans
      (hotstep _ _ (hot i l h.le) (blank _ _ l h))⟩
  have stepV (i : ℕ) (l : P ≤ i) (h : i<T) :
      v (i+1) = if a i=v i%m then v i+1 else v i := by
    have hi : i<w.length := by omega
    unfold v
    rw [value]
    simp [bits,hi,blank _ hi l h,show ¬ (i < Q) by omega]
  have go (i : ℕ) (l : P ≤ i) (h : i<T) (eq : a i=v i%m) :
      a (i+1)=v (i+1)%m := by
    rw [(useA i l h).2,stepV i l h,if_pos eq,eq,Nat.mod_add_mod]
  by_contra ne
  change a T ≠ v T%m at ne
  have bad (j : ℕ) (jl : P ≤ j) (jt : j ≤ T) : a j ≠ v j%m := by
    intro eq
    apply ne
    suffices ∀ i, j ≤ i → i ≤ T → a i=v i%m from this T jt le_rfl
    intro i ji it
    induction i,ji using Nat.le_induction with
    | base => exact eq
    | succ i ji ih => exact go i (by omega) (by omega) (ih (by omega))
  have init := (useA P le_rfl (by omega)).1
  have fixed (i : ℕ) (h : i ≤ m) : v (P+i)=v P ∧ a (P+i)=(a P+i)%m := by
    induction i with
    | zero => simp [Nat.mod_eq_of_lt init]
    | succ i ih =>
      obtain ⟨x,y⟩ := ih (by omega)
      rw [←Nat.add_assoc,stepV _ (by omega) (by omega),if_neg (bad _ (by omega) (by omega)),
        x,(useA (P+i) (by omega) (by omega)).2,y,Nat.mod_add_mod,Nat.add_assoc]
      exact ⟨rfl,rfl⟩
  let c := (v P%m + m-a P)%m
  have := Nat.mod_lt (v P%m+m-a P) mp
  obtain ⟨x,y⟩ := fixed c (by unfold c; omega)
  apply bad (P+c) (by omega) (by unfold c; omega)
  rw [x,y]
  unfold c
  rw [Nat.add_mod_mod,show a P+(v P%m+m-a P)=v P%m+m by omega,Nat.add_mod_right,Nat.mod_mod]


lemma warmRaw (path : Path σ w Q T m C a)
    (h : ρ ≤ value (bits b w) a m A B Q i) (_aq : A ≤ Q) (lo : Q ≤ i)
    (it : i < T) (hi : i < w.length) :
    raw b σ A B Q ρ m x (storeAt m ρ (value (bits b w) a m A B Q i) (a i)) w[i] =
      storeAt m ρ (value (bits b w) a m A B Q (i+1)) (a (i+1)) := by
  have tag : (storeAt m ρ (value (bits b w) a m A B Q i) (a i)).2 ≠ 0 := by
    unfold storeAt; split_ifs <;> simp
  rw [raw,if_neg tag,revive h,path.next i hi (by omega) it,value]
  simp only [storeAt,bits,hi,↓reduceDIte,if_neg lo.not_gt,Nat.sub_add_cancel h]

lemma warmTrack (hotstep : ∀ j x, j < m → b x=false → σ j x=(j+1)%m) (hp : Params A B K Q R ρ m C n d u)
    (ready : Ready f t w n d e r D) (wt : T ≤ w.length) (path : Path σ w Q T m C a)
    (qi : Q ≤ i) (it : i ≤ T) (hi : value (bits b w) a m A B Q i < R) :
    run f b σ n d A B K Q R ρ m C (a Q) u w i =
      storeAt m ρ (value (bits b w) a m A B Q i) (a i) := by
  have ⟨aq,dq,qr,rn⟩ := hp.span
  obtain ⟨j,jk,eq⟩ := hp.grid
  let v := value (bits b w) a m A B Q
  have bound (l : ℕ) (ql : Q≤l) : Q ≤ v l := keeps hp.bp _ _ eq ql
  have mark (l : ℕ) (ql : Q≤l) (lt : l ≤ T) :
      base A B (v l)=v l ∨ a l=v l%m := by
    induction l,ql using Nat.le_induction with
    | base =>
      left
      unfold v
      rw [early _ _ _ _ le_rfl]
      rw [eq,grid hp.bp]
    | succ l ql ih =>
      have hh : l<w.length := by omega
      have recStep : v (l+1) =
          if b w[l] then base A B (v l) else if a l=v l%m then v l+1 else v l := by
        unfold v
        rw [value]
        simp [bits,hh,ql.not_gt]
      rw [recStep]
      cases h : b w[l] with
      | true =>
        left
        simp only [↓reduceIte]
        exact grid hp.bp A ((v l-A)/B)
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        by_cases al : a l=v l%m
        · right
          rw [if_pos al,path.next l hh (by omega) (by omega),
            hotstep _ _ (by rw [al]; exact Nat.mod_lt _ hp.mp) h,al,Nat.mod_add_mod]
        left
        rw [if_neg al]
        exact (ih (by omega)).resolve_right al
  induction i,qi using Nat.le_induction with
  | base =>
    rw [early _ _ _ _ le_rfl]
    exact launch hp ready (path.ok Q le_rfl it) _ _
  | succ i qi ih =>
    have old := backward hp.bp hp.endg hi
    have iw : i<w.length := by omega
    rw [one (ih (by omega) old) iw]
    have oi := bound i qi
    have ni := bound (i+1) (by omega)
    change Q ≤ value (bits b w) a m A B Q i at oi
    change Q ≤ value (bits b w) a m A B Q (i+1) at ni
    have grow : v (i+1) ≤ v i+1 := by
      have := (floorLow A B (v i)).2
      unfold v at *
      rw [value]
      split_ifs <;> omega
    unfold v at grow
    refine upper (by simp [storeAt]; omega) (by simp [storeAt]; omega) rn
      (warmRaw path (by omega) aq qi (by omega) iw) (by simp [storeAt]; omega)
      (by simp [storeAt]; omega) ?_
    rcases mark (i+1) (by omega) it with bb|aa
    · exact explicitState hp.bp hp.endg ni hi (path.ok _ (by omega) it) bb
    unfold v at aa
    rw [storeAt,if_pos aa]
    exact implicit ni (by omega)


lemma warmReject (hotstep : ∀ j x, j < m → b x=false → σ j x=(j+1)%m) (hp : Params A B K Q R ρ m C n d u)
    (ready : Ready f t w n d e r D) (spare : n-R+u ≤ d-r)
    (ti : T ≤ R+e-u) (qo : Q ≤ q) (qu : q+R+e=T+R+u+ρ)
    (start : run f b σ n d A B K Q R ρ m C x u w T=(q-ρ,1))
    (blank : ∀ i, ∀ hi : i < w.length, T ≤ i → i < R+e → b w[i]=false) :
    w ∉ lang f b σ n d A B K Q R ρ m C x u := by
  have ⟨aq,dq,qr,rn⟩ := hp.span
  have len := ready.len
  have balance := ready.eqn
  have last (i : ℕ) (l : T ≤ i) (h : i ≤ R+e-u) :
      run f b σ n d A B K Q R ρ m C x u w i=(q+(i-T)-ρ,1) := by
    induction i,l using Nat.le_induction with
    | base => simpa using start
    | succ i l ih =>
      have iw : i < w.length := by omega
      rw [one (ih (by omega)) iw]
      have pos : ρ ≤ q+(i-T) := by omega
      have eq : q+(i+1-T)-ρ=q+(i-T)-ρ+1 := by omega
      refine upper (by simp; omega) (by simp; omega) rn ?_ (by simp; omega) (by simp; omega)
        (implicit (by omega) (by omega))
      have h0 := blank i iw l (by omega)
      have update := hotstep _ _ (Nat.mod_lt (q+(i-T)) hp.mp) h0
      simp [raw,decode,h0,storeAt,Nat.sub_add_cancel pos,update,Nat.mod_add_mod,eq]
      omega
  have endQ := last (R+e-u) ti le_rfl
  rw [show q+(R+e-u-T)-ρ=R by omega] at endQ
  have first := one endQ (by omega)
  simp only [step,if_neg (by omega : ¬R < d),if_neg rn.ne,↓reduceIte] at first
  have tail (i : ℕ) (hi : R+e-u+1 ≤ i) (iw : i ≤ w.length) :
      run f b σ n d A B K Q R ρ m C x u w i = (d+i-w.length,0) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [first]
      congr 1
      omega
    | succ i lo ih =>
      have hw : i < w.length := by omega
      have hh := ready.tail i hw (by omega)
      have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
      rw [one (ih hw.le) hw]
      simp only [step,if_pos (by omega : d+i-w.length < d),if_pos unit]
      congr 1
      omega
  have out := tail w.length (by omega) le_rfl
  unfold run at out
  rw [List.take_length,Nat.add_sub_cancel] at out
  change ¬(w.foldl (step f b σ n d A B K Q R ρ m C x u) (0,0)).1 ≠ d
  rw [out]
  simp


lemma warmCover (hf : ∀ q y, q+1 ≤ f q y) (b : α → Bool) (σ : ℕ → α → ℕ)
    (mp : 0 < m) (room : d+m < A) (bp : 0 < B) (rk : R=A+K*B)
    (sp : R+m+K*(C*m)<n) (bd : n-R+2*B ≤ d) :
    Forces f n d (K*(L*(2*B))) (fun w =>
      ∀ j<K, ∀ l<L, ∀ u<2*B, w ∈ family f b σ n d A B K R m C (j,l,u)) := by
  classical
  let I := range K ×ˢ range L ×ˢ range (2*B)
  refine ⟨I.image (family f b σ n d A B K R m C),card_image_le.trans ?_,?_,?_⟩
  · simp [I]
  · intro S h
    obtain ⟨⟨j,l,u⟩,hi,rfl⟩ := mem_image.mp h
    simp only [I,mem_product,mem_range] at hi
    apply safe hf
    exact ⟨mp,room,⟨j,hi.1,rfl⟩,rk,bp,Nat.mod_lt _ mp,sp,by change n-R+u ≤ d; omega⟩
  intro w hw j jk l lc u ub
  exact hw _ (mem_image_of_mem _ (show (j,l,u) ∈ I by simp [I,jk,lc,ub]))

end GateWidth.PhaseTest

open GateWidth GateWidth.Alternate GateWidth.PhaseTest in

theorem op_3013_timer_clock {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (b : α → Bool) (σ : ℕ → α → ℕ) (n d A B K R E m C L : ℕ)
    (hf : ∀ q y, q+1 ≤ f q y) (hotstep : ∀ j x, j < m → b x=false → σ j x=(j+1)%m) (mp : 0 < m) (mb : m ∣ B)
    (da : d+m < A) (bp : 0 < B) (rk : R=A+K*B) (rn : R+6*B+1=n)
    (sp : m+K*(C*m) ≤ 6*B) (lo : d+E ≤ R) :
    Forces f n d (K*(L*(2*B))+(E+1)*20) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 6*B+1 < e → e ≤ E → 8*B+1 ≤ d-r →
      ∀ hu : n+e<w.length, b w[n+e]=false →
      (∀ i, ∀ hi : i < w.length, R+e-3*B ≤ i → i < R+e → b w[i] = false) ∧
      ∀ c, Coupling σ w A B K R (R+e-2*B) m C L c →
        loss (bits b w) (c 0) m A (R+e-2*B) < e) := by
  by_cases bd : 8*B+1 ≤ d
  · have pool := PhaseTest.warmCover (L:=L) (n:=n) hf b σ mp da bp rk (C:=C) (by omega) (by omega)
    let P (e : ℕ) (w : List α) :=
      ∀ r D, Ready f t w n d e r D → 6*B+1 < e → 8*B+1 ≤ d-r →
        ∀ hu : n+e < w.length, b w[n+e] = false →
        ∀ i, ∀ hi : i < w.length, R+e-3*B ≤ i → i < R+e → b w[i] = false
    have gaps := Forces.ranged (f:=f) (n:=n) (d:=d) (E+1) 20 P (by
      intro e he
      by_cases h : 6*B+1 < e
      · exact (Tiles.window (B:=3*B) (by omega : d<n) hf t b (by omega) (R:=R) (by omega)
          (e:=e) (by omega) (by omega) (by omega)).mono le_rfl
          (fun w q r D a _ s => q r D a (by omega))
      exact Forces.pure (fun w r D _ _ => False.elim (by omega)))
    refine (pool.joint gaps).mono le_rfl ?_
    rintro w ⟨accept,pay⟩ e r D ready be el spare hu miss
    have gap := pay e (by omega) r D ready be spare hu miss
    refine ⟨gap,?_⟩
    intro c pair
    by_contra! big
    let T := R+e-2*B
    obtain ⟨j,jk,le,lt⟩ := PhaseTest.coupledCross (z:=bits b w) mp mb bp rk
      (by unfold T; omega : R≤T) pair (by unfold T; omega)
    let a := c j
    have path := pair.paths j jk
    have last := pair.finish j jk
    let Q := A+j*B
    let v := PhaseTest.value (bits b w) a m A B Q T
    have qr : Q < R := by have := Nat.mul_lt_mul_of_pos_right jk bp; unfold Q; omega
    have aq : A ≤ Q := Nat.le_add_right _ _
    have qt : Q ≤ T := by unfold T; omega
    have len := ready.len
    have wt : T ≤ w.length := by unfold T; omega
    have mm := Nat.le_of_dvd bp mb
    have syncEnd : a T=v%m := PhaseTest.warmSynced mp hotstep path
      (by unfold T; omega) (by unfold T; omega) wt
      (fun i hi l h => gap i hi (by omega) (by omega)) (pair.finalHot j jk)
    have ok : a Q < L*m := pair.launch j jk
    let ρ := a Q % m
    have hr : ρ < m := Nat.mod_lt _ mp
    obtain ⟨u,ub,eq,enc⟩ := calibrate mp mb hr le lt (syncEnd.symm.trans last)
    have pars : Params A B K Q R ρ m C n d u :=
      ⟨mp,da,⟨j,jk,rfl⟩,rk,bp,hr,by omega,by omega⟩
    have tracked := PhaseTest.warmTrack hotstep pars ready wt path qt le_rfl lt
    change PhaseTest.run f b σ n d A B K Q R ρ m C (a Q) u w T=storeAt m ρ v (a T) at tracked
    rw [storeAt,if_pos syncEnd] at tracked
    change v+2*B=R+u+ρ at eq
    have qv : Q≤v := PhaseTest.keeps bp _ _ (K:=j) rfl qt
    have outside := PhaseTest.warmReject hotstep pars ready (by omega) (by unfold T; omega : T ≤ R+e-u)
      qv (by unfold T; omega) tracked (fun i hi l h => gap i hi (by unfold T at l; omega) h)
    have paid := accept j jk (a Q/m) ((Nat.div_lt_iff_lt_mul mp).mpr ok) u ub
    change w ∈ PhaseTest.lang f b σ n d A B K Q R (delay B m u) m C
      (a Q/m*m+delay B m u) u at paid
    rw [enc,show a Q/m*m+ρ=a Q by unfold ρ; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]] at paid
    exact outside paid
  exact Forces.pure fun w e r D _ _ _ _ => False.elim (by omega)
