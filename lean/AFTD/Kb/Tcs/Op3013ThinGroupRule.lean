import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013NarrowLatticeGate
import AFTD.Kb.Tcs.Op3013PrivateScanGate
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# op_3013_thin_group_rule

Topic: automata   Node: 39bbbb5ff197

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Section 5. Middle part of the short-suffix cover, developed in the campaign note narrow.md. Experiment 83427 checks the arithmetic on sparse words.

For an advancing counter, one group of k consecutive returns at a given width H can share the local comparisons with at most 1000000 H times the square of j+12 admissible factors, where k is 2 to the j and the specified timing and register bounds hold.
-/

namespace GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α}
variable {n d e r D : ℕ}
set_option maxHeartbeats 1800000

/-- The low labels have a maximum in the target bin. -/
def Tile (t : α → ℕ) (w : List α) (d y H z h : ℕ) : Prop :=
  (∃ i, ∃ hi : i < w.length, i ≤ z ∧ z < i+h ∧ y < t w[i]+H ∧ t w[i] ≤ d) ∧
  ∀ i, ∀ hi : i < w.length, i ≤ z → z < i+h → t w[i] ≤ d → t w[i] ≤ y+H

def hitCode (t : α → ℕ) (d W h j : ℕ) (a : α) :=
  if W+j ≤ t a ∧ t a ≤ d then (j-1)/h+1 else 0

def hits (t : α → ℕ) (w : List α) (d e W Q h s : ℕ) :=
  readAt (hitCode t d W h) w (e+1+W+s) 1 (Q+1)

lemma gets (W Q h s j : ℕ) (hj : 1 ≤ j) (jq : j ≤ Q)
    (hw : e+1+W+s+j < w.length)
    (hh : W+j ≤ t w[e+1+W+s+j]) (hd : t w[e+1+W+s+j] ≤ d) :
    (j-1)/h+1 ≤ hits t w d e W Q h s := by
  have m : j ∈ Finset.Ico 1 (Q+1) := Finset.mem_Ico.mpr ⟨hj,by omega⟩
  unfold hits readAt
  apply le_trans _ (Finset.le_sup m)
  simp only [dif_pos hw,hitCode,if_pos (And.intro hh hd),le_refl]

lemma witness (W Q h s b : ℕ) (val : hits t w d e W Q h s = b+1) :
    ∃ j, ∃ hw : e+1+W+s+j < w.length, 1 ≤ j ∧ j ≤ Q ∧ (j-1)/h=b ∧
      W+j ≤ t w[e+1+W+s+j] ∧ t w[e+1+W+s+j] ≤ d := by
  unfold hits readAt at val
  have ne : b < (Finset.Ico 1 (Q+1)).sup (fun i =>
      if h' : e+1+W+s+i < w.length then hitCode t d W h i w[e+1+W+s+i] else 0) := by omega
  obtain ⟨j,m,hj⟩ := Finset.lt_sup_iff.mp ne
  have le := Finset.le_sup (f := fun i =>
      if h' : e+1+W+s+i < w.length then hitCode t d W h i w[e+1+W+s+i] else 0) m
  rw [val] at le
  obtain ⟨a,c⟩ := Finset.mem_Ico.mp m
  split at hj
  next hw =>
    simp only [dif_pos hw,hitCode] at le
    unfold hitCode at hj
    split at hj
    next ok =>
      rw [if_pos ok] at le
      exact ⟨j,hw,a,by omega,by omega,ok⟩
    omega
  omega

lemma final_hits (ready : Ready f t w n d e r D)
    (M W Q h : ℕ) (m : d+1+M=n) (wr : W < r) (rq : r ≤ W+Q)
    (hw : n+D < w.length) (rt : r ≤ t w[n+D]) (td : t w[n+D] ≤ d) :
    hits t w d e W Q h M = (r-W-1)/h+1 := by
  have eqn := ready.eqn
  have len := ready.len
  have eq : e+1+W+M+(r-W)=n+D := by omega
  apply le_antisymm
  · unfold hits readAt
    apply Finset.sup_le
    intro j mj
    split
    next hw' =>
      simp only [hitCode]
      split
      next hit =>
        by_cases h' : j ≤ r-W
        · exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))
        have := ready.tail _ hw' (by omega)
        omega
      exact Nat.zero_le _
    exact Nat.zero_le _
  exact gets W Q h M (r-W) (by omega) (by omega) (by omega)
    (by simp only [eq]; omega) (by simp only [eq]; exact td)

lemma tile_of_hits (W Q h s H y : ℕ) (hh : 1 ≤ h) (hs : h ≤ s) (hH : h ≤ H)
    (hr : W < r) (ry : r ≤ y) (yr : y < r+H) (fit : y+h ≤ W+Q)
    (div : h ∣ y-W) (hmul : h ∣ H)
    (eq : ∀ j, j*h ≤ H → hits t w d e W Q h (s-h+j*h) = (r-W-1)/h+1) :
    Tile t w d y H (e+1+y+s) h := by
  let b := (r-W-1)/h
  have lo : b*h < r-W := by
    have := Nat.div_mul_le_self (r-W-1) h
    dsimp only [b]; omega
  have up : r-W ≤ b*h+h := by
    have := Nat.lt_mul_div_succ (r-W-1) hh
    rw [Nat.mul_comm, Nat.succ_mul] at this
    dsimp only [b]; omega
  obtain ⟨v,hv⟩ := div
  rw [Nat.mul_comm] at hv
  have bv : b < v := by
    by_contra! no
    have := Nat.mul_le_mul_right h no
    omega
  have vh : (v-b)*h = v*h-b*h := Nat.sub_mul _ _ _
  have top : b*h+h ≤ v*h := by
    have a := Nat.mul_le_mul_right h bv
    rw [Nat.succ_mul] at a
    exact a
  have small : (v-b)*h ≤ H := by
    by_contra! no
    have hdiv : h ∣ H := by
      -- H is a multiple of h, as is the chosen endpoint.
      exact hmul
    obtain ⟨u,hu⟩ := hdiv
    rw [Nat.mul_comm] at hu
    have uv : u < v-b := by
      by_contra! bad
      have := Nat.mul_le_mul_right h bad
      omega
    have a := Nat.mul_le_mul_right h uv
    rw [Nat.succ_mul] at a
    omega
  constructor
  · obtain ⟨j,hw,a,c,bj,hh',td⟩ := witness W Q h _ b (eq _ small)
    have jl := Nat.div_mul_le_self (j-1) h
    have ju := Nat.lt_mul_div_succ (j-1) hh
    rw [bj] at jl
    rw [bj,Nat.mul_comm,Nat.succ_mul] at ju
    exact ⟨_,hw,by omega,by omega,by omega,td⟩
  intro i hi il ih td
  by_contra! high
  let j := i-(e+1+W+(s-h))
  have ji : e+1+W+(s-h)+j=i := by unfold j; omega
  have above : v*h < j := by omega
  have idx : v ≤ (j-1)/h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have test := gets (d:=d) (t:=t) (w:=w) (e:=e) W Q h (s-h) j (by omega) (by omega)
    (by omega) (by simp only [ji]; omega) (by simp only [ji]; exact td)
  have eq' := eq 0 (by simp)
  simp only [zero_mul,add_zero] at eq'
  rw [eq'] at test
  unfold b at bv
  omega

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type}

set_option maxHeartbeats 1000000

/-- At parity ε the class of i has endpoints (i−1)H+1 and (i+1)H.
Shift by two before subtracting the group base, reserving zero for no hit. -/
def label (t : α → ℕ) (d H u k ε : ℕ) (a : α) : ℕ :=
  if 1 ≤ t a ∧ t a ≤ d then
    min (k+8) (((t a-1+(1-ε)*H)/(2*H))+2-u/2)
  else 0

def target (u i : ℕ) : ℕ := i/2+2-u/2

def decode (H u ε j : ℕ) : ℕ := (2*(j+u/2-2)+ε)*H

lemma label_le (t : α → ℕ) (d H u k ε : ℕ) (a : α) :
    label t d H u k ε a ≤ k+8 := by
  unfold label
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

lemma code_point (t : α → ℕ) (a : α) (d H u k i : ℕ)
    (hh : 1 ≤ H) (ui : u ≤ i) (ik : i < u+k) (ip : 1 ≤ i) :
    (target u i ≤ label t d H u k (i%2) a ↔ i*H < t a+H ∧ t a ≤ d) ∧
    (label t d H u k (i%2) a ≤ target u i ↔ (t a ≤ d → t a ≤ i*H+H)) := by
  have ih : H ≤ i*H := by simpa using Nat.mul_le_mul_right H ip
  have shift : i*H+(1-i%2)*H=i/2*(2*H)+H := by
    rw [← Nat.add_mul,show i+(1-i%2)=2*(i/2)+1 by omega]
    ring
  unfold label target
  by_cases valid : 1 ≤ t a ∧ t a ≤ d
  · rw [if_pos valid]
    have lo : i/2 ≤ (t a-1+(1-i%2)*H)/(2*H) ↔ i*H < t a+H := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*H)]
      omega
    have hi : (t a-1+(1-i%2)*H)/(2*H) < i/2+1 ↔ t a ≤ i*H+H := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2*H),Nat.succ_mul]
      omega
    omega
  rw [if_neg valid]
  omega

lemma code_ok (t : α → ℕ) (w : List α) (d H u k i z h : ℕ)
    (hh : 1 ≤ H) (ui : u ≤ i) (ik : i < u+k) (ip : 1 ≤ i) :
    (viewAt (label t d H u k (i%2)) w z h = target u i ↔ Tile t w d (i*H) H z h) ∧
    target u i ≤ k+8 ∧ decode H u (i%2) (target u i)=i*H := by
  refine ⟨?_,by unfold target; omega,?_⟩
  · have pos : 1 ≤ target u i := by unfold target; omega
    let F (j : ℕ) := if hj : j < w.length then label t d H u k (i%2) w[j] else 0
    let W := Finset.Ico (z+1-h) (z+1)
    change W.sup F = target u i ↔ _
    constructor
    · intro val
      constructor
      · have ne : target u i-1 < W.sup F := by omega
        obtain ⟨j,m,hj⟩ := Finset.lt_sup_iff.mp ne
        obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp m
        dsimp only [F] at hj
        split at hj
        next hw =>
          exact ⟨j,hw,by omega,by omega,
            (code_point t w[j] d H u k i hh ui ik ip).1.mp (by omega)⟩
        omega
      intro j hw jl jh
      have m : j ∈ W := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      have le : F j ≤ target u i := (Finset.le_sup (f := F) m).trans val.le
      simp only [F,dif_pos hw] at le
      exact (code_point t w[j] d H u k i hh ui ik ip).2.mp le
    rintro ⟨⟨j,hw,jl,jh,lo,td⟩,all⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro b mb
      obtain ⟨bl,bh⟩ := Finset.mem_Ico.mp mb
      dsimp only [F]
      split
      next bw =>
        exact (code_point t w[b] d H u k i hh ui ik ip).2.mpr
          (all b bw (by omega) (by omega))
      exact Nat.zero_le _
    have m : j ∈ W := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    apply le_trans _ (Finset.le_sup (f := F) m)
    simp only [F,dif_pos hw]
    exact (code_point t w[j] d H u k i hh ui ik ip).1.mpr ⟨lo,td⟩
  · unfold decode target
    exact congrArg (fun a : ℕ => a*H) (show 2*(i/2+2-u/2+u/2-2)+i%2=i by omega)

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type}

def Lattice (t : α → ℕ) (w : List α) (d e y H h k s : ℕ) : Prop :=
  ∀ j ≤ k, Tile t w d y H (e+1+y+s+8*H+j*(32*H)) h

def LocalData (f : ℕ → α → ℕ) (t : α → ℕ) (n d R H h v k u l : ℕ) (w : List α) :=
  ∀ e r D i I p a b T : ℕ, Ready f t w n d e r D → r ≤ i*H → i*H+l ≤ d →
    u ≤ i → i < u+k → 1 ≤ i → (u+1)/2 ≤ I → I < (u+1)/2+k → 1 ≤ I →
    trigger t w d R p → 1 ≤ a → a ≤ 128*H → (b=16*H ∨ b=17*H) →
    ((T=0 ∧ p+a=e+1+i*H) ∨
      (T=(k+32)*H ∧ 64*H ≤ a ∧ p+a ≤ e+1+i*H ∧ e+1+i*H+b ≤ p+T ∧
       64*H ∣ e+1+i*H-(p+a) ∧
       (p+a < e+1+i*H → ¬ Tile t w d (I*(2*H)) (2*H) (e+1+i*H+b-64*H) v) ∧
       ∀ j, a+b+j*(64*H) ≤ T →
          Tile t w d (I*(2*H)) (2*H) (e+1+i*H+b+j*(64*H)) v)) →
    Tile t w d (i*H) H (n+D+(i*H-r)) h →
    Lattice t w d e (i*H) H h k l →
    (∀ j, a+b+j*(64*H) ≤ T →
        Tile t w d (I*(2*H)) (2*H) (e+1+i*H+l+b+j*(64*H)) v) →
    Lattice t w d e (i*H) H h k 0

def GroupRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) :=
  ∀ (R H h v k u l j : ℕ), 1 ≤ H → 1 ≤ h → h ≤ H → 1 ≤ v → v ≤ 2*H →
    k = 2^j → 128*H+32*H*k+64*H ≤ l → d+1+2*l+2*H ≤ n →
    2*(k+8)*((k+2)*(h-1)+(k+1)*(v-1))+1 ≤ 8*H →
    Forces f n d (1000000*H*(j+12)^2) (LocalData f t n d R H h v k u l)

end GateWidth.Thin

namespace GateWidth.Thin
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def Watch (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d R H h v k u l a b T ε η : ℕ) (G C : ℕ × Bool) (w : List α) :=
  let g := label t d H u k ε
  let c := label t d (2*H) ((u+1)/2) k η
  ∀ e r D y p : ℕ, Ready f t w n d e r D → r ≤ y → y+l ≤ d →
    trigger t w d R p → narrowAligned c (testOne C) w p (e+1+y) H T a b v →
    decode H u ε (viewAt g w (n+D+(y-r)) h) = y →
    (∃ j ≤ k, testOne G (viewAt g w (e+1+y+8*H+j*(32*H)) h)) →
    (∀ j ≤ k, ¬ testOne G (viewAt g w (e+1+y+l+8*H+j*(32*H)) h)) →
    (∀ j, a+b+j*(64*H) ≤ T → ¬ testOne C (viewAt c w (e+1+y+l+b+j*(64*H)) v)) → False

def AllWatch (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d R H h v k u l j : ℕ) (w : List α) :=
  ∀ (a b T ε η : ℕ) (G C : ℕ × Bool), 1 ≤ a → a ≤ 128*H → (b=16*H ∨ b=17*H) →
    (T=0 ∨ T=(k+32)*H) → ε < 2 → η < 2 → G ∈ testSet j → C ∈ testSet j →
    Watch f t n d R H h v k u l a b T ε η G C w

lemma pool_watch (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a)
    (rule : NarrowRule f t n d) (R H h v k u l j : ℕ)
    (hh : 1 ≤ H) (ph : 1 ≤ h) (uh : h ≤ H) (pv : 1 ≤ v) (uv : v ≤ 2*H)
    (hl : 128*H+32*H*k+64*H ≤ l) (hn : d+1+2*l+2*H ≤ n)
    (mem : 2*(k+8)*((k+2)*(h-1)+(k+1)*(v-1))+1 ≤ 8*H) :
    Forces f n d (1000000*H*(j+12)^2) (AllWatch f t n d R H h v k u l j) := by
  classical
  let B : Finset ℕ := {16*H,17*H}
  let T₀ : Finset ℕ := {0,(k+32)*H}
  let U := Finset.Icc 1 (128*H) ×ˢ B ×ˢ T₀ ×ˢ Finset.range 2 ×ˢ Finset.range 2 ×ˢ
    testSet j ×ˢ testSet j
  let P (x : ℕ × ℕ × ℕ × ℕ × ℕ × (ℕ × Bool) × (ℕ × Bool)) :=
    Watch f t n d R H h v k u l x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2
  have each : ∀ x ∈ U, Forces f n d 1 (P x) := by
    rintro ⟨a,b,T,ε,η,G,C⟩ hx
    simp only [U,B,T₀,Finset.mem_product,Finset.mem_Icc,Finset.mem_insert,
      Finset.mem_singleton] at hx
    obtain ⟨ha,hb,hT,_⟩ := hx
    obtain ⟨K,ok,reject⟩ := rule R H h v k (k+8) T a b l (label t d H u k ε)
      (label t d (2*H) ((u+1)/2) k η) (testOne G) (testOne C) (decode H u ε) hd hf
      (label_le _ _ _ _ _ _) (label_le _ _ _ _ _ _) hh ph uh pv uv ha.1 ha.2
      (by omega) (by omega) (by omega) (by omega) hn mem
    refine ⟨{K},by simp,by simpa using ok,?_⟩
    intro w hw
    dsimp only [P,Watch]
    intro e r D y p ready ry yd tr al ret bad good fine
    exact reject w e r D y p ready ry yd tr al ret bad good fine (hw K (Finset.mem_singleton_self _))
  refine (Forces.allOf U 1 P each).mono ?_ ?_
  · have bc : B.card ≤ 2 := by
      unfold B
      exact (Finset.card_insert_le _ _).trans (by simp)
    have tc : T₀.card ≤ 2 := by
      unfold T₀
      exact (Finset.card_insert_le _ _).trans (by simp)
    simp only [U,Finset.card_product,Finset.card_range,Finset.card_univ,testSet,
      Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_one]
    calc
      _ ≤ 128*H*(2*(2*(2*(2*((j+12)*2*((j+12)*2)))))) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul bc (Nat.mul_le_mul tc le_rfl))
      _ = 8192*H*(j+12)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8192 ≤ 1000000))
  intro w hw a b T ε η G C ha hA hb hT he hη hg hc
  apply hw (a,b,T,ε,η,G,C)
  simp only [U,B,T₀,Finset.mem_product,Finset.mem_Icc,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_range]
  exact ⟨⟨ha,hA⟩,hb,hT,he,hη,hg,hc⟩

lemma use_watch {w : List α} {R H h v k u l j : ℕ}
    (hh : 1 ≤ H) (hk : k=2^j) (hw : AllWatch f t n d R H h v k u l j w) :
    LocalData f t n d R H h v k u l w := by
  intro e r D i I p a b T ready ry yd ui ik ip uI Ik Ip tr ha hA hb al ret good fine
  let g := label t d H u k (i%2)
  let c := label t d (2*H) ((u+1)/2) k (I%2)
  let V := target ((u+1)/2) I
  have child (z : ℕ) : viewAt g w z h = target u i ↔ Tile t w d (i*H) H z h :=
    (code_ok t w d H u k i z h hh ui ik ip).1
  have parent (z : ℕ) : viewAt c w z v = V ↔ Tile t w d (I*(2*H)) (2*H) z v :=
    (code_ok t w d (2*H) ((u+1)/2) k I z v (by omega) uI Ik Ip).1
  have ub : V ≤ k+8 :=
    (code_ok t w d (2*H) ((u+1)/2) k I 0 v (by omega) uI Ik Ip).2.1
  have lim (z : ℕ) : viewAt c w z v ≤ k+8 :=
    view_limit c w z v _ (label_le _ _ _ _ _ _)
  have sel : ∃ C ∈ testSet j, narrowAligned c (testOne C) w p (e+1+i*H) H T a b v ∧
      (∀ z, a+b+z*(64*H) ≤ T → ¬ testOne C (viewAt c w (e+1+i*H+l+b+z*(64*H)) v)) ∧
      (T=0 ∨ T=(k+32)*H) := by
    rcases al with ⟨t0,eq⟩|⟨t1,lb,lo,hi,div,prev,sites⟩
    · refine ⟨(0,false),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show 0 < j+12 by omega),Finset.mem_univ _⟩,
        Or.inl ⟨t0,eq⟩,?_,Or.inl t0⟩
      intro z zt
      omega
    let Z := e+1+i*H+b-64*H
    have pick : ∃ C ∈ testSet j, (p+a < e+1+i*H → testOne C (viewAt c w Z v)) ∧
        ¬ testOne C V := by
      by_cases lt : p+a < e+1+i*H
      · have ne : viewAt c w Z v ≠ V := fun eq => prev lt ((parent Z).mp eq)
        have le := lim Z
        obtain ⟨C,cm,yes,no⟩ := test_pick j k (viewAt c w Z v) V hk (by omega) (by omega) ne
        exact ⟨C,cm,fun _ => yes,no⟩
      refine ⟨(0,!(V.testBit 0)),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show 0 < j+12 by omega),Finset.mem_univ _⟩,
        fun h => False.elim (lt h),?_⟩
      change ¬ (V.testBit 0 = !(V.testBit 0))
      cases V.testBit 0 <;> decide
    obtain ⟨C,cm,yes,no⟩ := pick
    refine ⟨C,cm,Or.inr ⟨lb,lo,hi,div,yes,?_⟩,?_,Or.inr t1⟩
    · intro z zt
      rw [(parent _).mpr (sites z zt)]
      exact no
    · intro z zt
      rw [(parent _).mpr (fine z zt)]
      exact no
  obtain ⟨C,cm,alignment,farC,mode⟩ := sel
  change Lattice t w d e (i*H) H h k 0
  intro z zk
  apply (child (e+1+i*H+8*H+z*(32*H))).mp
  by_contra ne
  have le := view_limit g w (e+1+i*H+8*H+z*(32*H)) h (k+8) (label_le _ _ _ _ _ _)
  obtain ⟨ci,dt⟩ := (code_ok t w d H u k i 0 h hh ui ik ip).2
  obtain ⟨G,gm,yes,no⟩ := test_pick j k (viewAt g w (e+1+i*H+8*H+z*(32*H)) h)
    (target u i) hk (by omega) (by omega) ne
  refine hw a b T (i%2) (I%2) G C ha hA hb mode (by omega) (by omega) gm cm
    e r D (i*H) p ready ry yd tr alignment ?_ ⟨z,zk,yes⟩ ?_ farC
  · change decode H u (i%2) (viewAt g w _ h)=_
    rw [(child _).mpr ret]
    exact dt
  intro i' hi'
  change ¬ testOne G (viewAt g w _ h)
  rw [(child _).mpr (good i' hi')]
  exact no

end GateWidth.Thin

theorem op_3013_thin_group_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) : GateWidth.Thin.GroupRule f t n d := by
  intro R H h v k u l j hh ph uh pv uv hk hl hn mem
  have rule := op_3013_narrow_lattice_gate f t n d
  exact (GateWidth.Thin.pool_watch hd hf rule R H h v k u l j hh ph uh pv uv hl hn mem).mono
    le_rfl (fun _ hw => GateWidth.Thin.use_watch hh hk hw)
