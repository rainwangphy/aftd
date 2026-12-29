import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainWindowGaps
import AFTD.Kb.Tcs.BalancedChainWindowAverage
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.Tcs.BalancedChainEditedWindow
import AFTD.Kb.Tcs.BalancedChainWindowFailures
import AFTD.Kb.Tcs.BalancedChainLocalLosses
import AFTD.Kb.Tcs.BalancedChainScaleSelection
import AFTD.Kb.Tcs.BalancedChainFinitePressure
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_window_charges

Topic: combinatorics   Node: 6568887ec6e9

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

With regularity of the scales and six bounds on differences as in BCWindow.gaps, assume that the weighted population for each bounded local test at a nearby height is at most twice the height-zero value plus U/(EM). Assume Q=8M and 2D+3≤N. For reference paths on Γ the weighted number of charged starts summed across all anchors is at most 252DU/E.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

def groupOn (G : Family n) (Z : Face n) (Q P : ℕ) (j : ℤ) (I : Finset ℤ) :=
  ((pop G Z j).filter fun y => time y ∈ I).filter fun y => (ball G y (Q+2)).card ≤ P

def statOn (G : Family n) (Z : Face n) (j : ℤ) (I : Finset ℤ) (F : Face n → Face n → ℕ) : ℕ :=
  ∑ y ∈ (pop G Z j).filter (fun y => time y ∈ I), F y Z

lemma q_count_on (G : Family n) (Z : Face n) (j : ℤ) (I : Finset ℤ) (Q P A A' : ℕ) :
    ((groupOn G Z Q P j I).filter fun y =>
      A < ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ∧
      ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ≤ A').card =
    statOn G Z j I (qLoss G Q P A A') := by
  let good := fun y => (ball G y (Q+2)).card ≤ P ∧
      A < ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ∧
      ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ≤ A'
  unfold groupOn
  rw [filter_filter]
  change (((pop G Z j).filter fun y => time y ∈ I).filter good).card = _
  rw [← show (∑ y ∈ (pop G Z j).filter (fun u => time u ∈ I), if good y then (1:ℕ) else 0) =
    (((pop G Z j).filter fun y => time y ∈ I).filter good).card by simp]
  apply sum_congr rfl
  intro y hy
  simp only [qLoss,peers,(mem_filter.mp (mem_filter.mp hy).1).2,good]

lemma m_count_on (G : Family n) (Z : Face n) (j : ℤ) (I : Finset ℤ) (Q P A B B' : ℕ) :
    (∑ y ∈ (groupOn G Z Q P j I).filter (fun y =>
       ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ≤ A),
       ((edge G y).filter (fun x => B <
          (((pop G Z j).filter fun z => dist y z ≤ Q ∧ x ∈ edge G z).image time).card ∧
          (((pop G Z j).filter fun z => dist y z ≤ Q ∧ x ∈ edge G z).image time).card ≤ B')).card) =
    statOn G Z j I (mLoss G Q P A B B') := by
  unfold groupOn
  rw [filter_filter,sum_filter]
  apply sum_congr rfl
  intro y hy
  simp only [mLoss,peers,seen,(mem_filter.mp (mem_filter.mp hy).1).2]

end BCWindow


open BCWindow Finset in
set_option maxHeartbeats 4500000 in
theorem BCWindow.window {n : ℕ} (G : Family n) (Z : Face n)
    (X : ℤ → Face n) (a : ℤ) (S T : Finset ℤ)
    (K L D R Q P A A' B B' : ℕ)
    (big : 4*K ≤ L) (_lr : L ≤ R) (rd : 2*R ≤ D) (dq : 8*D ≤ Q)
    (h : BCWindow.path G Z a (a+2*D) X) (cover : Ioc a (a+2*D) ⊆ T)
    (starts : ∀ s ∈ S, a ≤ s ∧ s ≤ a+D ∧ ready G Z X s K L D R Q P A' B' ∧
      (∀ u : ℤ, s+K ≤ u → u ≤ s+L →
        4*(((X u \ Z) \ (X s \ Z)) ∩ past G Z X a s).card ≤ (u-s).toNat) ∧
      ∃ b : ℤ, s+L ≤ b ∧ b ≤ s+2*R ∧ repair G Z X a s b K L) :
    S.card * L ≤ 2 * (2*K+1) * ∑ k ∈ range (L+1),
      (A * B * (lag G Z X T L (2*D)).card +
        statOn G Z (-(k:ℤ)) T (qLoss G Q P A A') + statOn G Z (-(k:ℤ)) T (mLoss G Q P A B B')) := by
  classical
  let V := fun k : ℕ => pop G Z (-(k:ℤ))
  let W := fun k : ℕ => groupOn G Z Q P (-(k:ℤ)) T
  let N := ball G (X a) (4*D)
  have near : ∀ y ∈ N, ∀ z ∈ N, dist y z ≤ Q := by
    intro y hy z hz
    have m := (mem_filter.mp hy).2
    have l := (mem_filter.mp hz).2
    have u := dist_tri y (X a) z
    rw [dist_comm y (X a)] at u
    omega
  let U := past G Z X a
  let M := fun t => X t \ Z
  have xm : Monotone M := fun s t st => sdiff_subset_sdiff (h.1 st) (Subset.refl _)
  have pre (s) (hs : s ∈ S) : 0 ≤ s ∧ M s ⊆ U s := by
    obtain ⟨l,u,_⟩ := starts s hs
    exact ⟨(path_time h s l (by omega)).2.2.2,sdiff_subset.trans subset_union_left⟩
  have gr (s) (hs : s ∈ S) (r) (hr : r ∈ S) (sr : s ≤ r) :
      (r-s).toNat ≤ (M r \ M s).card := by
    obtain ⟨l,u,_⟩ := starts s hs
    obtain ⟨v,w,_⟩ := starts r hr
    obtain ⟨_,_,cs,ps⟩ := path_time h s l (by omega)
    obtain ⟨_,_,cr,pr⟩ := path_time h r v (by omega)
    rw [card_sdiff_of_subset (xm sr)]
    unfold M
    omega
  have press := balanced_chain_finite_pressure Z M U (past_mono G Z X a h.1) S K L big pre
    (fun s hs => (starts s hs).2.2.2.1) gr BCWindow.time BCWindow.dist V W
    (fun k _ => (filter_subset _ _).trans (filter_subset _ _)) (edge G) (lag G Z X T L (2*D)) Q A A' B B' N near
  dsimp only [V,W] at press
  simp_rw [← q_count_on,← m_count_on]
  apply press
  intro s hs
  obtain ⟨sa,sd,rdys,_,b,sb,br,Y,E,pathY,eq,edit,fin⟩ := starts s hs
  obtain ⟨gap,size,rows,sites⟩ := rdys
  have ba : b ≤ a+2*D := by omega
  have xb := subpath h (le_refl a) ba
  obtain ⟨closeY,le,levels⟩ := segment_edit G Z E a s b X Y K L D sa sb ba xb pathY eq gap edit
  refine ⟨Y,E,pathY.1,?_,?_,le,?_,?_⟩
  · intro t ht'
    obtain ⟨l,u⟩ := mem_Icc.mp ht'
    exact (path_time pathY t (sa.trans l) (u.trans sb)).2.2.1
  · intro t ht'
    obtain ⟨l,u⟩ := mem_Icc.mp ht'
    exact (path_time pathY t (sa.trans l) (u.trans sb)).1
  · have sub : (X s \ Z) \ (Y s \ Z) ⊆ X s \ Y s := by
      intro x hx
      obtain ⟨x1,x2⟩ := mem_sdiff.mp hx
      obtain ⟨xs,xz⟩ := mem_sdiff.mp x1
      exact mem_sdiff.mpr ⟨xs,fun e => x2 (mem_sdiff.mpr ⟨e,xz⟩)⟩
    exact (card_le_card sub).trans ((Nat.le_add_right _ _).trans closeY)
  intro u iu x xy xe xf
  obtain ⟨st,tu⟩ := mem_Ioc.mp iu
  have au := sa.trans_lt st
  have ub := tu.trans sb
  obtain ⟨j,jl,jh⟩ := levels u (Ioc_subset_Icc_self iu)
  have gy := (pathY.2 u (mem_Icc.mpr ⟨au.le,ub⟩)).1
  have yt := (path_time pathY u au.le ub).1
  have xb' : x ∈ X b := by
    obtain ⟨w,z⟩ := mem_sdiff.mp xy
    exact fin (mem_sdiff.mpr ⟨pathY.1 tu w,fun e => z (pathY.1 (by omega : s ≤ u-1) e)⟩)
  have xx := (le x (pathY.1 tu (mem_sdiff.mp xy).1)).mp xe
  have nx : x ∉ X (s+L) := fun e => xf (mem_sdiff.mpr ⟨e,xx.1⟩)
  have rare := early G Z X h.1 T a s b L (2*D)
    ((Ioc_subset_Ioc_right (by omega : s ≤ a+2*D)).trans cover) (by omega) x xx.2 xb' nx
  have edgeX : x ∈ edge G (Y u) :=
    mem_biUnion.mpr ⟨Y (u-1),(step_mem pathY u au ub).1,xy⟩
  have d := paths_dist xb pathY eq s u sa (by omega) au.le ub
  have c : dist (X s) (Y u) ≤ Q := by omega
  have d0 := path_dist pathY a u le_rfl au.le ub
  have ny : Y u ∈ N := mem_filter.mpr ⟨gy,by rw [eq]; omega⟩
  refine ⟨j,jl,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨gy,jh⟩,by rw [yt]; exact cover (mem_Ioc.mpr ⟨au,ub.trans ba⟩)⟩,ball_move G _ _ Q P c size⟩,
    ny,rare,edgeX,?_,?_⟩
  · refine le_trans (card_le_card ?_) (rows u iu j jl)
    intro z hz
    obtain ⟨g,_,timez⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨g,timez.trans yt⟩
  have xsub : x ∈ X (s+2*R) \ X s := mem_sdiff.mpr
    ⟨h.1 br xb',fun e => nx (h.1 (by omega : s ≤ s+L) e)⟩
  refine le_trans (card_le_card (image_mono BCWindow.time ?_)) (sites x xsub j jl)
  intro y hy
  obtain ⟨g,_,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨g,e⟩

namespace BCWindow
open Finset
variable {n : ℕ}

noncomputable def interval (a : ℤ) (D : ℕ) := Icc a (a+2*D)

lemma overlap_time (N D : ℕ) (dn : 2*D+3 ≤ N) (f : ℤ → ℕ) :
    ∑ a ∈ anchors N, ∑ t ∈ interval a D, f t ≤ (2*D+1) * ∑ t ∈ times N, f t := by
  have eq (a) (ha : a ∈ anchors N) : interval a D =
      (times N).filter (fun t => t ∈ Icc a (a+2*D)) := by
    ext t
    simp only [interval,times,mem_filter,mem_Icc]
    obtain ⟨l,u⟩ := mem_Ico.mp ha
    omega
  refine le_trans ?_ (overlap N D (times N) id f)
  exact sum_le_sum fun a ha => by rw [eq a ha]; exact le_rfl

lemma overlap_lag (N D L : ℕ) (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (inc : Monotone X) (dn : 2*D+3 ≤ N) (ld : L ≤ 2*D) :
    ∑ a ∈ anchors N, (lag G Z X (interval a D) L (2*D)).card ≤
      (2*D+1) * (cumulative G Z X (times N) (2*D) - cumulative G Z X (times N) L) := by
  let c := fun (r : ℕ) (t : ℤ) => (touches G Z (-1) t ∩ X (t+r)).card
  let f := fun t => c (2*D) t - c L t
  have eq (T : Finset ℤ) :
      ∑ t ∈ T, f t = cumulative G Z X T (2*D) - cumulative G Z X T L := by
    unfold f cumulative
    apply sum_tsub_distrib
    intro t _
    exact card_le_card (inter_subset_inter (Subset.refl _) (inc (by omega)))
  rw [← eq]
  refine le_trans (sum_le_sum ?_) (overlap_time N D dn f)
  intro a _
  rw [eq]
  exact Nat.le_sub_of_add_le (lag_cost G Z X _ _ _ ld inc)

def lagBill (N : ℕ) (G : Family n) (Z : Face n) (X : ℤ → Face n) (c : Scale) :=
  cumulative G Z X (times N) (2*c.D) - cumulative G Z X (times N) c.L

def bill (N : ℕ) (G : Family n) (Z : Face n) (X : ℤ → Face n) (c : Scale) (Q P : ℕ) :=
  ∑ k ∈ range (c.L+1),
    (c.A*c.B * lagBill N G Z X c +
      stat G Z (-(k:ℤ)) (qLoss G Q P c.A c.A') +
      stat G Z (-(k:ℤ)) (mLoss G Q P c.A c.B c.B'))

set_option maxHeartbeats 2400000 in
lemma bills (N : ℕ) (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (c : Scale) (Q P : ℕ) (big : 4*c.K ≤ c.L)
    (lr : c.L ≤ c.R) (rd : 2*c.R ≤ c.D) (dn : 2*c.D+3 ≤ N) (dq : 8*c.D ≤ Q)
    (h : path G Z N (3*N-3) X) :
    (∑ a ∈ anchors N, (charged N G Z X c Q P a).card) * c.L ≤
      2 * (2*c.K+1) * ((2*c.D+1) * bill N G Z X c Q P) := by
  classical
  let cost := fun a (k : ℕ) =>
    c.A*c.B*(lag G Z X (interval a c.D) c.L (2*c.D)).card +
      statOn G Z (-(k:ℤ)) (interval a c.D) (qLoss G Q P c.A c.A') +
      statOn G Z (-(k:ℤ)) (interval a c.D) (mLoss G Q P c.A c.B c.B')
  have per (a) (ha : a ∈ anchors N) :
      (charged N G Z X c Q P a).card*c.L ≤ 2*(2*c.K+1)* ∑ k ∈ range (c.L+1), cost a k := by
    obtain ⟨na,an⟩ := mem_Ico.mp ha
    have ad : a+2*c.D ≤ 3*N-3 := by omega
    refine window G Z X a _ (interval a c.D) c.K c.L c.D c.R Q P c.A c.A' c.B c.B'
      big lr rd dq (subpath h na ad) Ioc_subset_Icc_self ?_
    intro s hs
    obtain ⟨start,gs,b,hb,ok⟩ := mem_filter.mp hs
    obtain ⟨_,sa,sd,rb,br,_,_,_,st,_⟩ := triple_bounds rd dn ha start hb
    obtain ⟨_,_,_,_,ready,thin⟩ := avoid G Z X _ c Q P s st gs
    refine ⟨sa,sd,ready,?_,b,by omega,br,ok⟩
    intro r l u
    by_contra! no
    apply thin
    refine mem_filter.mpr ⟨st,a,?_,by omega,mem_Icc.mpr ⟨by omega,by omega⟩,r,l,u,no⟩
    intro t ht
    obtain ⟨lt,le⟩ := mem_Ioc.mp ht
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [sum_mul]
  refine (sum_le_sum per).trans ?_
  rw [← mul_sum,sum_comm]
  refine Nat.mul_le_mul_left _ ?_
  unfold bill
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  unfold cost
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,mul_add,mul_add]
  have statCost (F : Face n → Face n → ℕ) :
      ∑ a ∈ anchors N, statOn G Z (-(k:ℤ)) (interval a c.D) F ≤
        (2*c.D+1)*stat G Z (-(k:ℤ)) F :=
    overlap N c.D (pop G Z (-(k:ℤ))) time (fun y => F y Z)
  refine Nat.add_le_add (Nat.add_le_add ?_ (statCost _)) (statCost _)
  rw [mul_left_comm (2*c.D+1)]
  exact Nat.mul_le_mul_left _ (overlap_lag N c.D c.L G Z X h.1 dn (by omega))
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ} {p : Fin n → ℝ} {Ω Γ G : Family n} {N Q P M E K : ℕ} {U : ℝ}

lemma agreement.loss (law : agreement p Ω G Q P M E U) (up : 0 < U)
    (ep : 0 < E) (kp : 0 < K) (km : K ≤ M)
    (hp : Proper p) (sub : Γ ⊆ Ω)
    {f : ℕ → ℕ → Face n → Face n → ℕ} (s : partitioned f) (a b : ℕ)
    (small : ∀ y ∈ G, ∀ Z, f a b y Z ≤ P*2+1)
    (locality : ∀ y ∈ G, ∃ W : Face n, W.card ≤ P*Q ∧
      ∀ X Y, X ∩ W = Y ∩ W → f a b y X = f a b y Y)
    (gap : layers p Ω G f 0 b - layers p Ω G f 0 a ≤ U/((E:ℝ)*K))
    (j : ℤ) (hj : |j| ≤ 2*(Q:ℤ)+4) :
    wt p Γ (fun Z => stat G Z j (f a b)) ≤ 3*(U/((E:ℝ)*K)) := by
  have diff : wt p Ω (fun Z => stat G Z 0 (f a b)) ≤ U/((E:ℝ)*K) :=
    s.gap p Ω G (by positivity) gap
  have error : U/((E:ℝ)*M) ≤ U/((E:ℝ)*K) := by
    apply div_le_div_of_nonneg_left up.le (by positivity)
    gcongr
  refine (wt_restrict hp sub _).trans ((law _ ?_ ?_ j hj).trans ?_)
  · intro y hy Z
    exact (small y hy Z).trans (by omega)
  · intro y hy
    obtain ⟨W,h,t⟩ := locality y hy
    exact ⟨W,by omega,t⟩
  · linarith only [diff,error]

lemma lag_amount {A B : ℕ} (ap : 0 < A) (bp : 0 < B) (v w : ℝ)
    (h : v ≤ w/((A:ℝ)*B)) : ((A*B:ℕ):ℝ)*v ≤ w := by
  rw [Nat.cast_mul,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

lemma wt_lagBill (hp : Proper p) (X : Face n → ℤ → Face n) (c : Scale)
    (paths : ∀ Z ∈ Γ, path G Z N (3*N-3) (X Z)) (ap : 0 < c.A) (bp : 0 < c.B)
    (ld : c.L ≤ 2*c.D)
    (gap : history p Γ G X N (2*c.D) - history p Γ G X N c.L ≤
      U/((E:ℝ)*c.K*c.A*c.B)) :
    wt p Γ (fun Z => c.A*c.B*lagBill N G Z (X Z) c) ≤ U/((E:ℝ)*c.K) := by
  have d := wt_mono (Ω := Γ) hp (f := fun Z =>
    lagBill N G Z (X Z) c + cumulative G Z (X Z) (times N) c.L)
    (g := fun Z => cumulative G Z (X Z) (times N) (2*c.D)) (fun Z hz =>
      le_of_eq (Nat.sub_add_cancel (cum_mono G Z (X Z) (times N) (paths Z hz).1 ld)))
  rw [wt_add] at d
  rw [wt_mul]
  apply lag_amount ap bp
  rw [div_div,← mul_assoc ((E:ℝ)*c.K)]
  exact (le_sub_iff_add_le.mpr d).trans gap

set_option maxHeartbeats 1600000 in
lemma wt_bill {C : ℕ} (hp : Proper p) (sub : Γ ⊆ Ω)
    (X : Face n → ℤ → Face n) (paths : ∀ Z ∈ Γ, path G Z N (3*N-3) (X Z))
    (c : Scale) (law : agreement p Ω G Q P M E U)
    (up : 0 < U) (ep : 0 < E) (q : Q = 8*M) (val : c.valid C E) (bd : c.bounded M)
    (gap : gaps p Ω Γ G X N Q P M E U c) :
    wt p Γ (fun Z => bill N G Z (X Z) c Q P) ≤
      ((c.L:ℝ)+1)*(7*(U/((E:ℝ)*c.K))) := by
  obtain ⟨_,_,gq,gm,gl,_⟩ := gap
  obtain ⟨kp,ap,bp,_,_,_,_,_,_,_,_,_,lr,rd,_⟩ := val
  obtain ⟨km,_,_,lm,_⟩ := bd
  have hl := wt_lagBill hp X c paths ap bp (by omega) gl
  have localTest := balanced_chain_local_losses G Q P c.A c.A' c.B c.B'
  unfold bill
  refine le_trans (wt_sum_le (range (c.L+1)) _ (7*(U/((E:ℝ)*c.K))) ?_) ?_
  · intro k hk
    have hj : |-(k:ℤ)| ≤ 2*(Q:ℤ)+4 := by have := mem_range.mp hk; rw [abs_le]; omega
    have hq := law.loss up ep kp km hp sub (q_split G Q P) c.A c.A'
      (fun y _ Z => ((localTest y).1 Z).1.trans (by omega))
      (fun y _ => by
        obtain ⟨W,h,t⟩ := (localTest y).2
        exact ⟨W,h,fun x z hx => (t x z hx).1⟩) gq _ hj
    have hm := law.loss up ep kp km hp sub (m_split G Q P c.A) c.B c.B'
      (fun y _ Z => ((localTest y).1 Z).2.trans (by omega))
      (fun y _ => by
        obtain ⟨W,h,t⟩ := (localTest y).2
        exact ⟨W,h,fun x z hx => (t x z hx).2⟩) gm _ hj
    rw [wt_add,wt_add]
    linarith only [hl,hq,hm]
  · simp

set_option maxHeartbeats 1200000 in
lemma wt_charge_scale {E K L D U : ℝ} (ep : 0 < E) (kp : 1 ≤ K) (lp : 1 ≤ L)
    (dp : 1 ≤ D) (up : 0 < U) :
    (2*(2*K+1)*(2*D+1))*((L+1)*(7*(U/(E*K)))) ≤ L*(252*D*U/E) := by
  have k : 0 < K := by linarith only [kp]
  have d : 0 < D := by linarith only [dp]
  have l : 0 < L := by linarith only [lp]
  calc
    _ ≤ (2*(3*K)*(3*D))*((2*L)*(7*(U/(E*K)))) := by
      gcongr <;> linarith
    _ = _ := by field_simp; ring

end BCWindow

open BCWindow Finset in
set_option maxHeartbeats 2200000 in
theorem balanced_chain_window_charges {n N C E M Q P : ℕ} {p : Fin n → ℝ}
    {Ω Γ G : Family n} {U : ℝ} (hp : BCWindow.Proper p) (sub : Γ ⊆ Ω)
    (X : Face n → ℤ → Face n) (paths : ∀ Z ∈ Γ, BCWindow.path G Z N (3*N-3) (X Z))
    (c : Scale) (law : agreement p Ω G Q P M E U)
    (up : 0 < U) (ep : 0 < E) (q : Q = 8*M) (val : c.valid C E) (bd : c.bounded M)
    (dn : 2*c.D+3 ≤ N) (gap : gaps p Ω Γ G X N Q P M E U c) :
    wt p Γ (fun Z => ∑ a ∈ anchors N, (charged N G Z (X Z) c Q P a).card) ≤
      252*(c.D:ℝ)*U/E := by
  have cost := wt_bill hp sub X paths c law up ep q val bd gap
  obtain ⟨kp,_,_,lp,_,_,_,_,dp,_,_,kl,lr,rd,_⟩ := val
  obtain ⟨_,_,_,_,_,_,_,_,dm,_⟩ := bd
  refine wt_cap (a := c.L) (b := 2*(2*c.K+1)*(2*c.D+1)) hp lp (by positivity) ?_ cost ?_
  · intro Z hz
    rw [mul_comm c.L, mul_assoc (2*(2*c.K+1))]
    exact bills N G Z (X Z) c Q P kl lr rd dn (by omega) (paths Z hz)
  push_cast
  apply wt_charge_scale (by positivity) _ _ _ up <;> exact_mod_cast (by omega :
    1 ≤ _ )
