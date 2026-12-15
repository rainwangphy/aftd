import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK
import AFTD.Kb.Tcs.BernoulliMeanWeightListCost
import AFTD.Kb.Tcs.BernoulliWseptVarianceCurveSharp
import AFTD.Kb.Tcs.Op3556CandidateExtremizerCostIdentity
import AFTD.Kb.Tcs.BernoulliMeanWeightListCostRealizedWaitIdentity
import AFTD.Kb.Tcs.BernoulliMeanWeightWaterFillingLpLeCappedVolumeCharges
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.C

/-!
# wsept_three_wave_sharpness

Topic: approximation   Node: 816216ca69bf

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

For 0 < q ≤ 1/2 and k ≥ 2 with level L_k ≥ 1, some finite independent Bernoulli lists approach the forward to reverse expected cost ratio 1+1/(2qL_k) to any prescribed positive tolerance.
-/

namespace TripleWave
noncomputable section
open BatchSharp
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ} {p r : Row} {u K e C : ℝ}

def observe (m : ℕ) (p : Row) (f : ℝ → ℝ) := ((loads m p).map f).sum
def Test (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → f a ≤ f b ∧ f b - f a ≤ C*(b-a)
def Near (m : ℕ) (C e : ℝ) (p r : Row) : Prop :=
  ∀ f : ℝ → ℝ, Test C f → |observe m p f - observe m r f| ≤ C*e

theorem cut_test {f : ℝ → ℝ} (hf : Test C f) (_hc : 0 ≤ C) (a b : ℝ) :
    ∃ g : ℝ → ℝ, Test C g ∧ (∀ x, a ≤ x → f x ≤ g x) ∧
      (∀ x, b ≤ x → g x ≤ f x) ∧ ∀ x, f (a+x) - f (b+x) ≤ g a - g b := by
  rcases le_total a b with h|h
  · refine ⟨fun x => max (f b) (f x), ?_, fun x _ => le_max_right _ _,
      fun x hx => (max_eq_right (hf _ _ hx).1).le, ?_⟩
    · intro x y hxy
      obtain ⟨k,l⟩ := hf x y hxy
      refine ⟨max_le_max le_rfl k, ?_⟩
      dsimp only
      rcases max_choice (f b) (f y) with hy|hy <;> rw [hy]
      · linarith [le_max_left (f b) (f x),mul_nonneg _hc (sub_nonneg.mpr hxy)]
      linarith [le_max_right (f b) (f x)]
    intro x
    dsimp only
    rw [max_self, max_eq_left (hf _ _ h).1]
    linarith [(hf (a+x) (b+x) (by linarith)).1]
  refine ⟨fun x => min (f x) (f a+C*(x-a)), ?_, ?_, fun x _ => min_le_left _ _, ?_⟩
  · intro x y hxy
    obtain ⟨k,l⟩ := hf x y hxy
    refine ⟨min_le_min k (by nlinarith), ?_⟩
    dsimp only
    rcases min_choice (f x) (f a+C*(x-a)) with hx|hx <;> rw [hx]
    · linarith [min_le_left (f y) (f a+C*(y-a))]
    linarith [min_le_right (f y) (f a+C*(y-a))]
  · intro x hx
    exact le_min le_rfl (by linarith [(hf a x hx).2])
  intro x
  simp only [sub_self,mul_zero,add_zero,min_self]
  linarith [(hf (b+x) (a+x) (by linarith)).2, min_le_right (f b) (f a+C*(b-a))]

theorem same_side (hm : 1 ≤ m) (hc : 0 ≤ C) (h : Near m C e p r)
    (x : ℝ) (f : ℝ → ℝ) (hf : Test C f) :
    observe m (p++[x]) f - observe m (r++[x]) f ≤ C*e := by
  obtain ⟨s,es,hs⟩ := entry hm p
  obtain ⟨t,et,ht⟩ := entry hm r
  obtain ⟨g,hg,l,u,b⟩ := cut_test hf hc (top m p) (top m r)
  have a := (le_abs_self _).trans (h g hg)
  unfold observe at a ⊢
  rw [update hm,update hm,es,et]
  rw [es,et] at a
  simp only [List.map_cons,List.sum_cons] at a ⊢
  linarith only [a,b x,List.sum_le_sum (l:=s) (f:=f) (g:=g) (fun z hz => l z (hs z hz)),
    List.sum_le_sum (l:=t) (f:=g) (g:=f) (fun z hz => u z (ht z hz))]

theorem Near.flip (h : Near m C e p r) : Near m C e r p := by
  intro f hf
  rw [abs_sub_comm]; exact h _ hf

theorem Near.same (h : Near m C e p r) (hm : 1 ≤ m) (hc : 0 ≤ C) (x : ℝ) :
    Near m C e (p++[x]) (r++[x]) := by
  intro f hf
  exact abs_sub_le_iff.mpr ⟨same_side hm hc h x f hf, same_side hm hc h.flip x f hf⟩

theorem Near.left (h : Near m C e p r) (hm : 1 ≤ m) (hx : 0 ≤ u) :
    Near m C (e+u) (p++[u]) r := by
  intro f hf
  obtain ⟨a,b⟩ := hf (top m p) (top m p+u) (by linarith)
  obtain ⟨l,k⟩ := abs_le.mp (h f hf)
  unfold observe at *
  rw [update hm]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Near.batch (h : Near m C e p r) (hm : 1 ≤ m) (hc : 0 ≤ C)
    (hu : 0 ≤ u) {s : Row} (hs : typeL u s) (n : ℕ) :
    Near m C (e+|s.sum-n*u|) (p++s) (r++List.replicate n u) := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have w := (ih.flip.left hm hu).flip
      have a : 0 ≤ (n:ℝ)*u := by positivity
      have b : 0 ≤ (n:ℝ)*u+u := by positivity
      simp only [List.sum_nil,zero_sub,abs_neg,abs_of_nonneg a,Nat.cast_succ,abs_of_nonneg b,
        List.replicate_succ',←List.append_assoc,add_mul,one_mul,←add_assoc] at w ⊢
      exact w
  | append_singleton s x ih =>
    have t := hs.sub
    rcases hs x (by simp) with hx|hx
    · subst x
      simpa [←List.append_assoc] using (ih t n).left hm (le_refl (0:ℝ))
    subst x
    cases n with
    | zero =>
      have a := nonnegative (t.pos hu)
      simpa [←List.append_assoc,abs_of_nonneg a,abs_of_nonneg (add_nonneg a hu),add_assoc]
        using (ih t 0).left hm hu
    | succ n =>
      have z : (s++[u]).sum - ((n+1:ℕ):ℝ)*u = s.sum-n*u := by
        simp only [List.sum_append,List.sum_singleton,Nat.cast_succ]; ring
      rw [z,List.replicate_succ',←List.append_assoc,←List.append_assoc]
      exact (ih t n).same hm hc u

def Cap (m : ℕ) (K : ℝ) (p : Row) := (∀ x ∈ p, x ∈ Set.Icc (0:ℝ) K) ∧ p.sum ≤ m*K

theorem Cap.bound (hm : 1 ≤ m) (hk : 0 ≤ K) (h : Cap m K p) :
    ∀ x ∈ loads m p, x ∈ Set.Icc (0:ℝ) (2*K) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro x hx
    have w : x=0 := (List.mem_replicate.mp hx).2
    rw [w]; exact ⟨le_rfl,by linarith⟩
  | append_singleton p x ih =>
    have hx := h.1 x (by simp)
    have t := h.2
    rw [List.sum_append,List.sum_singleton] at t
    have a : Cap m K p := ⟨fun y hy => h.1 y (List.mem_append_left _ hy),by linarith [hx.1]⟩
    have mp : 0 < (m:ℝ) := by exact_mod_cast hm
    have tb : top m p ≤ K := by
      have k := List.sum_le_sum (l:=loads m p) (f:=fun _=>top m p) (g:=id) (base hm p).2
      rw [constant,size,List.map_id,total hm] at k
      exact le_of_mul_le_mul_left (k.trans a.2) mp
    intro y hy
    rcases BatchSharp.next hm p x hy with rfl|z
    · exact ⟨add_nonneg (ih a _ (base hm p).1).1 hx.1,by linarith [hx.2]⟩
    exact ih a y z.1

def box (K x : ℝ) := max 0 (min x (2*K))

theorem box_mem (hk : 0 ≤ K) (x : ℝ) : 0 ≤ box K x ∧ box K x ≤ 2*K :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem test_sq (hk : 0 ≤ K) : Test (4*K) (fun x => (box K x)^2) := by
  intro x y h
  have hx := box_mem hk x
  have hy := box_mem hk y
  have w : box K x ≤ box K y := max_le_max le_rfl (min_le_min h le_rfl)
  have t : box K y - box K x ≤ y-x := by
    have b : min y (2*K) - min x (2*K) ≤ y-x := by
      rcases min_choice x (2*K) with g|g <;> rw [g] <;>
        linarith [min_le_left y (2*K),min_le_right y (2*K)]
    unfold box
    rcases max_choice (0:ℝ) (min y (2*K)) with g|g <;> rw [g] <;>
      linarith [le_max_left (0:ℝ) (min x (2*K)),le_max_right (0:ℝ) (min x (2*K))]
  exact ⟨pow_le_pow_left₀ hx.1 w _,by
    rw [sq_sub_sq]
    exact mul_le_mul (by linarith [hx.2,hy.2]) t (sub_nonneg.mpr w) (by positivity)⟩

theorem observed_sq (hm : 1 ≤ m) (hk : 0 ≤ K) (h : Cap m K p) :
    observe m p (fun x => (box K x)^2) = energy m p := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨a,b⟩ := Cap.bound hm hk h _ hx
  simp [box,min_eq_left b,max_eq_right a]

def Close (m : ℕ) (K e : ℝ) (p r : Row) :=
  Near m (4*K) e p r ∧ |J p - J r| ≤ K*e

theorem start (m : ℕ) (K : ℝ) : Close m K 0 [] [] := by
  refine ⟨?_, by simp⟩
  intro f hf
  simp

theorem Close.more {d : ℝ} (h : Close m K e p r) (hm : 1 ≤ m) (hk : 0 ≤ K)
    (hu : 0 ≤ u) (ub : u ≤ K) {s : Row} (hs : typeL u s) (n : ℕ)
    (hd : |s.sum-n*u| ≤ d) : Close m K (e+d) (p++s) (r++List.replicate n u) := by
  refine ⟨?_,?_⟩
  · intro f hf
    exact (h.1.batch hm (by positivity) hu hs n f hf).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hd e) (by positivity))
  have aa : typeL u (List.replicate n u) := fun _ hy => Or.inr (List.mem_replicate.mp hy).2
  rw [J_cat,J_cat,hs.sq,aa.sq,List.sum_replicate,nsmul_eq_mul]
  have err : |u*s.sum - u*(n*u)| ≤ K*d := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul ub hd (abs_nonneg _) hk
  rw [show J p + u*s.sum - (J r + u*(n*u)) = (J p-J r)+(u*s.sum-u*(n*u)) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add h.2 err)

theorem Close.cost {q : ℝ} (h : Close m K e p r) (hm : 1 ≤ m) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 ≤ K) (hp : Cap m K p) (hr : Cap m K r) :
    |actual m q p - actual m q r| ≤ 5*K*e := by
  have w := h.1 _ (test_sq hk)
  rw [observed_sq hm hk hp,observed_sq hm hk hr] at w
  have j : |(2*q-1)*(J p-J r)| ≤ K*e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hq.1], by linarith [hq.2]⟩)).trans h.2
  rw [show actual m q p - actual m q r =
    energy m p - energy m r + (2*q-1)*(J p-J r) by unfold actual; ring]
  exact (abs_add_le _ _).trans (by linarith only [w,j])


def Profile (m : ℕ) (p : Row) (h : ℕ) (a : ℝ) (t : ℕ) (b : ℝ) :=
  ∀ f : ℝ → ℝ, observe m p f = h*f a + t*f b

private theorem minimum (hm : 1 ≤ m) {a b x A B X : ℝ}
    (ha : 0 < A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hb : a ≤ b) (hx : 0 ≤ x)
    (h : ∀ f : ℝ → ℝ, observe m p f = A*f a+B*f b+X*f (a+x)) : top m p = a := by
  obtain ⟨s,es,hs⟩ := entry hm p
  apply le_antisymm
  · by_contra! hg
    let f := fun z : ℝ => if z=a then (1:ℝ) else 0
    have ez : observe m p f = 0 := by
      have eq : (loads m p).map f = (loads m p).map (fun _=>0) := by
        apply List.map_congr_left
        intro z hz
        exact if_neg (ne_of_gt (hg.trans_le ((base hm p).2 z hz)))
      rw [observe,eq,constant,mul_zero]
    have r := h f
    rw [ez,show f a=1 by simp [f]] at r
    have y : B*f b ≥ 0 := by unfold f;split <;>simp [hB]
    have z : X*f (a+x) ≥ 0 := by unfold f;split <;>simp [hX]
    linarith
  by_contra! hg
  let f := fun z : ℝ => if z=top m p then (1:ℝ) else 0
  have k : 0 ≤ (s.map f).sum := by
    apply List.sum_nonneg
    intro w hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    unfold f;split <;>norm_num
  have r := h f
  rw [observe,es,List.map_cons,List.sum_cons,show f (top m p)=1 by simp [f],
      show f a=0 from if_neg hg.ne',show f b=0 from if_neg (by linarith),
      show f (a+x)=0 from if_neg (by linarith)] at r
  linarith

variable {a b x : ℝ} {h t : ℕ}
theorem Profile.pour (z : Profile m p h a t b) (hm : 1 ≤ m) (hab : a ≤ b)
    (hx : 0 ≤ x) : Profile m (p++List.replicate h x) h (a+x) t b := by
  have aux (j : ℕ) (hj : j ≤ h) (f : ℝ → ℝ) :
      observe m (p++List.replicate j x) f =
        ((h:ℝ)-j)*f a+t*f b+j*f (a+x) := by
    induction j generalizing f with
    | zero => simpa using z f
    | succ j ih =>
      have lo : (j:ℝ) < h := by exact_mod_cast (show j<h from hj)
      have k := ih (by omega)
      have w := minimum hm (sub_pos.mpr lo) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hab hx k
      rw [List.replicate_succ',←List.append_assoc,observe,update hm,w]
      specialize k f
      unfold observe at k
      rw [k,Nat.cast_succ];ring
  intro f
  rw [aux h le_rfl]; ring

theorem Profile.rounds (z : Profile m p h a t b) (hm : 1 ≤ m) (hx : 0 ≤ x)
    (k : ℕ) (hb : a+k*x ≤ b) :
    Profile m (p++List.replicate (k*h) x) h (a+k*x) t b := by
  induction k with
  | zero => simpa using z
  | succ k ih =>
    rw [Nat.succ_mul,List.replicate_add,←List.append_assoc]
    push_cast at hb ⊢
    have ha : a+k*x ≤ b := by nlinarith
    rw [show a+((k:ℝ)+1)*x=a+k*x+x by ring]
    exact (ih ha).pour hm ha hx

theorem Profile.swap (z : Profile m p h a t b) : Profile m p t b h a := by
  intro f; rw [z f,add_comm]

theorem empty (h t : ℕ) : Profile (h+t) [] h 0 t 0 := by
  intro f
  simp [observe,loads,add_mul]

def tickets (k N : ℕ) (u L : ℝ) :=
  List.replicate (k*N) (1:ℝ) ++ List.replicate (k*N) u ++ List.replicate N L

theorem ahead (k N : ℕ) (hm : 1 ≤ k*N+N) (hk : 2 ≤ k) (L : ℝ) (hl : 1 ≤ L) :
    Profile (k*N+N) (tickets k N (1/k) L) N (1+L) (k*N) 1 := by
  have kp : 0 < (k:ℝ) := by positivity
  have ke : 0 + (k:ℝ)*(1/k) = 1 := by field_simp; ring
  have a : Profile (k*N+N) (List.replicate (k*N) 1) (k*N) 1 N 0 := by
    simpa using (empty (k*N) N).pour hm le_rfl (show (0:ℝ) ≤ 1 by norm_num)
  have g := a.swap.rounds hm (show (0:ℝ) ≤ 1/k by positivity) k ke.le
  rw [ke] at g
  exact g.pour hm le_rfl (by linarith)

theorem back (k N : ℕ) (hm : 1 ≤ k*N+N) (hk : 2 ≤ k) (L : ℝ) (hl : 1 ≤ L) :
    Profile (k*N+N) (tickets k N (1/k) L).reverse (k*N) (1/k+1) N L := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have ku : 1/(k:ℝ) ≤ L := (div_le_self zero_le_one kp).trans hl
  have a : Profile (k*N+N) (List.replicate N L) N L (k*N) 0 := by
    simpa using (empty (k*N) N).swap.pour hm le_rfl (show (0:ℝ) ≤ L by linarith)
  have g := a.swap.pour hm (show (0:ℝ) ≤ L by linarith) (show (0:ℝ) ≤ 1/k by positivity)
  rw [zero_add] at g
  simpa [tickets,List.append_assoc] using g.pour hm ku zero_le_one

theorem ideal_cost (k N : ℕ) (hm : 1 ≤ k*N+N) (hk : 2 ≤ k) (q : ℝ) (hq : 0 < q)
    (L : ℝ) (hl : 1 ≤ L) (eq : L = wsept_staircase_L_k k q) :
    let p := tickets k N (1/k) L
    2*N ≤ actual (k*N+N) q p.reverse ∧
    actual (k*N+N) q p = (1+1/(2*q*L))*actual (k*N+N) q p.reverse := by
  intro p
  have kp : 0 < (k:ℝ) := by positivity
  have f := ahead k N hm hk L hl (fun z=>z^2)
  have r := back k N hm hk L hl (fun z=>z^2)
  change energy (k*N+N) p = _ at f
  change energy (k*N+N) p.reverse = _ at r
  have j : J p = N*((k:ℝ)+1/k+L^2) := by
    simp only [p,tickets,J,List.map_append,List.map_replicate,List.sum_append,
      List.sum_replicate,nsmul_eq_mul,Nat.cast_mul]
    field_simp
  have jr : J p.reverse = J p := by simp [J]
  have cf : actual (k*N+N) q p =
      2*N*(q*((k:ℝ)+1/k+L^2)+L+((k:ℝ)-1)/(2*k)) := by
    rw [actual,f,j,Nat.cast_mul];field_simp; ring
  have cr : actual (k*N+N) q p.reverse = 2*N*(q*((k:ℝ)+1/k+L^2)+1) := by
    rw [actual,r,jr,j,Nat.cast_mul];field_simp; ring
  rw [cf,cr]
  constructor
  · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  subst L
  have w := op3556_candidate_extremizer_cost_identity k hk q hq
  dsimp only at w
  rw [w];ring

structure Wave (N : ℕ) (K d u : ℝ) (j : ℕ) (s : Row) : Prop where
  ty : typeL u s
  lo : 0 ≤ u
  hi : u ≤ K
  realSum : s.sum ≤ N*K
  idealSum : j*u ≤ N*K
  err : |s.sum-j*u| ≤ d

variable {N j j' j'' : ℕ} {s s' s'' : Row} {d d' d'' u' u'' q L : ℝ}

theorem Wave.flip (z : Wave N K d u j s) : Wave N K d u j s.reverse := by
  refine ⟨fun x hx => z.ty x (List.mem_reverse.mp hx),z.lo,z.hi,?_,z.idealSum,?_⟩
  · rw [List.sum_reverse];exact z.realSum
  rw [List.sum_reverse]; exact z.err

theorem Wave.ideal (z : Wave N K d u j s) : Wave N K 0 u j (List.replicate j u) :=
  ⟨fun x hx => Or.inr (List.mem_replicate.mp hx).2,z.lo,z.hi,
    by rw [List.sum_replicate,nsmul_eq_mul];exact z.idealSum,
    z.idealSum,by simp [nsmul_eq_mul]⟩

theorem Wave.cap (z : Wave N K d u j s) (y : Wave N K d' u' j' s')
    (w : Wave N K d'' u'' j'' s'') (hn : N ≤ m) : Cap m (3*K) (s++s'++s'') := by
  have hk := z.lo.trans z.hi
  refine ⟨?_,?_⟩
  · intro i hi
    rw [Set.mem_Icc]
    simp only [List.mem_append] at hi
    rcases hi with (a|a)|a
    · rcases z.ty _ a with hz|hz <;> constructor <;> linarith [z.lo,z.hi]
    · rcases y.ty _ a with hy|hy <;> constructor <;> linarith [y.lo,y.hi]
    rcases w.ty _ a with hw|hw <;> constructor <;> linarith [w.lo,w.hi]
  rw [List.sum_append,List.sum_append]
  linarith only [z.realSum,y.realSum,w.realSum,
    mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ m by exact_mod_cast hn) hk]

theorem Wave.cost (z : Wave N K d u j s) (y : Wave N K d' u' j' s')
    (w : Wave N K d'' u'' j'' s'') (hn : N ≤ m) (hm : 1 ≤ m) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    |actual m q (s++s'++s'') - actual m q
      (List.replicate j u ++ List.replicate j' u' ++ List.replicate j'' u'')|
      ≤ 15*K*(d+d'+d'') := by
  have hk := z.lo.trans z.hi
  have ht : 0 ≤ 3*K := by positivity
  have c := (start m (3*K)).more hm ht z.lo (by linarith [z.hi]) z.ty j z.err
  have b := c.more hm ht y.lo (by linarith [y.hi]) y.ty j' y.err
  have a := b.more hm ht w.lo (by linarith [w.hi]) w.ty j'' w.err
  simp only [List.nil_append,zero_add] at a
  have h := a.cost hm hq ht (z.cap y w hn) (z.ideal.cap y.ideal w.ideal hn)
  rwa [show 15*K=5*(3*K) by ring]

def dev {a : ℕ} (N : ℕ) (L x : ℝ) (i : Fin a → Fin n) (S : Ω n) :=
  N*L*|normHits N 1 i S - x|

def roll {a : ℕ} (u : ℝ) (i : Fin a → Fin n) (S : Ω n) : Row :=
  List.ofFn (fun j=>if i j∈S then u else 0)

theorem roll_wave {a : ℕ} {x : ℝ} (hn : 1 ≤ N) (hu : 0 ≤ u) (hu' : u ≤ L)
    (hl : L ≤ K) (hq : q ∈ Set.Ioc (0:ℝ) 1) (low : a*q*1 ≤ N*x)
    (hk : x*L ≤ K*q) (hj : (j:ℝ)=N*x) (i : Fin a → Fin n) (S : Ω n) :
    Wave N K (dev N L x i S) u j (roll u i S) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have lp := hu.trans hu'
  have kp := lp.trans hl
  obtain ⟨t,r,b⟩ := (one_row u i S).resolve_right hu.not_gt
  refine ⟨t,hu,hu'.trans hl,b.trans ?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hq.1
    linarith only [mul_le_mul_of_nonneg_right low hu,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (show 0 ≤ x by
        have := mul_nonneg (Nat.cast_nonneg a) hq.1.le
        exact nonneg_of_mul_nonneg_right (by linarith) np)) np.le,
      mul_le_mul_of_nonneg_left hk np.le]
  · have g := mul_le_mul_of_nonneg_left hk np.le
    rw [←mul_assoc,←hj] at g
    exact (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)).trans (g.trans
      (by nlinarith [mul_le_of_le_one_right (mul_nonneg np.le kp) hq.2]))
  unfold roll
  rw [r,hj,show u*countHits i S-N*x*u = N*u*(normHits N 1 i S-x) by
    unfold normHits;field_simp,abs_mul,abs_of_nonneg (mul_nonneg np.le hu)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' np.le) (abs_nonneg _)

theorem avg_dev {a : ℕ} {x δ : ℝ} (hn : 1 ≤ N) (hl : 0 ≤ L) (hp : 0 < δ)
    (hq : q ∈ Set.Ioc (0:ℝ) 1) (low : a*q*1 ≤ N*x) (up : N*x < (a+1:ℝ)*q*1)
    (big : x+1 ≤ N*δ^2) {i : Fin a → Fin n} (inj : Function.Injective i) :
    avg q (dev N L x i) ≤ N*L*(2*δ) := by
  let f : Ω n → ℝ := fun S => normHits N 1 i S - x
  have sq : avg q (fun S => f S ^ 2) ≤ δ^2 := by
    refine (mean_error hq hn zero_lt_one low up.le inj).trans ?_
    exact (div_le_iff₀ (show 0 < (N:ℝ) by exact_mod_cast hn)).mpr (by linarith)
  have h : avg q (fun S => δ*|f S|) ≤ avg q (fun S => f S ^ 2 + δ^2) := by
    apply BatchSharp.cmp ⟨hq.1.le,hq.2⟩
    intro S
    nlinarith [sq_nonneg (|f S|-δ),sq_abs (f S),mul_nonneg hp.le (abs_nonneg (f S))]
  rw [factor,plus,avg_const] at h
  unfold dev
  rw [factor]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (by
    change δ * avg q (fun S => |f S|) ≤ _
    linarith only [h,sq]) hp) (by positivity)

theorem perturbation {A B F D E R ε M : ℝ} (ratio : A = R*B)
    (hb : 2*M ≤ B) (he : 0 ≤ ε) (f : |F-A| ≤ E) (g : |D-B| ≤ E) :
    (R-ε)*D ≤ F + (1+|R-ε|)*E - 2*ε*M := by
  have h : (R-ε)*(D-B) ≤ |R-ε| * E := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left g (abs_nonneg _)
  linarith only [h,ratio,(abs_le.mp f).1,mul_le_mul_of_nonneg_left hb he]

theorem aggregate {R ε δ : ℝ} (hm : 1 ≤ m) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 ≤ K) (b : Fin n → ℝ) (E : Ω n → ℝ) (herr : avg q E ≤ 6*N*L*δ)
    (small : 90*K*L*(1+|R-ε|)*δ ≤ 2*ε)
    (pt : ∀ S, (R-ε)*actual m q (packet b S).reverse ≤ actual m q (packet b S)
      + (1+|R-ε|)*(15*K*E S) - 2*ε*N) :
    (R-ε) * bernoulli_mean_weight_list_cost m n q (fun j => b j.rev) ≤
      bernoulli_mean_weight_list_cost m n q b := by
  have h := BatchSharp.cmp hq pt
  have hcost : avg q (fun S=>actual m q (packet b S)) =
      2*bernoulli_mean_weight_list_cost m n q b := (cost_avg hm b q).symm
  rw [factor,←reverse_cost hm,minus,plus,hcost,factor,factor,avg_const] at h
  have z := mul_le_mul_of_nonneg_left herr (show 0 ≤ (1+|R-ε|)*(15*K) by positivity)
  linarith only [h,z,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg N)]

def jobs (a b : ℕ) (u L : ℝ) : Fin (a+a+b) → ℝ :=
  Fin.append (units a a 1 u) (fun _ => L)

theorem packet_eq (a b : ℕ) (u L : ℝ) (S : Ω (a+a+b)) :
    packet (jobs a b u L) S =
      roll 1 (Fin.castAdd b ∘ @Fin.castAdd a a) S ++
      roll u (Fin.castAdd b ∘ @Fin.natAdd a a) S ++
      roll L (Fin.natAdd (a+a)) S := by
  unfold packet roll
  rw [←List.ofFn_fin_append,←List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases <;>simp only [jobs,units,trial,Fin.append_left,Fin.append_right,Function.comp_apply]
  | right i => simp [jobs,units,trial]

theorem construct (k : ℕ) (hk : 2 ≤ k) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hl : 1 ≤ L) (eq : L = wsept_staircase_L_k k q)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hn : 1 ≤ N) (big : (k:ℝ)+1 ≤ N*δ^2)
    (kl : L ≤ K) (sk : k*L ≤ K*q)
    (small : 90*K*L*(1+|1+1/(2*q*L)-ε|)*δ ≤ 2*ε) :
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      ∃ b : Fin n → ℝ, (∀ j, 0 < b j) ∧
        (1+1/(2*q*L)-ε)*bernoulli_mean_weight_list_cost m n q (fun j => b j.rev) ≤
          bernoulli_mean_weight_list_cost m n q b := by
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp' : 0 < (k:ℝ) := by linarith
  have np : (1:ℝ) ≤ N := by exact_mod_cast hn
  have lp : 0 < L := by linarith
  have ku : 1/(k:ℝ) ≤ L := (div_le_self zero_le_one (by linarith : (1:ℝ) ≤ k)).trans hl
  have sk' : 1*L ≤ K*q := (mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)≤k) lp.le).trans sk
  have hm : 1 ≤ k*N+N := by omega
  have mn : N ≤ k*N+N := by omega
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2⟩
  obtain ⟨a,al,au⟩ := rounding N hq.1 zero_lt_one kp'.le
  obtain ⟨b,bl,bu⟩ := rounding N hq.1 zero_lt_one zero_le_one
  have bn : 1 ≤ b := by
    by_contra! ha
    have := hq.2
    rw [show b=0 by omega,Nat.cast_zero] at bu
    linarith
  let i : Fin a → Fin (a+a+b) := Fin.castAdd b ∘ Fin.castAdd a
  let j : Fin a → Fin (a+a+b) := Fin.castAdd b ∘ Fin.natAdd a
  let l : Fin b → Fin (a+a+b) := Fin.natAdd (a+a)
  let E := fun S => dev N L k i S + dev N L k j S + dev N L 1 l S
  refine ⟨k*N+N,a+a+b,hm,by omega,jobs a b (1/k) L,?_,?_⟩
  · intro r
    induction r using Fin.addCases with
    | left z => induction z using Fin.addCases <;>simp only [jobs,units,Fin.append_left,Fin.append_right] <;>positivity
    | right z => simpa [jobs] using lp
  have totalErr : avg q E ≤ 6*N*L*δ := by
    have ii : Function.Injective i := (Fin.castAdd_injective (a+a) b).comp (Fin.castAdd_injective a a)
    have jj : Function.Injective j := (Fin.castAdd_injective (a+a) b).comp (Fin.natAdd_injective a a)
    have ll : Function.Injective l := Fin.natAdd_injective b (a+a)
    have x := avg_dev hn lp.le hd hq al au big ii
    have y := avg_dev hn lp.le hd hq al au big jj
    have z := avg_dev hn lp.le hd hq bl bu (by linarith) ll
    unfold E
    rw [plus,plus]
    linarith only [x,y,z]
  apply aggregate hm hq' (lp.le.trans kl) _ E totalErr small
  intro S
  have ct : ((k*N:ℕ):ℝ) = N*(k:ℝ) := by push_cast;ring
  have x := roll_wave hn zero_le_one hl kl hq al sk ct i S
  have y := roll_wave hn (show (0:ℝ) ≤ 1/k by positivity) ku kl hq al sk ct j S
  have z := roll_wave hn lp.le le_rfl kl hq bl sk' (show (N:ℝ)=N*1 by ring) l S
  have f := x.cost y z mn hm hq'
  have g := z.flip.cost y.flip x.flip mn hm hq'
  obtain ⟨lt,r⟩ := ideal_cost k N hm hk q hq.1 L hl eq
  rw [packet_eq]
  refine perturbation r lt he.le f ?_
  simp only [List.reverse_append,List.reverse_replicate,tickets,E,List.append_assoc]
  rw [show dev N L k i S + dev N L k j S + dev N L 1 l S =
        dev N L 1 l S + dev N L k j S + dev N L k i S by ring]
  simpa only [List.append_assoc] using g
end
end TripleWave

theorem wsept_three_wave_sharpness (q : ℝ) (hq : 0 < q) (hu : q ≤ 1 / 2)
    (k : ℕ) (hk : 2 ≤ k) (hl : 1 ≤ wsept_staircase_L_k k q) :
    ∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      ∃ b : Fin n → ℝ, (∀ j, 0 < b j) ∧
        (1+1/(2*q*wsept_staircase_L_k k q)-ε) *
          bernoulli_mean_weight_list_cost m n q (fun j => b j.rev) ≤
          bernoulli_mean_weight_list_cost m n q b := by
  intro ε he
  let L := wsept_staircase_L_k k q
  let K := k*L/q
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have kl : L ≤ K := (le_div_iff₀ hq).mpr (by nlinarith)
  have kp := lp.trans_le kl
  let C := 90*K*L*(1+|1+1/(2*q*L)-ε|)
  have cp : 0 < C := by unfold C; positivity
  let δ := ε/C
  have hd : 0 < δ := by positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (((k:ℝ)+1)/δ^2)
  have np : 1 ≤ N := by
    have a : (0:ℝ) < N := lt_trans (by positivity) hn
    exact_mod_cast a
  apply TripleWave.construct k hk ⟨hq,by linarith⟩ hl rfl he hd np
    ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hn).le kl (div_mul_cancel₀ _ hq.ne').ge
  change C*(ε/C) ≤ 2*ε
  rw [mul_div_cancel₀ _ cp.ne'];linarith
