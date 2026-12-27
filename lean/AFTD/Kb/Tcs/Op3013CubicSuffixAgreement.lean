import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_cubic_suffix_agreement

Topic: automata   Node: efff24d64f03

Provenance: helper lemma. OP-3013, arXiv:2612.05989 Section 5. Experiment 83775. This gives a linear cost per bit shared by all suffix bands in the cubic range.

For every counter f advancing by at least one on natural states, arbitrary natural letter labels t, d<n and any Boolean test b on letters, at most 1600n admissible factors force the following for each Ready word with positive D and terminal label in [r,d]. If 2e≤M and e cubed is at most M times the square of d−r, where M=n−d−1, the terminal label equals r and the test b is constant on positions d+D through n+D.
-/

namespace GateWidth.Color

variable {α : Type}
set_option maxHeartbeats 1200000

def Last (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool) (w : List α) :=
  ∀ (e r D : ℕ), Ready f t w n d e r D → 0 < D → ∀ hw : n+D < w.length,
    t w[n+D] = r →
    (∀ i, ∀ hi : i < w.length, n ≤ i → i ≤ n+D → b w[i] = b w[n+D]) →
    ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D → b w[i] = b w[n+D]

def disagreeStep (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool)
    (c : Bool) (j q : ℕ) (a : α) : ℕ :=
  if q < d then min (d+1) (f q a)
  else if j ≤ q ∧ b a = c then j
  else if q < n then q+1 else min d (t a)

def lastLang (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool)
    (c : Bool) (j : ℕ) : Language α :=
  {w : List α | w.foldl (disagreeStep f t n d b c j) 0 ≠ d}

lemma last_safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool)
    (c : Bool) (j : ℕ) (hd : d < n) (dj : d < j) (hf : ∀ q a, q+1 ≤ f q a) :
    admissible f n d (lastLang f t n d b c j) := by
  let g := disagreeStep f t n d b c j
  have sm := small g {q | q ≠ d} n (by
    intro q a h
    unfold g disagreeStep
    split_ifs <;> omega)
  let tracks (q z : ℕ) := n < z ∨ (q = z ∧ q ≤ d) ∨ (d < q ∧ q ≤ z)
  have step (q z : ℕ) (a : α) (h : tracks q z) : tracks (g q a) (f z a) := by
    have grow := hf z a
    unfold tracks at h ⊢
    unfold g disagreeStep
    by_cases lo : q < d
    · rw [if_pos lo]
      by_cases eq : q = z
      · subst q
        omega
      omega
    rw [if_neg lo]
    split_ifs <;> omega
  have run (w : List α) : tracks (w.foldl g 0) (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩)
    | append_singleton w a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact step _ _ a ih
  refine ⟨sm.1,sm.2,?_⟩
  intro w hw ne
  change w.foldl g 0 ≠ d
  have h := run w
  unfold tracks at h
  omega

lemma last_reject (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool)
    (c : Bool) (j : ℕ) (w : List α) (e r D i : ℕ) (h : Ready f t w n d e r D)
    (dj : d < j) (ji : j ≤ i) (in' : i < n) (phase : j+D = i+1)
    (hi : i < w.length) (hit : b w[i] = c)
    (hw : n+D < w.length) (term : t w[n+D] = r)
    (after : ∀ k, ∀ hk : k < w.length, i < k → k ≤ n+D → b w[k] ≠ c) :
    w ∉ lastLang f t n d b c j := by
  let g := disagreeStep f t n d b c j
  have len := h.len
  have eqn := h.eqn
  have rd := h.hr
  have start : (w.take j).foldl g 0 = j := by
    apply segment w g (fun k => k) 0 j rfl (by omega) (by omega)
    intro k _ kj hk
    unfold g disagreeStep
    by_cases kd : k < d
    · rw [if_pos kd,h.pre k hk kd]
      omega
    split_ifs <;> omega
  -- Earlier occurrences may cause any number of resets. None goes below j.
  have bounds (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) :
      j ≤ (w.take k).foldl g 0 ∧ (w.take k).foldl g 0 ≤ k := by
    induction k, jk using Nat.le_induction with
    | base => rw [start]; exact ⟨le_rfl,le_rfl⟩
    | succ k jk ih =>
      have hk : k < w.length := by omega
      have prev := ih (by omega)
      rw [List.take_succ_eq_append_getElem hk,List.foldl_append,List.foldl_cons,List.foldl_nil]
      let q := (w.take k).foldl g 0
      change j ≤ q ∧ q ≤ k at prev
      change j ≤ g q w[k] ∧ g q w[k] ≤ k+1
      unfold g disagreeStep
      split_ifs <;> omega
  have reset : (w.take (i+1)).foldl g 0 = j := by
    have jq := (bounds i ji le_rfl).1
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]
    let q := (w.take i).foldl g 0
    change j ≤ q at jq
    change g q w[i] = j
    unfold g disagreeStep
    rw [if_neg (by omega), if_pos ⟨jq,hit⟩]
  have count : (w.take (n+D)).foldl g 0 = n := by
    have run := segment w g (fun k => k-D) (i+1) (n+D) (by omega) (by omega) hw.le
    refine (run ?_).trans (by omega)
    intro k ik kt hk
    unfold g disagreeStep
    rw [if_neg (by omega), if_neg (by rintro ⟨_,eq⟩; exact after k hk ik kt.le eq),
      if_pos (by omega)]
    omega
  have back : (w.take (n+D+1)).foldl g 0 = r := by
    rw [List.take_succ_eq_append_getElem hw,List.foldl_append,List.foldl_cons,List.foldl_nil,count]
    unfold g disagreeStep
    rw [if_neg (by omega), if_neg (by rintro ⟨_,eq⟩; exact after _ hw (by omega) le_rfl eq),
      if_neg (by omega),term,min_eq_right rd]
  have tail : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun k => d+k-w.length) (n+D+1) w.length (by omega) hw le_rfl
    intro k tk kl hk
    have tl := h.tail k hk (by omega)
    have unit := h.ht w[k] (d+k-w.length) (by omega) (by omega)
    unfold g disagreeStep
    rw [if_pos (by omega),unit]
    omega
  rw [List.take_length,Nat.add_sub_cancel] at tail
  exact fun accept => accept tail

lemma last_force (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    Forces f n d (2*n) (Last f t n d b) := by
  classical
  let U := (Finset.univ : Finset Bool) ×ˢ Finset.Ioc d n
  let K (z : Bool × ℕ) := lastLang f t n d b z.1 z.2
  refine ⟨U.image K,Finset.card_image_le.trans ?_,?_,?_⟩
  · simp only [U,Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.card_Ioc]
    omega
  · intro L hL
    obtain ⟨⟨c,j⟩,cj,rfl⟩ := Finset.mem_image.mp hL
    exact last_safe f t n d b c j hd (Finset.mem_Ioc.mp (Finset.mem_product.mp cj).2).1 hf
  intro w accept e r D h pos hw term same p hp dp pt
  by_contra bad
  let V := (Finset.Icc (d+D) (n+D)).filter fun k =>
    ∃ hk : k < w.length, b w[k] ≠ b w[n+D]
  have nonempty : V.Nonempty :=
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨dp,pt⟩,hp,bad⟩⟩
  let i := V.max' nonempty
  have mem : i ∈ V := Finset.max'_mem V nonempty
  obtain ⟨di,hi,ne⟩ := Finset.mem_filter.mp mem
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp di
  have lt : i < n := lt_of_not_ge fun ni => ne (same i hi ni up)
  let j := i+1-D
  have dj : d < j := by unfold j; omega
  have ji : j ≤ i := by unfold j; omega
  have phase : j+D = i+1 := by unfold j; omega
  have later (k : ℕ) (hk : k < w.length) (ik : i < k) (kt : k ≤ n+D) :
      b w[k] ≠ b w[i] := by
    intro eq
    have ki : k ≤ i := Finset.le_max' V k (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,kt⟩,hk,fun a => ne (eq.symm.trans a)⟩)
    omega
  have member : (b w[i],j) ∈ U :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Ioc.mpr ⟨dj,by omega⟩⟩
  exact last_reject f t n d b (b w[i]) j w e r D i h dj ji lt phase hi rfl hw term later
    (accept _ (Finset.mem_image.mpr ⟨_,member,rfl⟩))

end GateWidth.Color

namespace GateWidth.Color

def quota (M i : ℕ) := 4*(Nat.sqrt (M*(i+1))-Nat.sqrt (M*i)+1)

lemma quota_sum (M : ℕ) : (∑ i ∈ Finset.range M, quota M i) ≤ 8*M := by
  have total (k : ℕ) :
      (∑ i ∈ Finset.range k, quota M i) = 4*(Nat.sqrt (M*k)+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have inc := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left M (Nat.le_succ k))
      change Nat.sqrt (M*k) ≤ Nat.sqrt (M*(k+1)) at inc
      rw [Finset.sum_range_succ,ih,quota]
      omega
  rw [total,Nat.sqrt_eq]
  omega

lemma quota_bound (M i x : ℕ) (hp : 0 < M) (h : (i+1)^3 ≤ M*x^2) :
    1 ≤ quota M i ∧ i+1 ≤ quota M i*x := by
  refine ⟨by unfold quota; omega,?_⟩
  let a := Nat.sqrt (M*i)
  let y := Nat.sqrt (M*(i+1))
  let A := y-a+1
  have ay : a ≤ y := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left M (Nat.le_succ i))
  have yp : 0 < y := Nat.sqrt_pos.mpr (Nat.mul_pos hp (Nat.succ_pos _))
  have add : y+1 = A+a := by unfold A; omega
  have lo : a^2 ≤ M*i := Nat.sqrt_le' _
  have hi : M*(i+1) < (y+1)^2 := Nat.lt_succ_sqrt' _
  have bound : M ≤ quota M i*y := by
    calc
      M ≤ A*(y+1+a) := by
        rw [add] at hi ⊢
        rw [show (A+a)^2 = a^2+A*(A+a+a) by ring, Nat.mul_add, Nat.mul_one] at hi
        omega
      _ ≤ A*(4*y) := Nat.mul_le_mul_left A (by omega)
      _ = quota M i*y := by change A*(4*y) = 4*A*y; ring
  have sq : M ≤ (quota M i)^2*(i+1) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      M*M ≤ (quota M i*y)*(quota M i*y) := Nat.mul_self_le_mul_self bound
      _ = (quota M i)^2*y^2 := by ring
      _ ≤ (quota M i)^2*(M*(i+1)) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = M*((quota M i)^2*(i+1)) := by ring
  apply Nat.mul_self_le_mul_self_iff.mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos i)
  calc
    (i+1)*((i+1)*(i+1)) = (i+1)^3 := by ring
    _ ≤ M*x^2 := h
    _ ≤ (quota M i)^2*(i+1)*x^2 := Nat.mul_le_mul_right _ sq
    _ = (i+1)*((quota M i*x)*(quota M i*x)) := by ring

end GateWidth.Color

namespace GateWidth.Color
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {n d : ℕ}

set_option maxHeartbeats 1200000

def Local (f : ℕ → α → ℕ) (t : α → ℕ) (n d e : ℕ) (b : α → Bool) (w : List α) :=
  ∀ (r D : ℕ), Ready f t w n d e r D → 0 < D → 128 ≤ d-r →
    2*e ≤ n-(d+1) → e^3 ≤ (n-(d+1))*(d-r)^2 →
    ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
    t w[n+D] = r ∧ ∀ i, ∀ hi : i < w.length, n ≤ i → i ≤ n+D → b w[i] = b w[n+D]

lemma local_force (rule : ColorRule f t n d) (hd : d < n) (b : α → Bool) (i : ℕ) :
    Forces f n d (162*quota (n-(d+1)) i) (Local f t n d (i+1) b) := by
  let M := n-(d+1)
  let K := quota M i
  let e := i+1
  let H := e/(8*K)+2
  let S := 2*H+1
  let L (j : ℕ) := n-e+j*(H-1)
  let Q (j : ℕ) (w : List α) :=
    d+1 ≤ L j → L j+H ≤ n-S+1 → H+1 ≤ e → d+1+e ≤ L j+H → S+1 ≤ d →
      Constant f t n d (L j) H S e b w ∧ Equal f t n d (L j) H S e w
  have kh : 1 ≤ K := by unfold K quota; omega
  have hh : 2 ≤ H := Nat.le_add_left _ _
  have each (j : ℕ) (_ : j < 8*K+1) : Forces f n d 18 (Q j) := by
    by_cases legal : d+1 ≤ L j ∧ L j+H ≤ n-S+1 ∧ H+1 ≤ e ∧ d+1+e ≤ L j+H ∧ S+1 ≤ d
    · obtain ⟨dl,ls,he,de,sd⟩ := legal
      exact (rule (L j) H S e b (by omega) le_rfl dl ls he de sd).mono le_rfl
        fun _ h _ _ _ _ _ => h
    exact Forces.pure fun _ a c g l m => False.elim (legal ⟨a,c,g,l,m⟩)
  refine (Forces.ranged _ _ _ each).mono ?_ ?_
  · change (8*K+1)*18 ≤ 162*K
    omega
  intro w all r D ready pos big mid cube hw rt td
  have len := ready.len
  have eq := ready.eqn
  have hr := ready.hr
  have he : e = i+1 := rfl
  have size : e ≤ K*(d-r) := (quota_bound M i (d-r) (by unfold M; omega) cube).2
  have small : 8*(e/(8*K)) ≤ d-r := by
    apply Nat.le_of_mul_le_mul_left _ kh
    calc
      K * (8*(e/(8*K))) = e/(8*K)*(8*K) := by ring
      _ ≤ e := Nat.div_mul_le_self _ _
      _ ≤ _ := size
  have hsmall : 3*H+2 ≤ d-r ∧ H+1 ≤ e ∧ S+1 ≤ d-r := by
    unfold S H
    omega
  have locate (z : ℕ) (hz : z ≤ D) :
      ∃ j, L j ≤ n-e+z ∧ n-e+z+1 < L j+H ∧
        Constant f t n d (L j) H S e b w ∧ Equal f t n d (L j) H S e w := by
    let j := z/(H-1)
    have lo : j*(H-1) ≤ z := Nat.div_mul_le_self _ _
    have hi : z < (j+1)*(H-1) := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ z (by omega)
    have cap : e < 8*K*(H-1) := by
      rw [show H-1=e/(8*K)+1 by unfold H; omega]
      exact Nat.lt_mul_div_succ e (by omega)
    have jb : j < 8*K+1 := by
      by_contra! bad
      have := Nat.mul_le_mul_right (H-1) (show 8*K ≤ j by omega)
      omega
    rw [Nat.succ_mul] at hi
    have l : L j = n-e+j*(H-1) := rfl
    refine ⟨j,by omega,by omega,all j jb (by omega) ?_ (by omega) (by omega) (by omega)⟩
    unfold S
    omega
  obtain ⟨j,jl,jr,_,endpt⟩ := locate D le_rfl
  have term := endpt r D ready hsmall.2.2 (by omega) (by omega) hw rt td
  have hn : n < w.length := by omega
  have same (z : ℕ) (hz : z ≤ D) (hwz : n+z < w.length) : b w[n+z] = b w[n] := by
    induction z with
    | zero => rfl
    | succ z ih =>
      obtain ⟨l,lo,hi,cons,_⟩ := locate z (by omega)
      have prev := ih (by omega) (by omega)
      have step := cons r D ready hsmall.2.2 (n+z) (n+(z+1)) (by omega) hwz
        (by omega) (by omega) (by omega)
      exact step.symm.trans prev
  refine ⟨term,?_⟩
  intro p hp np pt
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le np
  exact (same z (by omega) hp).trans (same D le_rfl hw).symm

end GateWidth.Color

open GateWidth GateWidth.Color

theorem op_3013_cubic_suffix_agreement {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (b : α → Bool) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (1600*n) (fun w =>
      ∀ (e r D : ℕ), GateWidth.Ready f t w n d e r D → 0 < D →
        2*e ≤ n-(d+1) → e^3 ≤ (n-(d+1))*(d-r)^2 →
        ∀ hw : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
        t w[n+D] = r ∧ ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D → b w[i] = b w[n+D]) := by
  let M := n-(d+1)
  have rule := op_3013_consecutive_window_rule f t n d hd hf
  have bulk := Forces.budget M (fun i => 162*quota M i) (fun i => Local f t n d (i+1) b)
    (fun i _ => local_force rule hd b i)
  refine (((short_waits f t n d hd hf).joint (last_force f t n d b hd hf)).joint bulk).mono ?_ ?_
  · rw [← Finset.mul_sum]
    have := quota_sum M
    have mm : M ≤ n := by unfold M; omega
    omega
  rintro w ⟨⟨short,last⟩,all⟩ e r D ready pos mid cube hw rt td
  have eq := ready.eqn
  have hr := ready.hr
  by_cases sm : d-r < 128
  · obtain ⟨p,_,_,rp,low,early,_⟩ :=
      (short r hr).2 sm e r D (n+D) ready le_rfl hw (by omega) rt (by omega) (by omega) (by omega)
    omega
  cases e with
  | zero => omega
  | succ i =>
    obtain ⟨term,tail⟩ := all i (by unfold M; omega) r D ready pos (by omega) mid cube hw rt td
    exact ⟨term,last (i+1) r D ready pos hw term tail⟩
