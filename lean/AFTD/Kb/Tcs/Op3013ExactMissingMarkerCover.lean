import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013AncestorScales
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison

/-!
# op_3013_exact_missing_marker_cover

Topic: automata   Node: d8878c205b9e

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Exact-terminal branch of op_3013_missing_marker_cover. Translated rank blocks from sharing.md with adaptive return at the terminal in the radius descent. Experiment 84864.

For any advancing natural counter with d<n and arbitrary letter labels, at most 33000 n admissible factors force GateWidth.Share.covered on every Ready word with positive D, label r at position n+D and 4(d−r)<n−(d+1).
-/

namespace GateWidth.Packed
set_option maxHeartbeats 2000000
def group (v h k : ℕ) : Prop := ∃ u, u%3=h ∧ k=(v+4)*2^u
def Y (m k : ℕ) := 2^(m-k)
def C (m k : ℕ) := 2^(m-(k-k/32))
def B (m k : ℕ) := 2^(m-k/2)
def W (m k : ℕ) := if 8*k ≤ m then 2*B m (8*k) else 0
def fee (m k : ℕ) := 2^(m-k/32)

lemma sparse {v h i j : ℕ} (a : group v h i) (b : group v h j)
    (lt : i < j) : 8*i ≤ j := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨w,hw,rfl⟩ := b
  have uw : u < w := by
    by_contra! bad
    exact (not_le.mpr lt) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two bad))
  have hw' := Nat.pow_le_pow_right Nat.zero_lt_two (show 3+u ≤ w by omega)
  rw [pow_add] at hw'
  calc
    _ = (v+4)*(2^3*2^u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw'

lemma choose_group (a : ℕ) (ha : 128 ≤ a) :
    ∃ v < 32, ∃ h < 3, ∃ k, group v h k ∧ 35*a ≤ 32*k ∧ 4*k ≤ 5*a := by
  let u := Nat.log 2 a - 4
  let v := a / 2^u
  have lm : 4 ≤ Nat.log 2 a :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega)
  have low : 16*2^u ≤ a := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 4+u=Nat.log 2 a by unfold u; omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have up : a < 32*2^u := by
    rw [show (32:ℕ)=2^5 by decide,← pow_add,show 5+u=Nat.log 2 a+1 by unfold u; omega]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have one : v*2^u ≤ a := Nat.div_mul_le_self _ _
  have two : a < v*2^u+2^u := by
    rw [← Nat.succ_mul,Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  refine ⟨v,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr up,u%3,by omega,
    (v+4)*2^u,⟨u,rfl,rfl⟩,?_⟩
  rw [Nat.add_mul]
  omega

lemma cheap {M m k : ℕ} (up : M < 2^(m+1)) (sm : k ≤ m) :
    C m k ≤ fee m k ∧ B m k ≤ fee m k ∧ Y m k ≤ fee m k ∧
    (M / C m k) * Y m k ≤ 2*fee m k := by
  unfold C B Y fee
  refine ⟨Nat.pow_le_pow_right Nat.zero_lt_two (by omega),
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega),
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega),?_⟩
  have div : M / 2^(m-(k-k/32)) < 2^(1+(k-k/32)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rwa [← pow_add,show 1+(k-k/32)+(m-(k-k/32))=m+1 by omega]
  refine (Nat.mul_le_mul_right _ div.le).trans ?_
  rw [← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

lemma sum_fee (m : ℕ) : (∑ k ∈ Finset.range (m+1), fee m k) ≤ 64*2^m := by
  have bound (s : ℕ) (hs : s ≤ m+1) :
      (∑ k ∈ Finset.range s, fee m k) + (64-s%32)*fee m s ≤ 64*2^m := by
    induction s with
    | zero => simp [fee]
    | succ s ih =>
      rw [Finset.sum_range_succ]
      have prev := ih (by omega)
      by_cases h : s%32 = 31
      · rw [h] at prev
        have p : fee m s = 2*fee m (s+1) := by
          unfold fee
          rw [← pow_succ',show m-s/32 = m-(s+1)/32+1 by omega]
        rw [show (s+1)%32 = 0 by omega]
        omega
      · rw [show fee m (s+1)=fee m s by unfold fee; rw [show (s+1)/32=s/32 by omega]]
        rw [show 64-s%32 = 64-(s+1)%32+1 by omega,Nat.succ_mul] at prev
        omega
  exact (Nat.le_add_right _ _).trans (bound _ le_rfl)

lemma power_size (a : ℕ) (ha : 128 ≤ a) : 2*(2*a+1) ≤ 2^(a/4) := by
  have grow (t : ℕ) (ht : 32 ≤ t) : 16*(t+1) ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  have := grow (a/4) (by omega)
  omega

lemma costs {M m e a k D x : ℕ} (lo : 2^m ≤ M) (up : M < 2^(m+1))
    (log : a=m-Nat.log 2 e) (ep : 0<e) (large : 128 ≤ a)
    (ek : 35*a ≤ 32*k) (ke : 4*k ≤ 5*a)
    (xm : x ≤ Y m k) (ed : e = D+x) (sm : k ≤ m) :
    (k+1)*e ≤ B m k ∧ B m k ≤ M ∧ W m k < B m k ∧
      256*(M+D)*W m k < D*D := by
  have lg : Nat.log 2 e = m-a := by omega
  have le : 2^(m-a) ≤ e := by rw [←lg]; exact Nat.pow_log_le_self _ ep.ne'
  have ue : e < 2^(m-a+1) := by rw [←lg]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have small : 2*e ≤ M := by
    have := Nat.pow_le_pow_right Nat.zero_lt_two (show m-a+1+1 ≤ m by omega)
    rw [pow_succ'] at this
    omega
  have big : 2^(m-a-1) ≤ D := by
    have dx : x ≤ 2^(m-a-1) := xm.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    rw [show m-a=m-a-1+1 by omega,pow_succ'] at le
    omega
  have lk : (k+1)*e ≤ B m k := by
    have kpow : k+1 ≤ 2^(a/4) := by have := power_size a large; omega
    refine (Nat.mul_le_mul kpow ue.le).trans ?_
    unfold B
    rw [←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have bm : B m k ≤ M := le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) lo
  have db : 0 < D := lt_of_lt_of_le (Nat.two_pow_pos _) big
  refine ⟨lk,bm,?_,?_⟩
  · unfold W B
    split
    · rw [←pow_succ']
      exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    exact Nat.two_pow_pos _
  unfold W
  split
  · have sm' : M+D ≤ 2^(m+2) := by rw [pow_succ']; omega
    have yy : 256*(M+D)*(2*B m (8*k)) ≤ 2^8*2^(m+2)*(2*B m (8*k)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 sm')
    refine lt_of_le_of_lt yy (lt_of_lt_of_le ?_ (Nat.mul_le_mul big big))
    unfold B
    rw [←pow_succ',←pow_add,←pow_add,←pow_add]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  rw [Nat.mul_zero]
  exact Nat.mul_pos db db

lemma exponent {M m e x a b : ℕ} (lo : 2^m ≤ M)
    (log : a=m-Nat.log 2 e) (lb : b=Nat.log 2 x)
    (xp : 0 < x) (large : 128 ≤ a)
    (bad : 2*e ≤ M → e^3 ≤ M*x^2 → False) : 3*a < 2*(m-b)+3 := by
  have ue : e < 2^(m-a+1) := by
    rw [show m-a = Nat.log 2 e by omega]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have small : 2*e ≤ M := by
    have := Nat.pow_le_pow_right Nat.zero_lt_two (show m-a+1+1 ≤ m by omega)
    rw [pow_succ'] at this
    omega
  have lx : 2^b ≤ x := by rw [lb]; exact Nat.pow_log_le_self _ xp.ne'
  have h : m+b*2 < (m-a+1)*3 := by
    by_contra! inv
    apply bad small
    calc
      e^3 ≤ (2^(m-a+1))^3 := Nat.pow_le_pow_left ue.le _
      _ ≤ 2^m*(2^b)^2 := by
        rw [←pow_mul,←pow_mul,←pow_add]
        exact Nat.pow_le_pow_right Nat.zero_lt_two inv
      _ ≤ M*x^2 := Nat.mul_le_mul lo (Nat.pow_le_pow_left lx _)
  omega

end GateWidth.Packed

namespace GateWidth.Packed
variable {α : Type}
open scoped Classical
set_option maxHeartbeats 1200000

/-- Number of passed gates after i letters of the upper word. Continue past M
to distinguish a premature exit from reaching the terminal gate on time. -/
noncomputable def run (mask : ℕ → α → Prop) (w : List α) (d s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let q := run mask w d s i
    if h : d+1+i < w.length then
      if mask (q+s) w[d+1+i] then q else q+1
    else q+1

lemma run_step (mask : ℕ → α → Prop) (w : List α) (d s i : ℕ) (h : d+1+i < w.length) :
    run mask w d s (i+1) =
      if mask (run mask w d s i+s) w[d+1+i] then run mask w d s i
      else run mask w d s i+1 := by
  rw [run]
  rw [dif_pos h]

lemma run_mono (mask : ℕ → α → Prop) (w : List α) (d s : ℕ) :
    Monotone (run mask w d s) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [run]
  split_ifs <;> omega

/-- On the same physical input the two shifted scans preserve their order.
At equality of the mask indices they make exactly the same decision. -/
lemma run_adjacent (mask : ℕ → α → Prop) (w : List α) (d s i : ℕ)
    (h : d+1+i ≤ w.length) :
    run mask w d s i ≤ run mask w d (s+1) i+1 := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    have hi : d+1+i < w.length := by omega
    have prev := ih hi.le
    rw [run_step mask w d s i hi,run_step mask w d (s+1) i hi]
    by_cases eq : run mask w d s i+s = run mask w d (s+1) i+(s+1)
    · rw [eq]
      split <;> omega
    · split_ifs <;> omega

noncomputable def slideStep (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (mask : ℕ → α → Prop) (s q : ℕ) (a : α) : ℕ :=
  if q < d then min (d+1) (f q a)
  else if d < q ∧ mask (q-(d+1)+s) a then q
  else if q < n then q+1 else min d (t a)

def slideLang (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (mask : ℕ → α → Prop) (s : ℕ) : Language α :=
  {w : List α | w.foldl (slideStep f t n d mask s) 0 ≠ d}

lemma slide_safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (mask : ℕ → α → Prop)
    (s : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    admissible f n d (slideLang f t n d mask s) := by
  let g := slideStep f t n d mask s
  have sm := small g {q | q ≠ d} n (by
    intro q a h
    unfold g slideStep
    split_ifs <;> omega)
  let track (q r : ℕ) := n < r ∨ (q = r ∧ q ≤ d) ∨ (d < q ∧ q ≤ r)
  have keep (q r : ℕ) (a : α) (h : track q r) : track (g q a) (f r a) := by
    have step := hf r a
    unfold track at *
    by_cases eq : q = r
    · subst r
      unfold g slideStep
      split_ifs <;> omega
    · unfold g slideStep
      split_ifs <;> omega
  have tr (w : List α) : track (w.foldl g 0) (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩)
    | append_singleton w a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ a ih
  refine ⟨sm.1,sm.2,?_⟩
  intro w hw ne
  change w.foldl g 0 ≠ d
  have trw := tr w
  unfold track at trw
  omega

lemma slide_hit (f : ℕ → α → ℕ) (t : α → ℕ) (n d M : ℕ) (mask : ℕ → α → Prop)
    (s : ℕ) (mn : d+1+M=n) (w : List α) (e r D : ℕ)
    (ready : Ready f t w n d e r D) (hw : n+D < w.length)
    (term : t w[n+D]=r) (pass : ¬mask (M+s) w[n+D])
    (timed : run mask w d s (M+D) = M) :
    w ∉ slideLang f t n d mask s := by
  let g := slideStep f t n d mask s
  have hd := ready.hd
  have len := ready.len
  have hr := ready.hr
  have eqn := ready.eqn
  have pre : (w.take (d+1)).foldl g 0 = d+1 := by
    apply segment w g (fun i => i) 0 (d+1) rfl (by omega) (by omega)
    intro i _ hi hi'
    unfold g slideStep
    by_cases lo : i < d
    · rw [if_pos lo,ready.pre i hi' lo]
      omega
    · split_ifs <;> omega
  have upper (i : ℕ) (hi : i ≤ M+D) :
      (w.take (d+1+i)).foldl g 0 = d+1+run mask w d s i := by
    induction i with
    | zero => simpa [run] using pre
    | succ i ih =>
      have hh : d+1+i < w.length := by omega
      have bnd := (run_mono mask w d s hi).trans timed.le
      rw [Nat.add_succ (d+1) i,List.take_succ_eq_append_getElem hh,List.foldl_append,ih (by omega)]
      simp only [List.foldl_cons,List.foldl_nil,g,slideStep]
      rw [run_step mask w d s i hh] at bnd ⊢
      rw [if_neg (by omega : ¬d+1+run mask w d s i < d), Nat.add_sub_cancel_left]
      by_cases hit : mask (run mask w d s i+s) w[d+1+i]
      · rw [if_pos ⟨by omega,hit⟩,if_pos hit]
      · rw [if_neg hit] at bnd
        rw [if_neg (fun h : d < d+1+run mask w d s i ∧ mask (run mask w d s i+s) w[d+1+i] => hit h.2),if_pos (by omega),if_neg hit]
        omega
  have atN : (w.take (n+D)).foldl g 0 = n := by
    have u := upper (M+D) le_rfl
    rw [timed,mn,show d+1+(M+D)=n+D by omega] at u
    exact u
  have reset : (w.take (n+D+1)).foldl g 0 = r := by
    rw [List.take_succ_eq_append_getElem hw,List.foldl_append,atN]
    simp only [List.foldl_cons,List.foldl_nil,g,slideStep]
    rw [if_neg (by omega : ¬n<d),show n-(d+1)=M by omega,
      if_neg (fun h : d < n ∧ mask (M+s) w[n+D] => pass h.2),if_neg (lt_irrefl n),term,min_eq_right hr]
  have post : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun i => d+i-w.length) (n+D+1) w.length (by omega) (by omega) le_rfl
    intro i hi _ hi'
    have hl := ready.tail i hi' (by omega)
    have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
    unfold g slideStep
    rw [if_pos (by omega),unit]
    omega
  rw [List.take_length,Nat.add_sub_cancel] at post
  exact fun h => h post

lemma slides (f : ℕ → α → ℕ) (t : α → ℕ) (n d M L : ℕ) (mask : ℕ → α → Prop)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n) :
    Forces f n d (L+1) (fun w => ∀ e r D, Ready f t w n d e r D →
      ∀ hw : n+D < w.length, t w[n+D]=r → ∀ a b, a ≤ b → b ≤ L →
        (∀ s, a ≤ s → s ≤ b → ¬mask (M+s) w[n+D]) →
        M < run mask w d a (M+D) → run mask w d b (M+D) ≤ M → False) := by
  let K := slideLang f t n d mask
  refine ⟨(Finset.range (L+1)).image K,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro k hk
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
    exact slide_safe f t n d mask s hd hf
  intro w accept e r D ready hw term a b ab bl pass first last
  have go (s : ℕ) (lo : a ≤ s) (hi : s ≤ b) : M < run mask w d s (M+D) := by
    induction s,lo using Nat.le_induction with
    | base => exact first
    | succ s lo ih =>
      have prev := ih (by omega)
      have step := run_adjacent mask w d s (M+D) (by omega)
      by_contra! small
      apply slide_hit f t n d M mask (s+1) mn w e r D ready hw term
        (pass _ (by omega) hi) (by omega)
      exact accept _ (Finset.mem_image_of_mem K (Finset.mem_range.mpr (by omega)))
  exact (go b ab le_rfl).not_ge last

end GateWidth.Packed

namespace GateWidth.Packed

lemma find_group (a : ℕ → ℕ) (M D W : ℕ) (ha : ∀ i, a i ≤ 1)
    (big : 256*(M+D)*W < D*D) (pos : 1 ≤ W)
    (enough : D ≤ ∑ i ∈ Finset.range (M+D), a i)
    (late : (∑ i ∈ Finset.Ico M (M+D), a i) ≤ W) :
    ∃ s b : ℕ, s+W ≤ M ∧ s ≤ b ∧ b ≤ M+D ∧ W ≤ (∑ i ∈ Finset.Ico s b, a i) ∧
      b + (∑ i ∈ Finset.Ico b (M+D), a i) < s+D := by
  by_contra fail
  have d8 : 8 ≤ D := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right D (show D ≤ 256 by omega)
    have h₂ := Nat.mul_le_mul_left (256*(M+D)) pos
    rw [Nat.mul_one] at h₂
    omega
  have bound (k : ℕ) : ∀ s ≤ M, M ≤ s+k →
      D*(∑ i ∈ Finset.Ico s (M+D), a i) ≤ 8*(M-s+D)*W := by
    induction k with
    | zero =>
      intro s hs hk
      have : s = M := by omega
      subst s
      exact (Nat.mul_le_mul_left D late).trans (Nat.mul_le_mul_right W (by omega))
    | succ k ih =>
      intro s hs hk
      let b := min M (s+D/4)
      have sb : s ≤ b := by unfold b; omega
      have bm : b ≤ M := min_le_left _ _
      have tail := ih b bm (by unfold b; omega)
      have short : 2*(∑ i ∈ Finset.Ico b (M+D), a i) < D := by
        by_contra! full
        have h₁ := Nat.mul_le_mul_left D full
        have h₂ := Nat.mul_le_mul_right W (show 2*(8*(M-b+D)) ≤ 256*(M+D) by omega)
        rw [show 2*(8*(M-b+D))*W = 2*(8*(M-b+D)*W) by ring] at h₂
        rw [show D*(2*(∑ i ∈ Finset.Ico b (M+D), a i)) =
            2*(D*(∑ i ∈ Finset.Ico b (M+D), a i)) by ring] at h₁
        omega
      have few : (∑ i ∈ Finset.Ico s b, a i) ≤ W := by
        by_contra! many
        have len : (∑ i ∈ Finset.Ico s b, a i) ≤ b-s := calc
          _ ≤ ∑ _i ∈ Finset.Ico s b, 1 := Finset.sum_le_sum fun i _ => ha i
          _ = _ := by simp
        exact fail ⟨s,b,by omega,sb,by omega,many.le,by unfold b at *; omega⟩
      rw [← Finset.sum_Ico_consecutive a sb (show b ≤ M+D by omega), Nat.mul_add]
      by_cases last : b=M
      · rw [last] at few ⊢
        refine (Nat.add_le_add (Nat.mul_le_mul_left D few)
          (Nat.mul_le_mul_left D late)).trans ?_
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right W (by omega)
      · refine (Nat.add_le_add (Nat.mul_le_mul_left D few) tail).trans ?_
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right W (by unfold b at *; omega)
  have contradiction := bound M 0 (by omega) (by omega)
  rw [Nat.Ico_zero_eq_range] at contradiction
  have edge := Nat.mul_le_mul_right W (show 8*(M-0+D) ≤ 256*(M+D) by omega)
  exact (not_le.mpr big) ((Nat.mul_le_mul_left D enough).trans (contradiction.trans edge))

end GateWidth.Packed

namespace GateWidth.Packed
variable {α : Type}
set_option maxHeartbeats 1600000

/-- The broad trigger releases the counter at W. A missed narrow test at q
and a successful one C steps later implement the required shift. -/
def BackTest (f : ℕ → α → ℕ) (t : α → ℕ) (n d Y Z W q C : ℕ) (w : List α) : Prop :=
  W+C ≤ q → q ≤ n → ∀ e r D p, Ready f t w n d e r D →
    trigger t w d (d-Y) p → p+C = W+D → C ≤ D →
    ∀ ht : n+D < w.length, t w[n+D] = r →
    ∀ hv : q+D < w.length, d-Z ≤ t w[q+D] → t w[q+D] ≤ d →
    ∀ hu : q+D-C < w.length, d-Z ≤ t w[q+D-C] ∧ t w[q+D-C] ≤ d

lemma backTest_force (f : ℕ → α → ℕ) (t : α → ℕ) (n d Y Z W q C : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (hZ : Z ≤ Y)
    (hC : 0 < C) (hW : d < W) :
    Forces f n d 1 (BackTest f t n d Y Z W q C) := by
  classical
  by_cases valid : W+C ≤ q ∧ q ≤ n
  swap
  · exact Forces.pure fun _ a b => False.elim (valid ⟨a,b⟩)
  obtain ⟨wq,qn⟩ := valid
  -- The trigger reads positivity, the narrower probe reads the low bit.
  let u (a : α) := if d-Z ≤ t a ∧ t a ≤ d then 1 else
    if d-Y ≤ t a ∧ t a ≤ d then 2 else 0
  let ret (a : α) := min d (t a)
  let g := jumpGate f u ret n d 1 W q C 0 false
  let K := jumpLanguage f u ret n d 1 W q C 0 false
  have safe : admissible f n d K :=
    jump_admissible f u ret n d 1 W q C 0 false hd hW (by omega) (Or.inl hC)
      (fun _ => min_le_left _ _) hf
  refine ⟨{K}, by simp, by simpa using safe, ?_⟩
  intro w accepts _ _ e r D p ready tr matchp cD ht term hv lo hi hu
  by_contra fail
  obtain ⟨hp,dp,py,pd,prior⟩ := tr
  have fire : 1 ≤ u w[p] ∧ u w[p] ≤ W+1 := by
    dsimp only [u]
    split_ifs <;> omega
  have wait (i : ℕ) (h : i < w.length) (di : d < i) (ip : i < p) :
      ¬ (1 ≤ u w[i] ∧ u w[i] ≤ W+1) := by
    have none := prior i h di ip
    dsimp only [u]
    split_ifs <;> omega
  have low : (u w[q+D-C]).testBit 0 = false := by
    dsimp only [u]
    rw [if_neg fail]
    split <;> decide
  have high : (u w[q+D]).testBit 0 ≠ false := by
    dsimp only [u]
    rw [if_pos ⟨lo,hi⟩]
    decide
  have start : (w.take W).foldl g 0 = W := by
    apply segment w g (fun i => i) 0 W rfl (by omega) (by omega)
    intro i _ lt h
    dsimp only [g,jumpGate]
    by_cases small : i < d
    · rw [if_pos small,ready.pre i h small]
      omega
    · split_ifs <;> omega
  have hold : (w.take p).foldl g 0 = W := by
    apply segment w g (fun _ => W) W p start (by omega) hp.le
    intro i wi ip h
    dsimp only [g,jumpGate]
    rw [if_neg (by omega),if_pos ⟨rfl,wait i h (by omega) ip⟩]
  have first : (w.take (q+D-C)).foldl g 0 = q := by
    have walk := segment w g (fun i => i+C-D) p (q+D-C) (by omega) (by omega) hu.le
    refine (walk ?_).trans (by omega)
    intro i pi iq h
    dsimp only [g,jumpGate]
    rw [if_neg (by omega),if_neg ?_,if_neg (by rintro ⟨eq,_⟩; omega),if_pos (by omega)]
    · omega
    · rintro ⟨eq,no⟩
      have eip : i=p := by omega
      subst i
      exact no fire
  have turn : (w.take (q+D-C+1)).foldl g 0 = q+1-C := by
    rw [List.take_succ_eq_append_getElem hu,List.foldl_append,first]
    simp only [List.foldl_cons,List.foldl_nil,g,jumpGate]
    rw [if_neg (by omega),if_neg (by rintro ⟨eq,_⟩; omega),if_pos ⟨True.intro,low⟩]
  have miss (i : ℕ) (h : i < w.length) (j : ℕ) (eq : j+D=i) :
      ¬ (j=q ∧ (u w[i]).testBit 0 = false) := by
    rintro ⟨rfl,pol⟩
    subst i
    exact high pol
  have count : (w.take (n+D)).foldl g 0 = n := by
    have walk := segment w g (fun i => i-D) (q+D-C+1) (n+D) (by omega) (by omega) ht.le
    refine (walk ?_).trans (by omega)
    intro i qi it h
    dsimp only [g,jumpGate]
    rw [if_neg (by omega),if_neg (by rintro ⟨eq,_⟩; omega),
      if_neg (miss i h (i-D) (by omega)),if_pos (by omega)]
    omega
  have rd := ready.hr
  have back : (w.take (n+D+1)).foldl g 0 = r := by
    rw [List.take_succ_eq_append_getElem ht,List.foldl_append,count]
    simp only [List.foldl_cons,List.foldl_nil,g,jumpGate]
    rw [if_neg (by omega),if_neg (by rintro ⟨eq,_⟩; omega),
      if_neg (miss _ ht n rfl),if_neg (by omega)]
    exact (congrArg (min d) term).trans (min_eq_right rd)
  have len := ready.len
  have eqn := ready.eqn
  have post : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun i => d+i-w.length) (n+D+1) w.length (by omega) (by omega) le_rfl
    intro i ti il h
    have a := ready.tail i h (by omega)
    have b := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
    dsimp only [g,jumpGate]
    rw [if_pos (by omega),b]
    omega
  have no : w.foldl g 0 ≠ d := accepts K (Finset.mem_singleton_self _)
  exact no (by simpa using post)

lemma descend (f : ℕ → α → ℕ) (t : α → ℕ) (n d M Y Z C : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (hY : 1 ≤ Y) (hZ : Z ≤ Y) (hc : 2*Y ≤ C) :
    Forces f n d (100*(C+(M/C+1)*Y)) (fun w => ∀ e r D, Ready f t w n d e r D →
      ∀ hw : n+D < w.length, t w[n+D]=r → d-r ≤ Z → 4*C ≤ e →
      Share.early t w d e Y → Share.early t w d e Z) := by
  let start := d+1+C-Y
  have each (j : ℕ) (_ : j < M/C+1) (a : ℕ) (_ : a < 2*Y) :=
    backTest_force f t n d Y Z (start+a) (n-j*C) C hd hf hZ (by omega)
      (by unfold start; omega)
  have cells := Forces.ranged (M/C+1) (2*Y*1)
    (fun j w => ∀ a, a < 2*Y → BackTest f t n d Y Z (start+a) (n-j*C) C w)
    (fun j hj => Forces.ranged _ _ _ (each j hj))
  have late := noLate_force f t n d d (d-Z) (4*C) hd le_rfl hf
  refine (cells.joint late).mono ?_ ?_
  · rw [mul_one,← Nat.mul_assoc,mul_comm (M/C+1) 2,Nat.mul_assoc]
    omega
  rintro w ⟨checks,short⟩ e r D ready hw term xZ big ⟨Q,hQ,dq,qe,qt,td⟩
  obtain ⟨p,hp,dp,pq,pt,pl,prior⟩ := first_low w t n d e (d-Y) Q ready.letters
    hQ dq ⟨qt,by omega⟩
  have tr : trigger t w d (d-Y) p :=
    ⟨hp,dp,pt,by omega,fun i hi di ip a => prior i hi di ip ⟨a.1,by omega⟩⟩
  have eqn := ready.eqn
  have rd := ready.hr
  let a := p+C-D-start
  have az : a < 2*Y := by unfold a start; omega
  have matchp : p+C = start+a+D := by unfold a start; omega
  by_contra no
  have far (q : ℕ) (dq' : d < q) (qn : q ≤ n) (hq : q+D < w.length)
      (lo : d-Z ≤ t w[q+D]) (hi : t w[q+D] ≤ d) : d+1+4*C < q := by
    by_contra near
    obtain ⟨i,hi',di,ti,te,ie,_⟩ :=
      short e r D (q+D) ready rd hq (by omega) lo (by omega) (by omega) (by omega)
    exact no ⟨i,hi',di,ie,ti,by omega⟩
  have go (j : ℕ) (hj : j ≤ M/C) :
      ∃ h : n-j*C+D < w.length, d-Z ≤ t w[n-j*C+D] ∧ t w[n-j*C+D] ≤ d := by
    induction j with
    | zero =>
      simp only [zero_mul, Nat.sub_zero]
      exact ⟨hw,by rw [term]; omega,by rw [term]; omega⟩
    | succ j ih =>
      obtain ⟨hv,lo,hi⟩ := ih (by omega)
      have jc : j*C ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < C)).mp (by omega)
      have bound := far (n-j*C) (by omega) (by omega) hv lo hi
      have room : start+a+C ≤ n-j*C := by unfold start; omega
      have test := checks j (by omega) a az room (by omega) e r D p ready tr matchp
        (by omega) hw term hv lo hi
      have turn : n-(j+1)*C+D = n-j*C+D-C := by rw [Nat.succ_mul]; omega
      rw [turn]
      exact ⟨by omega,test (by omega)⟩
  obtain ⟨hv,lo,hi⟩ := go (M/C) le_rfl
  have rem := Nat.mod_add_div' M C
  have bound := Nat.mod_lt M (by omega : 0 < C)
  have tooFar := far (n-(M/C)*C) (by omega) (by omega) hv lo hi
  omega

end GateWidth.Packed

namespace GateWidth.Packed
variable {α : Type}
open scoped Classical
set_option maxHeartbeats 2400000

def stop (t : α → ℕ) (d m v h i : ℕ) (z : α) :=
  group v h i ∧ ¬ (d-Y m i ≤ t z ∧ t z ≤ d)

noncomputable def index (t : α → ℕ) (d m v h : ℕ) (z : α) : ℕ :=
  if h' : ∃ i, stop t d m v h i z then Nat.find h' else m+1

def block (t : α → ℕ) (d M m v h q : ℕ) (z : α) :=
  let i := index t d m v h z
  i ≤ m ∧ M+B m i ≤ q ∧ q < M+2*B m i

lemma front {t : α → ℕ} {d m v h k : ℕ} {z : α}
    (g : group v h k) (hz : ¬ (d-Y m k ≤ t z ∧ t z ≤ d)) :
    index t d m v h z ≤ k := by
  have ex : ∃ i, stop t d m v h i z := ⟨k,g,hz⟩
  rw [index,dif_pos ex]
  exact Nat.find_min' ex ⟨g,hz⟩

lemma rear {t : α → ℕ} {d m v h k : ℕ} {z : α} (km : k ≤ m)
    (hz : d-Y m k ≤ t z ∧ t z ≤ d) :
    k < index t d m v h z := by
  unfold index
  split
  next ex =>
    by_contra! bad
    have y : Y m k ≤ Y m (Nat.find ex) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact (Nat.find_spec ex).2 (by omega)
  omega

lemma hit_range {t : α → ℕ} {d M m v h k q : ℕ} {z : α}
    (g : group v h k) (test : block t d M m v h q z) :
    M ≤ q ∧ (index t d m v h z ≤ k → M+B m k ≤ q) ∧
      (k < index t d m v h z → q < M+W m k) := by
  obtain ⟨i,lo,hi⟩ := test
  refine ⟨by omega,fun le => ?_,fun lt => ?_⟩
  · have : B m k ≤ B m (index t d m v h z) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have act : group v h (index t d m v h z) := by
    unfold index at i ⊢
    split at i
    next ex => rw [dif_pos ex]; exact (Nat.find_spec ex).1
    omega
  have bound := sparse g act lt
  have : B m (index t d m v h z) ≤ B m (8*k) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  rw [W, if_pos (by omega)]
  omega

lemma progress (mask : ℕ → α → Prop) (w : List α) (d s i j : ℕ)
    (ij : i ≤ j) (room : d+1+j ≤ w.length)
    (a : ℕ → ℕ) (ha : ∀ k, a k ≤ 1) (goal : ℕ)
    (pass : ∀ k, i ≤ k → k < j → run mask w d s k < goal → a k = 1 →
      ∀ hk : d+1+k < w.length, ¬mask (run mask w d s k+s) w[d+1+k]) :
    goal ≤ run mask w d s j ∨
      run mask w d s i + (∑ k ∈ Finset.Ico i j, a k) ≤ run mask w d s j := by
  induction j,ij using Nat.le_induction with
  | base => right; simp
  | succ j ij ih =>
    have inc : run mask w d s j ≤ run mask w d s (j+1) := run_mono mask w d s (Nat.le_succ j)
    by_cases done : goal ≤ run mask w d s j
    · exact Or.inl (done.trans inc)
    have prev := (ih (by omega) (fun k b c => pass k b (by omega))).resolve_left done
    right
    rw [Finset.sum_Ico_succ_top ij]
    have := ha j
    by_cases yes : a j = 1
    · have ok : d+1+j < w.length := by omega
      rw [run_step mask w d s j ok,if_neg (pass j ij (by omega) (by omega) yes ok)]
      omega
    omega

lemma run_le (mask : ℕ → α → Prop) (w : List α) (d s i : ℕ) : run mask w d s i ≤ i := by
  induction i with
  | zero => simp [run]
  | succ i ih => rw [run]; split_ifs <;> omega

lemma fast {t : α → ℕ} {d M m v h k D : ℕ}
    (w : List α) (g : group v h k) (room : d+1+(M+D) ≤ w.length)
    (bw : W m k < B m k) (bm : B m k ≤ M)
    (big : 256*(M+D)*W m k < D*D)
    (a : ℕ → ℕ) (ha : ∀ i, a i ≤ 1)
    (high : ∀ i, ∀ hi : d+1+i < w.length, a i = 1 ↔ index t d m v h w[d+1+i] ≤ k)
    (enough : D ≤ ∑ i ∈ Finset.range (M+D), a i) :
    ∃ s, W m k ≤ s ∧ s ≤ M ∧ M < run (block t d M m v h) w d s (M+D) := by
  let F := block t d M m v h
  have prefixRun (s : ℕ) (sm : s ≤ M) : s ≤ run F w d (M-s) s := by
    have b := progress F w d (M-s) 0 s (by omega) (by omega)
      (fun _ => 1) (fun _ => le_rfl) s (by
        intro j _ _ rj _ hj st
        have := (hit_range g st).1
        omega)
    simp at b
    omega
  by_cases late : W m k < ∑ i ∈ Finset.Ico M (M+D), a i
  · let s := W m k
    refine ⟨s,le_rfl,by unfold s; omega,?_⟩
    have prev := (prefixRun (M-s) (by unfold s; omega)).trans
      (run_mono F w d (M-(M-s)) (Nat.sub_le M s))
    rw [show M-(M-s)=s by unfold s; omega] at prev
    have b := progress F w d s M (M+D) (by omega) room a ha (M+1) (by
      intro j _ _ rj one hj st
      have := (hit_range g st).2.1 ((high j hj).mp one)
      unfold s at *
      omega)
    change M < run F w d s (M+D)
    unfold s at *
    omega
  have witness : ∃ s b, s+W m k ≤ M ∧ s ≤ b ∧ b ≤ M+D ∧
      W m k ≤ (∑ i ∈ Finset.Ico s b, a i) ∧
      b + (∑ i ∈ Finset.Ico b (M+D), a i) < s+D := by
    by_cases emp : W m k=0
    · have : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < D*D)
      exact ⟨M,M,by omega,le_rfl,by omega,by omega,by omega⟩
    exact find_group a M D _ ha big (by omega) enough (by omega)
  obtain ⟨s,b,sm,sb,bt,many,rest⟩ := witness
  refine ⟨M-s,by omega,by omega,?_⟩
  have pass := progress F w d (M-s) s b sb (by omega) a ha (s+W m k) (by
    intro j _ _ rj one hj st
    have := (hit_range g st).2.1 ((high j hj).mp one)
    omega)
  have init := prefixRun s (by omega)
  have win : s+W m k ≤ run F w d (M-s) b := by omega
  have c := progress F w d (M-s) b (M+D) bt room (fun i => 1-a i)
    (fun _ => Nat.sub_le _ _) (M+1) (by
      intro j bj _ _ one hj st
      have rj := win.trans (run_mono F w d (M-s) bj)
      have lo : k < index t d m v h w[d+1+j] := by
        have := high j hj
        omega
      have := (hit_range g st).2.2 lo
      omega)
  have add : (∑ i ∈ Finset.Ico b (M+D), (1-a i)) + (∑ i ∈ Finset.Ico b (M+D), a i)
      = M+D-b := by
    rw [←Finset.sum_add_distrib]
    simp [fun i => Nat.sub_add_cancel (ha i)]
  change M < run F w d (M-s) (M+D)
  omega

lemma slow {t : α → ℕ} {d M m v h k D : ℕ} (w : List α)
    (room : d+1+(M+D) ≤ w.length) (km : k ≤ m) (lo : 2^m ≤ M)
    (bk : (k+1)*D ≤ B m k) (bm : B m k ≤ M) (rank : ℕ → ℕ)
    (eval : ∀ i, ∀ hi : d+1+i < w.length, rank i = index t d m v h w[d+1+i])
    (many : ∀ i, i < B m k → rank i ≤ k) :
    ∃ s, M ≤ s ∧ s ≤ 2*M ∧ run (block t d M m v h) w d s (M+D) ≤ M := by
  let U := Finset.range (B m k)
  have maps (j : ℕ) (hj : j ∈ U) : rank j ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (many j (Finset.mem_range.mp hj)))
  obtain ⟨i,hi,full⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (n:=D) maps (by simp) (by simpa only [U,Finset.card_range] using bk)
  have ik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have bi : B m k ≤ B m i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have ib : B m i ≤ M := le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) lo
  let s := M+B m i
  let F := block t d M m v h
  let c (j : ℕ) := if j < B m k ∧ rank j = i then 1 else 0
  have delay (j : ℕ) (hj : j ≤ M+D) : run F w d s j + ∑ u ∈ Finset.range j, c u ≤ j := by
    induction j with
    | zero => simp [run]
    | succ j ih =>
      have pre := ih (by omega)
      have b := run_le F w d s j
      have valid : d+1+j < w.length := by omega
      rw [Finset.sum_range_succ,run_step F w d s j valid]
      by_cases yes : j < B m k ∧ rank j = i
      · have test : F (run F w d s j+s) w[d+1+j] := by
          change block t d M m v h (run F w d s j+s) w[d+1+j]
          unfold block
          rw [← eval j valid, yes.2]
          have hs : s=M+B m i := rfl
          dsimp only
          omega
        rw [if_pos test]
        unfold c at pre ⊢
        rw [if_pos yes]
        omega
      · unfold c at pre ⊢
        rw [if_neg yes]
        split <;> omega
  have card : D ≤ ∑ j ∈ Finset.range (M+D), c j := by
    unfold c
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    refine full.trans (Finset.card_le_card ?_)
    intro u hu
    simp only [Finset.mem_filter,U,Finset.mem_range] at hu ⊢
    omega
  refine ⟨s,by unfold s; omega,by unfold s; omega,?_⟩
  change run F w d s (M+D) ≤ M
  have := delay (M+D) le_rfl
  omega

def planted (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m v h : ℕ) (w : List α) :=
  ∀ (e r D k : ℕ), Ready f t w n d e r D → ∀ hw : n+D < w.length, t w[n+D]=r →
    group v h k → k ≤ m → W m k < B m k → B m k ≤ M →
    256*(M+D)*W m k < D*D → (k+1)*e ≤ B m k → d-r ≤ Y m k →
    noLate f t n d d (d-Y m k) (B m k) w → Share.early t w d e (Y m k)

lemma plant (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m v h : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n) (lo : 2^m ≤ M) :
    Forces f n d (2*M+1) (planted f t n d M m v h) := by
  have pay := slides f t n d M (2*M) (block t d M m v h) hd hf mn
  refine pay.mono le_rfl ?_
  intro w tests e r D k ready hw term g km bw bm big bk xk nl
  by_contra no
  have rd := ready.hr
  have eqn := ready.eqn
  have len := ready.len
  let rank (i : ℕ) := if hi : d+1+i < w.length then index t d m v h w[d+1+i] else m+1
  have eval (i : ℕ) (hi : d+1+i < w.length) :
      rank i = index t d m v h w[d+1+i] := dif_pos hi
  have many (i : ℕ) (hi : i < B m k) : rank i ≤ k := by
    have h : d+1+i < w.length := by omega
    rw [eval i h]
    apply front g
    rintro ⟨left,right⟩
    obtain ⟨p,hp,dp,pt,le,late,_⟩ := nl e r D (d+1+i) ready rd h (by omega)
      left (by omega) (by omega) (by omega)
    exact no ⟨p,hp,dp,late,pt,by omega⟩
  have dd : (k+1)*D ≤ B m k := (Nat.mul_le_mul_left _ (show D ≤ e by omega)).trans bk
  obtain ⟨b,mb,bb,slowb⟩ := slow w (by omega) km lo dd bm rank eval many
  let a (i : ℕ) := if rank i ≤ k then 1 else 0
  have enough : D ≤ ∑ i ∈ Finset.range (M+D), a i := by
    have db : D ≤ B m k := by rw [Nat.succ_mul] at dd; omega
    calc
      _ = ∑ _i ∈ Finset.range D, 1 := by simp
      _ = ∑ i ∈ Finset.range D, a i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (if_pos (many i ((Finset.mem_range.mp hi).trans_le db))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  obtain ⟨s,ws,sm,fasts⟩ := fast (t:=t) (d:=d) w g (by omega) bw bm big a
    (by intro i; unfold a; split <;> omega) (by intro i hi; simp [a,eval i hi]) enough
  refine tests e r D ready hw term s b (by omega) bb ?_ fasts slowb
  intro u su _ test
  have idx : k < index t d m v h w[n+D] := rear km (by rw [term]; omega)
  have := (hit_range g test).2.2 idx
  omega

end GateWidth.Packed

namespace GateWidth.Packed
variable {α : Type}
set_option maxHeartbeats 2000000

def layer (f : ℕ → α → ℕ) (t : α → ℕ) (n d _M m k : ℕ) (w : List α) :=
  64 ≤ k → noLate f t n d d (d-Y m k) (B m k) w ∧
    ∀ e r D, Ready f t w n d e r D → ∀ hw : n+D < w.length, t w[n+D]=r →
      d-r ≤ Y m (k+1) → 4*C m k ≤ e →
      Share.early t w d e (Y m k) → Share.early t w d e (Y m (k+1))

lemma layers (f : ℕ → α → ℕ) (t : α → ℕ) (n d M m : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (mn : d+1+M=n)
    (lo : 2^m ≤ M) (up : M < 2^(m+1)) :
    Forces f n d (32000*M) (fun w => ∀ k, k < m+1 → layer f t n d M m k w) := by
  have step (k : ℕ) (hk : k < m+1) : Forces f n d (500*fee m k) (layer f t n d M m k) := by
    by_cases large : 64 ≤ k
    swap
    · exact Forces.pure fun _ h => False.elim (large h)
    have late := noLate_force f t n d d (d-Y m k) (B m k) hd le_rfl hf
    have shift := descend f t n d M (Y m k) (Y m (k+1)) (C m k)
      hd hf mn (Nat.two_pow_pos _) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      (by unfold Y C; rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    refine (late.joint shift).mono ?_ (fun _ ok _ => ok)
    obtain ⟨c,b,y,q⟩ := cheap up (show k ≤ m by omega)
    have pos : 0 < fee m k := Nat.two_pow_pos _
    rw [Nat.succ_mul (M / C m k)]
    omega
  refine (Forces.budget (m+1) (fun k => 500*fee m k) (layer f t n d M m) step).mono
    ?_ (fun _ h => h)
  rw [←Finset.mul_sum]
  have := sum_fee m
  omega

lemma initial {f : ℕ → α → ℕ} {t : α → ℕ} {n d M m : ℕ}
    (mn : d+1+M=n) (lo : 2^m ≤ M) (up : M < 2^(m+1))
    (w : List α) (start : noLate f t n d d (d-Y m 256) M w)
    (many : ∀ k, k < m+1 → layer f t n d M m k w)
    (dense : ∀ v, v < 32 → ∀ h, h < 3 → planted f t n d M m v h w)
    (e r D b : ℕ) (ready : Ready f t w n d e r D) (pos : 0 < D)
    (hw : n+D < w.length) (term : t w[n+D]=r)
    (lb : b=Nat.log 2 (d-r)) (xp : 0 < d-r) (gap : 2^32 ≤ m-b)
    (bad : 2*e ≤ M → e^3 ≤ M*(d-r)^2 → False) :
    ∃ k, 64 ≤ k ∧ k ≤ m ∧ 4*C m k ≤ e ∧ Share.early t w d e (Y m k) := by
  let a := m-Nat.log 2 e
  have hr := ready.hr
  have he := ready.eqn
  have small : d-r < 2^(b+1) := by rw [lb]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hC (k : ℕ) (km : k ≤ m) (high : 35*a ≤ 32*k) (big : 128 ≤ k) : 4*C m k ≤ e := by
    have lower : 2^Nat.log 2 e ≤ e := Nat.pow_log_le_self _ (by omega)
    refine le_trans ?_ lower
    unfold C
    rw [show (4:ℕ)=2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by unfold a at *; omega)
  by_cases large : 128 ≤ a
  · have j := exponent lo (show a=m-Nat.log 2 e from rfl) lb xp large bad
    obtain ⟨v,hv,h,hh,k,g,ek,ke⟩ := choose_group a large
    have km : k ≤ m := by omega
    have xk : d-r ≤ Y m k := le_trans small.le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    obtain ⟨bk,bm,bw,big⟩ := costs lo up (show a=m-Nat.log 2 e from rfl) (by omega)
      large ek ke xk (by omega : e=D+(d-r)) km
    exact ⟨k,by omega,km,hC k km ek (by omega),dense v hv h hh e r D k ready hw term
      g km bw bm big bk xk (many k (by omega) (by omega)).1⟩
  have xk : d-r ≤ Y m 256 := le_trans small.le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  refine ⟨256,by omega,by omega,hC _ (by omega) (by omega) (by omega),?_⟩
  obtain ⟨p,hp,dp,pt,le,late,_⟩ := start e r D (n+D) ready hr hw (by omega)
    (by rw [term]; omega) (by rw [term]; omega) (by omega) (by omega)
  exact ⟨p,hp,dp,late,pt,by omega⟩

end GateWidth.Packed

open GateWidth GateWidth.Packed in
theorem op_3013_exact_missing_marker_cover {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (33000*n) (fun w =>
      ∀ e r D, GateWidth.Ready f t w n d e r D → 0 < D →
        ∀ hw : n+D < w.length, t w[n+D] = r →
          4*(d-r) < n-(d+1) → GateWidth.Share.covered t n d w e r) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  have mn : d+1+M=n := by unfold M; omega
  by_cases mp : M=0
  · exact Forces.pure fun _ _ _ _ _ _ _ _ tiny => False.elim (by change 4*_ < M at tiny; omega)
  have lo : 2^m ≤ M := Nat.pow_log_le_self _ mp
  have up : M < 2^(m+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have a := noLate_force f t n d d (d-Y m 256) M hd le_rfl hf
  have b := layers f t n d M m hd hf mn lo up
  have c (v : ℕ) (_ : v < 32) := Forces.ranged 3 (2*M+1)
    (planted f t n d M m v) (fun h _ => plant f t n d M m v h hd hf mn lo)
  refine ((a.joint b).joint (Forces.ranged _ _ _ c)).mono (by omega) ?_
  rintro w ⟨⟨base,steps⟩,all⟩ e r D ready pos hw term tiny
  let l := Nat.log 2 (d-r)
  change 4*(d-r) < M ∧ (r=0 ∨ l < 2^32 ∨ m-l < 2^32 ∨ (2*e ≤ M ∧ e^3 ≤ M*(d-r)^2) ∨
      Share.early t w d e (Share.radius m l))
  refine ⟨tiny,?_⟩
  by_cases easy : r=0 ∨ l < 2^32 ∨ m-l < 2^32 ∨ (2*e ≤ M ∧ e^3 ≤ M*(d-r)^2)
  · tauto
  have gap : 2^32 ≤ m-l := by omega
  have xp : 0 < d-r := by
    by_contra! zero
    have : l=0 := by simp [l,show d-r=0 by omega]
    omega
  obtain ⟨k,kl,km,kc,early⟩ := initial mn lo up w base steps all e r D l ready pos hw term
    rfl xp gap (fun i j => easy (Or.inr (Or.inr (Or.inr ⟨i,j⟩))))
  let z := Share.cut (Share.gap (m-l)) (Share.rank (m-l))
  have cap : 8*z ≤ 7*(m-l) := (Share.geometry (m-l) (by omega)).2.2
  have xu : d-r < 2^(l+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  right; right; right; right
  change Share.early t w d e (Y m z)
  by_cases kz : k ≤ z
  · have go (i : ℕ) (ki : k ≤ i) (iz : i ≤ z) : Share.early t w d e (Y m i) := by
      induction i,ki using Nat.le_induction with
      | base => exact early
      | succ i ki ih =>
        have dst : d-r ≤ Y m (i+1) := xu.le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
        have bound : C m i ≤ C m k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        exact (steps i (by omega) (by omega)).2 e r D ready hw term dst (by omega) (ih (by omega))
    exact go z kz le_rfl
  have y : Y m k ≤ Y m z := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  obtain ⟨p,hp,dp,pe,pt,td⟩ := early
  exact ⟨p,hp,dp,pe,by omega,td⟩
