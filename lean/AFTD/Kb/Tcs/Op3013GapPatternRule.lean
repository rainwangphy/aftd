import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_gap_pattern_rule

Topic: automata   Node: c8368d40bb47

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5, IN-3141. Experiment 85650. See state/campaigns/op_3013_missing_marker_cover_clocks.md. Reuses the square-root budget of op_3013_cubic_suffix_agreement.

Given a Boolean hit predicate and a budget parameter E, at most 9E admissible factors force a long-gap count on every Ready word of positive excess. For h between 1 and E misses after the last hit, let K be GateWidth.Color.quota E (h−1). Provided d+h+K(h+1) ≤ n, scanning from absolute position n+1−h−K(h+1) through the last hit must find more than K occurrences of h consecutive misses followed by a hit.
-/

namespace GateWidth.Pattern
variable {α : Type}
set_option maxHeartbeats 1500000

/-- Count hits preceded by at least h consecutive misses in the scanned list.
The quotient by h+1 counts completed patterns and the remainder counts
the current run of misses, capped at h. -/
def hop (b : α → Bool) (h q : ℕ) (a : α) : ℕ :=
  if b a then (q+1)/(h+1)*(h+1)
  else min (q+1) (q/(h+1)*(h+1)+h)

def count (b : α → Bool) (h : ℕ) (v : List α) :=
  v.foldl (hop b h) 0 / (h+1)

variable {f : ℕ → α → ℕ} {t : α → ℕ} {n d h k e r D J : ℕ}
  {b : α → Bool} {w : List α}

lemma up (q : ℕ) (a : α) : hop b h q a ≤ q+1 := by
  unfold hop
  split
  · exact Nat.div_mul_le_self _ _
  exact min_le_left _ _

lemma mono (a : α) {q z : ℕ} (le : q ≤ z) : hop b h q a ≤ hop b h z a := by
  unfold hop
  split
  · exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
  exact min_le_min (by omega) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.div_le_div_right le)) _)

lemma antitone (b : α → Bool) (h : ℕ) (v : List α) {i j : ℕ} (le : i ≤ j) :
    count b h (v.drop j) ≤ count b h (v.drop i) := by
  have grow (u : List α) (q z : ℕ) (l : q ≤ z) :
      u.foldl (hop b h) q ≤ u.foldl (hop b h) z := by
    induction u generalizing q z with
    | nil => exact l
    | cons a u ih => exact ih _ _ (mono a l)
  unfold count
  apply Nat.div_le_div_right
  calc
    _ ≤ (v.drop j).foldl (hop b h) (((v.drop i).take (j-i)).foldl (hop b h) 0) :=
      grow _ _ _ (Nat.zero_le _)
    _ = _ := by
      rw [← List.foldl_append,← show (v.drop i).drop (j-i) = v.drop j by
        rw [List.drop_drop, show i+(j-i)=j by omega],List.take_append_drop]

def start (n h k : ℕ) := n+1-h-k*(h+1)

lemma locate (b : α → Bool) (h n : ℕ) (v : List α) (K : ℕ)
    (le : count b h (v.drop (start n h K)) ≤ K) :
    ∃ k ≤ K, count b h (v.drop (start n h k)) = k := by
  induction K with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ K ih =>
    by_cases eq : count b h (v.drop (start n h (K+1))) = K+1
    · exact ⟨_,le_rfl,eq⟩
    have l : start n h (K+1) ≤ start n h K := by
      unfold start
      rw [Nat.succ_mul]
      omega
    have := antitone b h v l
    obtain ⟨k,hk,ok⟩ := ih (by omega)
    exact ⟨k,by omega,ok⟩

def move (f : ℕ → α → ℕ) (b : α → Bool) (n d h J q : ℕ) (a : α) :=
  if q < d then min (d+1) (f q a)
  else if q < J then q+1
  else let p := J + hop b h (q-J) a
       if n < p then d else p

def lang (f : ℕ → α → ℕ) (b : α → Bool) (n d h J : ℕ) : Language α :=
  {w | w.foldl (move f b n d h J) 0 ≠ d}

lemma safe (hf : ∀ i a, i+1 ≤ f i a) (dj : d < J) (jn : J ≤ n) :
    admissible f n d (lang f b n d h J) := by
  let g := move f b n d h J
  have sm := small g {q | q ≠ d} n (by
    intro q a _
    dsimp only [g,move]
    split_ifs <;> omega)
  let tracks (q z : ℕ) := n < z ∨ (q = z ∧ q ≤ d) ∨ (d < q ∧ q ≤ z)
  have step (q z : ℕ) (a : α) (hy : tracks q z) : tracks (g q a) (f z a) := by
    have grow := hf z a
    have advance : hop b h (q-J) a ≤ q-J+1 := up _ _
    unfold tracks at hy ⊢
    dsimp only [g,move]
    by_cases lo : q < d
    · rw [if_pos lo]
      by_cases eq : q=z
      · subst q
        omega
      omega
    rw [if_neg lo]
    split_ifs <;> omega
  have run (v : List α) : tracks (v.foldl g 0) (v.foldl f 0) := by
    induction v using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩)
    | append_singleton v a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact step _ _ a ih
  refine ⟨sm.1,sm.2,?_⟩
  intro v hw ne
  change v.foldl g 0 ≠ d
  have := run v
  unfold tracks at this
  omega

lemma cap (a : α) (q : ℕ) (ge : k*(h+1)+h ≤ q) :
    k*(h+1)+h ≤ hop b h q a := by
  have pos : 0<h+1 := by omega
  unfold hop
  split
  · have x : k+1 ≤ (q+1)/(h+1) := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.succ_mul]
      omega
    have y := Nat.mul_le_mul_right (h+1) x
    rw [Nat.succ_mul] at y
    omega
  have x : k ≤ q/(h+1) := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have := Nat.mul_le_mul_right (h+1) x
  omega

lemma before (dj : d < J) (size : J+k*(h+1)+h=n+1)
    (v : List α) (le : v.foldl (hop b h) 0 < k*(h+1)+h) :
    v.foldl (move f b n d h J) J = J+v.foldl (hop b h) 0 := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at le ⊢
    have lt : v.foldl (hop b h) 0 < k*(h+1)+h := by
      by_contra! ge
      exact le.not_ge (cap a _ ge)
    rw [ih lt,move,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
    dsimp only
    rw [if_neg (by omega)]

lemma misses (dj : d < J) (size : J+k*(h+1)+h=n+1)
    (v : List α) (quiet : ∀ a ∈ v, b a = false)
    (i : ℕ) (len : i+v.length=h) (lt : i<h) :
    v.foldl (move f b n d h J) (J+(k*(h+1)+i)) = d := by
  induction v generalizing i with
  | nil => simp at len; omega
  | cons a v ih =>
    rw [List.length_cons] at len
    have p : k ≤ (k*(h+1)+i)/(h+1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr (by omega)
    have y := Nat.mul_le_mul_right (h+1) p
    have hop_eq : hop b h (k*(h+1)+i) a = k*(h+1)+(i+1) := by
      rw [hop, if_neg (by simp [quiet a (by simp)])]
      omega
    rw [List.foldl_cons,move,if_neg (by omega),if_neg (by omega),
      Nat.add_sub_cancel_left,hop_eq]
    dsimp only
    by_cases done : v=[]
    · subst v
      simp only [List.length_nil] at len
      rw [if_pos (by omega), List.foldl_nil]
    have pos := List.length_pos_iff.mpr done
    rw [if_neg (by omega)]
    exact ih (fun x hx => quiet x (by simp [hx])) (i+1) (by omega) (by omega)

lemma reject (ready : Ready f t w n d e r D) (ep : 0 < e)
    (dj : d < J) (size : J+k*(h+1)+h=n+1) (hp : 0<h)
    (u : List α) (a : α) (v : List α) (eq : w=u++[a]++v)
    (hit : b a=true) (len : v.length=h) (quiet : ∀ z ∈ v, b z=false)
    (num : count b h ((u++[a]).drop J) = k) :
    w ∉ lang f b n d h J := by
  have length := ready.len
  rw [eq,List.length_append,List.length_append,List.length_singleton,len] at length
  have ju : J ≤ u.length := by omega
  let g := move f b n d h J
  have front : (w.take J).foldl g 0 = J := by
    apply segment w g (fun i => i) 0 J rfl (by omega) (by have := ready.len; omega)
    intro i _ ij hi
    dsimp only [g,move]
    by_cases id : i < d
    · rw [if_pos id,ready.pre i hi id]
      omega
    rw [if_neg id,if_pos ij]
  have beg : (u.take J).foldl g 0 = J := by
    rw [eq,List.take_append_of_le_length (by simp; omega),List.take_append_of_le_length ju] at front
    exact front
  have block : ((u++[a]).drop J).foldl (hop b h) 0 = k*(h+1) := by
    unfold count at num
    rw [← num]
    rw [List.drop_append_of_le_length ju,List.foldl_append,List.foldl_cons,List.foldl_nil,
      hop,if_pos hit,Nat.mul_div_cancel _ (Nat.succ_pos h)]
  have m := before (f:=f) (b:=b) dj size ((u++[a]).drop J) (by rw [block]; omega)
  rw [block,List.drop_append_of_le_length ju] at m
  have last := misses (f:=f) dj size v quiet 0 (by omega) hp
  have endAt : w.foldl g 0=d := by
    rw [eq,← List.take_append_drop J u,List.append_assoc (u.take J) (u.drop J) [a],
      List.foldl_append,List.foldl_append,beg]
    unfold g
    rw [m]
    exact last
  exact fun ok => ok endAt

def many (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (b : α → Bool) (h K : ℕ)
    (w : List α) : Prop :=
  ∀ e r D, Ready f t w n d e r D → 0 < e →
    d+h+K*(h+1) ≤ n → ∀ (u : List α) (a : α) (v : List α), w=u++[a]++v →
    b a=true → v.length=h → (∀ z ∈ v, b z=false) →
    K < count b h ((u++[a]).drop (start n h K))

lemma one (hf : ∀ i a, i+1 ≤ f i a) (hp : 0<h) (K : ℕ) :
    Forces f n d (K+1) (many f t n d b h K) := by
  classical
  by_cases fits : d+h+K*(h+1) ≤ n
  · let L (i : ℕ) := lang f b n d h (start n h i)
    have good (i : ℕ) (hi : i ≤ K) :
        d < start n h i ∧ start n h i ≤ n ∧ start n h i+i*(h+1)+h=n+1 := by
      have := Nat.mul_le_mul_right (h+1) hi
      unfold start
      omega
    refine ⟨(Finset.range (K+1)).image L,
      Finset.card_image_le.trans (by simp),?_,?_⟩
    · intro A ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      have j := good i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      exact safe hf j.1 j.2.1
    intro w all e r D ready ep _ u a v eq hit len quiet
    by_contra! le
    obtain ⟨i,hi,num⟩ := locate _ _ _ _ _ le
    have j := good i hi
    exact reject ready ep j.1 j.2.2 hp u a v eq hit len quiet num
      (all (L i) (Finset.mem_image_of_mem L (Finset.mem_range.mpr (by omega))))
  exact Forces.pure (fun _ _ _ _ _ _ fit => (fits fit).elim)

end GateWidth.Pattern

open GateWidth GateWidth.Pattern GateWidth.Color in
theorem op_3013_gap_pattern_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d E : ℕ) (b : α → Bool) (hf : ∀ i a, i+1 ≤ f i a) :
    Forces f n d (9*E) (fun w => ∀ i < E, many f t n d b (i+1) (quota E i) w) := by
  have bulk := Forces.budget E (fun i => quota E i+1)
    (fun i => many f t n d b (i+1) (quota E i))
    (fun i _ => Pattern.one hf (Nat.succ_pos i) (quota E i))
  refine bulk.mono ?_ (fun _ h => h)
  rw [Finset.sum_add_distrib]
  have := quota_sum E
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega
