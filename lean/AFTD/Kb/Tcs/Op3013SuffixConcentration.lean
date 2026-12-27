import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_suffix_concentration

Topic: automata   Node: c67c200ccb66

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Dense gates for the endpoint of op_3013_missing_marker_cover. Safety follows the upper-counter invariant of op_3013_cubic_suffix_agreement.

For every list of k Boolean colorings, 4(n−d) admissible factors force the following for each Ready word of positive excess e. With W=floor((n−d)/2^i), among the e+W−1 letters immediately preceding the final letter, fewer than e have a different color from it in coloring i, for each i<k.
-/

namespace GateWidth.Pulse
variable {α : Type}
set_option maxHeartbeats 1600000

def move (f : ℕ → α → ℕ) (n d : ℕ) (b : α → Bool) (j q : ℕ) (a : α) :=
  if q < d then min (d+1) (f q a)
  else if j ≤ q ∧ b a = true then q
  else if q < n then q+1 else d

def lang (f : ℕ → α → ℕ) (n d : ℕ) (b : α → Bool) (j : ℕ) : Language α :=
  {w : List α | w.foldl (move f n d b j) 0 ≠ d}

lemma safe (f : ℕ → α → ℕ) (n d : ℕ) (b : α → Bool)
    (j : ℕ) (hd : d < n) (dj : d < j) (hf : ∀ q a, q+1 ≤ f q a) :
    admissible f n d (lang f n d b j) := by
  let g := move f n d b j
  have sm := small g {q | q ≠ d} n (by
    intro q a h
    unfold g move
    split_ifs <;> omega)
  let tracks (q z : ℕ) := n < z ∨ (q = z ∧ q ≤ d) ∨ (d < q ∧ q ≤ z)
  have step (q z : ℕ) (a : α) (h : tracks q z) : tracks (g q a) (f z a) := by
    have grow := hf z a
    unfold tracks at h ⊢
    unfold g move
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

lemma choose_cut (b : α → Bool) (u : List α) (e : ℕ)
    (h : e ≤ u.countP b) : ∃ k ≤ u.length, (u.drop k).countP b=e := by
  induction u with
  | nil => simp at h; exact ⟨0,le_rfl,h.symm⟩
  | cons a u ih =>
    by_cases eq : e=(a::u).countP b
    · exact ⟨0,Nat.zero_le _,eq.symm⟩
    rw [List.countP_cons] at h eq
    obtain ⟨k,le,hk⟩ := ih (by cases ha : b a <;> simp [ha] at h eq <;> omega)
    exact ⟨k+1, Nat.succ_le_succ le, hk⟩

lemma coast (f : ℕ → α → ℕ) (n d : ℕ) (b : α → Bool)
    (u : List α) (j q : ℕ) (dj : d < j) (jq : j ≤ q)
    (h : q+u.length=n+u.countP b) :
    u.foldl (move f n d b j) q = n := by
  induction u generalizing q with
  | nil => simpa using h
  | cons a u ih =>
    rw [List.foldl_cons]
    have le := List.countP_le_length (p:=b) (l:=u)
    rw [List.length_cons,List.countP_cons] at h
    unfold move
    rw [if_neg (by omega)]
    cases ha : b a
    · simp only [ha,Bool.false_eq_true, and_false, if_false] at h ⊢
      rw [if_pos (by omega)]
      exact ih _ (by omega) (by omega)
    · simp only [ha,jq,and_self,if_true] at h ⊢
      exact ih _ jq (by omega)

lemma reject {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w u : List α}
    {a : α} (ready : Ready f t w n d e r D) (atEnd : w=u++[a]) (b : α → Bool)
    (out : b a = false) (j : ℕ) (dj : d < j) (jn : j ≤ n)
    (phase : (u.drop j).countP b=e) : w ∉ lang f n d b j := by
  let g := move f n d b j
  have hlen := ready.len
  have len : u.length=n+e := by simp [atEnd] at hlen; omega
  have start : (w.take j).foldl g 0 = j := by
    apply segment w g (fun k => k) 0 j rfl (by omega) (by omega)
    intro k _ kj hk
    unfold g move
    by_cases kd : k < d
    · rw [if_pos kd,ready.pre k hk kd]
      omega
    split_ifs <;> omega
  have coasted := coast f n d b (u.drop j) j j dj le_rfl (by rw [phase,List.length_drop]; omega)
  have first : u.foldl g 0 = n := by
    rw [atEnd,List.take_append_of_le_length (by omega)] at start
    rw [← List.take_append_drop j u,List.foldl_append,start]
    exact coasted
  have hd := ready.hd
  have last : w.foldl g 0 = d := by
    rw [atEnd,List.foldl_append,first,List.foldl_cons,List.foldl_nil]
    simp [g,move,hd.not_gt,out]
  exact fun ok => ok last

def agrees (f : ℕ → α → ℕ) (t : α → ℕ) (n d W : ℕ) (b : α → Bool) (w : List α) : Prop :=
  ∀ e r D, Ready f t w n d e r D → 0 < e →
    ∀ (u : List α) (a : α), w=u++[a] →
    (u.drop (n+1-W)).countP (fun c => b c != b a) < e

lemma force_one (f : ℕ → α → ℕ) (t : α → ℕ) (n d W : ℕ) (b : α → Bool)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (width : W ≤ n-d) :
    Forces f n d (2*W) (agrees f t n d W b) := by
  classical
  let U := (Finset.univ : Finset Bool) ×ˢ Finset.Ioc (n-W) n
  let K (z : Bool × ℕ) := lang f n d (fun a => b a != z.1) z.2
  refine ⟨U.image K,Finset.card_image_le.trans ?_,?_,?_⟩
  · simp only [U,Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.card_Ioc]
    omega
  · intro L hL
    obtain ⟨⟨c,j⟩,cj,rfl⟩ := Finset.mem_image.mp hL
    have hj := (Finset.mem_Ioc.mp (Finset.mem_product.mp cj).2).1
    exact safe f n d (fun a => b a != c) j hd (by omega) hf
  intro w accept e r D ready pos u a atEnd
  let P := fun v => b v != b a
  by_contra! enough
  obtain ⟨k,_,hk⟩ := choose_cut P (u.drop (n+1-W)) e enough
  rw [List.drop_drop] at hk
  let j := n+1-W+k
  have h : (u.drop j).countP P=e := hk
  have le : e ≤ u.length-j := by
    rw [← h,← List.length_drop]
    exact List.countP_le_length
  have len : u.length=n+e := by have := ready.len; simp [atEnd] at this; omega
  have eq : j=n+1-W+k := rfl
  have mem : K (b a,j) ∈ U.image K := Finset.mem_image_of_mem _
    (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩⟩)
  exact reject ready atEnd P (by simp [P]) j (by omega) (by omega) h (accept _ mem)

lemma cost (r M : ℕ) :
    (∑ i ∈ Finset.range r, 2*(M/2^i)) + 4*(M/2^r) ≤ 4*M := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ,← Nat.div_div_eq_div_mul]
    omega

end GateWidth.Pulse

theorem op_3013_suffix_concentration {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d k : ℕ) (b : ℕ → α → Bool) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (4*(n-d)) (fun w =>
      ∀ i < k, ∀ e r D, GateWidth.Ready f t w n d e r D → 0 < e →
        ∀ (u : List α) (a : α), w=u++[a] →
          (u.drop (n+1-(n-d)/2^i)).countP (fun c => b i c != b i a) < e) := by
  have fam := GateWidth.Forces.budget k (fun i => 2*((n-d)/2^i))
    (fun i => GateWidth.Pulse.agrees f t n d ((n-d)/2^i) (b i))
    (fun i _ => GateWidth.Pulse.force_one f t n d _ (b i) hd hf (Nat.div_le_self _ _))
  exact fam.mono ((Nat.le_add_right _ _).trans (GateWidth.Pulse.cost k (n-d))) (fun _ h => h)
