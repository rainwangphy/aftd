import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionPhaseSuccessor
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# three_move_subtraction_long_gap_seed

Topic: combinatorial_games   Node: 2a736d5119c3

Provenance: helper lemma. OP-4360, strict excess preperiod question following arXiv:2612.36820, Section 9

For L = y+z divisible by x and at least 6x, if there is no further losing position in the x-class of a losing t up to t+L-2x, the initial residue r = t mod x satisfies y ≤ r+2x and z ≤ r+3x.
-/

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma step (n : ℤ) (hn : f n = 0) :
    f (n+y+z-x) = 0 ∨ f (n+y+z) = 0 := by
  have nn : 0 ≤ n := R.nn (by omega)
  have a := (R.avoid (n+y) (by omega)).2.1
  have b := (R.avoid (n+z) (by omega)).2.2
  simp only [add_sub_cancel_right,hn] at a b
  by_cases h : f (n+y+z-x) = 0
  · exact Or.inl h
  right
  apply (R.zero _ (by omega)).mpr
  rw [add_sub_cancel_right,show n+(y:ℤ)+z-y = n+z by omega]
  exact ⟨h,b,a⟩

def jump (x y z : ℕ) (f : ℤ → ℕ) (n : ℤ) :=
  if f (n+y+z-x) = 0 then n+y+z-x else n+y+z

noncomputable def prior (x : ℕ) (f : ℤ → ℕ) (n : ℤ) :=
  (Finset.Ico 0 n).filter (fun i => f i = 0 ∧ (x:ℤ) ∣ n-i)

lemma jumpinfo (n : ℤ) (hn : f n = 0) :
    f (jump x y z f n) = 0 ∧
    (n+y+z-x = jump x y z f n ∨ n+y+z = jump x y z f n) := by
  have := R.step n hn
  unfold jump
  split <;> tauto

lemma spacing {i n : ℤ} (hi : f i = 0) (hn : f n = 0)
    (h : i < n) (d : (x:ℤ) ∣ n-i) : i+x < n := by
  have := Int.le_of_dvd (show 0 < n-i by omega) d
  have e := (R.avoid n (R.nn (by omega))).1
  by_contra! l
  rw [show n-(x:ℤ) = i by omega] at e
  omega

lemma rank_step (n : ℤ) (hn : f n = 0)
    (B : Finset ℤ) (hb : ∀ i ∈ B, f i = 0 ∧ i < (y:ℤ)+z-x ∧ (x:ℤ) ∣ n+y+z-i) :
    (prior x f n).card + B.card ≤ (prior x f (jump x y z f n)).card := by
  let J := jump x y z f
  let A := prior x f n
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  have spec (i : ℤ) (e : f i = 0) :
      f (J i) = 0 ∧ (y:ℤ)+z-x ≤ J i ∧ (x:ℤ) ∣ i+y+z-J i ∧
      i+y+z-x ≤ J i ∧ J i ≤ i+y+z := by
    have nn : 0 ≤ i := R.nn (by omega)
    obtain ⟨a,b⟩ := R.jumpinfo i e
    change _ = J i ∨ _ = J i at b
    refine ⟨a,by omega,?_,by omega,by omega⟩
    rcases b with b|b
    · rw [show i+(y:ℤ)+z-J i = x by omega]
    · rw [show i+(y:ℤ)+z-J i = 0 by omega]
      exact dvd_zero _
  have src (i : ℤ) (h : i ∈ A) : i < n ∧ f i = 0 ∧ (x:ℤ) ∣ n-i := by
    simp only [A,prior,Finset.mem_filter,Finset.mem_Ico] at h
    exact ⟨h.1.2,h.2⟩
  have mono (i j : ℤ) (hi : f i = 0) (hj : f j = 0) (lt : i < j)
      (d : (x:ℤ) ∣ j-i) : J i < J j := by
    have u := R.spacing hi hj lt d
    have v := spec i hi
    have w := spec j hj
    omega
  have hcard : (A.image J).card = A.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    obtain ⟨_,a,b⟩ := src i hi
    obtain ⟨_,c,d⟩ := src j hj
    have dvd : (x:ℤ) ∣ j-i := by
      rw [show j-i = (n-i)-(n-j) by omega]
      exact dvd_sub b d
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((mono i j a c lt dvd).ne e).elim
    · exact eq
    · exact ((mono j i c a gt (by rw [← neg_sub]; exact dvd_neg.mpr dvd)).ne e.symm).elim
  have disj : Disjoint (A.image J) B := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (hb _ h).2.1.not_ge (spec j (src j hj).2.1).2.1
  have sub : A.image J ∪ B ⊆ prior x f (J n) := by
    intro i hi
    simp only [prior,Finset.mem_filter,Finset.mem_Ico]
    have a := spec n hn
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨l,e,d⟩ := src j hj
      obtain ⟨u,v,w,_⟩ := spec j e
      refine ⟨⟨by omega,mono _ _ e hn l d⟩,u,?_⟩
      rw [show J n-J j = n-j+(j+y+z-J j)-(n+y+z-J n) by omega]
      exact dvd_sub (dvd_add d w) a.2.2.1
    · obtain ⟨u,v,w⟩ := hb i h
      refine ⟨⟨R.nn (by omega),by omega⟩,u,?_⟩
      rw [show J n-i = n+y+z-i-(n+y+z-J n) by omega]
      exact dvd_sub w a.2.2.1
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,hcard] at this
  exact this

lemma rank_iter (n : ℤ) (hn : f n = 0) (k : ℕ) :
    ∃ j : ℤ, f j = 0 ∧ j ≤ n + k*((y:ℤ)+z) ∧ (x:ℤ) ∣ n+k*((y:ℤ)+z)-j ∧
      (prior x f n).card + k ≤ (prior x f j).card := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  induction k with
  | zero => exact ⟨n,hn,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨j,hj,le,d,c⟩ := ih
    let r := (j+y+z) % (x:ℤ)
    have lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hi : r < x := Int.emod_lt_of_pos _ (by omega)
    have dv : (x:ℤ) ∣ j+y+z-r := Int.dvd_self_sub_emod
    have a := R.rank_step j hj {r} (by
      intro i h
      obtain rfl := Finset.mem_singleton.mp h
      exact ⟨R.small _ lo hi,by omega,dv⟩)
    rw [Finset.card_singleton] at a
    obtain ⟨u,v⟩ := R.jumpinfo j hj
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    refine ⟨_,u,by omega,?_,by omega⟩
    rcases v with v|v
    · rw [← v,show n+(k:ℤ)*(y+z)+(y+z)-(j+y+z-x) = n+(k:ℤ)*(y+z)-j+x by omega]
      exact dvd_add d (dvd_refl _)
    · rw [← v,show n+(k:ℤ)*(y+z)+(y+z)-(j+y+z) = n+(k:ℤ)*(y+z)-j by omega]
      exact d

end TriGame.Rules

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

def Gap (x : ℕ) (f : ℤ → ℕ) (t b : ℤ) : Prop :=
  ∀ i, t < i → i ≤ b → (x:ℤ) ∣ i-t → f i ≠ 0

omit R in
lemma cardGap {t b j : ℤ} (h : Gap x f t b) (d : (x:ℤ) ∣ j-t)
    (le : j ≤ b+x) :
    (prior x f j).card ≤ (prior x f t).card + 1 := by
  have sub : prior x f j ⊆ insert t (prior x f t) := by
    intro i hi
    simp only [prior,Finset.mem_filter,Finset.mem_Ico] at hi
    have di : (x:ℤ) ∣ i-t := by
      rw [show i-t = j-t-(j-i) by omega]
      exact dvd_sub d hi.2.2
    have dij := Int.le_of_dvd (show 0 < j-i by omega) hi.2.2
    have li : i ≤ t := by
      by_contra! l
      exact h i l (by omega) di hi.2.1
    by_cases ei : i = t
    · simp [ei]
    apply Finset.mem_insert_of_mem
    simp only [prior,Finset.mem_filter,Finset.mem_Ico]
    exact ⟨⟨hi.1.1,by omega⟩,hi.2.1,by rw [← neg_sub]; exact dvd_neg.mpr di⟩
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

lemma gapLimit {t b : ℤ} (ht : f t = 0) (h : Gap x f t b)
    (k : ℕ) (hk : 1 ≤ k) (d : (x:ℤ) ∣ (k:ℤ)*(y+z))
    (le : t+(k:ℤ)*(y+z) ≤ b+x) : k = 1 ∧ b < t+(k:ℤ)*(y+z) := by
  obtain ⟨j,hj,l,dj,c⟩ := R.rank_iter t ht k
  have e : (x:ℤ) ∣ j-t := by
    rw [show j-t = (k:ℤ)*(y+z)-(t+k*(y+z)-j) by omega]
    exact dvd_sub d dj
  have lt : t < j := by
    by_contra! ne
    have sub : prior x f j ⊆ prior x f t := by
      intro i hi
      simp only [prior,Finset.mem_filter,Finset.mem_Ico] at hi ⊢
      refine ⟨⟨hi.1.1,by omega⟩,hi.2.1,?_⟩
      rw [show t-i = j-i-(j-t) by omega]
      exact dvd_sub hi.2.2 e
    have := Finset.card_le_card sub
    omega
  have a := cardGap h e (by omega)
  exact ⟨by omega,by by_contra! bad; exact h j lt (by omega) e hj⟩


lemma lastLoss (n : ℤ) (hn : 0 ≤ n) :
    ∃ t, f t = 0 ∧ t ≤ n ∧ (x:ℤ) ∣ n-t ∧ Gap x f t n := by
  have hx := R.hx
  let A := (Finset.Icc 0 n).filter (fun t => f t = 0 ∧ (x:ℤ) ∣ n-t)
  have ne : A.Nonempty := by
    refine ⟨n%x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.emod_nonneg _ (by omega),by
        by_cases le : n < x
        · rw [Int.emod_eq_of_lt hn le]
        · have := Int.emod_lt_of_pos n (show 0 < (x:ℤ) by omega)
          omega⟩,
      R.small _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)),
      Int.dvd_self_sub_emod⟩⟩
  let t := A.max' ne
  have h : t ∈ A := Finset.max'_mem _ _
  simp only [A,Finset.mem_filter,Finset.mem_Icc] at h
  refine ⟨t,h.2.1,h.1.2,h.2.2,?_⟩
  intro i l b d hi
  have mem : i ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,b⟩,hi,?_⟩
    rw [show n-i = n-t-(i-t) by omega]
    exact dvd_sub h.2.2 d
  exact l.not_ge (Finset.le_max' _ _ mem)

end TriGame.Rules

open TriGame TriGame.Rules in
theorem three_move_subtraction_long_gap_seed {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
    {t : ℤ} (ht : f t = 0) (h : Gap x f t (t+y+z-2*x))
    (large : 6*(x:ℤ) ≤ y+z) (d : (x:ℤ) ∣ (y:ℤ)+z) :
    (y:ℤ) ≤ t % x + 2*x ∧ (z:ℤ) ≤ t % x + 3*x := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  let J := jump x y z f t
  obtain ⟨u,v⟩ := R.jumpinfo t ht
  change f J = 0 at u
  change _ = J ∨ _ = J at v
  have e : (x:ℤ) ∣ J-t := by
    rcases v with v|v
    · rw [show J-t = (y:ℤ)+z-x by omega]
      exact dvd_sub d (dvd_refl _)
    · rw [show J-t = (y:ℤ)+z by omega]
      exact d
  have g : Gap x f t (J-x) := by
    intro i l b di hi
    have a : (x:ℤ) ∣ J-i := by
      rw [show J-i = J-t-(i-t) by omega]
      exact dvd_sub e di
    have s := R.spacing hi u (by omega) a
    have m := Int.le_of_dvd (show 0 < J-i-x by omega) (dvd_sub a (dvd_refl _))
    exact h _ l (by omega) di hi
  have card := cardGap g e (by omega)
  let r := t % (x:ℤ)
  have lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hi : r < x := Int.emod_lt_of_pos _ (by omega)
  have dv : (x:ℤ) ∣ t-r := Int.dvd_self_sub_emod
  have dv' : (x:ℤ) ∣ t+y+z-r := by
    rw [show t+(y:ℤ)+z-r = t-r+(y+z) by omega]
    exact dvd_add dv d
  have notP (n : ℤ) (l : r < n) (b : n < (y:ℤ)+z-x) (w : (x:ℤ) ∣ n-r) :
      f n ≠ 0 := by
    intro hn
    have c := R.rank_step t ht {r,n} (by
      intro i h'
      simp only [Finset.mem_insert,Finset.mem_singleton] at h'
      rcases h' with h'|h' <;> subst i
      · exact ⟨R.small _ lo hi,by omega,dv'⟩
      · refine ⟨hn,b,?_⟩
        rw [show t+(y:ℤ)+z-n = t+y+z-r-(n-r) by omega]
        exact dvd_sub dv' w)
    rw [Finset.card_pair l.ne] at c
    change _ ≤ (prior x f J).card at c
    omega
  have q := R.small _ lo hi
  have w1 := (R.avoid (r+x) (by omega)).1
  rw [add_sub_cancel_right] at w1
  have w2 := notP (r+2*x) (by omega) (by omega) (by exact ⟨2,by ring⟩)
  have w3 := notP (r+3*x) (by omega) (by omega) (by exact ⟨3,by ring⟩)
  have a := R.cover (r+2*x) (by omega) 0 (by omega)
  have b := R.cover (r+3*x) (by omega) 0 (by omega)
  rw [show r+2*(x:ℤ)-x = r+x by omega] at a
  rw [show r+3*(x:ℤ)-x = r+2*x by omega] at b
  change (y:ℤ) ≤ r+2*x ∧ (z:ℤ) ≤ r+3*x
  by_cases l : (z:ℤ) ≤ r+3*x
  · rcases a with a|a|a
    · omega
    · have : 0 ≤ r+2*x-y := R.nn (by omega)
      omega
    · have : 0 ≤ r+2*x-z := R.nn (by omega)
      omega
  · have l1 := R.neg (r+2*x-z) (by omega)
    have l2 := R.neg (r+3*x-z) (by omega)
    have h0 : 0 ≤ r+3*x-y := R.nn (by omega)
    have l3 := (R.avoid (r+3*x-y) h0).1
    rw [show r+3*(x:ℤ)-y-x = r+2*x-y by omega] at l3
    omega
