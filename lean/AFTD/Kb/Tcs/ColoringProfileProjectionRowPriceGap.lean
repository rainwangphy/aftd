import AFTD.Prelude

/-!
# coloring_profile_projection_row_price_gap

Topic: information   Node: 05bdcb35a420

Provenance: helper lemma. OP-4256, IN-3559. Experiments 94100, 94102, 94104, 94105. A limitation of the proposed row prices for mixed contacts toward coloring_profile_nested_shared_optimum in the signed nominal relaxation. See state/campaigns/color3559/Prices.md. Motivation from arXiv:2612.27023, IV.13, and arXiv:2612.29650, Theorem 11.

There are positive real z,s,t with 2z<t<s<1 for which all six orders of the two offsets s−z and the two offsets t−2z have nonnegative chain cost on every nondecreasing triple of nonnegative integral loads in units of z, with equality at (1,1,2) in the displayed order. But for c=t squared minus z there are no four real weights satisfying the terminal-pair and full-set equalities and the two bounds on triples containing the terminal pair in the unaugmented row price test. This obstructs that certificate for real offsets only.
-/

namespace ColoringRowGap
noncomputable section
def z : ℝ := 484/4625
def p : ℝ := 31676/50875
def q : ℝ := 6303/18500
def step (d : ℝ) (i : ℕ) (v : ℝ) : ℝ := (d+i*z)*(v+i*z)-i*z
def tab (n : ℕ) (x y w v : ℝ) : Prop :=
  x ≤ v ∧ (1 ≤ n → y ≤ v) ∧ (2 ≤ n → w ≤ v)

lemma propagate {m n : ℕ} {x y w a b c d v : ℝ}
    (h : tab n x y w v) (mn : m ≤ n)
    (ok : 0 ≤ d ∧ a ≤ b ∧ b ≤ c ∧ a ≤ step d 0 x ∧
      b ≤ step d 1 y ∧ c ≤ step d 2 w ∧ 1 ≤ d+w+5*z) :
    tab m a b c (step d n v) := by
  rcases h with ⟨h0,h1,h2⟩
  rcases ok with ⟨hd,ab,bc,r0,r1,r2,hw⟩
  have zp : 0 ≤ z := by norm_num [z]
  have mono : ∀ t, t ≤ v → step d n t ≤ step d n v := by
    intro t ht
    unfold step
    exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (by positivity)) le_rfl
  by_cases a0 : n = 0
  · subst n
    exact ⟨r0.trans (mono _ h0),fun _ => by omega,fun _ => by omega⟩
  by_cases a1 : n = 1
  · subst n
    have t := r1.trans (mono _ (h1 le_rfl))
    exact ⟨ab.trans t,fun _ => t,fun _ => by omega⟩
  have t : c ≤ step d n v := by
    refine r2.trans (le_trans ?_ (mono _ (h2 (by omega))))
    by_cases a2 : n = 2
    · subst n; exact le_rfl
    have n3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have g : 0 ≤ d+w+(n+2)*z-1 := by
      linarith only [hw,mul_nonneg (sub_nonneg.mpr n3) zp]
    unfold step
    push_cast
    linarith only [mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) zp) g]
  exact ⟨ab.trans (bc.trans t),fun _ => bc.trans t,fun _ => t⟩

lemma base (d : ℝ) (i : ℕ) : tab i d d d d :=
  ⟨le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩

lemma verify {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) :
    0 ≤ step p i (step p j (step q k q)) ∧
    0 ≤ step p i (step q j (step p k q)) ∧
    0 ≤ step q i (step p j (step p k q)) ∧
    0 ≤ step q i (step q j (step p k p)) := by
  have A : tab j (6897/74000) (6897/74000) (6897/74000) (step q k q) :=
    propagate (base _ _) jk (by norm_num [p,q,z,step])
  have B : tab j (4537587/21390625) (1014/4625) (5741/23125) (step p k q) :=
    propagate (base _ _) jk (by norm_num [p,q,z,step])
  have C : tab j (1003368976/2588265625) (237436/559625) (1249603976/2588265625) (step p k p) :=
    propagate (base _ _) jk (by norm_num [p,q,z,step])
  have finishP {v : ℝ} (h : tab i (363/9250) (363/9250) (19591/462500) v) :
      0 ≤ step p i v :=
    (propagate (a:=0) (b:=0) (c:=0) h le_rfl (by norm_num [p,q,z,step])).1
  have finishQ {v : ℝ} (h : tab i (36/275) (36/275) (201595244/1176484375) v) :
      0 ≤ step q i v :=
    (propagate (a:=0) (b:=0) (c:=0) h le_rfl (by norm_num [p,q,z,step])).1
  exact ⟨finishP (propagate A ij (by norm_num [p,q,z,step])),
    finishP (propagate B ij (by norm_num [p,q,z,step])),
    finishQ (propagate B ij (by norm_num [p,q,z,step])),
    finishQ (propagate C ij (by norm_num [p,q,z,step]))⟩
end
end ColoringRowGap

theorem coloring_profile_projection_row_price_gap :
    ∃ z s t : ℝ, 0 < z ∧ 2*z < t ∧ t < s ∧ s < 1 ∧
      let p := s-z
      let q := t-2*z
      let c := t^2-z
      let G := fun (d : ℝ) (n : ℕ) (v : ℝ) => (d+n*z)*(v+n*z)-n*z
      G p 1 (G p 1 (G q 2 q)) = 0 ∧
      (∀ i j k : ℕ, i ≤ j → j ≤ k →
        0 ≤ G p i (G p j (G q k q)) ∧ 0 ≤ G p i (G q j (G p k q)) ∧
        0 ≤ G p i (G q j (G q k p)) ∧ 0 ≤ G q i (G p j (G p k q)) ∧
        0 ≤ G q i (G p j (G q k p)) ∧ 0 ≤ G q i (G q j (G p k p))) ∧
      ¬ ∃ d₁ d₂ d₃ d₄ : ℝ,
        (1-t)*(d₃+d₄) = 1 ∧
        (1-s*c)*(d₁+d₂)+(1-s^2*t)*(d₃+d₄) = 3 ∧
        (1-c)*d₁+(1-s*t)*(d₃+d₄) ≤ 2 ∧
        (1-c)*d₂+(1-s*t)*(d₃+d₄) ≤ 2 := by
  refine ⟨484/4625,8/11,11/20,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  dsimp only
  refine ⟨by norm_num,?_,?_⟩
  · intro i j k ij jk
    rw [show (8:ℝ)/11-484/4625 = ColoringRowGap.p by norm_num [ColoringRowGap.p],
        show (11:ℝ)/20-2*(484/4625) = ColoringRowGap.q by norm_num [ColoringRowGap.q]]
    obtain ⟨a,b,c,d⟩ := ColoringRowGap.verify ij jk
    have swap : ColoringRowGap.step ColoringRowGap.q k ColoringRowGap.p =
        ColoringRowGap.step ColoringRowGap.p k ColoringRowGap.q := by
      unfold ColoringRowGap.step
      rw [mul_comm]
    exact ⟨a,b,by rw [← swap] at b; exact b,c,by rw [← swap] at c; exact c,d⟩
  · rintro ⟨d₁,d₂,d₃,d₄,h₁,h₂,h₃,h₄⟩
    norm_num at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄]
