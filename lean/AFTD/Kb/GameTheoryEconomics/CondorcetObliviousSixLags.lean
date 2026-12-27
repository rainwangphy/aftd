import AFTD.Prelude

/-!
# condorcet_oblivious_six_lags

Topic: social_choice   Node: 2df420cfbaac

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

Let t>0 satisfy 4t³=1 and put r=(1−t)/t. For a,b,c,d,e let f(a,b,c,d,e) be the six terms S₁,…,S₆ obtained with S₀=1, negative indices zero, and S_j=a S_(j−1)+b S_(j−2)+c S_(j−3)+d S_(j−4)+e S_(j−5). Let A=f(1−2r/3,r/3,r/3,0,0), B=f(1−5r/8,r/2,0,0,r/8), C=f(1−13r/18,2r/3,0,0,0), D=f(1−r/3,0,0,r/3,0). Then every coordinate of 10A+2B+5C+3D strictly exceeds 20t.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_six_lags
    (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1) :
    let f := fun (a b c d e : ℝ) =>
      let x := a
      let y := a*x+b
      let z := a*y+b*x+c
      let u := a*z+b*y+c*x+d
      let v := a*u+b*z+c*y+d*x+e
      let w := a*v+b*u+c*z+d*y+e*x
      (![x,y,z,u,v,w] : Fin 6 → ℝ)
    let r := (1-t)/t
    let A := f (1-2*r/3) (r/3) (r/3) 0 0
    let B := f (1-5*r/8) (r/2) 0 0 (r/8)
    let C := f (1-13*r/18) (2*r/3) 0 0 0
    let D := f (1-r/3) 0 0 (r/3) 0
    ∀ i, 20*t < 10*A i + 2*B i + 5*C i + 3*D i := by
  intro f r A B C D
  have tc : 6299605/10000000 < t ∧ t < 6299606/10000000 := by
    have cmp (a : ℝ) (ha : 0 < a) : (a < t ↔ 4*a^3 < 1) ∧ (t < a ↔ 1 < 4*a^3) := by
      have m := pow_lt_pow_iff_left₀ ha.le ht.le (show (3:ℕ) ≠ 0 by decide)
      have n := pow_lt_pow_iff_left₀ ht.le ha.le (show (3:ℕ) ≠ 0 by decide)
      constructor
      · rw [← m]; constructor <;> intro <;> linarith
      · rw [← n]; constructor <;> intro <;> linarith
    exact ⟨(cmp _ (by norm_num)).1.mpr (by norm_num),(cmp _ (by norm_num)).2.mpr (by norm_num)⟩
  have lr : 587400/1000000 ≤ r := (le_div_iff₀ ht).mpr (by linarith [tc.2])
  have ur : r ≤ 587402/1000000 := (div_le_iff₀ ht).mpr (by linarith [tc.1])
  have pos : 0 ≤ r := by linarith
  have mono (a b c d e A' B' C' D' E' : ℝ)
      (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (pd : 0 ≤ d) (pe : 0 ≤ e)
      (ha : a ≤ A') (hb : b ≤ B') (hc' : c ≤ C') (hd : d ≤ D') (he : e ≤ E') :
      ∀ i, f a b c d e i ≤ f A' B' C' D' E' i := by
    have pA := pa.trans ha
    have pB := pb.trans hb
    have pC := pc.trans hc'
    have pD := pd.trans hd
    have pE := pe.trans he
    simp only [f,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]
    repeat' apply And.intro
    all_goals gcongr
  let a := f (456299/750000) (979/5000) (979/5000) 0 0
  let b := f (506299/800000) (2937/10000) 0 0 (2937/40000)
  let c := f (5181887/9000000) (979/2500) 0 0 0
  let d := f (1206299/1500000) 0 0 (979/5000) 0
  have ca : ∀ i, a i ≤ A i := by unfold a A; apply mono <;> linarith only [lr,ur]
  have cb : ∀ i, b i ≤ B i := by unfold b B; apply mono <;> linarith only [lr,ur]
  have cc : ∀ i, c i ≤ C i := by unfold c C; apply mono <;> linarith only [lr,ur]
  have cd : ∀ i, d i ≤ D i := by unfold d D; apply mono <;> linarith only [lr,ur]
  have test : ∀ i, 20*(629961/1000000) < 10*a i + 2*b i + 5*c i + 3*d i := by
    simp only [a,b,c,d,f,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]
    norm_num
  intro i
  linarith only [tc.2,ca i,cb i,cc i,cd i,test i]
