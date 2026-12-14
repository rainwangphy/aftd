import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleArithmeticGeometricBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cradle_rounding_monotone_correction

Topic: classical_mechanics   Node: 4206a9d9451e

Provenance: helper lemma. AFTD lemma for the quadratic log deficit in OP-3551 on arXiv:2008.01685, Sections III–V. Uses the odd rounding and sine estimates from perfect_cradle_arithmetic_geometric_bound.

For n ≥ 1 and an odd integer D ≥ 128, put N = n+1 and t = π/(2N). There are frequencies f starting from zero with positive odd integer gaps at most D, strictly increasing numbers u in [0,1), a nondecreasing correction ρ in [1,1+256/D²] and a positive scale S with fⱼ = 2Sρⱼuⱼ. For each j either uⱼ = sin(jt) or both D(N−j) ≥ 32N and |uⱼ − sin(jt)| ≤ 2t/D.
-/

namespace CradleWave
open CradleMean Finset
noncomputable section
variable {N B D i : ℕ}

theorem choose_cut (hn : 2 ≤ N) (hd : 128 ≤ D) :
    ∃ B, B < N ∧ N ≤ 2 * B ∧ 32*(N:ℝ) ≤ D*((N:ℝ)-B) ∧
        D*((N:ℝ)-B-1) ≤ 32*N := by
  let L := (32*N-1)/D
  have f : L * D ≤ 32*N-1 := Nat.div_mul_le_self _ _
  have g : 32*N-1 < (L+1)*D := (Nat.lt_mul_div_succ _ (show 0 < D by omega)).trans_eq (mul_comm _ _)
  have h : L * 128 ≤ 32*N-1 := (Nat.mul_le_mul_left L hd).trans f
  let B := N-L-1
  have l : B+L+1=N := by unfold B; omega
  have u : (N:ℝ)-B = L+1 := by
    have t : (B:ℝ)+L+1=N := by exact_mod_cast l
    linarith
  refine ⟨B,by omega,by omega,?_,?_⟩
  · rw [u,mul_comm (D:ℝ)]
    exact_mod_cast (show 32*N ≤ (L+1)*D by omega)
  · rw [u,add_sub_cancel_right,mul_comm (D:ℝ)]
    exact_mod_cast (show L*D ≤ 32*N by omega)

theorem bulk_step (hi : i+1 ≤ B) (hb : B < N) (cut : 32*(N:ℝ) ≤ D*((N:ℝ)-B)) :
    2 < D*(y N (i+1)-y N i) ∧ y N (i+1)-y N i ≤ 1 := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have pi := Real.pi_pos
  have u : (i:ℝ)+1 ≤ B := by exact_mod_cast hi
  have v : (B:ℝ) < N := by exact_mod_cast hb
  have e := y_up (show i+1 < N by omega)
  constructor
  · let t := Real.pi/(2*N)
    have pt : 0 < t := by unfold t; positivity
    have z : ((i:ℝ)+1)*t ≤ Real.pi/2 := by
      unfold t
      field_simp
      linarith
    have q : 1/4 ≤ Real.sin (t/2)/t := by
      rw [le_div_iff₀ pt]
      have h := Real.mul_le_sin (x := t/2) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
      have a : 1/4 ≤ 1 / Real.pi := by rw [le_div_iff₀ pi]; linarith [Real.pi_lt_four]
      exact (mul_le_mul_of_nonneg_right a pt.le).trans ((show 1/Real.pi*t = 2/Real.pi*(t/2) by ring).le.trans h)
    have c : ((N:ℝ)-B)/N ≤ Real.cos ((((i:ℝ)+1)*t+i*t)/2) := by
      refine le_trans ?_ (Real.one_sub_mul_le_cos (by positivity) (by linarith))
      unfold t
      field_simp
      linarith
    have eq : y N (i+1)-y N i =
        2 * (Real.sin (t/2)/t) * Real.cos ((((i:ℝ)+1)*t+i*t)/2) := by
      change Real.sin (((i+1:ℕ):ℝ)*t)/t - Real.sin (i*t)/t = _
      push_cast
      rw [←sub_div,Real.sin_sub_sin,show ((i:ℝ)+1)*t-i*t = t by ring]
      ring
    rw [eq]
    have l : 32 ≤ D * (((N:ℝ)-B)/N) := by
      rw [←mul_div_assoc,le_div_iff₀ pn]; exact cut
    have b := mul_le_mul_of_nonneg_left (mul_le_mul q c
      (div_nonneg (by linarith) pn.le) (by linarith : 0 ≤ Real.sin (t/2)/t))
      (Nat.cast_nonneg (α := ℝ) D)
    linarith only [l,b]
  · by_cases b : i = 0
    · have h := (y_bounds (show i+1 < N by omega)).2
      rw [b] at *
      simpa [y] using h
    have h : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero b
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact e.2.trans (y_bounds (by omega)).2) h


theorem round (hn : 2 ≤ N) (hd : 128 ≤ D) (odd : Odd D)
    (hb : B < N) (nb : N ≤ 2*B) (cut : 32*(N:ℝ) ≤ D*((N:ℝ)-B))
    (cut' : D*((N:ℝ)-B-1) ≤ 32*N) :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧
    (∀ i, i+1 < N → ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f (i+1)-f i = r) ∧
    (∀ i, i ≤ B → D*y N i ≤ f i ∧ f i ≤ D*y N i+2) ∧
    ∀ i j, B ≤ i → i ≤ j → j < N →
      f i/y N i ≤ f j/y N j ∧ f j/y N j ≤ f i/y N i + 256/D := by
  classical
  have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  have pn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  let Q := fun (i : ℕ) (v : ℝ) =>
    if i < B then D*y N (i+1)-v else v/y N i*(y N (i+1)-y N i)
  let L := fun i v (r : ℕ) => Odd r ∧ r ≤ D ∧ Q i v ≤ r ∧ (r:ℝ) ≤ Q i v+2
  let inc := fun i v => if h : ∃ r, L i v r then h.choose else D
  let f := fun i => Nat.rec (motive := fun _ => ℝ) 0 (fun i v => v+inc i v) i
  have step (i : ℕ) : f (i+1) = f i + inc i (f i) := by rfl
  have law (i v) : Odd (inc i v) ∧ inc i v ≤ D := by
    unfold inc
    split
    · rename_i h; exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
    exact ⟨odd,le_rfl⟩
  have ok (i : ℕ) (h : 0 < Q i (f i)) (u : Q i (f i) ≤ D) :
      L i (f i) (inc i (f i)) := by
    have e : ∃ r, L i (f i) r := next_odd odd _ h u
    rw [show inc i (f i) = e.choose by simp [inc,e]]
    exact e.choose_spec
  have init : f 0 = 0 := rfl
  have fm (i) : 0 ≤ f i ∧ f i ≤ (D:ℝ)*i := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [step]; push_cast
      have a : (inc i (f i):ℝ) ≤ D := by exact_mod_cast (law i (f i)).2
      exact ⟨add_nonneg ih.1 (Nat.cast_nonneg _),by linarith [ih.2]⟩
  have fpos (i) (p : 0 < i) : 0 < f i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [step]
    exact add_pos_of_nonneg_of_pos (fm i).1 (Nat.cast_pos.mpr (law _ _).1.pos)
  have yp (i) (p : 0 < i) (h : i < N) : 0 < y N i :=
    lt_of_lt_of_le (by positivity) (y_bounds h).1
  have bulk (i) (h : i ≤ B) : D*y N i ≤ f i ∧ f i ≤ D*y N i + 2 := by
    induction i with
    | zero => simp [y,init]
    | succ i ih =>
      have e : Q i (f i) = D*y N (i+1)-f i := if_pos h
      obtain ⟨a,b⟩ := bulk_step h hb cut
      obtain ⟨u,v⟩ := ih (by omega)
      have r := ok i (by linarith) (by linarith [mul_le_mul_of_nonneg_left b pd.le])
      rw [step]
      constructor <;> linarith [r.2.2.1,r.2.2.2]
  have tail (i) (h : B ≤ i) (hi : i+1 < N) :
      f i / y N i ≤ f (i+1) / y N (i+1) ∧
        f (i+1) / y N (i+1) ≤ f i/y N i + 8/N := by
    have a := yp i (by omega) (by omega)
    have b := yp (i+1) (by omega) hi
    have eq : Q i (f i) = f i/y N i*(y N (i+1)-y N i) := if_neg (not_lt.mpr h)
    have q : 0 < Q i (f i) := by
      rw [eq]
      exact mul_pos (div_pos (fpos i (by omega)) a) (sub_pos.mpr (y_up hi).1)
    have u : Q i (f i) ≤ D := by
      rw [eq,div_mul_eq_mul_div,div_le_iff₀ a]
      apply (mul_le_mul_of_nonneg_right (fm i).2 (sub_nonneg.mpr (y_up hi).1.le)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (y_up hi).2 pd.le
    obtain ⟨_,_,l,r⟩ := ok i q u
    have e : f i/y N i*y N (i+1) = f i + Q i (f i) := by
      rw [eq,mul_sub,div_mul_cancel₀ _ a.ne']; ring
    have g1 : 2 ≤ 8/(N:ℝ)*y N (i+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ pn]
      have lo := (y_bounds hi).1
      have v : (N:ℝ) ≤ 2*i := by exact_mod_cast (show N ≤ 2*i by omega)
      push_cast at lo
      linarith
    rw [step,le_div_iff₀ b,div_le_iff₀ b,add_mul]
    constructor <;> linarith
  refine ⟨f,init,fun i _ => ⟨_,(law i (f i)).1,(law _ _).2,by rw [step];ring⟩,bulk,?_⟩
  intro i j ib ij jn
  have t : f i/y N i ≤ f j/y N j ∧ f j/y N j ≤ f i/y N i + ((j:ℝ)-i)*(8/N) := by
    induction j,ij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      obtain ⟨l,r⟩ := tail j (by omega) jn
      obtain ⟨u,v⟩ := ih (by omega)
      push_cast
      exact ⟨u.trans l,by linarith⟩
  refine ⟨t.1,t.2.trans (add_le_add le_rfl ?_)⟩
  have u : (j:ℝ)+1 ≤ N := by exact_mod_cast jn
  have v : (B:ℝ) ≤ i := by exact_mod_cast ib
  have z := mul_le_mul_of_nonneg_left (show (j:ℝ)-i ≤ N-B-1 by linarith) pd.le
  field_simp
  linarith


theorem trig (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ Real.pi/2)
    (hb : 0 ≤ b) (hb' : b ≤ Real.pi/2) :
    |a-b| * (Real.cos a + Real.cos b) ≤ 4*|Real.sin a-Real.sin b| := by
  have pi := Real.pi_pos
  have q := Real.mul_abs_le_abs_sin (x := (a-b)/2)
    (abs_le.mpr (by constructor <;> linarith))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at q
  have v : |a-b| ≤ 4*|Real.sin ((a-b)/2)| := by
    have t : |a-b| / Real.pi ≤ |Real.sin ((a-b)/2)| :=
      (show |a-b|/Real.pi = 2/Real.pi*(|a-b|/2) by ring).le.trans q
    rw [div_le_iff₀ pi] at t
    nlinarith [Real.pi_lt_four,abs_nonneg (Real.sin ((a-b)/2))]
  have u : 0 ≤ Real.cos ((a+b)/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  have c : Real.cos a + Real.cos b ≤ 2*Real.cos ((a+b)/2) := by
    rw [Real.cos_add_cos]
    nlinarith [Real.cos_le_one ((a-b)/2)]
  refine (mul_le_mul_of_nonneg_left c (abs_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 2*Real.cos ((a+b)/2))).trans ?_
  rw [Real.sin_sub_sin,abs_mul,abs_mul]
  simp only [abs_of_nonneg u,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

def t (N : ℕ) := Real.pi / (2*N)
theorem tp (hn : 0 < N) : 0 < t N := by unfold t; positivity
theorem angle (hi : i < N) :
    0 ≤ (i:ℝ)*t N ∧ (i:ℝ)*t N < Real.pi/2 ∧
    ((N:ℝ)-i)/N ≤ Real.cos (i*t N) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have pi := Real.pi_pos
  have a : 0 ≤ (i:ℝ)*t N := by unfold t; positivity
  have b : (i:ℝ)*t N < Real.pi/2 := by unfold t; field_simp; exact_mod_cast hi
  refine ⟨a,b,le_trans ?_ (Real.one_sub_mul_le_cos a b.le)⟩
  unfold t
  field_simp
  linarith

theorem phase_bound (hn : 0 < N) (hd : 128 ≤ D) (hi : i < N)
    (a : ℝ) (pa : 0 ≤ a) (ua : a < Real.pi/2)
    (ap : a = i*t N ∨
      (32*(N:ℝ) ≤ D*((N:ℝ)-i) ∧ |Real.sin a - Real.sin (i*t N)| ≤ 2*t N / D)) :
    1/2 ≤ Real.cos (2*N*(a-i*t N)) ∧
      (1 - Real.cos (2*N*(a-i*t N))) * (4 - (2 * Real.sin a)^2) ≤
      2048 / (D:ℝ)^2 := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast hn
  have pd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  rcases ap with e | ⟨c,u⟩
  · rw [e,sub_self,mul_zero,Real.cos_zero,sub_self,zero_mul]
    constructor
    · norm_num
    · positivity
  let z := 2*N*(a-i*t N)
  obtain ⟨l,r,v⟩ := angle hi
  have h := (trig a _ pa ua.le l r.le).trans (mul_le_mul_of_nonneg_left u (by norm_num))
  have w : |z| * (Real.cos a + Real.cos (i*t N)) ≤ 32/D := by
    unfold z
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)*N),mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)*N)).trans ?_
    unfold t
    field_simp
    linarith [Real.pi_lt_four]
  have p : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ua.le⟩
  have g : 32/(D:ℝ) ≤ Real.cos (i*t N) := (div_le_div_iff₀ pd pn).mpr (by linarith) |>.trans v
  have s : |z| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (32:ℝ)/D by positivity)
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg z)).trans w
  have d := Real.one_sub_sq_div_two_le_cos (x := z)
  constructor
  · change 1/2 ≤ Real.cos z
    nlinarith [sq_abs z,abs_nonneg z]
  have b : |z| * Real.cos a ≤ 32/D :=
    (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ 32/(D:ℝ) by positivity]) (abs_nonneg z)).trans w
  have k := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,sq_abs,div_pow] at k
  change (1 - Real.cos z) * _ ≤ _
  rw [show 4-(2*Real.sin a)^2 = 4*Real.cos a^2 by nlinarith [Real.sin_sq_add_cos_sq a]]
  rw [show (2048:ℝ)/D^2 = 2*(32^2/D^2) by ring]
  linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg (Real.cos a)),k]



theorem normal (n D : ℕ) (hn : 1 ≤ n) (hd : 128 ≤ D) (odd : Odd D) :
    ∃ (f u ρ : Fin (n+1) → ℝ) (S : ℝ), 0 < S ∧ f 0 = 0 ∧
      (∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r) ∧
      StrictMono u ∧ (∀ i, 0 ≤ u i ∧ u i < 1) ∧
      Monotone ρ ∧ (∀ i, 1 ≤ ρ i ∧ ρ i ≤ 1 + 256 / (D:ℝ)^2) ∧
      (∀ i, f i = ρ i * S * (2*u i)) ∧
      ∀ i, u i = Real.sin (i.val * t (n+1)) ∨
        (32*((n+1:ℕ):ℝ) ≤ D*(((n+1:ℕ):ℝ)-i.val) ∧
        |u i - Real.sin (i.val * t (n+1))| ≤ 2*t (n+1) / D) := by
  let N := n+1
  have pn : 2 ≤ N := by unfold N; omega
  have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  obtain ⟨B,hb,nb,c,c'⟩ := choose_cut pn hd
  obtain ⟨f,h0,g,b,r⟩ := round pn hd odd hb nb c c'
  have bp : 0 < B := by omega
  have pt := tp (show 0 < N by omega)
  have yp : 0 < y N B := lt_of_lt_of_le (by positivity) (y_bounds hb).1
  let L := f B / y N B
  have dl : D ≤ L := (le_div_iff₀ yp).mpr (b B le_rfl).1
  have pl := pd.trans_le dl
  let z := fun i => if i ≤ B then f i else L * y N i
  let ρ := fun i => if i ≤ B then (1:ℝ) else f i / y N i / L
  have za (i) (hi : i ≤ B) : z i = f i := if_pos hi
  have zb (i) (hi : B ≤ i) : z i = L * y N i := by
    rcases hi.eq_or_lt with e|e
    · subst i; rw [za _ le_rfl,show L = _ from rfl,div_mul_cancel₀ _ yp.ne']
    exact if_neg e.not_ge
  have inc (i) (hi : i+1 < N) : z i < z (i+1) := by
    by_cases h : i+1 ≤ B
    · rw [za _ (by omega),za _ h]
      obtain ⟨v,l,_,d⟩ := g i hi
      exact sub_pos.mp (d.symm ▸ (Nat.cast_pos (α := ℝ)).mpr l.pos)
    rw [zb _ (by omega),zb _ (by omega)]
    exact mul_lt_mul_of_pos_left (y_up hi).1 pl
  have sm : StrictMono (fun i : Fin (n+1) => z i.val) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i; exact inc i.val (by unfold N;omega)
  have iz : z 0 = 0 := (za _ (Nat.zero_le _)).trans h0
  have zp (i : Fin (n+1)) : 0 ≤ z i.val := by
    have l : z 0 ≤ z i.val := sm.monotone (Fin.zero_le i)
    rwa [iz] at l
  have rs (i) (hi : i < N) : 1 ≤ ρ i ∧ ρ i ≤ 1+256/(D:ℝ)^2 := by
    unfold ρ
    split
    · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    · next h =>
      obtain ⟨l,u⟩ := r B i le_rfl (by omega) hi
      rw [le_div_iff₀ pl,one_mul,div_le_iff₀ pl,add_mul,one_mul]
      refine ⟨l,u.trans (add_le_add le_rfl ?_)⟩
      calc
        _ = 256 / (D:ℝ)^2 * D := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left dl (by positivity)
  have rm (i j) (l : i ≤ j) (h : j < N) : ρ i ≤ ρ j := by
    by_cases q : i ≤ B
    · rw [show ρ i = 1 from if_pos q]
      exact (rs j h).1
    unfold ρ
    rw [if_neg q,if_neg (by omega)]
    exact div_le_div_of_nonneg_right (r i j (by omega) l h).1 pl.le
  let u := fun i => t N * z i / L
  have eq (i) (hi : B ≤ i) : u i = Real.sin (i * t N) := by
    unfold u
    rw [zb i hi,show y N i = Real.sin (i * t N)/t N from rfl]
    field_simp
  have us : StrictMono (fun i : Fin (n+1) => u i.val) :=
    fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sm h) pt) pl
  refine ⟨fun i => f i.val,fun i => u i.val,fun i => ρ i.val,L/(2*t N),
    by positivity,h0,fun i => g i.val (by unfold N;omega),us,?_,
    fun i j l => rm _ _ l j.isLt,fun i => rs _ i.isLt,?_,?_⟩
  · intro i
    have q (j) (h : j < N) : Real.sin (j*t N) < 1 := by
      obtain ⟨l,d,_⟩ := angle h
      rw [←Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],d.le⟩
        ⟨by linarith [Real.pi_pos],le_rfl⟩ d
    change 0 ≤ u i.val ∧ u i.val < 1
    refine ⟨div_nonneg (mul_nonneg pt.le (zp i)) pl.le,?_⟩
    by_cases h : B ≤ i.val
    · rw [eq _ h]; exact q _ i.isLt
    have w : u i.val ≤ u B :=
      us.monotone (show i ≤ (⟨B,hb⟩ : Fin (n+1)) from Fin.le_def.mpr (by simp;omega))
    exact w.trans_lt ((eq B le_rfl).trans_lt (q B hb))
  · intro i
    change f i.val = ρ i.val * (L/(2*t N)) * (2*u i.val)
    by_cases h : i.val ≤ B
    · rw [show ρ i.val = 1 from if_pos h]
      unfold u
      rw [za _ h]
      field_simp
    rw [eq i.val (by omega),show ρ i.val = f i.val/y N i.val/L from if_neg h,
      show y N i.val = Real.sin (i.val*t N)/t N from rfl]
    have v : 0 < Real.sin (i.val*t N) := by
      have l := (angle (show i.val < N from i.isLt)).2.1
      have pi : 0 < i.val := by omega
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    field_simp
  · intro i
    change u i.val = Real.sin (i.val*t N) ∨ _
    by_cases h : B ≤ i.val
    · exact Or.inl (eq i.val h)
    right
    have ij : i.val ≤ B := by omega
    have ym (j) (h : i.val ≤ j) (v : j < N) : y N i.val ≤ y N j := by
      induction j,h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (ih (by omega)).trans (y_up v).1.le
    have yl := ym B ij hb
    have yi : 0 ≤ y N i.val := (le_trans (by positivity) (y_bounds i.isLt).1)
    have d : 0 ≤ L - D := sub_nonneg.mpr dl
    have e : (L-D)*y N i.val ≤ 2 := by
      apply (mul_le_mul_of_nonneg_left yl d).trans
      rw [sub_mul,show L * y N B = f B from div_mul_cancel₀ _ yp.ne']
      linarith [(b B le_rfl).2]
    have a : |f i.val - L*y N i.val| ≤ 2 := by
      apply abs_le.mpr
      constructor <;> linarith [(b i.val ij).1,(b i.val ij).2,mul_nonneg d yi]
    have l : (i.val:ℝ) ≤ B := by exact_mod_cast ij
    refine ⟨c.trans (mul_le_mul_of_nonneg_left (by linarith) pd.le),?_⟩
    have ze : u i.val - Real.sin (i.val*t N) = t N * (f i.val - L*y N i.val)/L := by
      unfold u
      rw [za _ ij,show y N i.val = Real.sin (i.val*t N)/t N from rfl]
      field_simp
    change |u i.val - Real.sin (i.val*t N)| ≤ 2*t N / D
    rw [ze,abs_div,abs_mul,abs_of_pos pl,abs_of_pos pt]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*t N) pd dl)
    rw [mul_comm (2:ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a pt.le) pl.le


end
end CradleWave

theorem cradle_rounding_monotone_correction (n D : ℕ) (hn : 1 ≤ n) (hd : 128 ≤ D) (odd : Odd D) :
    ∃ (f u ρ : Fin (n+1) → ℝ) (S : ℝ), 0 < S ∧ f 0 = 0 ∧
      (∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r) ∧
      StrictMono u ∧ (∀ i, 0 ≤ u i ∧ u i < 1) ∧
      Monotone ρ ∧ (∀ i, 1 ≤ ρ i ∧ ρ i ≤ 1 + 256 / (D:ℝ)^2) ∧
      (∀ i, f i = ρ i * S * (2*u i)) ∧
      ∀ i, u i = Real.sin (i.val * (Real.pi / (2*((n+1:ℕ):ℝ)))) ∨
        (32*((n+1:ℕ):ℝ) ≤ D*(((n+1:ℕ):ℝ)-i.val) ∧
        |u i - Real.sin (i.val * (Real.pi / (2*((n+1:ℕ):ℝ))))| ≤ 2*(Real.pi / (2*((n+1:ℕ):ℝ))) / D) := by
  exact CradleWave.normal n D hn hd odd
