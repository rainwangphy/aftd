import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainStiffnessQuadraticForm
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# symmetric_spring_chain_first_gap_instability

Topic: classical_mechanics   Node: 15443d972c06

Provenance: original. Related work: Auxiliary obstruction to uniform inverse stability for OP-3551, motivated by AFTD experiment 61115. Spectral weight formulas for mirror-symmetric Jacobi inversion appear in arXiv:1110.6474 and arXiv:1605.00708. The free spring setting is from arXiv:2008.01685. The first-gap comparison is derived here.

Suppose n≥1, D is a positive integer and two positive reflection-symmetric free chains of n+1 masses have strictly increasing nonnegative frequencies ω and ν starting at zero. Suppose ω_j=ν_j+2 for every j>0, ω_j≤Dj and ν_n≥n. If the respective contrasts are R and S, then n² < (4 D² R S³)^D. In particular at fixed D, two designs differing only by lowering the first odd gap by two cannot both have bounded contrast along an unbounded sequence of lengths.
-/

namespace CradleCuts
open Finset

variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem annihilate (V : Spectral x m k) (I : Finset (Fin (n+1))) :
    ∀ i : Fin (n+1), I.card+i.val < n →
    ∑ j, V.p j * V.v i j * V.v (Fin.last n) j * factors x I j = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    intro i h
    have ne : i ≠ Fin.last n := by
      simp only [Finset.card_empty,zero_add] at h
      exact Fin.ne_of_val_ne (by rw [Fin.val_last]; omega)
    simpa [factors,ne] using V.orth i (Fin.last n)
  | @insert a I ha ih =>
    intro i h
    rw [Finset.card_insert_of_notMem ha] at h
    have e : (∑ j, V.p j * V.v i j * V.v (Fin.last n) j * (x j * factors x I j)) = 0 := by
      apply mul_left_cancel₀ (V.hm i).ne'
      calc
        _ = ∑ j, ∑ t, spring_chain_stiffness k i t *
            (V.p j * V.v t j * V.v (Fin.last n) j * factors x I j) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          calc
            _ = (∑ t, spring_chain_stiffness k i t * V.v t j) *
                (V.p j * V.v (Fin.last n) j * factors x I j) := by rw [V.col j i]; ring
            _ = _ := by
              rw [Finset.sum_mul]
              exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [Finset.sum_comm,mul_zero]
          refine sum_eq_zero fun t _ => ?_
          rw [← Finset.mul_sum]
          by_cases b : I.card + t.val < n
          · rw [ih t b,mul_zero]
          · rw [far k i t (by omega),zero_mul]
    have id (j : Fin (n+1)) : factors x (insert a I) j =
        x a * factors x I j - x j * factors x I j := by
      unfold factors
      rw [Finset.prod_insert ha,sub_mul]
    simp_rw [id,mul_sub,Finset.sum_sub_distrib,e,sub_zero]
    rw [← mul_zero (x a),← ih i (by omega), Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def other {n : ℕ} (j : Fin (n+1)) := ((univ : Finset (Fin (n+1))).erase 0).erase j

theorem endpoint_product (V : Spectral x m k) (x0 : x 0 = 0) (mon : StrictMono x)
    (j : Fin (n+1)) (hj : j ≠ 0) :
    V.p j / V.p 0 = ∏ l ∈ other j, x l / |x l-x j| := by
  let I := other j
  have h : I.card+0 < n := by
    unfold I other
    rw [Finset.card_erase_of_mem (by simp [hj]),Finset.card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    have t : j.val ≠ 0 := fun e => hj (Fin.ext e)
    omega
  have e := annihilate V I 0 (by simpa)
  rw [← Finset.sum_erase_add _ _ (mem_univ 0),
      ← Finset.sum_erase_add _ _ (show j ∈ (univ : Finset (Fin (n+1))).erase 0 by simp [hj])] at e
  have z : ∑ l ∈ I, V.p l * V.v 0 l * V.v (Fin.last n) l * factors x I l = 0 := by
    refine sum_eq_zero fun i hi => ?_
    unfold factors
    rw [prod_eq_zero hi (by simp),mul_zero]
  erw [z,zero_add,V.init,V.init,mul_one,mul_one,V.dc,mul_one] at e
  have eq := congrArg abs (eq_neg_of_add_eq_zero_left e)
  rw [abs_neg, abs_mul,abs_mul,abs_of_pos (V.pp _),V.last,mul_one,
    abs_mul,abs_of_pos (V.pp _)] at eq
  have p : |factors x I 0| = ∏ l ∈ I, x l := by
    unfold factors
    rw [Finset.abs_prod]
    refine prod_congr rfl fun l _ => ?_
    rw [x0,sub_zero,abs_of_nonneg (x0 ▸ mon.monotone (Fin.zero_le _))]
  rw [p] at eq
  rw [Finset.prod_div_distrib,←Finset.abs_prod]
  exact (div_eq_div_iff (V.pp _).ne' (abs_pos.mpr (nz mon.injective
    (show j ∉ I by simp [I,other]))).ne').mpr (eq.trans (mul_comm _ _))

end CradleCuts

namespace CradleCuts

open Finset
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem total (V : Spectral x m k) :
    ∑ j, V.p j / V.p 0 = (∑ i, m i) / m 0 := by
  have a : ∑ j, V.p j = 1/m 0 := by simpa [V.init] using V.orth 0 0
  have b : (∑ i, m i)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
  rw [←Finset.sum_div,a]
  have pm := V.hm 0
  have pp := V.pp 0
  field_simp
  linarith

theorem first (V : Spectral x m k) (hn : 1 ≤ n) :
    ∑ j, x j * (V.p j / V.p 0) = (k ⟨0,hn⟩/m 0) * ((∑ i, m i) / m 0) := by
  have a : spring_chain_stiffness k 0 0 = k ⟨0,hn⟩ := by
    rw [spring_chain_stiffness,Matrix.of_apply,Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
    · simp
    · intro i _ hi
      have e : (0 : Fin (n+1)) ≠ i.castSucc := fun h =>
        hi (Fin.ext (congrArg (fun t : Fin (n+1) => t.val) h.symm))
      simp [e,(Fin.succ_ne_zero i).symm]
    · simp
  have h : m 0 * (∑ j, x j * V.p j) = k ⟨0,hn⟩ * (1/m 0) := by
    calc
      _ = ∑ j, (∑ i, spring_chain_stiffness k 0 i * V.v i j) * V.p j := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [V.col j 0]
        simp only [V.init]
        ring
      _ = ∑ i, spring_chain_stiffness k 0 i * (∑ j, V.p j * V.v i j * V.v 0 j) := by
        simp only [Finset.sum_mul,Finset.mul_sum,V.init]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp_rw [V.orth]
        rw [Finset.sum_eq_single 0]
        · simp [a]
        · intro i _ hi; simp [hi]
        · simp
  have b : (∑ i, m i)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
  simp_rw [←mul_div_assoc,←Finset.sum_div]
  have pm := V.hm 0
  have pp := V.pp 0
  field_simp at h ⊢
  linear_combination h - k ⟨0,hn⟩*b

theorem freq_le (V : Spectral x m k) (hn : 1 ≤ n)
    (R : ℝ) (pr : 0 < R) (hm : ∀ i j, m i ≤ R*m j) (hk : ∀ i j, k i ≤ R*k j)
    (j : Fin (n+1)) :
    x j ≤ 4*R^2*(k ⟨0,hn⟩/m 0) := by
  let u := fun i => V.v i j
  have pm := V.hm 0
  have pk := V.hk ⟨0,hn⟩
  have nn : 0 < ∑ i, m i * u i ^ 2 := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (V.hm _).le (sq_nonneg _))
      ⟨0,mem_univ _,?_⟩
    simpa [u,V.init] using pm
  have E : x j * (∑ i, m i * u i ^ 2) = ∑ i : Fin n, k i * (u i.succ-u i.castSucc)^2 := by
    rw [←spring_chain_stiffness_quadratic_form,dotProduct, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = u i*(∑ l, spring_chain_stiffness k i l * V.v l j)
    rw [V.col j i]
    unfold u
    ring
  have simple (i : Fin n) (l : Fin (n+1)) :
      k i ≤ R^2 * (k ⟨0,hn⟩ / m 0) * m l := by
    apply (hk i ⟨0,hn⟩).trans
    field_simp
    exact hm _ _
  let C := 2*R^2*(k ⟨0,hn⟩/m 0)
  have cp : 0 < C := by unfold C; positivity
  apply (mul_le_mul_iff_left₀ nn).mp
  rw [E]
  calc
    _ ≤ ∑ i : Fin n, (C*(m i.succ*u i.succ^2) + C*(m i.castSucc*u i.castSucc^2)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold C
      linarith only [mul_le_mul_of_nonneg_right (simple i i.succ) (sq_nonneg (u i.succ)),
        mul_le_mul_of_nonneg_right (simple i i.castSucc) (sq_nonneg (u i.castSucc)),
        mul_nonneg (V.hk i).le (sq_nonneg (u i.succ+u i.castSucc))]
    _ ≤ C*(∑ i, m i*u i^2) + C*(∑ i, m i*u i^2) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ cp.le
        rw [Fin.sum_univ_succ (fun i => m i*u i^2)]
        exact le_add_of_nonneg_left (mul_nonneg pm.le (sq_nonneg _))
      · apply mul_le_mul_of_nonneg_left _ cp.le
        rw [Fin.sum_univ_castSucc (fun i => m i*u i^2)]
        exact le_add_of_nonneg_right (mul_nonneg (V.hm _).le (sq_nonneg _))
    _ = _ := by unfold C; ring

end CradleCuts

namespace CradleCuts

open Finset

theorem factor_shift (u v l : ℝ) (D : ℕ) (p : 0 < u) (q : 0 < v) (d : 0 < l)
    (ne : u ≠ v) (h : u + 2 ≤ D * l) :
    let f := u^2 / |u^2-v^2|
    let g := (u+2)^2 / |(u+2)^2-(v+2)^2|
    f ≤ g ∧ (u < v → ((l+1)/l)^2 * f^D ≤ g^D) := by
  intro f g
  have r := abs_pos.mpr (sub_ne_zero.mpr ne)
  have ef : f = u^2 / (|u-v| * (u+v)) := by
    unfold f
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos p q),mul_comm (u+v)]
  have eg : g = (u+2)^2 / (|u-v| * (u+v+4)) := by
    unfold g
    rw [sq_sub_sq,abs_mul,show u+2-(v+2)=u-v by ring,show u+2+(v+2)=u+v+4 by ring,
      abs_of_pos (by positivity : 0 < u+v+4),mul_comm (u+v+4)]
  constructor
  · rw [ef,eg]
    field_simp
    nlinarith [mul_pos p q]
  intro lt
  have a : (1+1/(u+2))^2 * f ≤ g := by
    have b : ((u+2)/u)*f ≤ g := by
      rw [ef,eg]
      field_simp
      linarith
    have pf : 0 ≤ f := by rw [ef]; positivity
    apply le_trans _ b
    apply mul_le_mul_of_nonneg_right _ pf
    field_simp
    nlinarith
  have low : (l+1)/l ≤ (1+1/(u+2))^D := by
    have h0 : (0:ℝ) ≤ 1/(u+2) := by positivity
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ 1/(u+2)) D)
    field_simp
    nlinarith
  have pf : 0 ≤ f := by rw [ef]; positivity
  calc
    _ ≤ ((1+1/(u+2))^D)^2 * f^D := by gcongr
    _ = ((1+1/(u+2))^2*f)^D := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm D]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) a _

theorem telescope (s : ℕ) :
    (∏ l ∈ Finset.Ico 1 (s+1), (((l:ℝ)+1)/l)^2) = ((s:ℝ)+1)^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_Ico_succ_top (by omega),ih]
    push_cast
    field_simp

theorem telescoped {n : ℕ} (j : Fin (n+1)) (hj : j ≠ 0) :
    (∏ l ∈ other j, if l<j then (((l.val:ℝ)+1)/l.val)^2 else 1) = (j.val:ℝ)^2 := by
  have p : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have e : (∏ l ∈ Finset.Ico 1 j.val, (((l:ℝ)+1)/l)^2) = (j.val:ℝ)^2 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [hm, telescope]
    push_cast
    rfl
  rw [←e,←prod_filter]
  refine Finset.prod_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_ (fun _ _ => rfl)
  · intro i hi
    have h := mem_filter.mp hi
    have a := (mem_erase.mp (mem_erase.mp h.1).2).1
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun e => a (Fin.ext e)),h.2⟩
  · intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    let y : Fin (n+1) := ⟨i,by omega⟩
    have e : y < j := u
    have z : y ≠ 0 := Fin.ne_of_val_ne (show i ≠ 0 by omega)
    exact ⟨y,mem_filter.mpr ⟨by simp [other,z,e.ne],e⟩,rfl⟩

end CradleCuts

namespace CradleCuts

open Finset
variable {n D : ℕ} {ω ν m b : Vec n} {k a : Fin n → ℝ}

theorem squares (z : ω 0 = 0) (h : StrictMono ω) : StrictMono (fun i => ω i ^ 2) := by
  have p (i) : 0 ≤ ω i := z ▸ h.monotone (Fin.zero_le i)
  exact fun i j e => (sq_lt_sq₀ (p i) (p j)).mpr (h e)

theorem shift_weight (V : Spectral (fun i => ω i ^ 2) m k)
    (W : Spectral (fun i => ν i ^ 2) b a)
    (z : ω 0 = 0) (t : ν 0 = 0) (h : StrictMono ω) (g : StrictMono ν)
    (shift : ∀ j, j ≠ 0 → ω j = ν j + 2)
    (top : ∀ i, ω i ≤ (D:ℝ)*i.val) (j : Fin (n+1)) (hj : j ≠ 0) :
    (j.val:ℝ)^2 * (W.p j / W.p 0)^D ≤ (V.p j / V.p 0)^D := by
  rw [endpoint_product V (by simp [z]) (squares z h) j hj,
      endpoint_product W (by simp [t]) (squares t g) j hj,←Finset.prod_pow,
      ←Finset.prod_pow,←telescoped j hj,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro l _
    split <;> positivity
  intro l hl
  have ne := (mem_erase.mp hl).1
  have e := (mem_erase.mp (mem_erase.mp hl).2).1
  have p (i : Fin (n+1)) (hi : i ≠ 0) : 0 < ν i := t ▸ g (Fin.pos_of_ne_zero hi)
  have d : 0 < (l.val:ℝ) := by exact_mod_cast (Fin.pos_of_ne_zero e : 0 < l.val)
  have H := factor_shift _ _ _ D (p l e) (p j hj) d (g.injective.ne ne)
    (by rw [←shift l e]; exact top l)
  rw [shift l e,shift j hj]
  split
  · exact H.2 (g (by assumption))
  rw [one_mul]
  exact pow_le_pow_left₀ (by positivity) H.1 D

theorem pow_weight (j n A B x C : ℝ) (D : ℕ) (hd : 0 < D)
    (pj : 0 ≤ j) (le : j ≤ n) (pa : 0 ≤ A) (pb : 0 ≤ B)
    (px : 0 ≤ x) (hx : x ≤ D*j) (pc : 0 ≤ C) (hc : C^D ≤ n^2)
    (wert : j^2 * B^D ≤ A^D) :
    C * (x^2 * B) ≤ ((D:ℝ)*n)^2 * A := by
  have pn := pj.trans le
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp
  calc
    _ ≤ (C * (((D:ℝ)*j)^2 * B))^D := by gcongr
    _ = C^D * ((D:ℝ)^2)^D * (j^2)^(D-1) * (j^2 * B^D) := by
      simp only [mul_pow]
      rw [mul_assoc (C^D * _),←mul_assoc ((j^2)^(D-1)), ←pow_succ, Nat.sub_add_cancel hd]
      ring
    _ ≤ n^2 * ((D:ℝ)^2)^D * (n^2)^(D-1) * A^D := by gcongr
    _ = _ := by
      simp only [mul_pow]
      rw [mul_comm (n^2),mul_assoc (_^D) (n^2), mul_comm (n^2),←pow_succ,Nat.sub_add_cancel hd]

end CradleCuts

namespace CradleCuts

open Finset
variable {n D : ℕ} {ω ν m b x : Vec n} {k a : Fin n → ℝ}

theorem total_upper (V : Spectral x m k) (R : ℝ) (hr : ∀ i j, m i ≤ R*m j) :
    ∑ j, V.p j / V.p 0 ≤ (n+1 : ℝ)*R := by
  rw [total, div_le_iff₀ (V.hm _)]
  simpa [mul_assoc] using sum_le_sum (s := univ) (fun i _ => hr i 0)

theorem first_lower (W : Spectral x b a) (hn : 1 ≤ n)
    (S : ℝ) (ps : 0 < S) (hb : ∀ i j, b i ≤ S*b j) (ha : ∀ i j, a i ≤ S*a j)
    (bot : (n:ℝ)^2 ≤ x (Fin.last n)) :
    (n:ℝ)^2 * (n+1:ℝ) ≤ 4*S^3 * (∑ j, x j * (W.p j / W.p 0)) := by
  have l := bot.trans (freq_le W hn S ps hb ha _)
  have pb := W.hm 0
  have pa := W.hk ⟨0,hn⟩
  have u : (n+1:ℝ) ≤ S*((∑ i, b i)/b 0) := by
    rw [←mul_div_assoc,le_div_iff₀ pb,Finset.mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => hb 0 i)
  rw [first W hn]
  exact (mul_le_mul l u (by positivity) (by positivity)).trans_eq (by ring)

theorem aggregate (V : Spectral (fun i => ω i ^ 2) m k)
    (W : Spectral (fun i => ν i ^ 2) b a) (hn : 1 ≤ n) (hd : 0 < D)
    (z : ω 0 = 0) (t : ν 0 = 0) (h : StrictMono ω) (g : StrictMono ν)
    (shift : ∀ j, j ≠ 0 → ω j = ν j + 2)
    (top : ∀ i, ω i ≤ (D:ℝ)*i.val) (bot : (n:ℝ) ≤ ν (Fin.last n))
    (R S : ℝ) (pr : 0 < R) (ps : 0 < S)
    (hr : ∀ i j, m i ≤ R*m j) (hb : ∀ i j, b i ≤ S*b j) (ha : ∀ i j, a i ≤ S*a j) :
    (n:ℝ)^2 < (4*(D:ℝ)^2*R*S^3)^D := by
  let C := 4*(D:ℝ)^2*R*S^3
  have pc : 0 < C := by unfold C; positivity
  by_contra! hc
  have s : C * (∑ j, ν j ^ 2 * (W.p j / W.p 0)) <
      ((D:ℝ)*n)^2 * (∑ j, V.p j / V.p 0) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = 0
      · have p := V.pp 0
        rw [hj,t]
        rw [show (0:ℝ)^2 = 0 by norm_num,zero_mul,mul_zero,div_self p.ne']
        positivity
      have l : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
      have d : ν j ≤ D*(j.val:ℝ) := by linarith only [shift j hj,top j]
      exact pow_weight _ _ _ _ _ _ D hd (by positivity) l
        (div_pos (V.pp _) (V.pp _)).le (div_pos (W.pp _) (W.pp _)).le
        (t ▸ g.monotone (Fin.zero_le _)) d pc.le hc (shift_weight V W z t h g shift top j hj)
    · refine ⟨0,mem_univ _,?_⟩
      have p := V.pp 0
      have pn : 0 < n := hn
      rw [t,div_self p.ne']
      rw [show (0:ℝ)^2 = 0 by norm_num,zero_mul,mul_zero]
      positivity
  have u := mul_le_mul_of_nonneg_left (total_upper V R hr) (sq_nonneg ((D:ℝ)*n))
  have l := mul_le_mul_of_nonneg_left (first_lower W hn S ps hb ha
    (show (n:ℝ)^2 ≤ ν (Fin.last n)^2 from pow_le_pow_left₀ (by positivity) bot 2))
    (show 0 ≤ (D:ℝ)^2*R by positivity)
  unfold C at s
  linarith only [s,u,l]

end CradleCuts

theorem symmetric_spring_chain_first_gap_instability {n D : ℕ} (hn : 1 ≤ n) (hd : 0 < D)
    (ω ν m b : Fin (n+1) → ℝ) (k a : Fin n → ℝ)
    (z : ω 0 = 0) (t : ν 0 = 0) (h : StrictMono ω) (g : StrictMono ν)
    (shift : ∀ j, j ≠ 0 → ω j = ν j + 2)
    (top : ∀ i, ω i ≤ (D:ℝ)*i.val) (bot : (n:ℝ) ≤ ν (Fin.last n))
    (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i) (hb : ∀ i, 0 < b i) (ha : ∀ i, 0 < a i)
    (sm : ∀ i, m i.rev = m i) (sk : ∀ i, k i.rev = k i)
    (sb : ∀ i, b i.rev = b i) (sa : ∀ i, a i.rev = a i)
    (s1 : ∀ j, (spring_chain_stiffness k - ω j ^ 2 • Matrix.diagonal m).det = 0)
    (s2 : ∀ j, (spring_chain_stiffness a - ν j ^ 2 • Matrix.diagonal b).det = 0) :
    (n:ℝ)^2 < (4*(D:ℝ)^2 * spring_chain_contrast m k * (spring_chain_contrast b a)^3)^D := by
  obtain ⟨V⟩ := CradleCuts.makeSpectral (by simp [z]) (CradleCuts.squares z h).injective
    hm hk sm sk s1
  obtain ⟨W⟩ := CradleCuts.makeSpectral (by simp [t]) (CradleCuts.squares t g).injective
    hb ha sb sa s2
  obtain ⟨r,_⟩ := (spring_chain_contrast_le_iff m k hm hk _).mp le_rfl
  obtain ⟨u,v⟩ := (spring_chain_contrast_le_iff b a hb ha _).mp le_rfl
  have p := pos_of_mul_pos_left ((hm 0).trans_le (r 0 0)) (hm 0).le
  have q := pos_of_mul_pos_left ((hb 0).trans_le (u 0 0)) (hb 0).le
  exact CradleCuts.aggregate V W hn hd z t h g shift top bot _ _ p q r u v
