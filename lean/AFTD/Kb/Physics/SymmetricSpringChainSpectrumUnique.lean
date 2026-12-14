import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# symmetric_spring_chain_spectrum_unique

Topic: classical_mechanics   Node: 3a2a49daa9ad

Provenance: helper lemma. Helper for the arbitrary-length upper direction of AFTD OP-3551. The inverse construction for free chains is in arXiv:2008.01685, Sections III–V. Related inverse spectral weights for persymmetric Jacobi matrices are in arXiv:1110.6474 and arXiv:1605.00708. Here the discrete orthogonal-polynomial sums are written directly as reciprocals of products across subsets, for a reduction to scalar inequalities.

Given n+1 distinct real squared frequencies x starting at x₀=0, if both (m,k) and (b,a) are positive reflection-symmetric free chains with these generalized eigenvalues, then b=c m and a=c k for one c>0.
-/

namespace CradleCuts

open Finset
variable {n : ℕ} {m : Fin (n+1) → ℝ} {k : Fin n → ℝ}

theorem adj (k : Fin n → ℝ) (i : Fin n) :
    spring_chain_stiffness k i.castSucc i.succ = -k i := by
  rw [mirror, entries _ _ _ i.castSucc_lt_succ]
  simp

theorem far (k : Fin n → ℝ) (i j : Fin (n+1)) (e : i.val+1 < j.val) :
    spring_chain_stiffness k i j = 0 := by
  rw [mirror,entries _ _ _ (by omega),if_neg (by omega)]

theorem refl_entry (h : ∀ i, k i.rev = k i) (i j : Fin (n+1)) :
    spring_chain_stiffness k i.rev j.rev = spring_chain_stiffness k i j := by
  simp only [spring_chain_stiffness, Matrix.of_apply]
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  refine Finset.sum_congr rfl fun a _ => ?_
  change k a.rev * ((if i.rev = a.rev.succ then 1 else 0) - (if i.rev = a.rev.castSucc then 1 else 0)) *
    ((if j.rev = a.rev.succ then 1 else 0) - (if j.rev = a.rev.castSucc then 1 else 0)) = _
  have eq (x y : Fin (n+1)) : x.rev = y.rev ↔ x = y := Fin.revPerm.injective.eq_iff
  simp only [h,←Fin.rev_castSucc,←Fin.rev_succ,eq]
  ring

def eig (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (t : ℝ) (u : Fin (n+1) → ℝ) :=
  ∀ i, (∑ l, spring_chain_stiffness k i l * u l) = t * (m i * u i)

theorem noZero {u : Fin (n+1) → ℝ} {t : ℝ} (hk : ∀ i, 0 < k i) (e : eig m k t u)
    (hz : u 0 = 0) : u = 0 := by
  have h : ∀ j : Fin (n+1), ∀ l ≤ j, u l = 0 := by
    refine Fin.induction ?_ ?_
    · intro l hl
      rw [show l = 0 from le_antisymm hl (Fin.zero_le _),hz]
    · intro i ih l hl
      by_cases b : l ≤ i.castSucc
      · exact ih l b
      have a : l = i.succ := le_antisymm hl (show i.succ ≤ l from (lt_of_not_ge b : i.castSucc < l))
      have eq := e i.castSucc
      rw [Finset.sum_eq_single i.succ,adj,ih _ le_rfl,mul_zero,mul_zero] at eq
      · rw [a]
        exact (mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr (hk i).ne')
      · intro j _ hj
        by_cases g : j ≤ i.castSucc
        · rw [ih j g,mul_zero]
        · have g' : i.succ ≤ j := (lt_of_not_ge g : i.castSucc < j)
          rw [far k i.castSucc j (show i.succ < j from lt_of_le_of_ne g' (Ne.symm hj)),zero_mul]
      · simp
  exact funext fun i => h i i le_rfl

theorem proportional {u v : Fin (n+1) → ℝ} {t c : ℝ} (hk : ∀ i, 0 < k i)
    (eu : eig m k t u) (ev : eig m k t v) (h : u 0 = c * v 0) (i) : u i = c*v i := by
  have e : eig m k t (fun a => u a-c*v a) := by
    intro j
    simp only [mul_sub,Finset.sum_sub_distrib]
    have d : (∑ l, spring_chain_stiffness k j l * (c*v l)) = c * (t * (m j * v j)) := by
      rw [← ev j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eu j,d]
    ring
  exact sub_eq_zero.mp (congrFun (noZero hk e (sub_eq_zero.mpr h)) i)

theorem endpoints {u : Fin (n+1) → ℝ} {t : ℝ} (hk : ∀ i, 0 < k i)
    (sm : ∀ i, m i.rev = m i) (sk : ∀ i, k i.rev = k i)
    (e : eig m k t u) (h : u 0 = 1) : |u (Fin.last n)| = 1 := by
  have er : eig m k t (fun i => u i.rev) := by
    intro i
    have r := e i.rev
    rw [← Equiv.sum_comp (Fin.revPerm (n := n+1)),sm] at r
    apply Eq.trans _ r
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = spring_chain_stiffness k i.rev j.rev * u j.rev
    rw [refl_entry sk]
  have a := proportional (c := u (Fin.last n)) hk er e (by simp [h]) (Fin.last n)
  rw [Fin.rev_last,h,←pow_two] at a
  rcases sq_eq_one_iff.mp a.symm with g|g <;> simp [g]

theorem mode_exists {t : ℝ} (hk : ∀ i, 0 < k i)
    (hd : (spring_chain_stiffness k - t • Matrix.diagonal m).det = 0) :
    ∃ u, eig m k t u ∧ u 0 = 1 := by
  obtain ⟨u,h,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,sub_eq_zero] at e
  have he : eig m k t u := by
    intro i
    change (spring_chain_stiffness k).mulVec u i = _
    rw [e,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal]
  have p : u 0 ≠ 0 := fun g => h (noZero hk he g)
  refine ⟨fun i => u i/u 0,fun i => ?_,div_self p⟩
  simp_rw [← mul_div_assoc,←Finset.sum_div,he i]

end CradleCuts

namespace CradleCuts

open Finset

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin (n+1) → ℝ

structure Spectral (x m : Vec n) (k : Fin n → ℝ) where
  v : Fin (n+1) → Vec n
  p : Vec n
  hm : ∀ i, 0 < m i
  hk : ∀ i, 0 < k i
  pp : ∀ i, 0 < p i
  col : ∀ j, eig m k (x j) (fun i => v i j)
  init : ∀ j, v 0 j = 1
  dc : ∀ i, v i 0 = 1
  last : ∀ j, |v (Fin.last n) j| = 1
  orth : ∀ i j, (∑ l, p l * v i l * v j l) = if i=j then 1/m i else 0
  complete : ∀ i j, (∑ l, v l i * m l * v l j) * p j = if i=j then 1 else 0

variable {x m : Vec n} {k : Fin n → ℝ}

theorem makeSpectral (x0 : x 0 = 0) (hx : Function.Injective x)
    (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i)
    (sm : ∀ i, m i.rev = m i) (sk : ∀ i, k i.rev = k i)
    (spec : ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0) :
    Nonempty (Spectral x m k) := by
  choose u hu h0 using (fun j => mode_exists hk (spec j))
  let D := fun i j => ∑ l, u i l * m l * u j l
  have z (i j) (h : i ≠ j) : D i j = 0 := by
    have a : x i * D i j = ∑ l, ∑ t, spring_chain_stiffness k l t * u i t * u j l := by
      simp only [D, Finset.mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul, hu i l]
      ring
    have b : x j * D i j = ∑ l, ∑ t, spring_chain_stiffness k l t * u i t * u j l := by
      rw [Finset.sum_comm]
      simp only [D, Finset.mul_sum]
      refine sum_congr rfl fun t _ => ?_
      calc
        _ = (∑ l, spring_chain_stiffness k t l * u j l)*u i t := by rw [hu j t]; ring
        _ = _ := by
          rw [Finset.sum_mul]
          refine sum_congr rfl fun l _ => ?_
          rw [mirror k t l]
          ring
    exact (mul_eq_zero.mp (show (x i-x j)*D i j = 0 by rw [sub_mul,a,b,sub_self])).resolve_left
      (sub_ne_zero.mpr (hx.ne h))
  have pos (i) : 0 < D i i := by
    apply Finset.sum_pos'
    · intro l _
      rw [mul_comm (u i l),mul_assoc]
      exact mul_nonneg (hm l).le (mul_self_nonneg _)
    · exact ⟨0,mem_univ _,by rw [h0,one_mul,mul_one]; exact hm _⟩
  let p := fun j => (D j j)⁻¹
  have complete (i j) : D i j * p j = if i=j then 1 else 0 := by
    split
    · rename_i h; subst j; exact mul_inv_cancel₀ (pos i).ne'
    · rename_i h; rw [z i j h,zero_mul]
  refine ⟨fun i j => u j i,p,hm,hk,fun j => inv_pos.mpr (pos _),hu,h0,?_,
    fun j => endpoints hk sm sk (hu j) (h0 j),?_,complete⟩
  · have hz : eig m k (x 0) (fun _ => 1) := by
      intro i
      simp [x0,rows]
    intro i
    simpa using proportional (c:=1) hk (hu 0) hz (by simp [h0]) i
  · let A : Matrix _ _ ℝ := Matrix.of (fun i j => u j i * p j)
    let B : Matrix _ _ ℝ := Matrix.of (fun j i => u j i * m i)
    have ba : B * A = 1 := by
      ext i j
      rw [Matrix.mul_apply,Matrix.one_apply,←complete]
      unfold D
      rw [Finset.sum_mul]
      simp only [B,A,Matrix.of_apply]
      exact sum_congr rfl fun _ _ => by ring
    have ab := mul_eq_one_comm.mp ba
    intro i j
    have a := congrArg (fun C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => C i j) ab
    change (A*B) i j = (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j at a
    rw [Matrix.mul_apply,Matrix.one_apply] at a
    apply (mul_right_cancel₀ (hm j).ne')
    rw [Finset.sum_mul]
    calc
      _ = ∑ l, A i l * B l j := by
        simp only [A,B,Matrix.of_apply]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [a]
        split
        · rename_i e; subst j; have pm := hm i; field_simp
        · simp

end CradleCuts

namespace CradleCuts

open Finset
variable {n : ℕ} {x m b : Vec n} {k a : Fin n → ℝ}

noncomputable def K (V : Spectral x m k) (W : Spectral x b a) (i t : Fin (n+1)) :=
  ∑ j, V.p j * V.v i j * W.v t j

theorem transfer (V : Spectral x m k) (W : Spectral x b a) (i t : Fin (n+1)) :
    m i * (∑ s, spring_chain_stiffness a t s * K V W i s) =
      b t * (∑ s, spring_chain_stiffness k i s * K V W s t) := by
  simp only [K,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun s j =>
    b t * (spring_chain_stiffness k i s * (V.p j * V.v s j * W.v t j)))]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = (m i * V.p j * V.v i j) * ∑ s, spring_chain_stiffness a t s * W.v s j := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = (b t * V.p j * W.v t j) * ∑ s, spring_chain_stiffness k i s * V.v s j := by
      rw [V.col j i,W.col j t]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring

theorem upper (V : Spectral x m k) (W : Spectral x b a) :
    ∀ t : Fin (n+1), ∀ i > t, K V W i t = 0 := by
  have h : ∀ t : Fin (n+1), ∀ u ≤ t, ∀ i > u, K V W i u = 0 := by
    refine Fin.induction ?_ ?_
    · intro u hu i hi
      have e : u = 0 := le_antisymm hu (Fin.zero_le _)
      have ne : i ≠ 0 := e ▸ hi.ne'
      subst u
      simpa [K,W.init,V.init,ne] using V.orth i 0
    · intro r ih u hu i hi
      by_cases p : u ≤ r.castSucc
      · exact ih u p i hi
      have eu : u = r.succ := le_antisymm hu (show r.succ ≤ u from (lt_of_not_ge p : r.castSucc < u))
      subst u
      have eq := transfer V W i r.castSucc
      have z : (∑ s, spring_chain_stiffness k i s * K V W s r.castSucc) = 0 := by
        apply sum_eq_zero
        intro s _
        rcases le_or_gt s r.castSucc with h|h
        · have g : s.val+1 < i.val := Nat.lt_of_le_of_lt (Nat.succ_le_succ (show s.val ≤ r.val from h))
            (show r.val+1 < i.val from hi)
          rw [mirror,far _ _ _ g,zero_mul]
        · rw [ih _ le_rfl _ h,mul_zero]
      rw [z,mul_zero,sum_eq_single r.succ,adj] at eq
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (V.hm i).ne')).resolve_left
          (neg_ne_zero.mpr (W.hk r).ne')
      · intro s _ h
        by_cases g : s ≤ r.castSucc
        · have t : s < i := lt_of_le_of_lt g (r.castSucc_lt_succ.trans hi)
          rw [ih _ g _ t,mul_zero]
        · have l : r.succ ≤ s := (lt_of_not_ge g : r.castSucc < s)
          rw [far a r.castSucc s (show r.succ < s from lt_of_le_of_ne l h.symm),zero_mul]
      · simp
  exact fun t => h t t le_rfl

theorem project (V : Spectral x m k) (W : Spectral x b a)
    (i : Fin (n+1)) (h : ∀ t, i < t → K V W i t = 0) (j) :
    V.p j * V.v i j = K V W i i * b i * W.v i j * W.p j := by
  have off (l) (ne : l ≠ i) : K V W i l = 0 := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact upper V W l i e
    · exact h _ e
  calc
    _ = ∑ t, (V.p t * V.v i t) * ((∑ l, W.v l t * b l * W.v l j)*W.p j) := by
      simp [W.complete]
    _ = ∑ l, K V W i l * b l * W.v l j * W.p j := by
      simp only [K,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_eq_single i]
      · intro l _ ne
        simp [off l ne]
      · simp

theorem diag (V : Spectral x m k) (W : Spectral x b a) :
    ∀ i j, j ≠ i → K V W i j = 0 := by
  let r := |K V W (Fin.last n) (Fin.last n) * b (Fin.last n)|
  have p (j) : V.p j = r * W.p j := by
    have h := congrArg abs (project V W (Fin.last n) (fun t ht => False.elim ((not_lt_of_ge (Fin.le_last t)) ht)) j)
    rw [abs_mul,abs_of_pos (V.pp _),V.last,mul_one,abs_mul,abs_mul,W.last,
      mul_one,abs_of_pos (W.pp _)] at h
    exact h
  intro i j ne
  rcases lt_or_gt_of_ne ne with u|u
  · exact upper V W j i u
  · calc
      _ = r * K W V j i := by
        unfold K
        rw [Finset.mul_sum]
        exact sum_congr rfl fun l _ => by rw [p l]; ring
      _ = 0 := by rw [upper W V i j u,mul_zero]

end CradleCuts

namespace CradleCuts

open Finset

variable {n : ℕ} {x m b : Vec n} {k a : Fin n → ℝ}

theorem same (V : Spectral x m k) (W : Spectral x b a) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, b i = c*m i) ∧ (∀ i, a i = c*k i) := by
  let C := V.p 0 / W.p 0
  have pc := div_pos (V.pp 0) (W.pp 0)
  have eq (i) : K V W i i * b i = C := by
    apply (eq_div_iff (W.pp 0).ne').mpr
    simpa [V.dc,W.dc] using (project V W i (fun t h => diag V W i t h.ne') 0).symm
  have q (i) : K V W i i ≠ 0 := left_ne_zero_of_mul (show K V W i i * b i ≠ 0 by rw [eq]; exact pc.ne')
  have h (i j : Fin (n+1)) :
      m i * spring_chain_stiffness a j i = b i * spring_chain_stiffness k j i := by
    have d := transfer V W i j
    have u : (∑ s, spring_chain_stiffness a j s * K V W i s) =
        spring_chain_stiffness a j i * K V W i i := by
      rw [sum_eq_single i]
      · intro l _ ne; rw [diag V W i l ne,mul_zero]
      · simp
    have v : (∑ s, spring_chain_stiffness k i s * K V W s j) =
        spring_chain_stiffness k i j * K V W j j := by
      rw [sum_eq_single j]
      · intro l _ ne; rw [diag V W l j ne.symm,mul_zero]
      · simp
    rw [u,v,mirror k i j] at d
    apply mul_right_cancel₀ (q i)
    linear_combination d + spring_chain_stiffness k j i * (eq j) - spring_chain_stiffness k j i * (eq i)
  have l (i : Fin n) : m i.castSucc * a i = b i.castSucc * k i := by
    have e := h i.castSucc i.succ
    rw [mirror a,mirror k,adj,adj] at e
    linarith
  have r (i : Fin n) : m i.succ * a i = b i.succ * k i := by
    have e := h i.succ i.castSucc
    rw [adj,adj] at e
    linarith
  let c := b 0 / m 0
  have f : ∀ i, b i = c * m i := by
    refine Fin.induction ?_ ?_
    · exact (div_mul_cancel₀ _ (V.hm 0).ne').symm
    · intro i ih
      have e : a i = c*k i := by
        apply mul_left_cancel₀ (V.hm i.castSucc).ne'
        rw [l,ih]; ring
      apply mul_right_cancel₀ (V.hk i).ne'
      rw [←r,e]; ring
  refine ⟨c,div_pos (W.hm _) (V.hm _),f,fun i => ?_⟩
  apply mul_left_cancel₀ (V.hm i.castSucc).ne'
  rw [l,f]; ring

end CradleCuts

theorem symmetric_spring_chain_spectrum_unique {n : ℕ} (x m b : Fin (n+1) → ℝ)
    (k a : Fin n → ℝ) (x0 : x 0 = 0) (hx : Function.Injective x)
    (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i) (hb : ∀ i, 0 < b i) (ha : ∀ i, 0 < a i)
    (sm : ∀ i, m i.rev = m i) (sk : ∀ i, k i.rev = k i)
    (sb : ∀ i, b i.rev = b i) (sa : ∀ i, a i.rev = a i)
    (s1 : ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0)
    (s2 : ∀ j, (spring_chain_stiffness a - x j • Matrix.diagonal b).det = 0) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, b i = c*m i) ∧ (∀ i, a i = c*k i) := by
  obtain ⟨V⟩ := CradleCuts.makeSpectral x0 hx hm hk sm sk s1
  obtain ⟨W⟩ := CradleCuts.makeSpectral x0 hx hb ha sb sa s2
  exact CradleCuts.same V W
