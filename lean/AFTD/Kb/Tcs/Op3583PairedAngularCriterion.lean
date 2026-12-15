import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583RadialTransfer
import AFTD.Kb.Tcs.Op3583OuterComparison
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_paired_angular_criterion

Topic: combinatorics   Node: 1ada8b5ddd25

Provenance: original. Related work: OP-3583, arXiv:2612.17520, equations (2), (5), (6) and Section 4.4. A sufficient condition for strict positivity of the paired correction at unequal radii in arbitrary degree. In the application j = p − l and w j is the degree-l term in the angular polynomial. Nonnegativity of the successive angular tests for all dimensions and powers remains open. The statement uses the explicit monic radial recurrence.

Let p be a natural number with p ≥ 2, d a real number with d ≥ 2 and w a function from the natural numbers to the real numbers satisfying w(p) = 1. Suppose that for every natural k with k ≤ p we have ∑_{j=0}^p w(j) · (∏_{l=0}^{k−1} ((j−l) · (2p+d−2−j−l))) ≥ 0, with all subtractions in the factors taken in the reals and empty product one. Let r and s be positive real numbers with r ≠ s. Put X = (r + r⁻¹)/2 and Y = (s + s⁻¹)/2. For each natural j and real t let G(j,t) denote the first component of op3583_radial_rec j (2p+d−3) t. Then 0 < (r^p−s^p)^2/(r·s)^p + ∑_{j=0}^{p−1} w(j) · ((G(j,X)−G(j,Y))^2 / (G(j,X)·G(j,Y))). Division uses the total real operation.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_paired_angular_criterion (p : ℕ) (hp : 2 ≤ p) (d : ℝ) (hd : 2 ≤ d)
    (w : ℕ → ℝ) (hw0 : w p = 1)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j *
      ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l)))
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    let G := fun j t => (op3583_radial_rec j (2*p+d-3) t).1
    let X := (r+r⁻¹)/2
    let Y := (s+s⁻¹)/2
    0 < (r^p-s^p)^2/(r*s)^p +
      ∑ j ∈ range p, w j * ((G j X-G j Y)^2/(G j X*G j Y)) := by
  intro G X Y
  let b := 2*(p : ℝ)+d-3
  let x := fun j : ℕ => (j : ℝ)*(b+1-j)
  let Q := fun j u => (op3583_radial_rec j b u).2
  let y := fun (u : ℝ) j => Q j u / G j u
  have hb : 2*(p : ℝ)-1 ≤ b := by unfold b; linarith
  have hx (i j : ℕ) (hij : i < j) (hj : j ≤ p) : x i < x j := by
    have hl : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
    have hu : (j : ℝ) ≤ p := by exact_mod_cast hj
    unfold x
    nlinarith
  have hh (k : ℕ) (hk : k ≤ p) :
      0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l) := by
    apply (hw k hk).trans_eq
    apply sum_congr rfl
    intro j _
    congr 1
    apply prod_congr rfl
    intros
    unfold x b
    ring
  have hG (t : ℝ) (ht : 1 ≤ t) (j : ℕ) (hj : j ≤ p) :
      0 < G j t ∧ 0 ≤ Q j t ∧ t * Q j t ≤ j * G j t ∧ HasDerivAt (G j) (Q j t) t ∧
        ∃ v : ℝ, HasDerivAt (Q j) v t ∧
          (t^2-1)*v = b*t*Q j t - x j*G j t := by
    have h : (j : ℝ) ≤ p := by exact_mod_cast hj
    exact op3583_radial_rec_ode j b (by linarith) t ht
  have ht (a : ℝ) (ha : 0 < a) : 1 ≤ (a+a⁻¹)/2 := by
    field_simp
    nlinarith [sq_nonneg (a-1)]
  have hmain : 0 ≤ ∑ j ∈ range (p+1), w j * ((G j X-G j Y)^2/(G j X*G j Y)) := by
    refine op3583_radial_transfer x p hx b hb (fun u j => G j u) y
      (fun t ht j hj => (hG t ht j hj).1) ?_ ?_ ?_ w hh X Y (ht r hr) (ht s hs)
    · intro t h j hj
      obtain ⟨hp',_,_,hd',_⟩ := hG t h j hj
      exact hd'.log hp'.ne'
    · intro t h j hj
      obtain ⟨h1,h2,h3,_⟩ := hG t h.le j hj
      refine ⟨div_nonneg h2 h1.le,?_⟩
      unfold y
      rw [div_le_div_iff₀ h1 (by linarith)]
      linarith
    · intro t h j hj
      obtain ⟨h1,_,_,h2,v,h3,h4⟩ := hG t h.le j hj
      have h5 : 0 < t^2-1 := by nlinarith
      unfold y
      convert! h3.fun_div h2 h1.ne' using 1
      rw [show v = (b*t*Q j t - x j*G j t)/(t^2-1) by
        rw [eq_div_iff h5.ne',mul_comm,h4]]
      field_simp
      ring
  have hout := op3583_outer_comparison p (by omega) (G p) (Q p)
    (fun t h => by
      obtain ⟨h1,h2,h3,h4,_⟩ := hG t h p le_rfl
      exact ⟨h1,h2,h3,h4⟩) r s hr hs hrs
  rw [sum_range_succ,hw0,one_mul] at hmain
  exact hmain.trans_lt (by rw [add_comm]; exact add_lt_add_left hout _)
