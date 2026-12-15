import AFTD.Prelude
import AFTD.Kb.Physics.CradlePathPointEstimate
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison

/-!
# spring_chain_local_weight_bound

Topic: classical_mechanics   Node: d080807055db

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For spectral data of a positive spring chain with mass ratio at most two and kᵢ≤(1+64/B²)(nsB)²mⱼ, take B≥16, 3200≤s≤gⱼ≤2^L and 4(nsB)²−xⱼ≤256n²gⱼ². Weight errors at most 32/gⱼ times the endpoint weight have relative size at most 512/(sB) below (nsB)², size at most one half above, and at every site their absolute sum against the squared high modes is at most 8192(L+1)/(sB) divided by that mass.
-/

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem rev_cols (V : Spectral x m k) (j l : Fin (n+1)) :
    (∑ i, m i*V.v i j*(V.v i l*V.p l)) = if j=l then 1 else 0 := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => V.v i j*V.p j
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun j i => m i*V.v i j
  have h : A*B=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    calc
      _ = m j*(∑ l, V.p l*V.v i l*V.v j l) := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by simp [A,B]; ring
      _ = _ := by
        rw [V.orth]
        by_cases e : i=j
        · subst i;simp [(V.hm j).ne']
        simp [e]
  have e := congrArg (fun C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => C j l)
    (mul_eq_one_comm.mp h)
  simpa only [Matrix.mul_apply,A,B,Matrix.of_apply,Matrix.one_apply] using e

def slice (V : Spectral x m k) (i : Fin (n+1)) (S : Finset (Fin (n+1))) :=
  fun l => ∑ j ∈ S, V.v i j*(V.v l j*V.p j)

theorem coeff_slice (V : Spectral x m k) (i : Fin (n+1)) (S : Finset (Fin (n+1)))
    (j) (hj : j∈S) : ∑ l, m l*V.v l j*slice V i S l = V.v i j := by
  unfold slice
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ S, V.v i a*(∑ l, m l*V.v l j*(V.v l a*V.p a)) := by
      exact sum_congr rfl fun a _ => by rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [rev_cols V,hj]

theorem slice_norm (V : Spectral x m k) (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
    ∑ l, m l*(slice V i S l)^2 = slice V i S i := by
  let f := slice V i S
  calc
    _ = ∑ l, ∑ j ∈ S, V.v i j*(m l*V.v l j*f l*V.p j) := by
      apply sum_congr rfl
      intro l _
      rw [sq,show slice V i S l * slice V i S l = (∑ j ∈ S, V.v i j*(V.v l j*V.p j))*f l from rfl,
        sum_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j hj => by rw [←mul_sum,←sum_mul,coeff_slice V i S j hj]

theorem slice_energy (V : Spectral x m k) (i : Fin (n+1)) (S : Finset (Fin (n+1)))
    {r : ℝ} (hS : ∀ j ∈ S, r ≤ x j) :
    r * slice V i S i ≤ ∑ a : Fin n, k a*(slice V i S a.succ - slice V i S a.castSucc)^2 := by
  let f := slice V i S
  have hp (l) : ∑ b, spring_chain_stiffness k l b*f b =
      ∑ j ∈ S, V.v i j*(x j*(m l*V.v l j)*V.p j) := by
    unfold f slice
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [←V.col j l,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h : CradleModes.E k f f = ∑ j ∈ S, x j*V.v i j*V.v i j*V.p j := by
    rw [CradleMean.energy,dotProduct]
    simp only [Matrix.mulVec,dotProduct,hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    calc
      _ = x j*V.v i j*(∑ l, m l*V.v l j*f l)*V.p j := by
        rw [mul_sum,sum_mul];exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [coeff_slice V i S j hj]
  simp only [CradleModes.E,←mul_assoc] at h
  simp only [sq,←mul_assoc]
  rw [←show (∑ a : Fin n, k a*(f a.succ-f a.castSucc)*(f a.succ-f a.castSucc)) =
    ∑ a : Fin n, k a*(slice V i S a.succ-slice V i S a.castSucc)*
      (slice V i S a.succ-slice V i S a.castSucc) from rfl,h]
  rw [slice,mul_sum]
  refine sum_le_sum fun j hj => ?_
  linarith only [mul_le_mul_of_nonneg_right (hS j hj)
    (mul_nonneg (sq_nonneg (V.v i j)) (V.pp j).le)]

theorem sum_path (v : Fin (n+1) → ℝ) :
    v 0^2 + (∑ j : Fin n, (v j.castSucc + v j.succ)^2) +
      (∑ j : Fin n, (v j.succ-v j.castSucc)^2) ≤ 4*∑ i, (v i)^2 := by
  have e : (∑ j : Fin n, (v j.castSucc + v j.succ)^2) +
      (∑ j : Fin n, (v j.succ-v j.castSucc)^2) =
      2*(∑ j : Fin n, (v j.succ)^2) + 2*(∑ j : Fin n, (v j.castSucc)^2) := by
    rw [←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have a := Fin.sum_univ_succ (fun i => (v i)^2)
  have b := Fin.sum_univ_castSucc (fun i => (v i)^2)
  linarith only [e,a,b,sq_nonneg (v 0),sq_nonneg (v (Fin.last n))]

end
end CradleEdge

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem slice_bound {A r d β : ℝ}
    (V : Spectral x m k) (S : Finset (Fin (n+1))) (i : Fin (n+1))
    (pA : 0 < A) (pT : 0 < T) (pβ : 0 ≤ β) (pr : 0 ≤ r)
    (h : ∀ j, A ≤ m j ∧ m j ≤ 2*A) (s : ∀ j, k j ≤ (1+β)*T*A)
    (w : ∀ j ∈ S, 4*T-d*T ≤ x j) (b : 4*β+d ≤ r^2) :
    (∑ j ∈ S, V.p j*(V.v i j)^2) ≤ 4*r/m i := by
  let f := slice V i S
  let L := f 0^2 + ∑ j : Fin n, (f j.castSucc + f j.succ)^2
  let R := ∑ j : Fin n, (f j.succ - f j.castSucc)^2
  let H := ∑ j, f j^2
  have pl : 0 ≤ L := add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : A*H ≤ f i := by
    calc
      _ ≤ ∑ j, m j*(f j)^2 := by
        unfold H;rw [mul_sum];exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).1 (sq_nonneg _)
      _ = _ := slice_norm V i S
  have hp : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
  have pf := (mul_nonneg pA.le hp).trans h1
  have h2 : (4*T-d*T)*f i ≤ (1+β)*T*A*R := by
    refine (slice_energy V i S w).trans ?_
    unfold R;rw [mul_sum];exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (s j) (sq_nonneg _)
  have h3 : L+R ≤ 4*H := sum_path f
  have h4 : A*L ≤ r^2*f i := by
    apply le_of_mul_le_mul_left _ pT
    linarith only [h2,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1+β)*T*A by positivity),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1+β)*T by positivity),
      mul_le_mul_of_nonneg_right b (mul_nonneg pT.le pf),
      mul_nonneg (show 0 ≤ β*T*A by positivity) pl]
  have h5 : (A*f i)^2 ≤ (2*r)^2 := by
    rcases pf.eq_or_lt with z|z
    · rw [←z,mul_zero,zero_pow (by decide : 2 ≠ 0)];exact sq_nonneg _
    have p : f i^4 ≤ 4*H*L := cradle_path_point_estimate f i
    have q := mul_le_mul h1 h4 (mul_nonneg pA.le pl) pf
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos z)
    linarith only [q,mul_le_mul_of_nonneg_left p (sq_nonneg A)]
  have h6 : A*f i ≤ 2*r := le_of_sq_le_sq h5 (by positivity)
  have h7 : (∑ j ∈ S, V.p j*(V.v i j)^2) = f i :=
    sum_congr rfl fun _ _ => by ring
  rw [h7,le_div_iff₀ (V.hm i)]
  linarith only [h6,mul_le_mul_of_nonneg_left (h i).2 pf]
end
end CradleEdge

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem dyad {g w h : Vec n} {s b a : ℝ}
    (ps : 1 ≤ s) (pb : 0 < b) (pa : 0 < a)
    (pw : ∀ i, 0 ≤ w i) (ph : ∀ i, h i ≤ 32/g i*w i)
    (hg : ∀ i, s ≤ g i) (bg : ∀ i, g i ≤ 2^L)
    (massBound : ∀ t, s ≤ t → ∑ i ∈ univ.filter (fun j => g j ≤ t), w i ≤ 128*t/(b*a)) :
    (∑ i, h i) ≤ 8192*((L:ℝ)+1)/b/a := by
  let S := fun t => univ.filter (fun i => g i ≤ t)
  have p : 0 < s := by linarith
  have aux (t : ℝ) (pt : s ≤ t) (U : Finset (Fin (n+1)))
      (it : ∀ i ∈ U, t ≤ g i ∧ g i ≤ 2*t) :
      ∑ i ∈ U, h i ≤ 8192/b/a := by
    have tp := p.trans_le pt
    calc
      _ ≤ ∑ i ∈ U, 32/t*w i := by
        refine sum_le_sum fun i hi => (ph i).trans ?_
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) tp (it _ hi).1) (pw _)
      _ ≤ 32/t*(128*(2*t)/(b*a)) := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (massBound (2*t) (by linarith))
        exact sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_filter.mpr ⟨mem_univ _,(it _ hi).2⟩) (fun i _ _ => pw i)
      _ = _ := by field_simp;ring
  have r (l : ℕ) : s ≤ s*2^l := le_mul_of_one_le_right p.le (one_le_pow₀ (by norm_num))
  have est (l : ℕ) : ∑ i ∈ S (s*2^l), h i ≤ 8192*((l:ℝ)+1)/b/a := by
    induction l with
    | zero =>
      simpa using aux s le_rfl (S s) (fun i hi => ⟨hg i,by
        linarith [(mem_filter.mp hi).2]⟩)
    | succ l ih =>
      have a1 : S (s*2^l) ⊆ S (s*2^(l+1)) := by
        intro i hi
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [pow_succ];linarith [(mem_filter.mp hi).2,r l]
      have t := aux (s*2^l) (r l) (S (s*2^(l+1)) \ S (s*2^l)) (by
        intro i hi
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        have he := (mem_filter.mp hi).2
        rw [pow_succ] at he
        have e : ¬ g i ≤ s*2^l := fun a => hn (mem_filter.mpr ⟨mem_univ _,a⟩)
        constructor <;> linarith)
      rw [←sum_sdiff a1]
      push_cast
      exact (add_le_add t ih).trans (le_of_eq (by ring))
  have u : S (s*2^L) = univ :=
    eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,
      (bg i).trans (le_mul_of_one_le_left (by positivity) ps)⟩
  simpa only [u] using est L

theorem local_mass {B s : ℝ} {g H : Vec n}
    (V : Spectral x m k) (hn : 0 < n) (ps : 3200 ≤ s) (pb : 16 ≤ B)
    (hg : ∀ i, s ≤ g i) (bg : ∀ i, g i ≤ 2^L)
    (geo : ∀ j, 4*((n:ℝ)*s*B)^2 - x j ≤ 256*(n:ℝ)^2*(g j)^2)
    (mass : ∀ i j, m i ≤ 2*m j)
    (cross : ∀ i j, k i ≤ (1+64/B^2)*((n:ℝ)*s*B)^2*m j)
    (b : ∀ i, H i ≤ (32/g i)*V.p i) (i) :
    E H (V.v i) ≤ 8192*((L:ℝ)+1)/(s*B)/m i := by
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  refine dyad (g:=g) (s:=s) (w:=fun j => V.p j*(V.v i j)^2) (by linarith)
    (by positivity) (V.hm i) (fun j => mul_nonneg (V.pp _).le (sq_nonneg _)) ?_ hg bg ?_
  · intro j
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (b j) (sq_nonneg _)
  intro t st
  have pt := sp.trans_le st
  obtain ⟨j,_,hj⟩ := exists_min_image univ m ⟨0,mem_univ _⟩
  let S := univ.filter (fun j => g j ≤ t)
  let T := ((n:ℝ)*s*B)^2
  have pT : 0 < T := by unfold T;positivity
  have h : (∑ j ∈ S, V.p j*(V.v i j)^2) ≤ 4*(32*t/(s*B))/m i := by
    refine slice_bound (d:=256*(t/(s*B))^2) (β:=64/B^2) V S i (V.hm j) pT
      (by positivity) (by positivity) (fun u => ⟨hj u (mem_univ _),mass u j⟩)
      (fun l => cross l j) ?_ ?_
    · intro u hu
      have a := pow_le_pow_left₀ (sp.le.trans (hg u)) (mem_filter.mp hu).2 2
      have h1 : 256*(t/(s*B))^2*T = 256*(n:ℝ)^2*t^2 := by
        unfold T;field_simp
      unfold T at *
      linarith only [h1,geo u,mul_le_mul_of_nonneg_left a (sq_nonneg (n:ℝ))]
    field_simp
    nlinarith [pow_le_pow_left₀ sp.le st 2]
  exact h.trans (le_of_eq (by ring))
end
end CradleEdge

open CradleScale

theorem spring_chain_local_weight_bound {n L : ℕ} {B s : ℝ}
    {x m g z : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (hn : 0 < n) (ps : 3200 ≤ s) (pb : 16 ≤ B)
    (hg : ∀ i, s ≤ g i) (bg : ∀ i, g i ≤ 2^L)
    (geo : ∀ j, 4*((n:ℝ)*s*B)^2 - x j ≤ 256*(n:ℝ)^2*(g j)^2)
    (mass : ∀ i j, m i ≤ 2*m j)
    (cross : ∀ i j, k i ≤ (1+64/B^2)*((n:ℝ)*s*B)^2*m j)
    (b : ∀ i, |V.p i-z i| ≤ (32/g i)*V.p i) :
    let T := ((n:ℝ)*s*B)^2
    (∀ j, x j < T → |V.p j-z j| ≤ 512/(s*B)*V.p j) ∧
    (∀ j, T ≤ x j → 2*|V.p j-z j| ≤ V.p j) ∧
    (∀ i, (∑ j, (if T ≤ x j then |V.p j-z j| else 0)*(V.v i j)^2) ≤
      8192*((L:ℝ)+1)/(s*B)/m i) := by
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have pg (j) := sp.trans_le (hg j)
  let T := ((n:ℝ)*s*B)^2
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have t : s*B ≤ 16*g j := by
      apply le_of_sq_le_sq _ (mul_pos (by norm_num) (pg j)).le
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show (0:ℝ)<n by exact_mod_cast hn))
      linarith only [geo j,hj,sq_nonneg ((n:ℝ)*s*B)]
    refine (b j).trans (mul_le_mul_of_nonneg_right ?_ (V.pp _).le)
    rw [div_le_div_iff₀ (pg j) (by positivity)]
    linarith
  · intro j _
    have h : 32/g j ≤ 1/2 := by rw [div_le_iff₀ (pg j)];linarith [hg j]
    linarith only [b j,mul_le_mul_of_nonneg_right h (V.pp j).le]
  intro i
  apply CradleEdge.local_mass (H:=fun j => if T ≤ x j then |V.p j-z j| else 0)
    V hn ps pb hg bg geo mass cross _ i
  intro j
  split_ifs
  · exact b j
  exact (abs_nonneg _).trans (b j)
