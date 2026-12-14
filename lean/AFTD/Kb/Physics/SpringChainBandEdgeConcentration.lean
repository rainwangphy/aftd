import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound

/-!
# spring_chain_band_edge_concentration

Topic: classical_mechanics   Node: 9b5952745807

Provenance: helper lemma. AFTD helper for the long-chain obstruction in OP-3551 on arXiv:2008.01685, Sections III–V.

For a symmetric free chain with n springs and spectral data V let H ≥ 1 be an integer with 100H ≤ n. The mass and compliance square-root deviations from one, squared and summed over all components, multiplied by 12H⁴, plus twice H times the number of squared frequencies within 1000/H² of 4, is at least (n+1)/12.
-/

namespace CradleBand
open Finset
open CradleCuts hiding P
noncomputable section
variable {n H a : ℕ} {x m : Vec n} {k : Fin n → ℝ}

def shape (h z : ℝ) := (max 0 (4*h^2 - z^2)/(4*h^2))^2

theorem shape_unit {h : ℝ} (hp : 0 < h) (z : ℝ) :
    0 ≤ shape h z ∧ shape h z ≤ 1 := by
  refine ⟨sq_nonneg _,pow_le_one₀ (by positivity) ?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact max_le (by positivity) (by linarith [sq_nonneg z])

theorem out {h z : ℝ} (hp : 0 < h) (q : 2*h ≤ z ∨ z ≤ -(2*h)) :
    shape h z = 0 := by
  have t : 4*h^2 - z^2 ≤ 0 := by rcases q with q|q <;> nlinarith
  simp [shape,max_eq_left t]

theorem interior {h z : ℝ} (p : -(2*h) ≤ z) (q : z ≤ 2*h) :
    shape h z = ((4*h^2-z^2)/(4*h^2))^2 := by
  have v : 0 ≤ 4*h^2 - z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr p)]
  rw [shape,max_eq_right v]

theorem middle {h z : ℝ} (hp : 0 < h) (p : 0 ≤ z) (q : z ≤ h) :
    1/2 ≤ shape h z := by
  rw [interior (by linarith) (by linarith)]
  have e : 3/4 ≤ (4*h^2-z^2)/(4*h^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem edge {h : ℝ} (hp : 1 ≤ h) :
    shape h (2*h-1) ≤ 1/h^2 := by
  rw [interior (by linarith) (by linarith)]
  have p : 0 < h := by linarith
  field_simp
  nlinarith

theorem smooth (H : ℕ) (ph : 1 ≤ H) (t : ℤ) :
    |shape H (t-1) + shape H (t+1) - 2*shape H t| ≤ 4/(H:ℝ)^2 := by
  let h := (H:ℝ)
  have o : 1 ≤ h := by unfold h;exact_mod_cast ph
  have p : 0 < (H:ℝ) := by exact_mod_cast ph
  by_cases high : 2*(H:ℤ) < t
  · have q : 2*(H:ℝ)+1 ≤ t := by exact_mod_cast high
    rw [out p (Or.inl (by linarith)),out p (Or.inl (by linarith)),
       out p (Or.inl (by linarith))]
    simp; positivity
  by_cases low : t < -(2*(H:ℤ))
  · have q : (t:ℝ)+1 ≤ -(2*(H:ℝ)) := by exact_mod_cast low
    rw [out p (Or.inr (by linarith)),out p (Or.inr (by linarith)),
       out p (Or.inr (by linarith))]
    simp; positivity
  by_cases up : t = 2*(H:ℤ)
  · have eq : (t:ℝ) = 2*(H:ℝ) := by exact_mod_cast up
    rw [eq,out (z:=2*(H:ℝ)+1) p (Or.inl (by linarith)),out (z:=2*(H:ℝ)) p (Or.inl le_rfl),
       mul_zero,sub_zero,add_zero,abs_of_nonneg (shape_unit p _).1]
    exact (edge o).trans (by gcongr;norm_num)
  by_cases dn : t = -(2*(H:ℤ))
  · have eq : (t:ℝ) = -(2*(H:ℝ)) := by exact_mod_cast dn
    rw [eq,out (z:=-(2*(H:ℝ))-1) p (Or.inr (by linarith)),out (z:=-(2*(H:ℝ))) p (Or.inr le_rfl),
       mul_zero,sub_zero,zero_add,abs_of_nonneg (shape_unit p _).1]
    rw [show -(2*(H:ℝ))+1 = -(2*(H:ℝ)-1) by ring,
      show shape H (-(2*(H:ℝ)-1)) = shape H (2*(H:ℝ)-1) by simp only [shape,neg_sq]]
    exact (edge o).trans (by gcongr;norm_num)
  have l : -(2*(H:ℝ))+1 ≤ t := by exact_mod_cast (show -(2*(H:ℤ))+1 ≤ t by omega)
  have u : (t:ℝ)+1 ≤ 2*(H:ℝ) := by exact_mod_cast (show t+1 ≤ 2*(H:ℤ) by omega)
  have v : (t:ℝ)^2 ≤ 4*(H:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  rw [interior (by linarith) (by linarith),interior (by linarith) (by linarith),
    interior (by linarith) (by linarith),abs_le]
  change (1:ℝ) ≤ H at o
  constructor <;> field_simp <;> nlinarith [sq_nonneg (t:ℝ)]

def wave (H a i : ℕ) := (-1:ℝ)^i * shape H ((i:ℝ)-a-3*H)
theorem small (ph : 1 ≤ H) (a i) : |wave H a i| ≤ 1 := by
  have p : 0 < (H:ℝ) := by exact_mod_cast ph
  simp only [wave,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (shape_unit p _).1]
  exact (shape_unit p _).2

theorem vanish (ph : 1 ≤ H) {i : ℕ} (h : i ≤ a+H ∨ a+5*H ≤ i) :
    wave H a i = 0 := by
  unfold wave
  have p : 0 < (H:ℝ) := by exact_mod_cast ph
  rw [out p,mul_zero]
  rcases h with h|h
  · right; have b : (i:ℝ) ≤ a+H := by exact_mod_cast h
    linarith
  · left;have b : (a:ℝ)+5*H ≤ i := by exact_mod_cast h
    linarith

theorem lap (ph : 1 ≤ H) (a i : ℕ) :
    |wave H a i + 2*wave H a (i+1) + wave H a (i+2)| ≤ 4/(H:ℝ)^2 := by
  have e := smooth H ph ((i:ℤ)+1-a-3*H)
  push_cast at e
  rw [show (i:ℝ)+1-a-3*H-1 = i-a-3*H by ring,
    show (i:ℝ)+1-a-3*H+1 = i+2-a-3*H by ring] at e
  unfold wave
  push_cast
  rw [pow_succ,pow_add,show (-1:ℝ)^2=1 by norm_num]
  convert e using 1
  have q : |(-1:ℝ)^i| = 1 := by simp
  conv_rhs => rw [←one_mul |shape _ _ + shape _ _ - _|,←q,←abs_mul]
  rw [q]
  congr 1
  ring

end
end CradleBand


namespace CradleBand
open Finset
open CradleCuts hiding P
open CradleModes
noncomputable section
variable {n H a : ℕ} {x m : Vec n} {k : Fin n → ℝ}

def dev (t : ℝ) := (Real.sqrt t - 1)^2
def ext (k : Fin n → ℝ) (d : ℕ) := if h : d < n then k ⟨d,h⟩ else 1
theorem ep (hk : ∀ i, 0 < k i) (d) : 0 < ext k d := by
  unfold ext; split; exact hk _; norm_num

def cost (m : Vec n) (k : Fin n → ℝ) (i : Fin (n+1)) :=
  dev (m i) + dev ((ext k (i.val-1))⁻¹) + dev ((ext k i.val)⁻¹)

theorem cp (m : Vec n) (k : Fin n → ℝ) (i) : 0 ≤ cost m k i := by
  unfold cost dev; positivity

theorem cost_sum (m : Vec n) (k : Fin n → ℝ) :
    ∑ i, cost m k i ≤ 3*((∑ i, dev (m i)) + ∑ i, dev ((k i)⁻¹)) := by
  let U := ∑ i, dev ((k i)⁻¹)
  have a : (∑ i : Fin (n+1), dev ((ext k i.val)⁻¹)) = U := by
    rw [Fin.sum_univ_castSucc]
    have b (i : Fin n) : ext k i.castSucc.val = k i := by simp [ext]
    simp [b,ext,dev,U]
  have d : dev ((ext k 0)⁻¹) ≤ U := by
    unfold ext
    split
    · next h =>
      exact single_le_sum (f := fun j => dev ((k j)⁻¹))
        (fun _ _ => sq_nonneg _) (mem_univ (⟨0,h⟩ : Fin n))
    · simp only [dev,inv_one,Real.sqrt_one,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
  have e : (∑ i : Fin (n+1), dev ((ext k (i.val-1))⁻¹)) ≤ 2*U := by
    rw [Fin.sum_univ_succ]
    have b (i : Fin n) : ext k (i.succ.val-1) = k i := by simp [ext]
    simp only [b,Fin.val_zero,Nat.zero_sub]
    change dev ((ext k 0)⁻¹) + U ≤ _
    linarith
  unfold cost
  rw [sum_add_distrib,sum_add_distrib,a]
  have t : 0 ≤ ∑ i, dev (m i) := sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ 3*((∑ i, dev (m i))+U)
  linarith

def res (m : Vec n) (k : Fin n → ℝ) (u : ℕ → ℝ) (i : Fin (n+1)) :=
  ext k (i.val-1)*(u i.val-u (i.val-1)) - ext k i.val*(u (i.val+1)-u i.val) - 4*m i*u i.val
def proj (V : Spectral x m k) (u : ℕ → ℝ) (j : Fin (n+1)) :=
  ∑ i, m i * u i.val * V.v i j

theorem mode (V : Spectral x m k) (u : ℕ → ℝ) (b : u (n+1)=u n) (j) :
    (x j - 4)*proj V u j = ∑ i, res m k u i * V.v i j := by
  have h : x j * proj V u j =
      E k (fun i => V.v i j) (fun i => u i.val) := by
    rw [CradleMean.energy,dotProduct,proj,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = u i.val*(∑ l, spring_chain_stiffness k i l * V.v l j)
    rw [V.col j i]
    ring
  rw [sub_mul,h]
  unfold res
  simp only [sub_mul,sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i : Fin (n+1) => ext k (i.val-1)*
      (u i.val-u (i.val-1))*V.v i j),
    Fin.sum_univ_castSucc (fun i : Fin (n+1) => ext k i.val*(u (i.val+1)-u i.val)*V.v i j)]
  have z (i : Fin n) : ext k i.val = k i := by simp [ext]
  simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,Nat.zero_sub,
    Nat.add_sub_cancel,z,b,sub_self,mul_zero,zero_mul,zero_add,add_zero]
  unfold E proj
  rw [mul_sum,←sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by simp only [Fin.val_succ,Fin.val_castSucc]; ring
  · exact sum_congr rfl fun i _ => by ring

theorem parseval (V : Spectral x m k) (f : Vec n) :
    ∑ j, V.p j * (∑ i, f i * V.v i j)^2 = ∑ i, f i ^ 2 / m i := by
  calc
    _ = ∑ i, ∑ l, f i * f l * (∑ j, V.p j * V.v i j * V.v l j) := by
      simp only [sq,sum_mul_sum,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [V.orth]
      simp [mul_ite,div_eq_mul_inv,sq]

theorem norm (V : Spectral x m k) (u : ℕ → ℝ) :
    ∑ j, V.p j * (proj V u j)^2 = ∑ i, m i*(u i.val)^2 := by
  unfold proj
  rw [parseval V (fun i => m i*u i.val)]
  exact sum_congr rfl fun i _ => by field_simp [(V.hm i).ne']

theorem error (V : Spectral x m k) (u : ℕ → ℝ) (b : u (n+1)=u n) :
    ∑ j, V.p j * ((x j-4)*proj V u j)^2 = ∑ i, res m k u i ^2 / m i := by
  simp_rw [mode V u b]
  exact parseval V _

theorem controlled {m : ℝ} (p : 0 < m) (q : dev m ≤ 1/4) :
    1/4 ≤ m ∧ m ≤ 4 ∧ (m-1)^2 ≤ 9*dev m := by
  have k := Real.sq_sqrt p.le
  have h : Real.sqrt m ≤ 3/2 := by unfold dev at q; nlinarith
  have g : 1/2 ≤ Real.sqrt m := by unfold dev at q; nlinarith
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [show m-1 = (Real.sqrt m-1)*(Real.sqrt m+1) by nlinarith,mul_pow]
  exact (mul_le_mul_of_nonneg_left (show (Real.sqrt m+1)^2 ≤ 9 by nlinarith)
    (sq_nonneg (Real.sqrt m-1))).trans_eq (by unfold dev;ring)

theorem spring {k : ℝ} (p : 0 < k) (q : dev (k⁻¹) ≤ 1/4) :
    (k-1)^2 ≤ 144*dev (k⁻¹) := by
  obtain ⟨l,_,v⟩ := controlled (inv_pos.mpr p) q
  have b : k ≤ 4 := by rw [le_inv_comm₀ (by norm_num) p] at l; norm_num at l; exact l
  calc
    _ = k^2 * (k⁻¹-1)^2 := by field_simp;ring
    _ ≤ 16 * (9*dev (k⁻¹)) := mul_le_mul (by nlinarith) v (sq_nonneg _) (by norm_num)
    _ = _ := by ring

end
end CradleBand


namespace CradleBand
open Finset
open CradleCuts hiding P
noncomputable section
variable {n H a : ℕ} {x m : Vec n} {k : Fin n → ℝ}

def block (n H a : ℕ) := univ.filter (fun i : Fin (n+1) => a ≤ i.val ∧ i.val < a+6*H)
theorem mem (i : Fin (n+1)) : i ∈ block n H a ↔ a ≤ i.val ∧ i.val < a+6*H := by simp [block]

theorem size (n H a) : (block n H a).card ≤ 6*H := by
  have q : (block n H a).image (fun i => i.val) ⊆ Ico a (a+6*H) := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ((mem i).mp h)
  simpa [card_image_of_injective _ Fin.val_injective] using card_le_card q

theorem fourth {a b c d : ℝ} :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-(c+d))]

theorem one_site {h m l r u v w : ℝ} (ph : 0 < h)
    (pm : 0 < m) (pl : 0 < l) (pr : 0 < r)
    (d : dev m + dev (l⁻¹) + dev (r⁻¹) ≤ 1/4)
    (bu : |u| ≤ 1) (bv : |v| ≤ 1) (bw : |w| ≤ 1) (e : |u+2*v+w| ≤ 4/h^2) :
    (l*(v-u) - r*(w-v) - 4*m*v)^2/m ≤
      256/h^4 + 9216*(dev m + dev (l⁻¹) + dev (r⁻¹)) := by
  have a : 0 ≤ dev m := sq_nonneg _
  have b : 0 ≤ dev (l⁻¹) := sq_nonneg _
  have c : 0 ≤ dev (r⁻¹) := sq_nonneg _
  obtain ⟨low,_,q⟩ := controlled pm (by linarith)
  have sr := spring pr (by linarith)
  have sl := spring pl (by linarith)
  have uv : (v-u)^2 ≤ 4 := by
    have b : |v-u| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith [sq_abs (v-u),abs_nonneg (v-u)]
  have vw : (v-w)^2 ≤ 4 := by
    have b : |v-w| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith [sq_abs (v-w),abs_nonneg (v-w)]
  have b2 : v^2 ≤ 1 := by nlinarith [sq_abs v,abs_nonneg v]
  have t : (-(u+2*v+w))^2 ≤ 16/h^4 := by
    have g := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs,div_pow,←pow_mul] at g
    norm_num at g
    rwa [neg_sq]
  have la : ((l-1)*(v-u))^2 ≤ 576*dev (l⁻¹) := by
    rw [mul_pow]
    linarith only [mul_le_mul sl uv (sq_nonneg _) (by positivity)]
  have ra : ((r-1)*(v-w))^2 ≤ 576*dev (r⁻¹) := by
    rw [mul_pow]
    linarith only [mul_le_mul sr vw (sq_nonneg _) (by positivity)]
  have ma : (-4*(m-1)*v)^2 ≤ 144*dev m := by
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul q b2 (sq_nonneg _) (by positivity)]
  rw [div_le_iff₀ pm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  rw [show l*(v-u)-r*(w-v)-4*m*v =
      -(u+2*v+w) + (l-1)*(v-u) + (r-1)*(v-w) + (-4*(m-1)*v) by ring]
  refine le_trans fourth ?_
  rw [show (256:ℝ)/h^4 = 16*(16/h^4) by ring]
  linarith only [la,ra,ma,a,t]

theorem away (ph : 1 ≤ H) (i : Fin (n+1)) (hi : i ∉ block n H a) :
    wave H a (i.val-1) = 0 ∧ wave H a i.val = 0 ∧ wave H a (i.val+1) = 0 := by
  rw [mem] at hi
  exact ⟨vanish ph (by omega),vanish ph (by omega),vanish ph (by omega)⟩

theorem block_error (V : Spectral x m k) (ph : 1 ≤ H)
    (good : ∀ i ∈ block n H a, cost m k i ≤ 1/4) :
    (∑ i, (res m k (wave H a) i)^2 / m i) ≤
      6*H*(256/(H:ℝ)^4) + 9216*(∑ i ∈ block n H a, cost m k i) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast ph
  rw [←sum_subset (subset_univ (block n H a)) (by
    intro i _ hi
    obtain ⟨l,v,r⟩ := away ph i hi
    simp [res,l,v,r])]
  calc
    _ ≤ ∑ i ∈ block n H a, (256/(H:ℝ)^4 + 9216*cost m k i) := by
      refine sum_le_sum fun i hi => ?_
      by_cases b : i.val=0
      · have d := vanish (a:=a) (i:=0) ph (Or.inl (by omega))
        have e := vanish (a:=a) (i:=1) ph (Or.inl (by omega))
        simp only [res,b,Nat.zero_sub,zero_add,d,e,sub_self,mul_zero,zero_pow
          (by decide : 2 ≠ 0),zero_div]
        have pc := cp m k i; positivity
      apply one_site hp (V.hm _) (ep V.hk _) (ep V.hk _) (good i hi)
        (small ph _ _) (small ph _ _) (small ph _ _)
      have g := lap ph a (i.val-1)
      rwa [show i.val-1+1=i.val by omega,show i.val-1+2=i.val+1 by omega] at g
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      have t : ((block n H a).card:ℝ) ≤ 6*H := by exact_mod_cast size n H a
      exact add_le_add (mul_le_mul_of_nonneg_right t (by positivity)) le_rfl

theorem block_norm (V : Spectral x m k) (ph : 1 ≤ H) (bound : a+6*H ≤ n)
    (good : ∀ i ∈ block n H a, cost m k i ≤ 1/4) :
    (H:ℝ)/16 ≤ ∑ i, m i*(wave H a i.val)^2 := by
  let f : Fin H → Fin (n+1) := fun i => ⟨a+3*H+i.val,by omega⟩
  have hp : 0 < (H:ℝ) := by exact_mod_cast ph
  have l (i : Fin H) : 1/16 ≤ m (f i)*(wave H a (f i).val)^2 := by
    have h : f i ∈ block n H a := (mem _).mpr (by simp [f];omega)
    have d : dev (m (f i)) ≤ 1/4 := by
      have r := good (f i) h
      unfold cost at r
      exact le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (sq_nonneg _))) r
    have q := (controlled (V.hm _) d).1
    have w : 1/2 ≤ |wave H a (f i).val| := by
      rw [wave,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply le_trans _ (le_abs_self _)
      have t : (i.val:ℝ) < H := by exact_mod_cast i.isLt
      simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      exact middle hp (by linarith) (by linarith)
    have v := pow_le_pow_left₀ (by norm_num) w 2
    rw [sq_abs] at v
    exact le_trans (by norm_num) (mul_le_mul q v (by positivity) (V.hm _).le)
  have inj : Function.Injective f := by
    intro i j e
    simp [f] at e
    exact Fin.ext e
  calc
    _ = ∑ _i : Fin H, (1:ℝ)/16 := by simp;ring
    _ ≤ ∑ i : Fin H, m (f i)*(wave H a (f i).val)^2 := sum_le_sum fun i _ => l i
    _ = ∑ i ∈ univ.image f, m i*(wave H a i.val)^2 :=
      (sum_image (f := fun i => m i*(wave H a i.val)^2) inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (V.hm _).le (sq_nonneg _)

end
end CradleBand


namespace CradleBand
open Finset
open CradleCuts hiding P
noncomputable section
variable {n H a : ℕ} {x m : Vec n} {k : Fin n → ℝ}

def band (x : Vec n) (H : ℕ) := univ.filter fun j => |x j-4| * (H:ℝ)^2 ≤ 1000
def piece (V : Spectral x m k) (H a : ℕ) (j : Fin (n+1)) :=
  ∑ i ∈ block n H a, V.p j*m i*(V.v i j)^2
theorem pp (V : Spectral x m k) (H a j) : 0 ≤ piece V H a j :=
  sum_nonneg fun i _ => mul_nonneg (mul_pos (V.pp _) (V.hm _)).le (sq_nonneg _)

theorem bessel (V : Spectral x m k) (ph : 1 ≤ H) (a : ℕ) (j : Fin (n+1)) :
    V.p j*(proj V (wave H a) j)^2 ≤
    (∑ i, m i*(wave H a i.val)^2)*piece V H a j := by
  have z : proj V (wave H a) j =
      ∑ i ∈ block n H a, m i * wave H a i.val * V.v i j := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi; rw [(away ph i hi).2.1,mul_zero,zero_mul]
  rw [z]
  let F := fun i => m i*(wave H a i.val)^2
  let G := fun i => m i*(V.v i j)^2
  have p (i) : 0 ≤ F i := mul_nonneg (V.hm _).le (sq_nonneg _)
  have q (i) : 0 ≤ G i := mul_nonneg (V.hm _).le (sq_nonneg _)
  have l := sum_sq_le_sum_mul_sum_of_sq_le_mul (block n H a)
    (r:=fun i => m i * wave H a i.val * V.v i j)
    (fun i _ => p i) (fun i _ => q i) (fun i _ => le_of_eq (by unfold F G;ring))
  have e : piece V H a j = V.p j * ∑ i ∈ block n H a, G i := by
    unfold piece G
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,←mul_left_comm (V.p j)]
  exact mul_le_mul_of_nonneg_left
    (l.trans (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun i _ _ => p i) (sum_nonneg fun i _ => q i))) (V.pp _).le

theorem leakage (V : Spectral x m k) (ph : 1 ≤ H) (bound : a+6*H ≤ n) :
    let u := wave H a
    let S := ∑ i, m i*(u i.val)^2
    10^6*S ≤ (H:ℝ)^4*(∑ i, (res m k u i)^2 / m i) +
      10^6*S*(∑ j ∈ band x H, piece V H a j) := by
  intro u S
  have b : u (n+1) = u n := (vanish ph (Or.inr (by omega))).trans
    (vanish ph (Or.inr (by omega))).symm
  have t (j) : 10^6*(V.p j * (proj V u j)^2) ≤
      (H:ℝ)^4*(V.p j*((x j-4)*proj V u j)^2) +
      (if j ∈ band x H then 10^6*S*piece V H a j else 0) := by
    have pj := V.pp j
    split
    · exact (mul_le_mul_of_nonneg_left (bessel V ph a j) (by norm_num : (0:ℝ) ≤ 10^6)).trans
        (by rw [←mul_assoc];exact le_add_of_nonneg_left (by positivity))
    · next h =>
      have l : (1000:ℝ) < |x j-4| * H^2 := by simpa [band] using h
      have q := pow_le_pow_left₀ (by norm_num) l.le 2
      rw [mul_pow,sq_abs,←pow_mul] at q
      norm_num at q
      linarith only [mul_le_mul_of_nonneg_right q (mul_nonneg pj.le (sq_nonneg (proj V u j)))]
  have g := sum_le_sum (s:=univ) fun j _ => t j
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,←mul_sum,filter_mem_eq_inter,
    univ_inter,norm,error V u b] at g
  exact g

theorem block_estimate (V : Spectral x m k) (ph : 1 ≤ H) (bound : a+6*H ≤ n) :
    (H:ℝ) ≤ 4*(H:ℝ)^4*(∑ i ∈ block n H a, cost m k i) +
      2*H*(∑ j ∈ band x H, piece V H a j) := by
  let U := ∑ i ∈ block n H a, cost m k i
  let W := ∑ j ∈ band x H, piece V H a j
  have p : (1:ℝ) ≤ H := by exact_mod_cast ph
  have h : 0 < (H:ℝ) := by linarith
  have r : 0 ≤ U := sum_nonneg fun i _ => cp _ _ _
  have q : 0 ≤ W := sum_nonneg fun j _ => pp _ _ _ _
  change (H:ℝ) ≤ 4*(H:ℝ)^4*U + 2*H*W
  by_cases b : 1/2 ≤ W
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    nlinarith
  by_cases c : 1/4 ≤ U
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have v : (H:ℝ) ≤ (H:ℝ)^4 := by simpa using pow_le_pow_right₀ p (by decide : 1 ≤ 4)
    linarith only [v,mul_le_mul_of_nonneg_left c (show 0 ≤ (H:ℝ)^4 by positivity)]
  have good (i) (hi : i ∈ block n H a) : cost m k i ≤ 1/4 :=
    (single_le_sum (f := cost m k) (fun j _ => cp _ _ _) hi).trans (le_of_not_ge c)
  have z := leakage V ph bound
  have e := block_error V ph good
  let S := ∑ i, m i * (wave H a i.val)^2
  let E := ∑ i, (res m k (wave H a) i)^2 / m i
  change 10^6*S ≤ (H:ℝ)^4*E + 10^6*S*W at z
  change E ≤ 6*H*(256/(H:ℝ)^4) + 9216*U at e
  have g : (H:ℝ)/16 ≤ S := block_norm V ph bound good
  have t : (H:ℝ)^4*E ≤ 1536*H + 9216*(H:ℝ)^4*U := by
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (H:ℝ)^4)).trans_eq ?_
    field_simp; ring
  have y := mul_le_mul_of_nonneg_left (le_of_not_ge b) (show 0 ≤ S by linarith)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  linarith
end
end CradleBand


namespace CradleBand
open Finset
open CradleCuts hiding P
noncomputable section
variable {n H D : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem blocks (n H M : ℕ) (f : Fin (n+1) → ℝ) (p : ∀ i, 0 ≤ f i) :
    ∑ d ∈ range M, ∑ i ∈ block n H (d*(6*H)), f i ≤ ∑ i, f i := by
  have h : (↑(range M) : Set ℕ).PairwiseDisjoint (fun d => block n H (d*(6*H))) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ai aj
    rw [mem] at ai aj
    rcases lt_or_gt_of_ne ne with l|l
    · have t := Nat.mul_le_mul_right (6*H) (show i+1 ≤ j from l)
      rw [Nat.add_mul,one_mul] at t; omega
    · have t := Nat.mul_le_mul_right (6*H) (show j+1 ≤ i from l)
      rw [Nat.add_mul,one_mul] at t; omega
  rw [←sum_biUnion h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => p i

theorem cover (V : Spectral x m k) (ph : 1 ≤ H) (big : 100*H ≤ n) :
    ((n:ℝ)+1)/12 ≤ 4*(H:ℝ)^4*(∑ i, cost m k i) + 2*H*(band x H).card := by
  let M := n/(6*H)
  have h (d) (hd : d ∈ range M) : d*(6*H) + 6*H ≤ n := by
    have v : d+1 ≤ M := mem_range.mp hd
    have t := (Nat.mul_le_mul_right (6*H) v).trans (Nat.div_mul_le_self n _)
    rw [Nat.add_mul,one_mul] at t
    exact t
  have low : n+1 ≤ 12*H*M := by
    have v : n < (6*H)*(M+1) := Nat.lt_mul_div_succ n (by omega)
    rw [Nat.mul_add,mul_one] at v
    rw [show 12*H*M = 6*H*M+6*H*M by ring]
    omega
  have t : ((n:ℝ)+1)/12 ≤ M*(H:ℝ) := by
    have b : (n:ℝ)+1 ≤ 12*H*M := by exact_mod_cast low
    linarith
  have z := sum_le_sum (s:=range M) fun d hd => block_estimate V ph (h d hd)
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum] at z
  refine t.trans (z.trans (add_le_add
    (mul_le_mul_of_nonneg_left (blocks n H M (cost m k) (cp m k)) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ band x H, (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      unfold piece
      refine (blocks n H M _ (fun i => mul_nonneg (mul_pos (V.pp j) (V.hm i)).le (sq_nonneg _))).trans_eq ?_
      have e := V.complete j j
      rw [if_pos rfl,sum_mul] at e
      rw [←e]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by simp

end
end CradleBand

theorem spring_chain_band_edge_concentration{n H : ℕ} {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (ph : 1 ≤ H) (big : 100*H ≤ n) :
    ((n:ℝ)+1)/12 ≤ 12*(H:ℝ)^4*
      ((∑ i, (Real.sqrt (m i)-1)^2) + ∑ i, (Real.sqrt ((k i)⁻¹)-1)^2) +
      2*H*(Finset.univ.filter (fun j => |x j-4| * (H:ℝ)^2 ≤ 1000)).card := by
  refine (CradleBand.cover V ph big).trans (add_le_add ?_ le_rfl)
  have q := mul_le_mul_of_nonneg_left (CradleBand.cost_sum m k)
    (show 0 ≤ (H:ℝ)^4 by positivity)
  unfold CradleBand.dev at q
  linarith only [q]
