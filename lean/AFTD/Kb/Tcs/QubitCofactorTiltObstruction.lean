import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Deficit

/-!
# qubit_cofactor_tilt_obstruction

Topic: quantum   Node: 58e276cadf59

Provenance: helper lemma. Auxiliary obstruction for OP-4063, proposed here after arXiv:2612.14414. The rational data come from experiment 70278. This refutes the proposed implication from the cofactor test to a large coupling.

There exist real symmetric three by three matrices with rows (a,c,u), (c,b,v), (u,v,d), indexed by three outcomes, summing to the identity, with strictly positive leading principal minors a, h² and determinant for every outcome. The traceless leading blocks have independent coordinates ((a−b)/2,c) for the first two outcomes. The sum of the adjugates divided by the corresponding positive h has zero entries in positions (0,2) and (1,2), and its leading block has quadratic form strictly less than (sum h) times the squared norm on all nonzero real vectors. Yet a single two by two real matrix sending the traceless coordinates to (u,v) for each outcome sends every real unit vector to a vector of squared norm strictly below two.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
namespace CofactorTilt

lemma pd {a b c : ℝ} (ha : 0 < a) (hb : b^2 < a*c)
    (x y : ℝ) (h : 0 < x^2+y^2) : 0 < a*x^2+2*b*x*y+c*y^2 := by
  apply pos_of_mul_pos_right _ ha.le
  rw [show a*(a*x^2+2*b*x*y+c*y^2) = (a*x+b*y)^2+(a*c-b^2)*y^2 by ring]
  rcases eq_or_ne y 0 with rfl|hy
  · have hx : 0 < x^2 := by simpa using h
    simpa [mul_pow] using mul_pos (sq_pos_of_pos ha) hx
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hy))

lemma contraction (p q r s : ℝ) (a : 0 < 2-p^2-r^2)
    (b : (-(p*q+r*s))^2 < (2-p^2-r^2)*(2-q^2-s^2)) :
    ∀ x y : ℝ, x^2+y^2=1 → (p*x+q*y)^2+(r*x+s*y)^2 < 2 := by
  intro x y h
  have k := pd a b x y (by linarith)
  linarith

lemma deficit (a b c f x y : ℝ)
    (ha : 0 < f-a) (hb : (-b)^2 < (f-a)*(f-c)) (h : 0 < x^2+y^2) :
    a*x^2 + 2*b*x*y + c*y^2 < f*(x^2+y^2) := by
  linarith only [pd ha hb x y h]

lemma third (a b c : ℝ) : (![a,b,c] : Fin 3 → ℝ) 2 = c := rfl

end CofactorTilt

theorem qubit_cofactor_tilt_obstruction :
    ∃ (a b c u v d h : Fin 3 → ℝ) (p q r s : ℝ),
    ((∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧ (∑ i, d i) = 1 ∧
      (∑ i, c i) = 0 ∧ (∑ i, u i) = 0 ∧ (∑ i, v i) = 0) ∧
    (a 0-b 0)*c 1 ≠ (a 1-b 1)*c 0 ∧
    (∀ i, 0 < a i ∧ 0 < h i ∧ h i^2 = a i*b i-c i^2 ∧
      0 < d i*h i^2 + 2*c i*u i*v i - a i*v i^2 - b i*u i^2 ∧
      u i = p*((a i-b i)/2) + q*c i ∧ v i = r*((a i-b i)/2) + s*c i) ∧
    (∑ i, (c i*v i-b i*u i)/h i) = 0 ∧ (∑ i, (c i*u i-a i*v i)/h i) = 0 ∧
    (∀ x y : ℝ, 0 < x^2+y^2 →
      (∑ i, (b i*d i-v i^2)/h i)*x^2 + 2*(∑ i, (u i*v i-c i*d i)/h i)*x*y +
      (∑ i, (a i*d i-u i^2)/h i)*y^2 < (∑ i, h i)*(x^2+y^2)) ∧
    ∀ x y : ℝ, x^2+y^2=1 → (p*x+q*y)^2+(r*x+s*y)^2 < 2 := by
  let a : Fin 3 → ℝ := ![8/429,5016453189182685419562462367/11720316188951356170517022976,2161767441638810336282339019/3906772062983785390172340992]
  let b : Fin 3 → ℝ := ![150615368/245838021,2422105086952035269933935065/15627088251935141560689363968,6242008956531995039556939502052173/26865261887049542808634437997495296]
  let c : Fin 3 → ℝ := ![0,1005615760983319325126658157/3906772062983785390172340992,-1005615760983319325126658157/3906772062983785390172340992]
  let u : Fin 3 → ℝ := ![5/221,582097046175099589040827929403/1648715194686473988864493034240,-10529771013702259932488110582251/28028158309670057810696381582080]
  let v : Fin 3 → ℝ := ![-411/980,1400502223036260926755942581651/6594860778745895955457972136960,1365301634172477070890206957421/6594860778745895955457972136960]
  let d : Fin 3 → ℝ := ![28/89,263/903,31676/80367]
  let h : Fin 3 → ℝ := ![34712/324753,71227530069531030298047133/7813544125967570780344681984,1950399061474480186887203555/7813544125967570780344681984]
  let p : ℝ := -31517695/413754432
  let q : ℝ := 305905859304928938809110095069318561779249/216643481582905758111262796946194185720320
  let r : ℝ := 863584843/611582720
  let s : ℝ := 4877798153988578001297409643419767677663/64045433469456302548729273305360573757440
  refine ⟨a,b,c,u,v,d,h,p,q,r,s,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [Fin.sum_univ_three,CofactorTilt.third,a,b,c,u,v,d]
  · norm_num [a,b,c]
  · intro i
    fin_cases i <;> norm_num [a,b,c,u,v,d,h,p,q,r,s]
  · norm_num [Fin.sum_univ_three,CofactorTilt.third,b,c,u,v,h]
  · norm_num [Fin.sum_univ_three,CofactorTilt.third,a,c,u,v,h]
  · intro x y hx
    refine CofactorTilt.deficit _ _ _ _ _ _ ?_ ?_ hx <;>
      norm_num [Fin.sum_univ_three,CofactorTilt.third,h,b,d,v,u,c,a]
  · apply CofactorTilt.contraction <;> norm_num [p,q,r,s]
