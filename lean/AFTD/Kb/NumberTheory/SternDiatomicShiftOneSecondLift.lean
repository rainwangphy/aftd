import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation

/-!
# stern_diatomic_shift_one_second_lift

Topic: elementary_number_theory   Node: ee0eed79a5b9

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). An intermediate step for the dyadic shift problem.

Let H(h,n) be the determinant over the rationals of the n by n matrix with entries s(i+j+h), using zero-based row and column indices for the diatomic sequence s. In LUMoment.hankel s h n the first numerical argument is the shift h and the second is the order n. For every natural number a, H(1,4·2^(2a)+1) is nonzero.
-/

namespace DiatomicDual
open DiatomicLift DiatomicPair

def next (u d : List ℕ) := (d.map (fun i => 2*i+1)) ++ (E u).map (fun i => i+2)
def short (k : ℕ) (d : List ℕ) :=
  ∀ g : ℕ → ℤ, (∀ i, i<4*k → g i=0) → S d g=0
def dual (k : ℕ) (d : List ℕ) :=
  short k d ∧ (∀ j, (2:ℤ) ∣ Y d j) ∧ (2:ℤ) ∣ T d 0 ∧
    ∀ i, i<4*k → (2:ℤ) ∣ T d (i+1) - t i

lemma smallT : t 0=1 ∧ t 1=2 ∧ t 2=2 ∧ t 3=3 ∧ t 4=3 ∧ t 5=4 ∧ t 6=3 ∧ t 7=4 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
  have h0 : t 0 = 1 := by rw [show 0=2*0 by rfl,t_even]; norm_num [s,e0,e1]
  have h1 : t 1 = 2 := by rw [show 1=2*0+1 by rfl,t_odd,h0]; norm_num [s,e1]
  have h2 : t 2 = 2 := by rw [show 2=2*1 by rfl,t_even]; norm_num [s,e1,e2]
  have h3 : t 3 = 3 := by rw [show 3=2*1+1 by rfl,t_odd,h1]; norm_num [s,e2]
  refine ⟨h0,h1,h2,h3,?_,?_,?_,?_⟩
  · rw [show 4=2*2 by rfl,t_even]; norm_num [s,e2,e3]
  · rw [show 5=2*2+1 by rfl,t_odd,h2]; norm_num [s,e3]
  · rw [show 6=2*3 by rfl,t_even]; norm_num [s,e3,e4]
  · rw [show 7=2*3+1 by rfl,t_odd,h3]; norm_num [s,e4]

lemma startD : dual 1 [0,3] := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := smallT
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    simp [hg 0 (by decide),hg 3 (by decide)]
  · intro j
    have hp : (2:ℤ) ∣ s (j+3)-s j := period j 1
    simp only [Y,S_cons,S_nil,zero_add,add_zero, Nat.add_comm 3 j]
    omega
  · norm_num [T,e0,e3]
  · intro i hi
    norm_num at hi
    interval_cases i <;> norm_num [T,e0,e1,e2,e3,e4,e5,e6,e7]

lemma shiftY (u d : List ℕ) (n : ℕ) :
    Y (next u d) n = S d (fun i => s (2*i+1+n)) + Y (E u) (n+2) := by
  simp only [Y,next,S_app,S_map,Nat.add_assoc,Nat.add_comm 2 n]
lemma shiftT (u d : List ℕ) (n : ℕ) :
    T (next u d) n = S d (fun i => t (2*i+1+n)) + T (E u) (n+2) := by
  simp only [T,next,S_app,S_map,Nat.add_assoc,Nat.add_comm 2 n]

lemma ystep {d : List ℕ} (u : List ℕ) (hy : ∀ j, (2:ℤ) ∣ Y d j) (n : ℕ) :
    (2:ℤ) ∣ Y (next u d) n := by
  rw [shiftY]
  apply dvd_add _ (Ye _ _)
  obtain ⟨j,rfl|rfl⟩ : ∃ j, n=2*j ∨ n=2*j+1 := ⟨n/2,by omega⟩
  · have eq (i : ℕ) : 2*i+1+2*j=2*(i+j)+1 := by omega
    simp only [eq,odd,Nat.add_assoc,S_add]
    exact dvd_add (hy j) (hy (j+1))
  · have eq (i : ℕ) : 2*i+1+(2*j+1)=2*(i+(j+1)) := by omega
    simp only [eq,even]
    exact hy _

lemma stepD {k : ℕ} {u d : List ℕ} (hk : 1 ≤ k) (hu : good k u) (hd : dual k d) :
    dual (2*k) (next u d) := by
  obtain ⟨hs,hy,ht,hd⟩ := hd
  have he := goodE hu
  refine ⟨?_,ystep u hy,?_,?_⟩
  · intro g hg
    rw [next,S_app,S_map,S_map,hs _ (by intro i hi; exact hg _ (by omega)),
      he.1 _ (by intro i hi; exact hg _ (by omega)),if_neg (by omega)]
    rw [hg _ (by omega),add_zero]
  · have ht' : T (next u d) 0 = T d 0 + Y d 1 + T (E u) 2 := by
      rw [shiftT]
      simp only [T,Y,Nat.add_zero,t_odd,S_add]
    have he' := he.2.2 2 (by omega) (by omega)
    have hy' := hy 1
    rw [ht']
    rw [show 2+1=3 by rfl,b3] at he'
    omega
  · intro i hi
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
    · have eq (i : ℕ) : 2*i+1+(2*j+1)=2*(i+(j+1)) := by omega
      have ht' : T (next u d) (2*j+1) = Y d (j+1) + Y d (j+2) + T (E u) (2*j+3) := by
        rw [shiftT]
        simp only [T,Y,eq,t_even,S_add,Nat.add_assoc]
      have h := he.2.2 (2*j+3) (by omega) (by omega)
      rw [show 2*j+3+1=2*(j+2) by omega,even] at h
      rw [ht',t_even]
      have h₀ := two j
      have h₁ := hy (j+1)
      have h₂ := hy (j+2)
      omega
    · have eq (i : ℕ) : 2*i+1+(2*j+1+1)=2*(i+(j+1))+1 := by omega
      have ht' : T (next u d) (2*j+1+1) =
          T d (j+1) + Y d (j+2) + T (E u) (2*j+4) := by
        rw [shiftT]
        simp only [T,Y,eq,t_odd,S_add,Nat.add_assoc]
      have h := he.2.2 (2*j+4) (by omega) (by omega)
      rw [show 2*j+4+1=2*(j+2)+1 by omega,odd] at h
      rw [ht',t_odd]
      have h₀ := two (j+1)
      have h₁ := hd j (by omega)
      have h₂ := hy (j+2)
      rw [show j+1+1=j+2 by omega,show j+1+2=j+2+1 by omega] at h₀
      omega

end DiatomicDual

namespace DiatomicDual
open DiatomicLift DiatomicPair

def diff (k i : ℕ) := f k i - 2*s i
def Z (k : ℕ) (u : List ℕ) (i : ℕ) := S u (fun j => diff k (j+i))

lemma diff_even (k i : ℕ) : diff (2*k) (2*i) = diff k i := by
  have e (j : ℕ) : 2*i+j*(2*k)=2*(i+j*k) := by ring
  simp only [diff,f,e,even]
lemma diff_odd (k i : ℕ) : diff (2*k) (2*i+1) = diff k i + diff k (i+1) := by
  have e (j : ℕ) : 2*i+1+j*(2*k)=2*(i+j*k)+1 := by ring
  have e' (j : ℕ) : i+j*k+1=i+1+j*k := by omega
  simp only [diff,f,e,odd,e']
  ring

lemma ZE (k : ℕ) (u : List ℕ) (i : ℕ) :
    Z (2*k) (E u) (2*i) = 2*(Z k u (i+1)+Z k u (i+2)) := by
  have eq (j : ℕ) : diff (2*k) (2*j+2+2*i)+diff (2*k) (2*j+3+2*i)+
      diff (2*k) (2*j+4+2*i) = 2*(diff k (j+(i+1))+diff k (j+(i+2))) := by
    rw [show 2*j+2+2*i=2*(j+(i+1)) by omega,diff_even,
      show 2*j+3+2*i=2*(j+(i+1))+1 by omega,diff_odd,
      show 2*j+4+2*i=2*(j+(i+2)) by omega,diff_even,
      show j+(i+1)+1=j+(i+2) by omega]
    ring
  simp only [Z,S_E,eq,S_mul,S_add]
lemma ZO (k : ℕ) (u : List ℕ) (i : ℕ) :
    Z (2*k) (E u) (2*i+1) = Z k u (i+1)+3*Z k u (i+2)+Z k u (i+3) := by
  have eq (j : ℕ) : diff (2*k) (2*j+2+(2*i+1))+diff (2*k) (2*j+3+(2*i+1))+
      diff (2*k) (2*j+4+(2*i+1)) = diff k (j+(i+1))+3*diff k (j+(i+2))+diff k (j+(i+3)) := by
    rw [show 2*j+2+(2*i+1)=2*(j+(i+1))+1 by omega,diff_odd,
      show 2*j+3+(2*i+1)=2*(j+(i+2)) by omega,diff_even,
      show 2*j+4+(2*i+1)=2*(j+(i+2))+1 by omega,diff_odd,
      show j+(i+1)+1=j+(i+2) by omega,show j+(i+2)+1=j+(i+3) by omega]
    ring
  simp only [Z,S_E,eq,S_mul,S_add]

def control (k : ℕ) (u : List ℕ) :=
  (4:ℤ) ∣ Z k u 2 ∧ (4:ℤ) ∣ Z k u 4 ∧ (8:ℤ) ∣ Z k u 2 + Z k u 4 ∧ Z k u 3 % 8 = 4

lemma move (k : ℕ) (u d : List ℕ) (h : control k u) :
    control (2*k) (E u) ∧
    (8:ℤ) ∣ Z (2*k) (next u d) 0 - (Z k d 0 + Z k d 1) ∧
    (8:ℤ) ∣ Z (2*k) (next u d) 1 - (Z k d 1 + 4) := by
  have a : Z (2*k) (E u) 2 = 2*(Z k u 2+Z k u 3) := ZE k u 1
  have b : Z (2*k) (E u) 3 = Z k u 2+3*Z k u 3+Z k u 4 := ZO k u 1
  have c : Z (2*k) (E u) 4 = 2*(Z k u 3+Z k u 4) := ZE k u 2
  have e : Z (2*k) (next u d) 0 = Z k d 0 + Z k d 1 + Z (2*k) (E u) 2 := by
    simp only [Z,next,S_app,S_map,Nat.add_zero,diff_odd,S_add]
  have e' : Z (2*k) (next u d) 1 = Z k d 1 + Z (2*k) (E u) 3 := by
    have eq (i : ℕ) : 2*i+1+1=2*(i+1) := by omega
    simp only [Z,next,S_app,S_map,eq,diff_even,Nat.add_assoc]
  unfold control at h ⊢
  omega

lemma data (a : ℕ) :
    let k := 2^(2*a)
    ∃ d, dual k d ∧ Z k d 0 % 8 = (4*(a:ℤ))%8 ∧ (8:ℤ) ∣ Z k d 1 := by
  suffices aux : ∀ b : ℕ, let k := 2^(2*b)
      ∃ u d, good k u ∧ control k u ∧ dual k d ∧ Z k d 0 % 8 = (4*(b:ℤ))%8 ∧
        (8:ℤ) ∣ Z k d 1 by
    obtain ⟨_,d,_,_,h⟩ := aux a
    exact ⟨d,h⟩
  intro b
  induction b with
  | zero =>
    refine ⟨[0],[0,3],start.2.1,?_,startD,?_,?_⟩ <;>
      obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small <;>
      norm_num [control,Z,diff,f,s,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  | succ b ih =>
    dsimp only at ih ⊢
    rw [show 2*(b+1)=2*b+1+1 by omega,pow_succ',pow_succ']
    obtain ⟨u,d,hg,hc,hd,h₀,h₁⟩ := ih
    have hk : 1 ≤ 2^(2*b) := Nat.one_le_pow _ _ (by decide)
    have hd' := stepD hk hg hd
    obtain ⟨hc',e,f⟩ := move _ _ d hc
    obtain ⟨hc'',e',f'⟩ := move _ _ (next u d) hc'
    refine ⟨_,_,goodE (goodE hg),hc'',stepD (by omega) (goodE hg) hd',?_,?_⟩
    · rw [Nat.cast_succ]; omega
    · omega

def test (d : List ℕ) (g : ℕ → ℤ) := S d (fun i => g i + g (i+1))
lemma test_eval {k : ℕ} {d : List ℕ} (hk : 1 ≤ k) (hd : dual k d) :
    (8:ℤ) ∣ test d (fun i => f k i + 2*s (i+3)) - (Z k d 0 + Z k d 1) := by
  have h : test d (fun i => f k i + 2*s (i+3)) - (Z k d 0 + Z k d 1) =
      4*(T d 0+T d 2-Y d 2) := by
    have eq (i : ℕ) : f k i + 2*s (i+3) + (f k (i+1)+2*s (i+1+3)) -
        (diff k i + diff k (i+1)) = 4*(t i+t (i+2)-s (i+2)) := by
      unfold diff
      rw [show i+1+3=i+2+2 by omega,show i+3=i+2+1 by omega]
      linear_combination 2*two i + 2*two (i+2)
    unfold test Z T Y
    simp only [Nat.add_zero,← S_add,← S_sub,← S_mul,eq]
  have hy := hd.2.1 2
  have ht := hd.2.2.1
  have he := hd.2.2.2 1 (by omega)
  have hs : t 1=2 := smallT.2.1
  rw [show 1+1=2 by rfl,hs] at he
  omega

end DiatomicDual

namespace DiatomicDual
open DiatomicLift DiatomicPair
noncomputable section

lemma test_add (d : List ℕ) (g f : ℕ → ℤ) :
    test d (fun i => g i + f i) = test d g + test d f := by
  simp only [test,S_add]
  ring
lemma test_mul (d : List ℕ) (c : ℤ) (g : ℕ → ℤ) :
    test d (fun i => c*g i) = c * test d g := by
  simp only [test,← mul_add,S_mul]
lemma test_congr {k : ℕ} {d : List ℕ} (hs : short k d)
    (g f : ℕ → ℤ) (he : ∀ i, i ≤ 4*k → g i=f i) : test d g = test d f := by
  rw [← sub_eq_zero,test,test,← S_sub]
  apply hs
  intro i hi
  rw [he i (by omega),he (i+1) (by omega),sub_self]

lemma commute {n : ℕ} (v w : Fin n → ℤ) :
    ∑ j, v j * r 1 w j.val = ∑ j, w j * r 1 v j.val := by
  simp only [r,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm j.val]
  ring

lemma combine {n : ℕ} (v w : Fin n → ℤ) (c : ℤ) :
    quad 1 (v+c • w) = quad 1 v + c^2*quad 1 w + 2*c*∑ j, v j * r 1 w j.val := by
  have he (i : ℕ) : r 1 (v+c • w) i = r 1 v i + c*r 1 w i := by
    simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.mul_sum,
      Finset.sum_add_distrib]
  have h := commute v w
  have eq (j : Fin n) : (v j + c * w j) * (r 1 v j.val + c * r 1 w j.val) =
      v j * r 1 v j.val + c^2 * (w j * r 1 w j.val) +
      c * (v j * r 1 w j.val) + c * (w j * r 1 v j.val) := by ring
  simp only [quad,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,Finset.sum_add_distrib,
    ← Finset.mul_sum,← h]
  ring

lemma add_test {n : ℕ} (d : List ℕ) (v w : Fin n → ℤ) (c : ℤ) :
    test d (r 1 (v+c • w)) = test d (r 1 v) + c*test d (r 1 w) := by
  have he : r 1 (v+c • w) = fun i => r 1 v i + c*r 1 w i := by
    funext i
    simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.mul_sum,
      Finset.sum_add_distrib]
  rw [he,test_add,test_mul]

lemma add_case {n : ℕ} (d : List ℕ) (v w : Fin n → ℤ) (c : ℤ)
    (hv : (4:ℤ) ∣ quad 1 v - test d (r 1 v))
    (hw : (4:ℤ) ∣ quad 1 w - test d (r 1 w))
    (he : ∀ i, (2:ℤ) ∣ r 1 w i) :
    (4:ℤ) ∣ quad 1 (v+c • w) - test d (r 1 (v+c • w)) := by
  have hr : (2:ℤ) ∣ ∑ j, v j * r 1 w j.val :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (he _) _
  have hq : (2:ℤ) ∣ quad 1 w := Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (he _) _
  have hc : (2:ℤ) ∣ c^2-c := by
    rcases (show (2:ℤ) ∣ c ∨ (2:ℤ) ∣ c-1 by omega) with h|h
    · rw [sq]; exact dvd_sub (dvd_mul_of_dvd_left h _) h
    · rw [show c^2-c=c*(c-1) by ring]
      exact dvd_mul_of_dvd_right h c
  rw [combine,add_test]
  have h₂ : (4:ℤ) ∣ (c^2-c)*quad 1 w := mul_dvd_mul hc hq
  have h₃ : (4:ℤ) ∣ 2*(∑ j, v j*r 1 w j.val) := mul_dvd_mul (dvd_refl 2) hr
  rw [show quad 1 v + c^2 * quad 1 w + 2*c*(∑ j, v j*r 1 w j.val) -
      (test d (r 1 v) + c*test d (r 1 w)) =
      (quad 1 v-test d (r 1 v))+c*(quad 1 w-test d (r 1 w))+
        ((c^2-c)*quad 1 w+c*(2*(∑ j, v j*r 1 w j.val))) by ring]
  exact dvd_add (dvd_add hv (dvd_mul_of_dvd_right hw c))
    (dvd_add h₂ (dvd_mul_of_dvd_right h₃ c))

lemma basis {k : ℕ} {d : List ℕ} (hd : dual k d) (v : Fin 2 → ℤ)
    (he : ∀ i, (2:ℤ) ∣ r 1 v i) : (4:ℤ) ∣ quad 1 v - test d (r 1 v) := by
  obtain ⟨_,e1,e2,e3,_⟩ := DiatomicBlocks.small
  have h₀ := he 0
  have h₁ := he 1
  norm_num [r,s,Fin.sum_univ_two,e1,e2,e3] at h₀ h₁
  have a : (2:ℤ) ∣ v 0 := by omega
  have b : (2:ℤ) ∣ v 1 := by omega
  apply dvd_sub
  · rw [quad,Fin.sum_univ_two]
    exact dvd_add (mul_dvd_mul a (he _)) (mul_dvd_mul b (he _))
  · have hr : r 1 v = fun i => v 0 * s (i+1) + v 1 * s (i+2) := by
      funext i
      simp [r,Fin.sum_univ_two,Nat.add_assoc]
    rw [hr,test_add,test_mul,test_mul]
    have hx (j : ℕ) : (2:ℤ) ∣ test d (fun i => s (i+j)) := by
      have eq (i : ℕ) : i+1+j=i+(j+1) := by omega
      simp only [test,eq,S_add]
      exact dvd_add (hd.2.1 j) (hd.2.1 (j+1))
    exact dvd_add (mul_dvd_mul a (hx 1)) (mul_dvd_mul b (hx 2))

lemma rep {k : ℕ} {d : List ℕ} (hd : dual k d) (n : ℕ) (hn : n+3 ≤ 4*k+1) :
    ∃ w : Fin (n+3) → ℤ, w (Fin.last (n+2))=1 ∧ (∀ i, (2:ℤ) ∣ r 1 w i) ∧
      (4:ℤ) ∣ quad 1 w - test d (r 1 w) := by
  let x : Fin (n+3) := ⟨n,by omega⟩
  let y : Fin (n+3) := ⟨n+1,by omega⟩
  let z := Fin.last (n+2)
  let w : Fin (n+3) → ℤ := Pi.single x 1 + Pi.single y 1 + Pi.single z 1
  have ev (g : Fin (n+3) → ℤ) : (∑ i, w i*g i) = g x + g y + g z := by
    change dotProduct w g = _
    simp [w,add_dotProduct,single_dotProduct]
  have hr (i : ℕ) : r 1 w i = 2*t (i+(n+1)) := by
    rw [r,ev (fun j => s (i+j.val+1))]
    dsimp only [x,y,z,Fin.val_last]
    rw [show i+n+1=i+(n+1) by omega,show i+(n+2)+1=i+(n+1)+2 by omega,two]
  refine ⟨w,?_,fun i => by rw [hr]; exact dvd_mul_right _ _,?_⟩
  · have a : z≠x := by intro e; have := congrArg Fin.val e; simp [z,x] at this
    have b : z≠y := by intro e; have := congrArg Fin.val e; simp [z,y] at this
    change w z=1
    simp [w,Pi.single_apply,a,b]
  · have eQ : quad 1 w = 2*t (2*n+1)+2*t (2*n+2)+2*t (2*n+3) := by
      rw [quad,ev (fun j => r 1 w j.val),hr,hr,hr]
      dsimp only [x,y,z,Fin.val_last]
      ring_nf
    have eT : test d (r 1 w) = 2*(T d (n+1)+T d (n+1+1)) := by
      have eq (i : ℕ) : i+1+(n+1)=i+(n+1+1) := by omega
      simp only [test,T,hr,eq,S_add,S_mul,mul_add]
    have h₀ := hd.2.2.2 n (by omega)
    have h₁ := hd.2.2.2 (n+1) (by omega)
    have h₂ := modOdd n
    omega

end
end DiatomicDual

namespace DiatomicDual
open DiatomicLift DiatomicPair
noncomputable section

lemma characteristic {k : ℕ} {d : List ℕ} (hd : dual k d)
    (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 4*k+1) (v : Fin n → ℤ)
    (he : ∀ i, (2:ℤ) ∣ r 1 v i) : (4:ℤ) ∣ quad 1 v - test d (r 1 v) := by
  induction n, hn using Nat.le_induction with
  | base => exact basis hd v he
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    obtain ⟨w,hl,hw,hq⟩ := rep hd m hu
    let c := v (Fin.last (m+2))
    let u := v-c • w
    have ul : u (Fin.last (m+2))=0 := by simp [u,hl,c]
    have hr (i : ℕ) : r 1 u i = r 1 v i - c*r 1 w i := by
      simp only [r,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,Finset.mul_sum,
        Finset.sum_sub_distrib]
    let u' := fun i : Fin (m+2) => u i.castSucc
    have hr' : r 1 u = r 1 u' := by
      funext i
      unfold r
      rw [Fin.sum_univ_castSucc,ul,zero_mul,add_zero]
      rfl
    have he' (i : ℕ) : (2:ℤ) ∣ r 1 u' i := by
      rw [← hr',hr]
      exact dvd_sub (he _) (dvd_mul_of_dvd_right (hw _) _)
    have eq : quad 1 u = quad 1 u' := by
      unfold quad
      rw [Fin.sum_univ_castSucc,ul,zero_mul,add_zero,hr']
      rfl
    have hq' : (4:ℤ) ∣ quad 1 u - test d (r 1 u) := by
      rw [eq,hr']
      exact ih (by omega) u' he'
    have hc := add_case d u w c hq' hq hw
    simpa only [u,sub_add_cancel] using hc

lemma all_rows {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) (he : ∀ i < n, (2:ℤ) ∣ r 1 v i)
    (i : ℕ) : (2:ℤ) ∣ r 1 v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i<n
    · exact he i h
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    have h₀ := ih j (by omega)
    have h₁ := ih (j+1) (by omega)
    have h₂ := triple 1 v j
    omega

lemma second {k : ℕ} {d : List ℕ} (hd : dual k d) (hk : 1 ≤ k)
    (q : Fin (4*k+1) → ℤ) (hq : valid 1 q) (hp : primitive q)
    (hx : ¬(16:ℤ) ∣ quad 1 q - 2*test d (r 1 q)) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (4*k+1)).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := get_kernel hz
  have hv' : valid 1 v := by intro i hi; rw [he _ hi]; exact dvd_zero _
  have hc : clean 1 (4*k+1+1) :=
    all_even 1 (4*k) (DiatomicBinary.regular 0 k hk 1 (4*k) (by decide) (.inr (by simp)))
  have he' (i) : (2:ℤ) ∣ q i - v i := dvd_sub_comm.mp (upper (by omega) hc v q hv' hv hq hp i)
  choose w hw using he'
  have eq : q = v+(2:ℤ) • w := by
    funext i
    have := hw i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    omega
  have hr (i : ℕ) (hi : i≤4*k) : r 1 q i = 2*r 1 w i := by
    rw [eq]
    have e : r 1 (v+(2:ℤ) • w) i = r 1 v i + 2*r 1 w i := by
      simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.mul_sum,
        Finset.sum_add_distrib]
    rw [e,he i (by omega),zero_add]
  have h₂ : ∀ i, (2:ℤ) ∣ r 1 w i := by
    apply all_rows (by omega)
    intro i hi
    have hi' := hq i hi
    rw [hr i (by omega)] at hi'
    omega
  have hq' : quad 1 q = 4*quad 1 w := by
    have hv₀ : quad 1 v = 0 := Finset.sum_eq_zero fun j _ => by rw [he j.val j.isLt,mul_zero]
    rw [eq,combine,commute v w,hv₀,Finset.sum_eq_zero
      (f:=fun j => w j * r 1 v j.val) (fun j _ => by rw [he j.val j.isLt,mul_zero])]
    ring
  have ht : test d (r 1 q) = 2*test d (r 1 w) := by
    rw [test_congr hd.1 _ (fun i => 2*r 1 w i) hr,test_mul]
  have h₄ := characteristic hd _ (by omega) le_rfl w h₂
  apply hx
  omega

end
end DiatomicDual

namespace DiatomicDual
open DiatomicLift DiatomicPair

lemma fourth (a : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (4*2^(2*a)+1)).det ≠ 0 := by
  let k := 2^(2*a)
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
  obtain ⟨d,hd,h₀,h₁⟩ := data a
  let n := 4*k+1
  let x : Fin n := ⟨2*k-1,by dsimp [n]; omega⟩
  let y : Fin n := ⟨3*k-1,by dsimp [n]; omega⟩
  let z : Fin n := ⟨4*k-1,by dsimp [n]; omega⟩
  let w : Fin n := ⟨2,by dsimp [n]; omega⟩
  let q : Fin n → ℤ := Pi.single x 1 + Pi.single y 1 + Pi.single z 1 + Pi.single w 2
  have ev (g : Fin n → ℤ) : (∑ i, q i * g i) = g x + g y + g z + 2*g w := by
    change dotProduct q g = _
    simp [q,add_dotProduct,single_dotProduct]
  have he (i : ℕ) : r 1 q i = f k i + 2*s (i+3) := by
    rw [r,ev (fun j => s (i+j.val+1))]
    dsimp only [x,y,z,w,f]
    rw [show i+(2*k-1)+1=i+2*k by omega,show i+(3*k-1)+1=i+3*k by omega,
      show i+(4*k-1)+1=i+4*k by omega,show i+2+1=i+3 by omega]
  have hq : valid 1 q := by
    intro i hi
    rw [he]
    exact valid_eval (2*a) 1 2 (by decide) i (show i ≤ 4*k by dsimp [n] at hi; omega)
  have hp : primitive q := by
    have hx : z≠x := by intro e; have := congrArg Fin.val e; dsimp [x,z] at this; omega
    have hy : z≠y := by intro e; have := congrArg Fin.val e; dsimp [y,z] at this; omega
    have hw : z≠w := by intro e; have := congrArg Fin.val e; dsimp [w,z] at this; omega
    exact ⟨z,by simp [q,Pi.single_apply,hx,hy,hw]⟩
  apply second hd hk q hq hp
  have hmain : f k (2*k-1)+f k (3*k-1)+f k (4*k-1)=20*((2:ℤ)*a+1) := by
    simpa [k] using triple_values 0 (2*a)
  have hh : (4:ℤ) ∣ f k 2 - 2 * s 2 := four (2*a) 2 (show 2 ≤ 4*k by omega)
  have hsum : quad 1 q =
      (f k (2*k-1)+f k (3*k-1)+f k (4*k-1)) + 4*f k 2 + 4*s 5 := by
    rw [quad,ev (fun j => r 1 q j.val)]
    dsimp only [x,y,z,w]
    rw [he,he,he,he,show 2*k-1+3 = 2+2*k by omega,
      show 3*k-1+3=2+3*k by omega,show 4*k-1+3=2+4*k by omega]
    unfold f
    norm_num
    ring
  have ht : (8:ℤ) ∣ test d (r 1 q) - (Z k d 0 + Z k d 1) := by
    rw [funext he]
    exact test_eval hk hd
  have h₂ : s 2=1 := by rw [show 2=2*1 by rfl,even,b1]
  have h₅ : s 5=3 := by
    rw [show 5=2*2+1 by rfl,odd,h₂,show 2+1=3 by rfl,b3]
    norm_num
  change Z k d 0 % 8 = (4*(a:ℤ))%8 at h₀
  change (8:ℤ) ∣ Z k d 1 at h₁
  omega

end DiatomicDual

theorem stern_diatomic_shift_one_second_lift (a : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (4*2^(2*a)+1)).det ≠ 0 :=
  DiatomicDual.fourth a
