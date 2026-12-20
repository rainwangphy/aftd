import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicMomentDoubling
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_filtered_mixed_differences

Topic: elementary_number_theory   Node: f3ba2d0551cd

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Iterations of the parity split for the inverse corner of the half-filter. The paper establishes unshifted nonvanishing for the original sequence but leaves dyadic shifts open.

Take q,d positive with 2^d≥q. At exponent u take order N=8(m+1)·2^u. Work in the integers modulo 2^q. The half-filter is the floor of half the sum of three consecutive diatomic values. For a list of positive exponents s with sum S, apply successive forward differences with steps 2^s in u. From u≥(S+1)d the result is divisible by 2^S for the ratio of the shift-four Hankel determinant on the half-filter of order N−2 to its unshifted Hankel determinant of order N, dividing by the unit denominator.
-/

namespace DiatomicBatch
noncomputable section
variable {R : Type} [CommRing R] {d b e k : ℕ} {x y : ℕ → R}
def changeBy (s : ℕ) (x : ℕ → R) := fun i=>x (i+2^s)-x i
def diffList (l : List ℕ) (x : ℕ → R) := l.foldr changeBy x
def Grade (d k : ℕ) (x : ℕ → R) := ∀ (l : List ℕ), (∀ s ∈ l, 0<s) →
    ∀ a, d+(k+l.sum)*d≤a → (2:R)^(k+l.sum) ∣ diffList l x a
lemma changeGrade (h : Grade d k x) {s : ℕ} (hs : 0<s) : Grade d (k+s) (changeBy s x) := by
  intro l hl a ha
  have e : k+(l++[s]).sum=k+s+l.sum := by rw [List.sum_append,List.sum_singleton];omega
  have u:=h (l++[s]) (by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hl _ ht
    · exact (List.mem_singleton.mp ht).symm ▸ hs) a (by rw [e];exact ha)
  rw [e,diffList,List.foldr_append,List.foldr_cons,List.foldr_nil] at u
  exact u
lemma diffShift (l : List ℕ) (x : ℕ → R) (u a : ℕ) :
    diffList l (fun i=>x (i+u)) a=diffList l x (a+u) := by
  induction l generalizing a with
  | nil => rfl
  | cons s l ih =>
    change diffList l _ _ - diffList l _ _ = diffList l x _ - diffList l x _
    rw [ih,ih,show a+2^s+u=a+u+2^s by omega]
lemma moveGrade (h : Grade d k x) (u : ℕ) : Grade d k (fun i=>x (i+u)) := by
  intro l hl a ha
  rw [diffShift]
  exact h l hl _ (by omega)
lemma diffPlus (l : List ℕ) (x y : ℕ → R) (a : ℕ) :
    diffList l (x+y) a=diffList l x a + diffList l y a := by
  induction l generalizing a with
  | nil => rfl
  | cons s l ih =>
    change diffList l _ _ - diffList l _ _ =
      (diffList l x _ - diffList l x _) + (diffList l y _ - diffList l y _)
    rw [ih,ih];abel
lemma diffMinus (l : List ℕ) (x y : ℕ → R) (a : ℕ) :
    diffList l (x-y) a=diffList l x a - diffList l y a := by
  induction l generalizing a with
  | nil => rfl
  | cons s l ih =>
    change diffList l _ _ - diffList l _ _ =
      (diffList l x _ - diffList l x _) - (diffList l y _ - diffList l y _)
    rw [ih,ih];abel
lemma prodGrade (hx : Grade d k x) (hy : Grade d e y) : Grade d (k+e) (x*y) := by
  intro l hl a ha
  induction l using List.reverseRecOn generalizing k e x y with
  | nil =>
    have u:=hx [] (by simp) a (by simp only [List.sum_nil,add_zero] at *;nlinarith)
    have v:=hy [] (by simp) a (by simp only [List.sum_nil,add_zero] at *;nlinarith)
    simp only [List.sum_nil,add_zero] at *
    rw [pow_add]
    exact mul_dvd_mul u v
  | append_singleton l s ih =>
    have hs : 0<s:=hl s (by simp)
    have ht (t) (h : t ∈ l) := hl t (by simp [h])
    have eq : changeBy s (x*y)=changeBy s x*(fun i=>y (i+2^s))+x*changeBy s y := by
      funext i;simp only [changeBy,Pi.add_apply,Pi.mul_apply];ring
    rw [List.sum_append,List.sum_singleton] at ha ⊢
    have u : k+s+e+l.sum=k+e+(l.sum+s):=by omega
    have v : k+(e+s)+l.sum=k+e+(l.sum+s):=by omega
    have m:=ih (changeGrade hx hs) (moveGrade hy (2^s)) ht (by rw [u];exact ha)
    have n:=ih hx (changeGrade hy hs) ht (by rw [v];exact ha)
    rw [u] at m
    rw [v] at n
    rw [diffList,List.foldr_append,List.foldr_cons,List.foldr_nil,eq]
    change _ ∣ diffList l _ a
    rw [diffPlus]
    exact dvd_add m n
end
end DiatomicBatch

namespace DiatomicBatch
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
def Q (p n : ℕ) : Z p :=
  (Matrix.of (fun i j : Fin (n-2) => (DiatomicBinary.half (i.val+j.val+4):Z p))).det *
    Ring.inverse (K p n).det

lemma cornerRatio (p n : ℕ) (hn : Reg p (n+2)) :
    let i : Fin (n+2) := ⟨0,by omega⟩
    let j : Fin (n+2) := ⟨1,by omega⟩
    let B := (K p (n+2))⁻¹
    Q p (n+2) = B i i * B j j - B i j * B j i := by
  intro i j B
  let M:=base (n+2)
  let f:=Int.castRingHom (Z p)
  have t : f.mapMatrix M=K p (n+2) := by
    ext u v
    simp [base,M,f,K,RingHom.mapMatrix_apply]
  have m : M.det≠0 := by
    intro h
    letI : Fact (1 < 2^(p+1)):=⟨one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega)⟩
    have hx : f M.det≠0 := by rw [RingHom.map_det,t];exact IsUnit.ne_zero hn
    exact hx (by rw [h,map_zero])
  have e : f.mapMatrix (M.submatrix (fun a : Fin n=>a.succ.succ) (fun a : Fin n=>a.succ.succ))=
      Matrix.of (fun a b : Fin n=>(DiatomicBinary.half (a.val+b.val+4):Z p)) := by
    ext u v
    simp [base,M,f,RingHom.mapMatrix_apply,show u.val+1+1+(v.val+1+1)=u.val+v.val+4 by omega]
  have h:=congrArg f (adjugate_two_corner_principal_minor n M m)
  have z (u v : Fin (n+2)) : f (M.adjugate u v) = (K p (n+2)).adjugate u v := by
    rw [← t,←RingHom.map_adjugate];rfl
  simp only [map_sub,map_mul,z,RingHom.map_det,t,e] at h
  let d:= (K p (n+2)).det
  let D:=(Matrix.of (fun a b : Fin n=>(DiatomicBinary.half (a.val+b.val+4):Z p))).det
  let A:=(K p (n+2)).adjugate
  have q : A i i*A j j-A i j*A j i=d*D:=h
  have b (u v : Fin (n+2)) : B u v=Ring.inverse d*A u v := by
    unfold B;rw [Matrix.inv_def];rfl
  rw [b,b,b,b,Q,Nat.add_sub_cancel]
  change D * Ring.inverse d = _
  have u : Ring.inverse d*d=1:=Ring.inverse_mul_cancel _ hn
  calc
    _ = (Ring.inverse d)^2*(d*D) := by linear_combination -(Ring.inverse d*D)*u
    _ = _ := by rw [←q];ring
lemma ratio (p m a : ℕ) :
    Q p (order m (a+1)) = corner p m a 0 0 * corner p m a 1 1 -
      corner p m a 0 1 * corner p m a 1 0 := by
  have hb (n : ℕ) (hn : 2≤n) (h : Reg p n) :
      let i : Fin n := ⟨0,by omega⟩
      let j : Fin n := ⟨1,by omega⟩
      let B := (K p n)⁻¹
      Q p n = B i i * B j j - B i j * B j i := by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le' hn
    exact cornerRatio p t h
  exact hb _ (by have : 0<2^(a+1)*(m+1):=by positivity
                 unfold order;omega) (regOrd p m (a+1))
end
end DiatomicBatch

theorem stern_diatomic_filtered_mixed_differences (m p r a : ℕ) (l : List ℕ)
    (hp : p+1≤2^(r+1)) (hl : ∀ s ∈ l, 0<s)
    (ha : r+1+l.sum*(r+1)≤a) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod (2^(p+1)))
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R:=fun u : ℕ =>
      let n:=4*(2^(u+1)*(m+1))
      H 4 (n-2) * Ring.inverse (H 0 n)
    (2:ZMod (2^(p+1)))^l.sum ∣ (l.foldr (fun s y u=>y (u+2^s)-y u) R) a := by
  intro b H R
  let C:=fun i j : Fin 2=>fun a=>DiatomicBatch.corner p m a i j
  have g (i j : Fin 2) : DiatomicBatch.Grade (r+1) 0 (C i j) := by
    intro t ht c hc
    rw [zero_add] at hc ⊢
    exact stern_diatomic_inverse_corner_differences m p r c t hp ht hc i j
  have e : R=C 0 0*C 1 1-C 0 1*C 1 0 := funext fun u=>DiatomicBatch.ratio p m u
  rw [e]
  change _ ∣ DiatomicBatch.diffList l _ a
  rw [DiatomicBatch.diffMinus]
  have u:=DiatomicBatch.prodGrade (g 0 0) (g 1 1) l hl a (by simpa using ha)
  have v:=DiatomicBatch.prodGrade (g 0 1) (g 1 0) l hl a (by simpa using ha)
  simpa only [zero_add] using dvd_sub u v
