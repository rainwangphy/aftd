import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictOfMissingStarDiagonal
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointSmul
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointRealSmul
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointNeg
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# qubit_compression_loss_strict_one_two_dimensional_block

Topic: quantum   Node: c8f3f6f7da4a

Provenance: original. Related work: OP-3544, IN-2286. The objective is from arXiv:2612.14414, equation (3). Theorem 1 gives scalar compression through n−2 observables. Proposition 3 gives the commuting obstruction at n−1. Here the critical noncommuting case has one common two-dimensional block and diagonal entries elsewhere. Experiment 69008 tested the construction.

Let r be a natural number at least 2. Let B be a family of r+1 complex Hermitian 2 by 2 matrices indexed by Fin (r+1), and let d be a family with the same index set of real vectors on Fin r. On Fin 2 ⊕ Fin r take A i to be the block diagonal matrix with blocks B i and the diagonal matrix of d i. Suppose trace(A i * A j) is 1 when i=j and 0 otherwise, and B i * B j differs from B j * B i for some i and j. There exists a complex matrix Q with rows indexed by Fin 2 ⊕ Fin r and two columns, with Qᴴ * Q=1 and qubit_compression_loss A Q strictly less than 2/(r+2). There is no hypothesis on the traces of individual matrices.
-/

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

open QSpur
variable {r : ℕ}
abbrev SIndex (r : ℕ) := Fin 2 ⊕ Fin r
abbrev RFamily (r : ℕ) := Fin (r+1) → Fin r → ℝ
abbrev Block (r : ℕ) := Fin (r+1) → Two
variable (B : Block r) (d : RFamily r)

def miss (X : Two) (h : Fin r → ℝ) : Prop :=
  X.IsHermitian ∧ dotR X 1 + (∑ i,h i) = 0 ∧
  ∀ k, dotR X (B k) + ∑ i,h i * d k i = 0

lemma tr_re (X : Two) : dotR X 1 = X.trace.re := by
  rw [dot_comm,dotR]
  simp

lemma herm_comb (S T U : Two) (hs : S.IsHermitian) (ht : T.IsHermitian)
    (hu : U.IsHermitian) (a b c : ℝ) :
    (a • S + b • T + c • U).IsHermitian := by
  exact ((hs.smul (by simp [IsSelfAdjoint])).add (ht.smul (by simp [IsSelfAdjoint]))).add
    (hu.smul (by simp [IsSelfAdjoint]))

lemma left_add (A B C : Two) : dotR (A+B) C = dotR A C + dotR B C := by
  rw [dot_comm,dot_add,dot_comm C,dot_comm C]

lemma nullvec (S T U : Two) (hs : S.IsHermitian) (ht : T.IsHermitian)
    (hu : U.IsHermitian) :
    ∃ (a b c : ℝ) (h : Fin r → ℝ),
      miss B d (a • S + b • T + c • U) h ∧ (h ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) := by
  let f : (ℝ × ℝ × ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r+1) → ℝ)) :=
    { toFun := fun ⟨a,b,c,h⟩ =>
        let X := a • S + b • T + c • U
        (dotR X 1 + ∑ i,h i,fun k => dotR X (B k) + ∑ i,h i * d k i)
      map_add' := by
        rintro ⟨a,b,c,h⟩ ⟨e,g,j,t⟩
        apply Prod.ext
        · simp [left_add,QSpur.dot_smul,add_mul,sum_add_distrib]
          <;> ring
        · funext k
          simp [left_add,QSpur.dot_smul,add_mul,sum_add_distrib]
          <;> ring
      map_smul' := by
        rintro x ⟨a,b,c,h⟩
        apply Prod.ext
        · simp [left_add,QSpur.dot_smul,← mul_sum]
          <;> ring
        · funext k
          simp [left_add,QSpur.dot_smul,mul_assoc,← mul_sum]
          <;> ring }
  have ne : ¬Function.Injective f := by
    intro h
    have e := LinearMap.finrank_le_finrank_of_injective h
    simp [Module.finrank_prod] at e
    <;> omega
  rw [injective_iff_map_eq_zero] at ne
  push Not at ne
  obtain ⟨⟨a,b,c,h⟩,hf,hn⟩ := ne
  refine ⟨a,b,c,h,⟨herm_comb _ _ _ hs ht hu _ _ _,congrArg Prod.fst hf,
    fun k => congrFun (congrArg Prod.snd hf) k⟩,?_⟩
  by_contra! g
  exact hn (by simp [g.1,g.2.1,g.2.2.1,g.2.2.2])

lemma coeff {S T : Two} (hn : S*T ≠ T*S) (a b c : ℝ)
    (he : a • S + b • T + c • (1:Two) = 0) : a=0 := by
  have e := congrArg (fun X : Two => X*T - T*X) he
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,sub_self] at e
  have z : a • (S*T-T*S) = 0 := by
    rw [smul_sub]
    convert e using 1
    abel
  exact (smul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hn)

lemma offblock (ha : ∀ k,(B k).IsHermitian)
    (i j : Fin (r+1)) (hn : B i * B j ≠ B j * B i) :
    ∃ (X : Two) (h : Fin r → ℝ), miss B d X h ∧ h ≠ 0 := by
  obtain ⟨a,b,c,h,hm,hne⟩ := nullvec B d _ _ 1 (ha i) (ha j) isHermitian_one
  refine ⟨_,h,hm,?_⟩
  intro eh
  subst h
  let X := a • B i + b • B j + c • (1:Two)
  have hj (k) : dotR X (B k) = 0 := by simpa using hm.2.2 k
  have ht : dotR X 1 = 0 := by simpa using hm.2.1
  have hx : X=0 := by
    by_contra ne
    have p := en_pos X ne
    change 0 < dotR X X at p
    conv at p => rhs; rhs; unfold X
    rw [QSpur.dot_add,QSpur.dot_add,QSpur.dot_smul',QSpur.dot_smul',QSpur.dot_smul',hj i,hj j,ht] at p
    norm_num at p
  have e := coeff hn a b c hx
  have g := coeff (Ne.symm hn) b a c (by rw [add_comm (b • _)]; exact hx)
  have m : c=0 := by
    have ec : c • (1:Two) = 0 := by simpa [X,e,g] using hx
    exact (smul_eq_zero.mp ec).resolve_right one_ne_zero
  simp [e,g,m] at hne

end
end QBlockFrame

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

open QSpur
variable {r : ℕ}
variable (B : Block r) (d : RFamily r)

lemma centered :
    ∃ (X : Two) (h : Fin r → ℝ),
      miss B d X h ∧ dotR X 1 = 0 ∧ (h ≠ 0 ∨ X ≠ 0) := by
  let S : Two := !![1,0;0,-1]
  let T : Two := !![0,1;1,0]
  let U : Two := !![0,I;-I,0]
  have hs : S.IsHermitian := by
    change Sᴴ = S
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have ht : T.IsHermitian := by
    change Tᴴ = T
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have hu : U.IsHermitian := by
    change Uᴴ = U
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
  obtain ⟨a,b,c,h,hm,hn⟩ := nullvec B d _ _ _ hs ht hu
  refine ⟨_,_,hm,?_,?_⟩
  · simp [left_add,dot_smul,tr_re,S,T,U,Matrix.trace,Fin.sum_univ_two]
  · apply or_iff_not_imp_left.mpr
    intro hz he
    have f := congrArg (fun A : Two => (A 0 0).re) he
    have g := congrArg (fun A : Two => (A 0 1).re) he
    have t := congrArg (fun A : Two => (A 0 1).im) he
    simp [S,T,U,Complex.real_smul] at f g t
    simp [hz,f,g,t] at hn

lemma choose_sign (ha : ∀ k,(B k).IsHermitian)
    (i j : Fin (r+1)) (hn : B i * B j ≠ B j * B i) :
    ∃ (X : Two) (h : Fin r → ℝ), miss B d X h ∧ h ≠ 0 ∧ 0 ≤ dotR X 1 := by
  obtain ⟨X,h,⟨hx,ht,he⟩,hh⟩ := offblock B d ha i j hn
  rcases le_total 0 (dotR X 1) with e | e
  · exact ⟨X,h,⟨hx,ht,he⟩,hh,e⟩
  refine ⟨-X,-h,⟨hx.neg,?_,?_⟩,neg_ne_zero.mpr hh,?_⟩
  · simpa [dotR,Matrix.neg_mul,sum_neg_distrib,add_comm] using congrArg Neg.neg ht
  · intro k
    simpa [dotR,Matrix.neg_mul,neg_mul,sum_neg_distrib,add_comm] using congrArg Neg.neg (he k)
  · simpa [dotR,Matrix.neg_mul] using e

lemma squash (ha : ∀ k,(B k).IsHermitian)
    (i j : Fin (r+1)) (hn : B i * B j ≠ B j * B i) :
    ∃ (X : Two) (h : Fin r → ℝ), miss B d X h ∧ h ≠ 0 ∧
      0 ≤ dotR X 1 ∧ (X = 0 ∨ (dotR X 1)^2 < en X) := by
  obtain ⟨Y,h,hy,hh,hpos⟩ := choose_sign B d ha i j hn
  obtain ⟨X,a,hx,h0,hne⟩ := centered B d
  by_cases e : a ≠ 0
  · refine ⟨X,a,hx,e,h0.ge,?_⟩
    by_cases g : X=0
    · exact Or.inl g
    right
    simpa [h0] using en_pos X g
  push Not at e
  subst a
  have ht : ∀ k, dotR X (B k)=0 := fun k => by simpa using hx.2.2 k
  have add (t : ℝ) : miss B d (Y+t • X) h := by
    refine ⟨hy.1.add (hx.1.smul (by simp [IsSelfAdjoint])),?_,?_⟩
    · simpa [left_add,dot_smul,h0] using hy.2.1
    · intro k
      simpa [left_add,dot_smul,ht] using hy.2.2 k
  have hp := en_pos X (hne.resolve_left (by simp))
  let c := dotR Y 1
  let s : ℝ := (c^2+1) / en X + 1
  have pl : 0 < (c^2+1) / en X := by positivity
  have large : c^2 < s^2 * en X := by
    have u : (c^2+1) / en X * en X = c^2+1 := div_mul_cancel₀ _ hp.ne'
    have v : (c^2+1) / en X < s^2 := by unfold s; nlinarith
    linarith [mul_lt_mul_of_pos_right v hp]
  have alt : c^2 < en (Y+s • X) ∨ c^2 < en (Y+(-s) • X) := by
    rw [en_add,en_add,en_smul,en_smul,dot_smul',dot_smul']
    by_contra! u
    nlinarith [en_nn Y]
  obtain ⟨t,hh'⟩ : ∃ t : ℝ,c^2 < en (Y+t • X) := alt.elim
    (fun u => ⟨s,u⟩) (fun u => ⟨-s,u⟩)
  refine ⟨_,h,add t,hh,?_,Or.inr ?_⟩
  · simpa [left_add,dot_smul,h0] using hpos
  · simpa [c,left_add,dot_smul,h0] using hh'

end
end QBlockFrame

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

open QSpur
variable {r : ℕ}
variable (B : Block r) (d : RFamily r)

def dia (u : Fin 2 → ℝ) := Matrix.diagonal (fun i => (u i:ℂ))

lemma diagform (X : Two) (hh : X.IsHermitian) (h : X=0 ∨ (dotR X 1)^2 < en X) :
    ∃ (V : Two) (u : Fin 2 → ℝ), Vᴴ*V = 1 ∧ X = V * dia u * Vᴴ ∧
      dotR X 1 = ∑ i,u i ∧ (u=0 ∨ ∃ i,u i<0) := by
  rcases h with rfl|hp
  · refine ⟨1,0,?_⟩
    simp [dia,dotR]
  let V : Two := hh.eigenvectorUnitary
  let u := hh.eigenvalues
  have hv : Vᴴ*V=1 := by
    simpa [V,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have ev : X=V*dia u*Vᴴ := by
    simpa [V,u,dia,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using hh.spectral_theorem
  have tr : dotR X 1 = ∑ i,u i := by
    rw [tr_re,ev,Matrix.trace_mul_cycle,hv,Matrix.one_mul]
    simp [dia,re_sum]
  have e : en X = (u 0)^2+(u 1)^2 := by
    have e' : X * X = V * (dia u * dia u) * Vᴴ := by
      calc
        _ = V * dia u * (Vᴴ * V) * dia u * Vᴴ := by simp only [ev,Matrix.mul_assoc]
        _ = _ := by rw [hv,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [en,dotR,hh.eq,e',Matrix.trace_mul_cycle,hv,Matrix.one_mul]
    simp [dia,Matrix.diagonal_mul_diagonal,Fin.sum_univ_two,sq]
  refine ⟨V,u,hv,ev,tr,Or.inr ?_⟩
  rw [e,tr,Fin.sum_univ_two] at hp
  by_contra! y
  nlinarith [mul_nonneg (y 0) (y 1)]

def fam (k : Fin (r+1)) : Matrix (SIndex r) (SIndex r) ℂ :=
  Matrix.fromBlocks (B k) 0 0 (Matrix.diagonal fun i => (d k i:ℂ))

lemma hermfam (ha : ∀ i, (B i).IsHermitian) (k : Fin (r+1)) :
    (fam B d k).IsHermitian := by
  change (fam B d k)ᴴ = fam B d k
  simp [fam,fromBlocks_conjTranspose,(ha k).eq]

lemma starshape (k : Fin (r+1)) (b : Fin 2) (i j : SIndex r)
    (hi : i ≠ Sum.inl b) (hj : j ≠ Sum.inl b) (hn : i ≠ j) :
    fam B d k i j = 0 := by
  rcases i with i|i <;> rcases j with j|j
  · fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all
  · simp [fam]
  · simp [fam]
  · simp [fam,Matrix.diagonal_apply,show i ≠ j from fun e => hn (congrArg Sum.inr e)]

lemma im_diag {A : Matrix J J ℂ} (h : A.IsHermitian) (i : J) :
    (A i i).im = 0 := by
  have e : conj (A i i) = A i i := congrFun (congrFun h.eq i) i
  have v := congrArg Complex.im e
  rw [conj_im] at v
  linarith

lemma miss_eq {V : Two} {u : Fin 2 → ℝ} {h : Fin r → ℝ}
    (ha : ∀ k,(B k).IsHermitian)
    (hm : miss B d (V*dia u*Vᴴ) h) (k : Fin (r+1)) :
    obs (fam (fun k => Vᴴ*B k*V) d k) (fun i => ((Sum.elim u h i:ℝ):ℂ)) = 0 := by
  have g : (Vᴴ*B k*V).IsHermitian := by
    change (Vᴴ*B k*V)ᴴ = _
    simp [(ha k).eq,Matrix.mul_assoc]
  have m := hm.2.2 k
  rw [dot_comm,dotR,(ha k).eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle,← Matrix.mul_assoc,dia,traceD] at m
  simp only [obs,dia,re_sum,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at m
  apply Complex.ext
  · simpa [obs,Fintype.sum_sum_type,fam,re_sum,mul_comm] using m
  · simp [obs,Fintype.sum_sum_type,fam,im_sum,im_diag g]

end
end QBlockFrame

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

open QSpur
variable {r : ℕ}
variable (B : Block r) (d : RFamily r)

lemma apply_missing (hr : 2 ≤ r) (ha : ∀ k,(B k).IsHermitian)
    (hg : ∀ i j, (fam B d i * fam B d j).trace = if i=j then 1 else 0)
    (u : Fin 2 → ℝ) (h : Fin r → ℝ) (hh : h ≠ 0)
    (hp : 0 ≤ ∑ i,u i) (ht : (∑ i,u i) + ∑ i,h i = 0)
    (he : ∀ k, obs (fam B d k) (fun i => ((Sum.elim u h i:ℝ):ℂ)) = 0)
    (hl : u = 0 ∨ ∃ i,u i<0) :
    ∃ Q : Matrix (SIndex r) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      qubit_compression_loss (fam B d) Q < 2 / ((r:ℝ)+2) := by
  obtain ⟨k,hk⟩ : ∃ k,h k ≠ 0 := Function.ne_iff.mp hh
  let w : SIndex r → ℝ := Sum.elim u h
  have hw : ∑ i,w i=0 := by simpa [w,Fintype.sum_sum_type] using ht
  rcases hl with e|⟨b,hb⟩
  · let v := fun i => (w i:ℂ)
    have s (j) : supported (fam B d j) v := by
      have t : v (Sum.inl 0)=0 := by simp [v,w,e]
      intro i l hi hl
      exact starshape B d j 0 i l (fun g => hi (g ▸ t)) (fun g => hl (g ▸ t))
    have nz : 0 < total v := by
      refine sum_pos' (fun _ _ => norm_nonneg _) ⟨Sum.inr k,mem_univ _,?_⟩
      simp [v,w,hk]
    have ev : ∑ i,v i = 0 := by simp [v,← ofReal_sum,hw]
    have f (j) : obs (fam B d j) v = obs (fam B d j) 0 := by
      rw [show obs (fam B d j) v = 0 from he j]
      simp [obs]
    have g : (Fintype.card (SIndex r):ℝ) * (∑ _ : SIndex r,normSq 0) < (total v)^2 := by
      simpa using sq_pos_of_pos nz
    simpa [SIndex,add_comm] using certify (fam B d) (hermfam B d ha) hg v 0 s ev f g
  let t := (-u b)⁻¹
  have tpos : 0<t := inv_pos.mpr (neg_pos.mpr hb)
  refine qubit_compression_loss_strict_of_missing_star_diagonal hr
    (fam B d) (hermfam B d ha) hg b (fun j => starshape B d j b) (fun i => t*w i)
    ?_ ?_ ?_ ⟨k,mul_ne_zero tpos.ne' hk⟩ ?_
  · rw [← mul_sum,hw,mul_zero]
  · change (-u b)⁻¹ * u b = -1
    rw [inv_neg,neg_mul,inv_mul_cancel₀ hb.ne]
  · rw [← mul_sum]
    exact mul_nonneg tpos.le hp
  · intro j
    have g : ∑ i, fam B d j i i * (w i:ℂ) = 0 := he j
    simp only [ofReal_mul,mul_left_comm _ (t:ℂ),← mul_sum,g,mul_zero]

lemma lift (hr : 2 ≤ r) (ha : ∀ k,(B k).IsHermitian)
    (hg : ∀ i j, (fam B d i * fam B d j).trace = if i=j then 1 else 0)
    (i j : Fin (r+1)) (hn : B i * B j ≠ B j * B i) :
    ∃ Q : Matrix (SIndex r) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      qubit_compression_loss (fam B d) Q < 2 / ((r:ℝ)+2) := by
  obtain ⟨X,h,hm,hh,hp,he⟩ := squash B d ha i j hn
  obtain ⟨V,u,hv,ev,tr,hu⟩ := diagform X hm.1 he
  let U : Matrix (SIndex r) (SIndex r) ℂ :=
    fromBlocks V 0 0 (1 : Matrix (Fin r) (Fin r) ℂ)
  have un : Uᴴ*U=1 := by
    simp [U,fromBlocks_conjTranspose,fromBlocks_multiply,hv,fromBlocks_one]
  have un' : U*Uᴴ=1 := mul_eq_one_comm.mp un
  let C : Block r := fun k => Vᴴ*B k*V
  have ch (k) : (C k).IsHermitian := by
    change (C k)ᴴ=C k
    simp [C,(ha k).eq,Matrix.mul_assoc]
  have cu (k) : fam C d k = Uᴴ * fam B d k * U := by
    simp [C,U,fam,fromBlocks_conjTranspose,fromBlocks_multiply]
  have cg (k l) : (fam C d k * fam C d l).trace = if k=l then 1 else 0 := by
    have m : fam C d k * fam C d l = Uᴴ * (fam B d k * fam B d l) * U := by
      calc
        _ = Uᴴ * fam B d k * (U * Uᴴ) * fam B d l * U := by simp only [cu,Matrix.mul_assoc]
        _ = _ := by rw [un',Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [m,Matrix.trace_mul_cycle,un',Matrix.one_mul,hg]
  have hs := hm.2.1
  rw [tr] at hs hp
  rw [ev] at hm
  obtain ⟨Q,hq,f⟩ := apply_missing C d hr ch cg u h hh hp hs (miss_eq B d ha hm) hu
  refine ⟨U*Q,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Qᴴ,un,Matrix.mul_one,hq]
  · rw [← qubit_compression_loss_unitary_conj,← show fam C d = _ from funext cu]
    exact f

end
end QBlockFrame

open Matrix in
theorem qubit_compression_loss_strict_one_two_dimensional_block
    {r : ℕ} (hr : 2 ≤ r)
    (B : Fin (r+1) → Matrix (Fin 2) (Fin 2) ℂ)
    (d : Fin (r+1) → Fin r → ℝ)
    (A : Fin (r+1) → Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) ℂ)
    (hb : ∀ i,(B i).IsHermitian)
    (ha : ∀ i, A i = Matrix.fromBlocks (B i) 0 0 (Matrix.diagonal fun j => (d i j:ℂ)))
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hn : ∃ i j, B i * B j ≠ B j * B i) :
    ∃ Q : Matrix (Fin 2 ⊕ Fin r) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      qubit_compression_loss A Q < 2 / ((r:ℝ)+2) := by
  obtain ⟨i,j,e⟩ := hn
  have f : A = QBlockFrame.fam B d := funext ha
  rw [f] at hg ⊢
  exact QBlockFrame.lift B d hr hb hg i j e
