import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousWeakSmoothing
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergJoinFrame
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_cyclic_power

Topic: combinatorics   Node: d73fbe79b543

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Common endpoint construction for powers of failures. See state/campaigns/op_4489_tolerance_additivity/profiles.md.

For any number r ≥ 2 of colors in even dimension d, let the alternating tolerance guarantee at budget t fail on n points. Let m be a multiple of r with d+1 ≤ m ≤ n. For every nonnegative integer a the guarantee fails in dimension ad+d on am+n points at budget at+t.
-/

set_option maxHeartbeats 3900000
namespace CyclicFrame

variable {k l n m : ℕ} {s b : ℝ}

def good (s : ℝ) (X : Fin n → Fin k → ℝ) : Prop :=
  (∀ f : Fin k → Fin n, StrictMono f → 0 ≤ s * Matrix.det (fun i j => X (f j) i)) ∧
  ∃ f : Fin k → Fin n, StrictMono f ∧ 0 < s * Matrix.det (fun i j => X (f j) i)

noncomputable def block (X : Fin n → Fin k → ℝ) (Z : Fin m → Fin l → ℝ) :
    Fin (n+m) → Fin (k+l) → ℝ :=
  Fin.append (fun j => Fin.append (X j) 0) (fun j => Fin.append 0 (Z j))

theorem diag (X : Fin n → Fin k → ℝ) (Z : Fin m → Fin l → ℝ)
    (hX : good s X) (hZ : good b Z) : good (s*b) (block X Z) := by
  classical
  obtain ⟨hxs,f,hf,hfp⟩ := hX
  obtain ⟨hzs,g,hh,hgp⟩ := hZ
  let F : Fin (n+m) → Fin (k+l) → ℝ := Fin.append
    (fun j => Fin.append (X j) 0) (fun j => Fin.append 0 (Z j))
  have hx (j) : F (Fin.castAdd m j) = Fin.append (X j) 0 := by simp [F]
  have hz (j) : F (Fin.natAdd n j) = Fin.append 0 (Z j) := by simp [F]
  have det (u : Fin (k+l) → Fin (n+m)) (hu : StrictMono u) :
    Matrix.det (fun i j => F (u j) i) =
      Matrix.det (fun i j : Fin k => F (u (j.castAdd l)) (i.castAdd l)) *
      Matrix.det (fun i j : Fin l => F (u (j.natAdd k)) (i.natAdd k)) := by
    let M : Matrix (Fin (k+l)) (Fin (k+l)) ℝ := fun i j => F (u j) i
    let A := M.submatrix (Fin.castAdd l) (Fin.castAdd l)
    let B := M.submatrix (Fin.castAdd l) (Fin.natAdd k)
    let C := M.submatrix (Fin.natAdd k) (Fin.castAdd l)
    let D := M.submatrix (Fin.natAdd k) (Fin.natAdd k)
    have e : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B C D := by
      ext i j
      cases i <;> cases j <;> rfl
    change M.det = A.det * D.det
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M,e]
    by_cases h : ∀ j : Fin k, (u (j.castAdd l)).val < n
    · have hC : C = 0 := by
        ext i j
        let w : Fin n := ⟨_,h j⟩
        have he : u (j.castAdd l) = w.castAdd m := Fin.ext rfl
        change F (u (j.castAdd l)) (i.natAdd k) = 0
        simp [he,hx]
      rw [hC,Matrix.det_fromBlocks_zero₂₁]
    · push Not at h
      obtain ⟨j,hj⟩ := h
      have hB : B = 0 := by
        ext i a
        have h' : n ≤ (u (a.natAdd k)).val :=
          hj.trans (hu.monotone (by simp [Fin.le_def]; omega))
        let w : Fin m := ⟨(u (a.natAdd k)).val-n,by omega⟩
        have he : u (a.natAdd k) = w.natAdd n := Fin.ext (by simp [w]; omega)
        change F (u (a.natAdd k)) (i.castAdd l) = 0
        simp [he,hz]
      rw [hB,Matrix.det_fromBlocks_zero₁₂]
  change good (s*b) F
  constructor
  · intro u hu
    rw [det u hu,mul_mul_mul_comm]
    apply mul_nonneg
    · by_cases h : ∀ j : Fin k, (u (j.castAdd l)).val < n
      · let v (j : Fin k) : Fin n := ⟨_,h j⟩
        have hm : StrictMono v := by
          intro i j hij
          exact hu (Fin.strictMono_castAdd l hij)
        have he (j : Fin k) : u (j.castAdd l) = (v j).castAdd m := Fin.ext rfl
        simp only [he,hx,Fin.append_left]
        exact hxs _ hm
      · push Not at h
        obtain ⟨j,hj⟩ := h
        let y : Fin m := ⟨(u (j.castAdd l)).val-n,by omega⟩
        have he : u (j.castAdd l) = y.natAdd n := Fin.ext (by simp [y]; omega)
        let T : Matrix (Fin k) (Fin k) ℝ :=
          fun i a => F (u (a.castAdd l)) (i.castAdd l)
        have hzero : T.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (A := T) j
          (by intro i; simp [T,he,hz])
        exact le_of_eq ((congrArg (s * ·) hzero).trans (mul_zero s)).symm
    · by_cases h : ∀ j : Fin l, n ≤ (u (j.natAdd k)).val
      · let v (j : Fin l) : Fin m := ⟨(u (j.natAdd k)).val-n,by have := h j; omega⟩
        have hm : StrictMono v := by
          intro i j hij
          have hlt := hu (Fin.strictMono_natAdd k hij)
          have := h i
          change (u (i.natAdd k)).val-n < (u (j.natAdd k)).val-n
          omega
        have he (j : Fin l) : u (j.natAdd k) = (v j).natAdd n :=
          Fin.ext (by simp [v]; have := h j; omega)
        simp only [he,hz,Fin.append_right]
        exact hzs _ hm
      · push Not at h
        obtain ⟨j,hj⟩ := h
        let y : Fin n := ⟨_,hj⟩
        have he : u (j.natAdd k) = y.castAdd m := Fin.ext rfl
        let T : Matrix (Fin l) (Fin l) ℝ :=
          fun i a => F (u (a.natAdd k)) (i.natAdd k)
        have hzero : T.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (A := T) j
          (by intro i; simp [T,he,hx])
        exact le_of_eq ((congrArg (b * ·) hzero).trans (mul_zero b)).symm
  · let u := Fin.append (fun i => (f i).castAdd m) (fun i => (g i).natAdd n)
    have hm : StrictMono u := by
      intro i j
      cases i using Fin.addCases <;> cases j using Fin.addCases
      · intro h; simp only [u,Fin.append_left]; exact hf h
      · intro _
        simp [u,Fin.lt_def]; omega
      · intro h
        simp [Fin.lt_def] at h
        omega
      · intro h; simp only [u,Fin.append_right]; exact (Fin.natAdd_lt_natAdd_iff n).mpr (hh ((Fin.natAdd_lt_natAdd_iff k).mp h))
    refine ⟨u,hm,?_⟩
    rw [det u hm,mul_mul_mul_comm]
    simp only [u,Fin.append_left,Fin.append_right,hx,hz]
    exact mul_pos hfp hgp

theorem cast_good {d : ℕ} (e : k=d) (X : Fin n → Fin d → ℝ)
    (h : good s (fun j => X j ∘ Fin.cast e)) : good s X := by
  subst d
  simpa [Function.comp_def] using h

noncomputable def up (X : Fin n → Fin k → ℝ) (h : Fin n → ℝ) (j : Fin n) :
    Fin (k+1) → ℝ := Fin.cons (h j) (X j)

theorem rotate (hk : Even k) (X : Fin n → Fin k → ℝ) (h : Fin n → ℝ) :
    good s (fun j => Fin.snoc (X j) (h j)) ↔ good s (up X h) := by
  have he (f : Fin (k+1) → Fin n) :
      Matrix.det (fun i j => Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) (X (f j)) (h (f j)) i) =
        Matrix.det (fun i j => up X h (f j) i) := by
    let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := fun i j => up X h (f j) i
    have hrot : ((fun i j => Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) (X (f j)) (h (f j)) i) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) =
        M.submatrix (finRotate (k+1)) id := by
      funext i j
      rw [Matrix.submatrix_apply]
      cases i using Fin.lastCases with
      | last => simp [M,up]
      | cast i =>
        have hr : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
        simp [M,up,hr]
    rw [hrot,Matrix.det_permute,sign_finRotate,Nat.add_sub_cancel,hk.neg_one_pow]
    simp [M]
  simp only [good,he]

theorem plus (X : Fin n → Fin k → ℝ) (u v : Fin n → ℝ)
    (hu : good s (up X u)) (hv : good s (up X v)) :
    good s (up X (u+v)) := by
  have he (f : Fin (k+1) → Fin n) :
      s * Matrix.det (fun i j => up X (u+v) (f j) i) =
        s * Matrix.det (fun i j => up X u (f j) i) +
        s * Matrix.det (fun i j => up X v (f j) i) := by
    let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := fun i j => up X u (f j) i
    have e (w : Fin n → ℝ) :
        (fun i j => up X w (f j) i) = M.updateRow 0 (w ∘ f) := by
      funext i j
      rw [Matrix.updateRow_apply]
      cases i using Fin.cases <;> simp [M,up]
    rw [e,e u,e v,show (u+v) ∘ f = u ∘ f + v ∘ f from rfl,
      Matrix.det_updateRow_add,mul_add]
  constructor
  · intro f hf
    rw [he]
    exact add_nonneg (hu.1 f hf) (hv.1 f hf)
  obtain ⟨f,hf,hp⟩ := hu.2
  refine ⟨f,hf,?_⟩
  rw [he]
  exact add_pos_of_pos_of_nonneg hp (hv.1 f hf)

theorem glue (hk : Even k) (hl : Even l) (X : Fin n → Fin k → ℝ) (Z : Fin m → Fin l → ℝ)
    (hX : good s X) (hZ : good b Z) (hU : good s (up X 1)) (hV : good b (up Z 1)) :
    good (s*b) (up (block X Z) 1) := by
  let u := Fin.append (1 : Fin n → ℝ) (0 : Fin m → ℝ)
  let v := Fin.append (0 : Fin n → ℝ) (1 : Fin m → ℝ)
  have hsum : u+v = 1 := by
    funext j
    cases j using Fin.addCases <;> simp [u,v]
  rw [← hsum]
  apply plus
  · apply cast_good (Nat.add_right_comm k 1 l)
    have he : (fun j => up (block X Z) u j ∘ Fin.cast (Nat.add_right_comm k 1 l)) =
        block (up X 1) Z := by
      funext j
      cases j using Fin.addCases with
      | left j => simp [block,u,up,Fin.append_cons]
      | right j =>
        simp only [block,u,Fin.append_right,up,Pi.zero_apply]
        rw [show (0 : Fin (k+1) → ℝ) = Fin.cons 0 (0 : Fin k → ℝ) by
          funext i; cases i using Fin.cases <;> simp, Fin.append_cons]
    rw [he]
    exact diag _ _ hU hZ
  · apply (rotate (hk.add hl) _ _).mp
    have he : (fun j => Fin.snoc (block X Z j) (v j)) =
        block X (fun j => Fin.snoc (Z j) (1:ℝ)) := by
      funext j
      cases j using Fin.addCases with
      | left j =>
        simp only [block,v,Fin.append_left,Pi.zero_apply]
        rw [show (0 : Fin (l+1) → ℝ) = Fin.snoc (0 : Fin l → ℝ) 0 by
          funext i; cases i using Fin.lastCases <;> simp, Fin.append_snoc]
      | right j => simp [block,v,Fin.append_snoc]
    rw [he]
    exact diag _ _ hX ((rotate hl _ _).mpr hV)

end CyclicFrame

namespace CyclicFrame
variable {d n : ℕ} {s : ℝ}

theorem center (hn : d+1 ≤ n) (p : Fin n → Fin d → ℝ)
    (z : Fin n) (hz : z.val = 0)
    (hs : ∀ f : Fin (d+1) → Fin n, StrictMono f →
      0 < s * Matrix.det (fun i j => Matrix.vecCons 1 (p (f j)) i)) :
    good s (fun j => p j - p z) ∧ good s (up (fun j => p j - p z) 1) := by
  let X (j : Fin n) := p j - p z
  have ht (f : Fin (d+1) → Fin n) (hf : StrictMono f) :
      0 < s * Matrix.det (fun i j => up X 1 (f j) i) := by
    have he : Matrix.det (fun i j => up X 1 (f j) i) =
        Matrix.det (fun i j => Matrix.vecCons 1 (p (f j)) i) := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_const
        (Fin.cons (0:ℝ) (fun i => -p z i)) 0 (by simp)
      intro i j
      cases i using Fin.cases <;> simp [up,X,sub_eq_add_neg]
    rw [he]
    exact hs f hf
  refine ⟨?_,fun f hf => (ht f hf).le,_,Fin.strictMono_castLE hn,
    ht _ (Fin.strictMono_castLE hn)⟩
  have om (f : Fin d → Fin n) (hf : StrictMono f) (h : ∀ j, z < f j) :
      0 < s * Matrix.det (fun i j => X (f j) i) := by
    let g : Fin (d+1) → Fin n := Fin.cons z f
    have hm : StrictMono g := by
      intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g] at hij ⊢
      · exact h _
      · exact hf hij
    let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => up X 1 (g j) i
    have he : M.det = Matrix.det (fun i j => X (f j) i) := by
      rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
      · simp [M,Matrix.submatrix,up,g]
        rfl
      · intro i _ hi
        cases i using Fin.cases <;> simp [M,up,g,X] at *
      · simp
    have H : 0 < s * M.det := ht _ hm
    rw [he] at H
    exact H
  constructor
  · intro f hf
    by_cases h : ∀ j, z < f j
    · exact (om f hf h).le
    push Not at h
    obtain ⟨j,hj⟩ := h
    have he : f j = z := Fin.ext (by omega)
    have hzero : Matrix.det (fun i l => X (f l) i) = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j (by intro i; simp [he,X])
    change 0 ≤ s * Matrix.det (fun i l => X (f l) i)
    rw [hzero,mul_zero]
  · let f := Fin.castLE hn ∘ (Fin.succ : Fin d → Fin (d+1))
    have hm : StrictMono f := (Fin.strictMono_castLE hn).comp Fin.strictMono_succ
    exact ⟨f,hm,om f hm (fun i => by simp [Fin.lt_def,f,hz])⟩

end CyclicFrame

namespace CyclicFrame
variable {d k l n m r t w : ℕ}

def family (P : ℕ → (Fin d → ℝ) → Prop) (k t n : ℕ) : Prop :=
  ∃ (X : Fin n → Fin k → ℝ) (s : ℝ) (A : (Fin k → ℝ) →L[ℝ] (Fin d → ℝ))
    (Y : Finset (Fin n)), good s X ∧ good s (up X 1) ∧ Y.card ≤ t ∧
    ∀ j, j ∉ Y → P j.val (A (X j))

theorem join (hk : Even k) (hl : Even l) (P : ℕ → (Fin d → ℝ) → Prop)
    (per : ∀ (j : ℕ) x, P j x → P (n+j) x)
    (a : family P k t n) (b : family P l w m) : family P (k+l) (t+w) (n+m) := by
  classical
  obtain ⟨X,s,A,Y,hx,hu,hy,hg⟩ := a
  obtain ⟨Z,b,B,V,hz,hv,hV,hb⟩ := b
  let fst : (Fin (k+l) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castAdd l)
  let snd : (Fin (k+l) → ℝ) →L[ℝ] (Fin l → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.natAdd k)
  let W := Y.image (Fin.castAdd m) ∪ V.image (Fin.natAdd n)
  refine ⟨block X Z,s*b,(A.comp fst)+(B.comp snd),W,diag X Z hx hz,
    glue hk hl X Z hx hz hu hv,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hy)
      (Finset.card_image_le.trans hV))
  intro j hj
  cases j using Fin.addCases with
  | left j =>
    have ex : fst (block X Z (j.castAdd m)) = X j := by ext; simp [fst,block]
    have ez : snd (block X Z (j.castAdd m)) = 0 := by ext; simp [snd,block]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ex,ez,map_zero,add_zero]
    exact hg j (fun h => hj (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,h,rfl⟩)))
  | right j =>
    have ex : fst (block X Z (j.natAdd n)) = 0 := by ext; simp [fst,block]
    have ez : snd (block X Z (j.natAdd n)) = Z j := by ext; simp [snd,block]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ex,ez,map_zero,zero_add]
    exact per _ _ (hb j (fun h => hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,h,rfl⟩))))

end CyclicFrame

open CyclicFrame

/-- For any number r ≥ 2 of colors in even dimension d, let the alternating tolerance guarantee at budget t fail on n points. Let m be a multiple of r with d+1 ≤ m ≤ n. For every nonnegative integer a the guarantee fails in dimension ad+d on am+n points at budget at+t. -/
theorem alternating_tverberg_cyclic_power {d n r t m : ℕ}
    (hr : 2 ≤ r) (hd : Even d) (hm : d+1 ≤ m) (hdiv : r ∣ m) (hmn : m ≤ n)
    (h : ¬ alternating_tverberg_tolerant d r t n) (a : ℕ) :
    ¬ alternating_tverberg_tolerant (a*d+d) r (a*t+t) (a*m+n) := by
  classical
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr h
  let z : Fin n := ⟨0,by omega⟩
  let P (k : ℕ) (x : Fin d → ℝ) := ∀ i : Fin r, k%r=i.val → b i < L i (x + p z)
  have hor : ∃ s : ℝ, ∀ f : Fin (d+1) → Fin n, StrictMono f →
      0 < s * Matrix.det (fun i j => Matrix.vecCons 1 (p (f j)) i) := by
    rcases hp with hp|hp
    · refine ⟨1,fun f hf => ?_⟩
      rw [one_mul]
      exact hp (OrderEmbedding.ofStrictMono f hf)
    · refine ⟨-1,fun f hf => ?_⟩
      rw [neg_one_mul,neg_pos]
      exact hp (OrderEmbedding.ofStrictMono f hf)
  obtain ⟨s,hs⟩ := hor
  have start (k : ℕ) (hk : d+1 ≤ k) (hle : k ≤ n) : family P d t k := by
    let f := Fin.castLE hle
    let q := p ∘ f
    let v : Fin k := ⟨0,by omega⟩
    have hq := center (s:=s) hk q v rfl
      (fun g hg => hs _ ((Fin.strictMono_castLE hle).comp hg))
    let V := Finset.univ.filter fun j : Fin k => f j ∈ Y
    refine ⟨_,s,ContinuousLinearMap.id ℝ _,V,hq.1,hq.2,?_,?_⟩
    · have hin : V.image f ⊆ Y := by
        intro l hl
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
        exact (Finset.mem_filter.mp hj).2
      rw [← Finset.card_image_of_injective V (Fin.strictMono_castLE hle).injective]
      exact (Finset.card_le_card hin).trans hY
    · intro j hj i heq
      have hy : f j ∉ Y := fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      have h0 : q v = p z := rfl
      change b i < L i (q j - q v + p z)
      rw [h0,sub_add_cancel]
      exact hg _ _ heq hy
  have rep : family P (a*d+d) (a*t+t) (a*m+n) := by
    induction a with
    | zero => simpa using start n (hm.trans hmn) le_rfl
    | succ a ih =>
      rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,
        show a*d+d+d=d+(a*d+d) by omega,
        show a*t+t+t=t+(a*t+t) by omega,
        show a*m+m+n=m+(a*m+n) by omega]
      refine join hd ((hd.mul_left a).add hd) P ?_ (start m hm hmn) ih
      intro k x hx i hi
      apply hx i
      simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv] using hi
  obtain ⟨X,u,A,V,_,hu,hV,hpass⟩ := rep
  let U (j : Fin (a*m+n)) := ⋂ i : Fin r,
    if j.val%r=i.val ∧ j ∉ V then {x | b i < L i (A x + p z)} else Set.univ
  have ho (j) : IsOpen (U j) := by
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_univ
  have hx (j) : X j ∈ U j := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · rename_i hj
      exact hpass j hj.2 i hj.1
    · exact Set.mem_univ _
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_weak_smoothing X u hu.1 hu.2 U ho hx
  intro good
  obtain ⟨x,hx⟩ := good q hq V hV
  obtain ⟨i,hi⟩ := he (A x + p z)
  apply hi.not_gt
  let H := {x | b i - L i (p z) < (L i).comp A x}
  have hc : Convex ℝ H := convex_halfSpace_gt ((L i).comp A).toLinearMap.isLinear _
  have hm : x ∈ H := by
    refine convexHull_min ?_ hc (Set.mem_iInter.mp hx i)
    rintro _ ⟨j,⟨hj,hy⟩,rfl⟩
    have e := Set.mem_iInter.mp (hU j) i
    rw [if_pos ⟨hj,hy⟩] at e
    change b i < L i (A (q j) + p z) at e
    rw [map_add] at e
    exact sub_lt_iff_lt_add.mpr e
  rw [map_add]
  exact sub_lt_iff_lt_add.mp hm
