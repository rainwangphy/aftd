import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.PerfectCradleArithmeticGeometricBound
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# perfect_cradle_reference_rounding

Topic: classical_mechanics   Node: 89a9db55638f

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. The inverse spectral construction in arXiv:2008.01685 allows a choice of odd gaps. This gives a quantitative transfer to odd gaps from an arbitrary sufficiently separated reference with prescribed contrast. Experiment 61593 suggested the cumulative rounding scheme. The stability estimates checked in doi:10.1137/S0895479802410098 and doi:10.1016/j.laa.2004.08.031 concern tridiagonal recurrence coefficients. The estimate here controls the maximum ratios of both physical component types. It leaves the construction of good reference chains and the dependence on length open.

Let n≥1, D odd and L be natural numbers. Let u,m be real lists of length n+1, k of length n. Assume m,k are each invariant under reversal and assume spectral data V of type CradleCuts.Spectral (fun i => u i ^ 2) m k for these masses and springs. Suppose u₀=0, G≥3200 and every adjacent difference uᵢ₊₁−uᵢ lies in [G+4,D−4]. For real 0<t≤1 and R≥0 assume the contrast of (m,k) is at most R, (nD)²≤t·2^L and t(n+1)((1+1280/G)^(6(2(L+1)+1)) R)≤1. Then there exist masses M and springs K satisfying is_odd_gap_symmetric_spring_chain n D M K and spring_chain_contrast M K ≤ (1+1280/G)^(12(2(L+1)+1)) R.
-/

namespace CradleScale
open Finset
open CradleCuts hiding P
noncomputable section
variable {n D : ℕ} {u v : Vec n} {G : ℝ}

theorem prev (i : Fin n) : Iio i.succ = pre i.castSucc := by
  ext j
  rw [mem_Iio,mem]
  change j.val < i.val+1 ↔ j.val ≤ i.val
  omega

theorem pieces (u v : Vec n)
    (h : ∀ i, |∑ j ∈ pre i, (v j-u j)| ≤ 1) :
    smallSums u v := by
  have h' (i : Fin (n+1)) : |∑ j ∈ Iio i, (v j-u j)| ≤ 1 := by
    cases i using Fin.cases with
    | zero =>
      have e : Iio (0:Fin (n+1)) = ∅ := by
        ext j;simp [not_lt.mpr (Fin.zero_le j)]
      simp [e]
    | succ i => rw [prev];exact h _
  intro S c
  rcases S.eq_empty_or_nonempty with a|a
  · simp [a]
  let i := S.min' a
  let j := S.max' a
  have ix : i ∈ S := min'_mem _ _
  have jx : j ∈ S := max'_mem _ _
  have m : i ≤ j := min'_le _ _ jx
  have eq : pre j = Iio i ∪ S := by
    ext r
    rw [mem,mem_union,mem_Iio]
    exact ⟨fun q => (lt_or_ge r i).imp_right (fun l => c i ix j jx r l q),
      fun z => z.elim (fun d => d.le.trans m) (fun e => le_max' _ _ e)⟩
  have d : Disjoint (Iio i) S := disjoint_left.mpr fun r l k =>
    (mem_Iio.mp l).not_ge (min'_le _ _ k)
  have p := h j
  rw [eq,sum_union d] at p
  obtain ⟨p1,p2⟩ := abs_le.mp p
  obtain ⟨r1,r2⟩ := abs_le.mp (h' i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def sign (j : Fin (n+1)) := (-1:ℝ)^j.val

theorem paired_round (h0 : u 0=0) (odd : Odd D) (pg : 3200 ≤ G)
    (bounds : ∀ i : Fin n, G+4 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ (D:ℝ)-4) :
    ∃ f v : Vec n, f 0=0 ∧ v 0=0 ∧
      (∀ i : Fin n, ∃ r : ℕ, Odd r ∧ r ≤ D ∧ f i.succ - f i.castSucc = r) ∧
      (∀ i, sign i = 1 → u i = v i) ∧ (∀ i, sign i = -1 → v i = f i) ∧
      smallSums u v ∧ smallSums v f ∧
      (∀ i, |f i-u i| ≤ 2) ∧ (∀ i, |v i-u i| ≤ 2) := by
  classical
  let Q := fun (i : Fin n) (a : ℝ × (ℝ → ℝ)) => u i.succ-a.1-a.2 (sign i.succ)-1
  let good := fun i a (r : ℕ) => Odd r ∧ r ≤ D ∧ Q i a ≤ r ∧ (r:ℝ) ≤ Q i a+2
  let inc := fun i a => if e : ∃ r, good i a r then e.choose else D
  let step := fun i (a : ℝ × (ℝ → ℝ)) =>
    (a.1+inc i a,fun s : ℝ => a.2 s +
      if sign i.succ = s then a.1+inc i a-u i.succ else 0)
  let t := fun i : Fin (n+1) =>
    Fin.induction (motive:=fun _ => ℝ × (ℝ → ℝ)) (0,fun _ => 0) step i
  let f : Vec n := fun i => (t i).1
  let d := fun i => (t i).2
  have start : t 0 = (0,fun _ => 0) := by simp [t]
  have go (i : Fin n) : t i.succ = step i (t i.castSucc) := by simp [t]
  have fs (i : Fin n) : f i.succ = f i.castSucc + inc i (t i.castSucc) := by
    unfold f;rw [go]
  have ds (i : Fin n) (s : ℝ) : d i.succ s = d i.castSucc s +
      if sign i.succ=s then f i.succ-u i.succ else 0 := by
    rw [fs];unfold d;rw [go]
  have z : f 0=0 := by simp [f,start]
  have ok (i) : |f i-u i| ≤ 2 ∧ (∀ s, |d i s| ≤ 1) := by
    induction i using Fin.induction with
    | zero => simp [z,h0,d,start]
    | succ i ih =>
      obtain ⟨p1,p2⟩ := abs_le.mp ih.1
      obtain ⟨r1,r2⟩ := abs_le.mp (ih.2 (sign i.succ))
      obtain ⟨l,v⟩ := bounds i
      have e : Q i (t i.castSucc) = u i.succ-f i.castSucc-d i.castSucc (sign i.succ)-1 := rfl
      have a : ∃ r, good i (t i.castSucc) r := CradleMean.next_odd odd _ (by linarith) (by linarith)
      have b : good i (t i.castSucc) (inc i (t i.castSucc)) := by
        unfold inc;rw [dif_pos a];exact a.choose_spec
      obtain ⟨_,_,x,y⟩ := b
      have w := fs i
      constructor
      · rw [abs_le];constructor <;> linarith
      · intro s
        rw [ds];split
        · next h => rw [←h,abs_le];constructor <;> linarith
        · simpa using ih.2 s
  have ps (s : ℝ) (i) :
      (∑ j ∈ pre i, if sign j=s then f j-u j else 0) = d i s := by
    induction i using Fin.induction with
    | zero =>
      have a : pre (0:Fin (n+1)) = {0} := by ext; simp [pre]
      simp [a,z,h0,d,start]
    | succ i ih =>
      have a : pre i.succ = insert i.succ (pre i.castSucc) := by
        rw [←prev]
        ext j;rw [mem,mem_insert,mem_Iio]
        exact le_iff_eq_or_lt
      rw [a,sum_insert (by rw [←prev];simp),ih,ds,add_comm]
  let v := fun i => if sign i = -1 then f i else u i
  have vf (i) (a : sign i = -1) : v i = f i := if_pos a
  have uv (i) (a : sign i = 1) : u i = v i := by norm_num [v,a]
  refine ⟨f,v,z,by simp [v,z,h0],?_,uv,vf,pieces _ _ ?_,pieces _ _ ?_,fun i => (ok i).1,?_⟩
  · intro i
    have l : Odd (inc i (t i.castSucc)) ∧ inc i (t i.castSucc) ≤ D := by
      unfold inc;split
      · next h => exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
      exact ⟨odd,le_rfl⟩
    exact ⟨_,l.1,l.2,by rw [fs];ring⟩
  · intro i
    have e (j) : v j-u j = if sign j = -1 then f j-u j else 0 := by
      unfold v;split <;> simp
    simp_rw [e,ps]
    exact (ok i).2 _
  · intro i
    have e (j) : f j-v j = if sign j = 1 then f j-u j else 0 := by
      have s : sign j^2 = 1 := by unfold sign;rw [←pow_mul,mul_comm,pow_mul];norm_num
      rcases sq_eq_one_iff.mp s with q|q <;> norm_num [v,q]
    simp_rw [e,ps]
    exact (ok i).2 _
  · intro i
    unfold v;split
    · exact (ok i).1
    · simp

theorem separated (pg : 3200 ≤ G)
    (bounds : ∀ i : Fin n, G+4 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ (D:ℝ)-4)
    (near : ∀ i, |v i-u i| ≤ 2) :
    (∀ i j, i < j → G ≤ v j-v i) ∧ ∀ i : Fin n, v i.succ-v i.castSucc ≤ D := by
  have a (i : Fin n) : G ≤ v i.succ-v i.castSucc ∧ v i.succ-v i.castSucc ≤ D := by
    obtain ⟨f,g⟩ := bounds i
    obtain ⟨l,r⟩ := abs_le.mp (near i.castSucc)
    obtain ⟨p,q⟩ := abs_le.mp (near i.succ)
    constructor <;> linarith
  have mv : StrictMono v := by
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => sub_pos.mp (by linarith [(a i).1])
  refine ⟨?_,fun i => (a i).2⟩
  intro i j l
  cases j using Fin.cases with
  | zero => exact False.elim (l.not_ge (Fin.zero_le _))
  | succ j =>
    have e : i ≤ j.castSucc := by
      change i.val < j.val+1 at l
      change i.val ≤ j.val
      omega
    linarith [(a j).1,mv.monotone e]


theorem box (h0 : v 0=0) (pg : 3200 ≤ G)
    (b : (∀ i j, i < j → G ≤ v j-v i) ∧ ∀ i : Fin n, v i.succ-v i.castSucc ≤ D) :
    StrictMono (fun i => v i^2) ∧ ∀ i, v i^2 ≤ ((n:ℝ)*D)^2 := by
  have mv : StrictMono v := fun i j l => sub_pos.mp (by linarith [b.1 i j l])
  have p (i) : 0 ≤ v i := h0 ▸ mv.monotone (Fin.zero_le i)
  refine ⟨fun i j l => (sq_lt_sq₀ (p i) (p j)).mpr (mv l),?_⟩
  have q (i : Fin (n+1)) : v i ≤ (i.val:ℝ)*D := by
    induction i using Fin.induction with
    | zero => simp [h0]
    | succ i ih =>
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
      linarith [b.2 i]
  intro i
  apply pow_le_pow_left₀ (p i)
  exact (q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (by positivity))

theorem fraction {x m : Vec n} {k : Fin n → ℝ} {t R : ℝ}
    (V : Spectral x m k) (old : spring_chain_contrast m k ≤ R)
    (pt : 0 < t) (small : t*(((n:ℝ)+1)*R) ≤ 1) (i) : t ≤ V.p 0*m i := by
  have a : (∑ j, m j)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at old
  have h : (∑ j, m j) ≤ ((n:ℝ)+1)*(R*m i) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _ => old.1 j i)
  have u : t*(∑ j, m j) ≤ m i := by
    linarith only [mul_le_mul_of_nonneg_left h pt.le,mul_le_mul_of_nonneg_right small (V.hm i).le]
  linarith only [congrArg (fun r : ℝ => t*r) a,mul_le_mul_of_nonneg_right u (V.pp 0).le]

end
end CradleScale

theorem perfect_cradle_reference_rounding {n D L : ℕ} (hn : 0<n) (odd : Odd D)
    {u m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {t G R : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k) (h0 : u 0=0)
    (mm : ∀ i, m i.rev=m i) (km : ∀ i, k i.rev=k i) (pg : 3200 ≤ G)
    (bounds : ∀ i : Fin n, G+4 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ (D:ℝ)-4)
    (pt : 0<t) (ut : t≤1) (box : ((n:ℝ)*D)^2 ≤ t*2^L)
    (pr : 0≤R) (old : spring_chain_contrast m k ≤ R)
    (small : t*(((n:ℝ)+1)*((1+1280/G)^(6*(2*(L+1)+1))*R)) ≤ 1) :
    ∃ (M : Fin (n+1) → ℝ) (K : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D M K ∧
      spring_chain_contrast M K ≤ (1+1280/G)^(12*(2*(L+1)+1))*R := by
  let B := (1+1280/G)^(6*(2*(L+1)+1))
  have gp : 0 < G := by linarith
  have bp : 1 ≤ B := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have br : R ≤ B*R := le_mul_of_one_le_left pr bp
  have t0 : t*(((n:ℝ)+1)*R) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left br (by positivity)) pt.le) small
  obtain ⟨f,v,f0,v0,gaps,uv,vf,s1,s2,fn',vn⟩ := CradleScale.paired_round h0 odd pg bounds
  have sep0 := CradleScale.separated (v:=u) pg bounds (by simp)
  have sep1 := CradleScale.separated pg bounds vn
  have sep2 := CradleScale.separated pg bounds fn'
  obtain ⟨_,bu⟩ := CradleScale.box h0 pg sep0
  obtain ⟨hv,bv⟩ := CradleScale.box v0 pg sep1
  obtain ⟨hf,_⟩ := CradleScale.box f0 pg sep2
  let y := fun i => v i^2
  let z := fun i => f i^2
  have y0 : y 0=0 := by simp [y,v0]
  have z0 : z 0=0 := by simp [z,f0]
  obtain ⟨ma,ka,ha,hb,hc,hd,he⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - y j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum y y0 hv⟩
  obtain ⟨W⟩ := CradleCuts.makeSpectral y0 hv.injective ha hb hc hd he
  have mid : spring_chain_contrast ma ka ≤ B*R :=
    spring_chain_discrepancy_stability hn (s:=1) V W h0 v0 pg sep0.1 sep1.1 mm hc km hd
      (fun i => (bu i).trans box) pt ut (CradleScale.fraction V old pt t0) (by norm_num) uv s1 pr old
  obtain ⟨M,K,a,b,c,d,e⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - z j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum z z0 hf⟩
  obtain ⟨U⟩ := CradleCuts.makeSpectral z0 hf.injective a b c d e
  refine ⟨M,K,⟨a,b,c,d,f,f0,e,gaps⟩,?_⟩
  have bound : spring_chain_contrast M K ≤ B*(B*R) :=
    spring_chain_discrepancy_stability hn (s:=-1) W U v0 f0 pg sep1.1 sep2.1 hc c hd d
      (fun i => (bv i).trans box) pt ut (CradleScale.fraction W mid pt small) (by norm_num) vf s2 (pr.trans br) mid
  unfold B at bound
  rw [←mul_assoc,←pow_add,←add_mul] at bound
  exact bound
