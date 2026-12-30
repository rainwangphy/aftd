import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeScoreCrossing
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeContinuousScores
import AFTD.Kb.GameTheoryEconomics.NecklaceAdditiveShares
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts

/-!
# necklace_one_continuous_score

Topic: fair_division   Node: 71721c4ea33f

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Section 6.2. Compare arXiv:2608.04340 Theorem 3(1) at prime powers and arXiv:2009.09862 for one score on a segment. Adapts the separation method of arXiv:1804.03057 Section 4.

For n ordered beads and any positive integer t, let k real weight functions on the beads and one continuous real-valued function f on real n-vectors be given. There is a nonnegative t by n matrix y whose columns sum to one, such that each weighted sum over a row with one of the k weights is equal across all rows and f takes the same value on all rows. Every assignment of each bead b to a recipient i with y(i,b)>0 uses at most (t−1)(k+1) adjacent transitions on the open line. The weights may be signed and k may be zero.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 5000
namespace NeckPath
open Finset Metric Set
noncomputable section
variable {n k p t : ℕ}
abbrev D (n : ℕ) := (Fin n → ℝ) × ℝ
def signs (f : D n → ℝ) := (∀ z, f (z,-1) ≤ -1) ∧ ∀ z, 1 ≤ f (z,1)

lemma separator (Z : Set (D n)) (hZ : IsClosed Z)
    (bottom : ∀ z, (z,(-1:ℝ)) ∉ Z) (top : ∀ z, (z,(1:ℝ)) ∉ Z)
    (stop : ∀ a b, ¬JoinedIn (Zᶜ) (a,(-1:ℝ)) (b,(1:ℝ))) :
    ∃ f : D n → ℝ, Continuous f ∧ signs f ∧ ∀ x, f x = 0 → x ∈ Z := by
  let U : Set (D n) := {x | ∃ a, JoinedIn (Zᶜ) (a,-1) x}
  let V := Zᶜ ∩ Uᶜ
  have hu (z) : (z,(-1:ℝ)) ∈ U := ⟨z,JoinedIn.refl (bottom z)⟩
  have hv (z) : (z,(1:ℝ)) ∈ V := ⟨top z,fun ⟨a,h⟩ => stop _ _ h⟩
  have ou : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨a,h⟩
    exact Filter.mem_of_superset ((hZ.isOpen_compl.pathComponentIn (a,-1)).mem_nhds h)
      (fun y hy => ⟨a,hy⟩)
  have ov : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hn⟩
    refine Filter.mem_of_superset ((hZ.isOpen_compl.pathComponentIn x).mem_nhds
      (show x ∈ pathComponentIn (Zᶜ) x from JoinedIn.refl hx)) ?_
    intro y hy
    change JoinedIn (Zᶜ) x y at hy
    exact ⟨hy.target_mem,fun ⟨a,h⟩ => hn ⟨a,h.trans hy.symm⟩⟩
  have nU : (Uᶜ).Nonempty := ⟨(0,1),(hv 0).2⟩
  have nV : (Vᶜ).Nonempty := ⟨(0,-1),fun h => h.2 (hu _)⟩
  let g := fun x => infDist x (Vᶜ) - infDist x (Uᶜ)
  have cg : Continuous g := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have neg (x) (h : x ∈ U) : g x < 0 := by
    have hp := (ou.isClosed_compl.notMem_iff_infDist_pos nU).mp (show x ∉ Uᶜ from fun e => e h)
    have hn : x ∈ Vᶜ := fun e => e.2 h
    simpa [g,infDist_zero_of_mem hn] using hp
  have pos (x) (h : x ∈ V) : 0 < g x := by
    have hp := (ov.isClosed_compl.notMem_iff_infDist_pos nV).mp (show x ∉ Vᶜ from fun e => e h)
    simpa [g,infDist_zero_of_mem h.2] using hp
  let r := fun z => min (-g (z,-1)) (g (z,1))
  have cr : Continuous r := by unfold r; fun_prop
  have hr (z) : 0 < r z := lt_min (neg_pos.mpr (neg _ (hu z))) (pos _ (hv z))
  refine ⟨fun x => g x / r x.1, cg.div (cr.comp continuous_fst) (fun x => (hr x.1).ne'),⟨?_,?_⟩,?_⟩
  · intro z
    exact (div_le_iff₀ (hr z)).mpr (by linarith [show r z ≤ -g (z,-1) from min_le_left _ _])
  · intro z
    exact (le_div_iff₀ (hr z)).mpr (by simpa using (show r z ≤ g (z,1) from min_le_right _ _))
  · intro x h
    have hx := (div_eq_zero_iff.mp h).resolve_right (hr x.1).ne'
    by_contra he
    by_cases u : x ∈ U
    · exact (neg _ u).ne hx
    · exact (pos _ ⟨he,u⟩).ne' hx

def split (p k n : ℕ) := NeckGrid.space n p ((p-1)*(k+1))

def setOfZeros (p : ℕ) (w : Fin k → Fin n → ℝ) (f : D n → ℝ) : Set (D n) :=
  {v | ∃ y ∈ split p k n,
    (∀ i, f (v.1 * y i,v.2) = 0) ∧
    (∀ a i j, ∑ r, w a r * (v.1 r * y i r) = ∑ r, w a r * (v.1 r * y j r))}

lemma closed [NeZero p] (w : Fin k → Fin n → ℝ) (f : D n → ℝ) (cf : Continuous f) :
    IsClosed (setOfZeros p w f) := by
  let K := split p k n
  have ck : IsCompact K := NeckGrid.compact
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let V : Set (D n × K) := {z | ∀ i, f (z.1.1 * z.2.val i,z.1.2) = 0}
  let W : Set (D n × K) := {z | ∀ (a : Fin k) (i j : Fin p),
    ∑ r, w a r * (z.1.1 r * z.2.val i r) = ∑ r, w a r * (z.1.1 r * z.2.val j r)}
  have hy (i : Fin p) : Continuous (fun z : D n × K => z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hz : Continuous (fun z : D n × K => z.1.1) := continuous_fst.fst
  have cv : IsClosed V := by
    unfold V
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (cf.comp ((hz.mul (hy i)).prodMk continuous_fst.snd)) continuous_const
  have cw : IsClosed W := by
    unfold W
    simp only [Set.setOf_forall]
    have cc (a : Fin k) (i : Fin p) : Continuous (fun z : D n × K =>
        ∑ r, w a r * (z.1.1 r * z.2.val i r)) :=
      continuous_finsetSum _ fun r _ => continuous_const.mul
        (((continuous_apply r).comp hz).mul ((continuous_apply r).comp (hy i)))
    exact isClosed_iInter fun a => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (cc a i) (cc a j)
  have eq : setOfZeros p w f = Prod.fst '' (V ∩ W) := by
    ext v
    constructor
    · rintro ⟨y,hy,hf,he⟩
      exact ⟨(v,⟨y,hy⟩),⟨hf,he⟩,rfl⟩
    · rintro ⟨⟨z,y⟩,⟨hf,he⟩,rfl⟩
      exact ⟨y.val,y.property,hf,he⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (cv.inter cw)


lemma step {p : ℕ} [NeZero p] [Fact p.Prime]
    (w : Fin k → Fin n → ℝ) (f : D n → ℝ) (cf : Continuous f) (sf : signs f) :
    ∃ g : D n → ℝ, Continuous g ∧ signs g ∧ ∀ v, g v = 0 → v ∈ setOfZeros p w f := by
  apply separator _ (closed (p:=p) w f cf)
  · rintro z ⟨y,_,e,_⟩
    have h := sf.1 (z * y 0)
    have h' : f (z * y 0,-1) = 0 := e 0
    linarith
  · rintro z ⟨y,_,e,_⟩
    have h := sf.2 (z * y 0)
    have h' : f (z * y 0,1) = 0 := e 0
    linarith
  · intro a b h
    let u := h.somePath
    let C : ℝ → D n := u.extend
    have cu : Continuous C := u.continuous_extend
    let F (v : ℝ × (Fin n → ℝ)) := f ((C v.1).1 * v.2,(C v.1).2)
    let G (i : Fin k) (v : ℝ × (Fin n → ℝ)) :=
      ∑ j, w i j * ((C v.1).1 j * v.2 j)
    let L : Fin (k+1) → ℝ × (Fin n → ℝ) → ℝ := Fin.cons F G
    have cl (i) : Continuous (L i) := by
      cases i using Fin.cases with
      | zero => simpa [L] using (show Continuous F by unfold F; fun_prop)
      | succ i => simpa [L] using (show Continuous (G i) by unfold G; fun_prop)
    have h0 (y) : L 0 (0,y) ≤ -1 := by
      simpa [L,F,C,Path.extend_zero] using sf.1 (a*y)
    have h1 (y) : 1 ≤ L 0 (1,y) := by
      simpa [L,F,C,Path.extend_one] using sf.2 (b*y)
    obtain ⟨r,x,hr,px,hx,eq,zero,cost⟩ := necklace_prime_score_crossing (p:=p) L cl h0 h1
    have bx : x ∈ Set.Icc (0 : Fin p → Fin n → ℝ) 1 := by
      refine ⟨px,fun i j => ?_⟩
      exact (single_le_sum (fun l _ => px l j) (mem_univ i)).trans_eq (hx j)
    have hv : C r ∉ setOfZeros p w f := by
      unfold C
      rw [Path.extend_apply _ hr]
      exact h.somePath_mem _
    apply hv
    refine ⟨x,⟨⟨bx,hx⟩,cost⟩,?_,?_⟩
    · simpa [L,F] using zero
    · intro i j l
      simpa [L,G] using eq i.succ j l

def common (w : Fin k → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (t : ℕ) (z : D n) :=
  ∃ y ∈ split t k n, (∀ i, f (z.1 * y i) = z.2) ∧
    ∀ a i j, ∑ r, w a r * (z.1 r * y i r) = ∑ r, w a r * (z.1 r * y j r)


lemma combine (ht : 0 < t) (hp : 0 < p)
    (w : Fin k → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (v : D n)
    (x : Fin t → Fin n → ℝ) (hx : x ∈ split t k n)
    (next : ∀ i, common w f p (v.1 * x i,v.2))
    (ex : ∀ a i j, ∑ r, w a r * (v.1 r * x i r) = ∑ r, w a r * (v.1 r * x j r)) :
    common w f (t*p) v := by
  classical
  choose y hy same ey using next
  have px : ∀ i b, 0 ≤ x i b := hx.1.1.1
  have cx : ∀ b, ∑ i, x i b = 1 := hx.1.2
  have py : ∀ i j b, 0 ≤ y i j b := fun i => (hy i).1.1.1
  have cy : ∀ i b, ∑ j, y i j b = 1 := fun i => (hy i).1.2
  let e : Fin (t*p) ≃ Fin t × Fin p := finProdFinEquiv.symm
  let z : Fin (t*p) → Fin n → ℝ := fun i b => x (e i).1 b * y (e i).1 (e i).2 b
  have comp (i : Fin t) (j : Fin p) (b) : z (finProdFinEquiv (i,j)) b = x i b * y i j b := by
    simp only [z,e,Equiv.symm_apply_apply]

  have mass (a : Fin k) (i : Fin (t*p)) :
      (p:ℝ) * (∑ b, w a b * (v.1 b * z i b)) = ∑ b, w a b * (v.1 b * x (e i).1 b) := by
    have h (u u' : Fin p) : ∑ b, w a b * (v.1 b * x (e i).1 b) * y (e i).1 u b =
        ∑ b, w a b * (v.1 b * x (e i).1 b) * y (e i).1 u' b := by
      simpa only [Pi.mul_apply,mul_assoc] using ey (e i).1 a u u'
    simpa only [z,mul_assoc] using NeckCombine.value
      (fun b => w a b * (v.1 b * x (e i).1 b)) _ (cy (e i).1) h (e i).2
  have pos (i b) : 0 ≤ z i b := mul_nonneg (px _ _) (py _ _ _)
  have col (b) : ∑ i, z i b = 1 := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := t) (n := p)) (fun i => z i b),Fintype.sum_prod_type]
    simp_rw [comp,← mul_sum,cy,mul_one,cx]
  have upper : z ≤ 1 := by
    intro i b
    exact (single_le_sum (fun l _ => pos l b) (mem_univ i)).trans_eq (col b)
  refine ⟨z,⟨⟨⟨pos,upper⟩,col⟩,?_⟩,?_,?_⟩
  · intro σ hσ
    let u := fun b => (e (σ b)).1
    let r := fun b => (e (σ b)).2
    have hu (b) : 0 < x (u b) b := pos_of_mul_pos_left (hσ b) (py _ _ _)
    have hr (b) : 0 < y (u b) (r b) b := pos_of_mul_pos_right (hσ b) (px _ _)
    choose d hd using fun i b => NeckCombine.pick (cy i) b
    let v := fun i b => if u b = i then r b else d i b
    have hv (i b) : 0 < y i (v i b) b := by
      by_cases hi : u b = i
      · subst i; simpa [v] using hr b
      · simpa [v,hi] using hd i b
    have proj (b) : σ b = finProdFinEquiv (u b, v (u b) b) := by
      simp only [v,if_true,u,r,e,Prod.mk.eta,Equiv.apply_symm_apply]
    refine (NeckCombine.project u v σ proj).trans ((Nat.add_le_add (hx.2 u hu)
      (sum_le_sum fun i _ => (hy i).2 (v i) (hv i))).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [← Nat.mul_assoc,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have := Nat.le_mul_of_pos_right t hp
    omega

  · intro i
    have eq := same (e i).1 (e i).2
    change f (v.1 * x (e i).1 * y (e i).1 (e i).2) = v.2 at eq
    rw [mul_assoc] at eq
    exact eq
  · intro a i j
    exact mul_left_cancel₀ (by positivity : (p:ℝ) ≠ 0)
      ((mass a i).trans ((ex _ _ _).trans (mass a j).symm))

lemma induction_score (w : Fin k → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (cf : Continuous f) (low : ∀ x, 0 ≤ f x) (high : ∀ x, f x ≤ 1/2)
    (t : ℕ) (ht : 0 < t) :
    ∃ g : D n → ℝ, Continuous g ∧ signs g ∧ ∀ v, g v = 0 → common w f t v := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t = 1
    · subst t
      let g := fun v : D n => 2*(v.2 - f v.1)
      refine ⟨g, by unfold g; fun_prop,⟨fun z => ?_,fun z => ?_⟩,?_⟩
      · dsimp [g]; linarith [low z]
      · dsimp [g]; linarith [high z]
      intro v h
      have e : f v.1 = v.2 := by unfold g at h; linarith
      refine ⟨fun _ _ => 1,⟨⟨⟨fun i b => zero_le_one,le_rfl⟩,by simp⟩,?_⟩,?_,fun _ _ _ => rfl⟩
      · intro σ _
        simp [open_necklace_cuts]
        intros; apply Subsingleton.elim
      · intro i
        change f (v.1 * 1) = v.2
        rw [mul_one,e]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨q,hq⟩ := hd
    subst t
    have hq : 0 < q := Nat.pos_of_mul_pos_left ht
    have lt : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    obtain ⟨g,cg,sg,hg⟩ := ih q lt hq
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨h,ch,sh,hh⟩ := step (p := p) w g cg sg
    refine ⟨h,ch,sh,?_⟩
    intro v hv
    obtain ⟨x,hx,e,ex⟩ := hh v hv
    exact combine hp.pos hq w f v x hx (fun i => hg _ (e i)) ex

lemma squeeze (f : (Fin n → ℝ) → ℝ) (cf : Continuous f) :
    ∃ g : (Fin n → ℝ) → ℝ, Continuous g ∧ (∀ z, 0 ≤ g z) ∧ (∀ z, g z ≤ 1/2) ∧
      ∀ x y, g x = g y → f x = f y := by
  let g := fun x => (1 : ℝ) / (2 + Real.exp (f x))
  refine ⟨g,continuous_const.div (continuous_const.add cf.rexp) (fun x => by positivity),
    fun z => by unfold g; positivity,?_,?_⟩
  · intro z
    exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right (Real.exp_pos _).le)
  · intro x y h
    simp [g,one_div] at h
    exact h

end
end NeckPath

open Finset in
theorem necklace_one_continuous_score {n k t : ℕ} (ht : 0 < t)
    (w : Fin k → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (cf : Continuous f) :
    ∃ y : Fin t → Fin n → ℝ, (∀ i b, 0 ≤ y i b) ∧ (∀ b, ∑ i, y i b = 1) ∧
      (∀ a i j, ∑ b, w a b * y i b = ∑ b, w a b * y j b) ∧
      (∀ i j, f (y i) = f (y j)) ∧
      ∀ σ : Fin n → Fin t, (∀ b, 0 < y (σ b) b) →
        open_necklace_cuts σ ≤ (t-1)*(k+1) := by
  obtain ⟨F,cF,h0,h1,hF⟩ := NeckPath.squeeze f cf
  obtain ⟨g,cg,sg,hg⟩ := NeckPath.induction_score w F cF h0 h1 t ht
  have cc : Continuous (fun r => g (1,r)) := cg.comp (by fun_prop)
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) cc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g (1,-1)) (g (1,1)) from
      ⟨(sg.1 _).trans (by norm_num),zero_le_one.trans (sg.2 _)⟩)
  obtain ⟨y,hy,e,eq⟩ := hg (1,r) hr
  have ey : ∀ i, F (y i) = r := by simpa using e
  refine ⟨y,hy.1.1.1,hy.1.2,?_,fun i j => hF _ _ ((ey i).trans (ey j).symm),hy.2⟩
  simpa using eq
