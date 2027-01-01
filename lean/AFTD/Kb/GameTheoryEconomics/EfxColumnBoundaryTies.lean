import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxFailureMinimalIntegerGrid

/-!
# efx_column_boundary_ties

Topic: fair_division   Node: 947f97eb9367

Provenance: original. Related work: OP-7, IN-3824. A common boundary profile for the single-column argument in arXiv:2208.08782 §4.1 Open Problem 2. Extends the one-row vacancy comparison approach of efx_failure_minimal_integer_grid and the ordered critical rows calculation to actual EFX assignments at the boundary. The smaller market hypothesis is explicit.

Fix a good g. Assume that a nonnegative additive instance with g strictly positive in all rows fails to admit a complete EFX allocation, and that reserving g alone for any agent always lets the rest divide the other goods in EFX, for arbitrary nonnegative rows. For any strictly positive item prices by row there is a failure w of minimum support among failures keeping g positive, together with nonnegative v giving g value one in every row, with w preserving all strict bundle comparisons of v. For each row i consider assignments that are EFX at v and pass all other rows at w. Some such assignment gives g to i. For each other good positive in w at i there is such an assignment in which every offending deletion contains that good. More generally for every nonzero signed row b supported where w at i is positive, zero at g, of positive price of zero price with nonpositive dot product with v at i, or positive on some good valued zero at v in that row, there is such an assignment where every violation at w is a tie at v and b strictly favors the deletion over the own bundle. All agents and directions use the same two profiles.
-/

set_option maxHeartbeats 800000
namespace EfxFrontier
open Finset EfxIntegerGrid
variable {n m : ℕ}
abbrev Table (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Seats (n m : ℕ) := Fin m → Fin n
abbrev Check (n m : ℕ) := Fin n × Finset (Fin m) × Finset (Fin m)
abbrev Pos (n m : ℕ) := Finset (Fin n × Fin m)
abbrev tag (σ : Seats n m) (i j : Fin n) (x : Fin m) : Check n m :=
  (i,(bundle_of σ j).erase x,bundle_of σ i)
abbrev score (w : Table n m) (t : Check n m) :=
  additive_valuation (w t.1) t.2.1 - additive_valuation (w t.1) t.2.2

def On (S : Pos n m) (w : Table n m) :=
  ∀ i x, (i,x) ∉ S → w i x = 0
def Feas (S : Pos n m) (w : Table n m) :=
  On S w ∧ ∀ i x, 0 ≤ w i x
def Std (g : Fin m) (S : Pos n m) (w : Table n m) :=
  Feas S w ∧ ∀ i, w i g = 1
def MinSupport (g : Fin m) (S : Pos n m) :=
  ∀ z : Table n m, (∀ i x, 0 ≤ z i x) → (∀ i, 0 < z i g) →
    (supp z).card < S.card → ∃ σ, is_efx_goods z σ
def Witness (w v : Table n m) :=
  ∀ σ, ∃ i j x, i ≠ j ∧ x ∈ bundle_of σ j ∧
    0 < score w (tag σ i j x) ∧ 0 ≤ score v (tag σ i j x)
def Side (g : Fin m) (S : Pos n m) : Set (Table n m) :=
  {v | Std g S v ∧ ∃ w, Feas S w ∧ Witness w v}
noncomputable def cost (p v : Table n m) : ℝ := ∑ i, ∑ x, p i x * v i x
noncomputable def norm2 (v : Table n m) : ℝ := cost v v
def Preserves (v w : Table n m) :=
  ∀ t, 0 < score v t → 0 < score w t

variable {g : Fin m} {S : Pos n m} {u v w : Table n m}
lemma sa (v w : Table n m) (a : ℝ) (t : Check n m) :
    score (v + a • w) t = score v t + a * score w t := by
  simp only [score,additive_valuation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum]
  ring

lemma sm (v w : Table n m) (a : ℝ) (t : Check n m) :
    score (v - a • w) t = score v t - a * score w t := by
  simp only [score,additive_valuation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_sub_distrib,← mul_sum]
  ring

lemma violation {σ : Seats n m} (h : ¬ is_efx_goods u σ) :
    ∃ i j x, i ≠ j ∧ x ∈ bundle_of σ j ∧ 0 < score u (tag σ i j x) := by
  unfold is_efx_goods at h
  push Not at h
  obtain ⟨i,j,ij,x,hx,lt⟩ := h
  exact ⟨i,j,x,ij,hx,sub_pos.mpr lt⟩

lemma forced (wit : Witness w v) : ¬ ∃ σ, is_efx_goods w σ := by
  rintro ⟨σ,h⟩
  obtain ⟨i,j,x,ij,hx,lt,_⟩ := wit σ
  exact lt.not_ge (sub_nonpos.mpr (h i j ij x hx))

lemma smaller (gw : ∀ i, 0 < w i g) (small : MinSupport g S) (f : Feas S w) (no : ¬ ∃ σ, is_efx_goods w σ) :
    supp w = S := by
  have sub : supp w ⊆ S := by
    rintro ⟨i,x⟩ hx
    by_contra n
    exact (mem_filter.mp hx).2.ne' (f.1 i x n)
  exact eq_of_subset_of_card_le sub (le_of_not_gt fun l => no (small w f.2 gw l))

lemma nonnegative (gw : ∀ i, 0 < w i g) (gv : ∀ i, v i g = 1)
    (small : MinSupport g S) (f : Feas S w)
    (onv : On S v) (wit : Witness w v) : ∀ i x, 0 ≤ v i x := by
  classical
  by_contra! neg
  obtain ⟨i,x,hx⟩ := neg
  let B := univ.filter fun a : Fin n × Fin m => v a.1 a.2 < 0
  let val (a : Fin n × Fin m) := w a.1 a.2 / (-v a.1 a.2)
  obtain ⟨⟨j,y⟩,hjy,mn⟩ := B.exists_min_image val ⟨(i,x),mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have vn : v j y < 0 := (mem_filter.mp hjy).2
  let r := val (j,y)
  have r0 : 0 ≤ r := div_nonneg (f.2 _ _) (neg_nonneg.mpr vn.le)
  let z := w + r • v
  have zf : Feas S z := by
    refine ⟨fun k a ka => by simp [z,f.1 k a ka,onv k a ka],?_⟩
    intro k a
    change 0 ≤ w k a + r * v k a
    by_cases h : v k a < 0
    · have b : r ≤ w k a / (-v k a) := mn (k,a) (mem_filter.mpr ⟨mem_univ _,h⟩)
      have t := (le_div_iff₀ (neg_pos.mpr h)).mp b
      linarith
    exact add_nonneg (f.2 k a) (mul_nonneg r0 (le_of_not_gt h))
  have zn : ¬ ∃ σ, is_efx_goods z σ := by
    rintro ⟨σ,hσ⟩
    obtain ⟨i,j,x,ij,xj,a,b⟩ := wit σ
    have h : 0 < score z (tag σ i j x) := by
      unfold z
      rw [sa]
      exact
        add_pos_of_pos_of_nonneg a (mul_nonneg r0 b)
    exact h.not_ge (sub_nonpos.mpr (hσ i j ij x xj))
  have gz (i) : 0 < z i g := add_pos_of_pos_of_nonneg (gw i)
    (mul_nonneg r0 (by rw [gv i]; exact zero_le_one))
  have eq := smaller gz small zf zn
  have js : (j,y) ∈ S := by
    by_contra n
    exact vn.ne (onv j y n)
  have pos : 0 < z j y := (mem_filter.mp (show (j,y) ∈ supp z from eq.symm ▸ js)).2
  change 0 < w j y + r * v j y at pos
  have rt : r * (-v j y) = w j y := div_mul_cancel₀ _ (neg_pos.mpr vn).ne'
  linarith

lemma shrink (v w : Table n m) :
    ∃ a : ℝ, 0 < a ∧ Preserves v (v + a • w) := by
  let c := fun t : Check n m => |score w t / score v t|
  have cp t (_ : t ∈ univ) : 0 ≤ c t := abs_nonneg _
  let L := (∑ t, c t) + 1
  have pos : 0 < L := add_pos_of_nonneg_of_pos (sum_nonneg cp) one_pos
  refine ⟨1/L,by positivity,?_⟩
  intro t gt
  have h : -score w t / score v t < L := by
    rw [neg_div]
    exact (neg_le_abs _).trans_lt ((single_le_sum cp (mem_univ t)).trans_lt (lt_add_one _))
  have g : L⁻¹ * (-score w t) < score v t := (inv_mul_lt_iff₀ pos).mpr ((div_lt_iff₀ gt).mp h)
  rw [sa,one_div]; rw [mul_neg] at g; linarith

lemma tie (pr : Preserves v w) (t : Check n m) (h : 0 < score w t)
    (a : score v t ≤ 0) : score v t = 0 := by
  by_contra ne
  have g := pr (t.1,t.2.2,t.2.1) (sub_pos.mpr (sub_neg.mp (a.lt_of_ne ne)))
  exact (sub_pos.mp h).not_ge (sub_pos.mp g).le

lemma both (s : v ∈ Side g S) : ∃ w, Feas S w ∧ (∀ i, 0 < w i g) ∧ Witness w v ∧ Preserves v w := by
  obtain ⟨st,w,f,hit⟩ := s
  obtain ⟨a,pa,keep⟩ := shrink v w
  refine ⟨v + a • w,⟨fun i x h => by simp [st.1.1 i x h,f.1 i x h],fun i x =>
    add_nonneg (st.1.2 i x) (mul_nonneg pa.le (f.2 i x))⟩,?_,?_,keep⟩
  · intro i
    exact add_pos_of_pos_of_nonneg (by rw [st.2 i]; exact one_pos) (mul_nonneg pa.le (f.2 i g))
  intro σ
  obtain ⟨i,j,x,ij,xj,p,q⟩ := hit σ
  exact ⟨i,j,x,ij,xj,by rw [sa]; exact add_pos_of_nonneg_of_pos q (mul_pos pa p),q⟩

def Possible (S : Pos n m) (T : Finset (Check n m)) :=
  ∃ w, Feas S w ∧ ∀ t ∈ T, 0 < score w t

def Box (T : Finset (Check n m)) : Set (Table n m) :=
  {v | ∀ σ, ∃ i j x, (i ≠ j ∧ x ∈ bundle_of σ j ∧ tag σ i j x ∈ T) ∧
    0 ≤ score v (tag σ i j x)}

lemma box_closed (T : Finset (Check n m)) : IsClosed (Box T) := by
  simp only [Box,Set.ofPred_forall,Set.ofPred_exists]
  refine isClosed_iInter fun σ => isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun x => ?_
  by_cases e : i ≠ j ∧ x ∈ bundle_of σ j ∧ tag σ i j x ∈ T
  · have eq : {z : Table n m | (i ≠ j ∧ x ∈ bundle_of σ j ∧ tag σ i j x ∈ T) ∧
          0 ≤ score z (tag σ i j x)} = {z | 0 ≤ score z (tag σ i j x)} := by
      ext z
      exact ⟨fun h => h.2,fun h => ⟨e,h⟩⟩
    rw [eq]
    simp only [score,additive_valuation]
    apply isClosed_le <;> fun_prop
  simp [e]

lemma side_eq (g : Fin m) (S : Pos n m) :
    Side g S = {v | Std g S v} ∩ ⋃ T : {T // Possible S T}, Box T.val := by
  classical
  ext v
  constructor
  · rintro ⟨st,w,f,hit⟩
    let T := univ.filter fun t => 0 < score w t
    have ok : Possible S T := ⟨w,f,fun t h => (mem_filter.mp h).2⟩
    refine ⟨st,Set.mem_iUnion.mpr ⟨⟨T,ok⟩,?_⟩⟩
    intro σ
    obtain ⟨i,j,x,ij,xj,a,b⟩ := hit σ
    exact ⟨i,j,x,⟨ij,xj,mem_filter.mpr ⟨mem_univ _,a⟩⟩,b⟩
  rintro ⟨st,mem⟩
  obtain ⟨T,box⟩ := Set.mem_iUnion.mp mem
  obtain ⟨w,f,good⟩ := T.property
  refine ⟨st,w,f,?_⟩
  intro σ
  obtain ⟨i,j,x,⟨ij,xj,h⟩,b⟩ := box σ
  exact ⟨i,j,x,ij,xj,good _ h,b⟩


lemma side_closed (g : Fin m) (S : Pos n m) : IsClosed (Side g S) := by
  rw [side_eq]
  refine IsClosed.inter ?_ (isClosed_iUnion_of_finite fun _ => box_closed _)
  simp only [Std,Feas,On,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const

lemma normalized (f : Feas S w) (gw : ∀ i, 0 < w i g) (no : ¬ ∃ σ, is_efx_goods w σ) :
    (Side g S).Nonempty := by
  let z : Table n m := fun i x => w i x / w i g
  have st : Std g S z := by
    exact ⟨⟨fun i x h => by simp [z,f.1 _ _ h],fun i x => div_nonneg (f.2 i x) (gw i).le⟩,
      fun i => div_self (gw i).ne'⟩
  refine ⟨z,st,w,f,?_⟩
  intro σ
  obtain ⟨i,j,x,ij,xj,h⟩ := violation (show ¬ is_efx_goods w σ from fun a => no ⟨σ,a⟩)
  refine ⟨i,j,x,ij,xj,h,?_⟩
  have eq : score z (tag σ i j x) = score w (tag σ i j x) / w i g := by
    simp only [score,z,additive_valuation,sub_div,sum_div]
  rw [eq]; exact div_nonneg h.le (gw i).le

lemma best (p : Table n m) (hp : ∀ i x, 0 < p i x) (ne : (Side g S).Nonempty) :
    ∃ v ∈ Side g S, (∀ z ∈ Side g S, cost p v ≤ cost p z) ∧
      ∀ z ∈ Side g S, cost p z = cost p v → norm2 z ≤ norm2 v := by
  have cc : Continuous (cost p) := by unfold cost; fun_prop
  have cn : Continuous (norm2 (n:=n) (m:=m)) := by unfold norm2 cost; fun_prop
  obtain ⟨y,sy⟩ := ne
  let M := cost p y
  let B : Table n m := fun i x => M / p i x
  let A := Side g S ∩ {z | cost p z ≤ M}
  have ca : IsCompact A := by
    refine (isCompact_Icc (a := (0 : Table n m)) (b := B)).of_isClosed_subset
      ((side_closed g S).inter (isClosed_le cc continuous_const)) ?_
    intro z hz
    have nn := hz.1.1.1.2
    have w (i x) : 0 ≤ p i x * z i x := mul_nonneg (hp i x).le (nn _ _)
    refine ⟨nn,fun i x => ?_⟩
    change z i x ≤ M / p i x
    rw [le_div_iff₀ (hp i x),mul_comm]
    exact (single_le_sum (fun j _ => w i j) (mem_univ x)).trans
      ((single_le_sum (f := fun j => ∑ k, p j k * z j k)
        (fun j _ => sum_nonneg fun k _ => w j k) (mem_univ i)).trans hz.2)
  obtain ⟨v,m,mini⟩ := ca.exists_isMinOn ⟨y,sy,show cost p y ≤ M from le_rfl⟩ cc.continuousOn
  let H := A ∩ {z | cost p z = cost p v}
  have cH : IsCompact H := ca.inter_right (isClosed_eq cc continuous_const)
  obtain ⟨w,hw,mx⟩ := cH.exists_isMaxOn ⟨v,m,rfl⟩ cn.continuousOn
  have we : cost p w = cost p v := hw.2
  refine ⟨w,hw.1.1,?_,?_⟩
  · intro z hz
    by_cases h : cost p z ≤ M
    · exact we.trans_le (mini (show z ∈ A from ⟨hz,h⟩))
    exact we.trans_le (le_trans m.2 (le_of_not_ge h))
  · intro z hz eq
    have ze := eq.trans we
    exact mx (show z ∈ H from ⟨⟨hz,ze.trans_le m.2⟩,ze⟩)

lemma start (g : Fin m) (hu : ∀ i x, 0 ≤ u i x) (ug : ∀ i, 0 < u i g)
    (no : ¬ ∃ σ, is_efx_goods u σ) :
    ∃ S : Pos n m, MinSupport g S ∧ (Side g S).Nonempty := by
  classical
  let P (k : ℕ) := ∃ z : Table n m, (∀ i x, 0 ≤ z i x) ∧ (∀ i, 0 < z i g) ∧
    (¬ ∃ σ, is_efx_goods z σ) ∧ (supp z).card = k
  have ne : ∃ k, P k := ⟨_,u,hu,ug,no,rfl⟩
  obtain ⟨z,nn,pg,bad,eq⟩ := Nat.find_spec ne
  have f : Feas (supp z) z :=
    ⟨fun i x h => le_antisymm
      (le_of_not_gt fun lt => h (mem_filter.mpr ⟨mem_univ _,lt⟩)) (nn _ _),nn⟩
  refine ⟨supp z,?_,normalized f pg bad⟩
  intro v nv pv lt
  by_contra fail
  have le := Nat.find_min' ne (show P (supp v).card from ⟨v,nv,pv,fail,rfl⟩)
  exact lt.not_ge (eq.le.trans le)

lemma cost_change (p v b : Table n m) (a : ℝ) :
    cost p (v - a • b) = cost p v - a * cost p b := by
  simp only [cost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma norm_change (v b : Table n m) (a : ℝ) :
    norm2 (v - a • b) = norm2 v - 2 * a * cost v b + a^2 * norm2 b := by
  simp only [norm2,cost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma norm_pos (b : Table n m) (ne : b ≠ 0) : 0 < norm2 b := by
  obtain ⟨i,x,h⟩ : ∃ i x, b i x ≠ 0 := by
    by_contra! z
    exact ne (funext fun i => funext fun x => z i x)
  exact sum_pos' (fun j _ => sum_nonneg fun g _ => mul_self_nonneg (b j g))
    ⟨i,mem_univ _,sum_pos' (fun g _ => mul_self_nonneg (b i g))
      ⟨x,mem_univ _,mul_self_pos.mpr h⟩⟩

lemma force {p : Table n m} (small : MinSupport g S) (sv : Std g S v)
    (mini : ∀ z ∈ Side g S, cost p v ≤ cost p z)
    (maxi : ∀ z ∈ Side g S, cost p z = cost p v → norm2 z ≤ norm2 v)
    (f : Feas S w) (gw : ∀ i, 0 < w i g) (pr : Preserves v w)
    (b : Table n m) (non : b ≠ 0) (bs : On S b) (total : ∀ i, b i g = 0)
    (sign : 0 < cost p b ∨ (cost p b = 0 ∧ cost v b ≤ 0) ∨ ∃ j x, v j x = 0 ∧ 0 < b j x) :
    ∃ σ, is_efx_goods v σ ∧ ∀ i j x, i ≠ j → x ∈ bundle_of σ j →
      0 < score w (tag σ i j x) →
      score v (tag σ i j x) = 0 ∧ 0 < score b (tag σ i j x) := by
  by_contra bad
  obtain ⟨a,pa,h⟩ := shrink v (-b)
  let z := v - a • b
  have pr' : Preserves v z := by simpa [z,sub_eq_add_neg] using h
  have wv : Witness w z := by
    intro σ
    by_cases good : is_efx_goods v σ
    · by_contra none
      apply bad
      refine ⟨σ,good,?_⟩
      intro i j x ij hx lt
      have eq := tie pr _ lt (sub_nonpos.mpr (good i j ij x hx))
      refine ⟨eq,lt_of_not_ge fun nb => ?_⟩
      apply none
      refine ⟨i,j,x,ij,hx,lt,?_⟩
      unfold z
      rw [sm,eq]
      exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos pa.le nb)
    obtain ⟨i,j,x,ij,hx,lt⟩ := violation good
    exact ⟨i,j,x,ij,hx,pr _ lt,(pr' _ lt).le⟩
  have sz : On S z := fun i x hx => by simp [z,sv.1.1 i x hx,bs i x hx]
  have mz : z ∈ Side g S := by
    refine ⟨⟨⟨sz,nonnegative gw (fun i => by simp [z,total i,sv.2 i]) small f sz wv⟩,?_⟩,w,f,wv⟩
    intro i
    simp [z,total i,sv.2 i]
  have change : cost p z = cost p v - a * cost p b := cost_change p v b a
  have better : 0 < cost p b ∨ cost p b = 0 ∧ cost v b ≤ 0 := by
    rcases sign with pos | eq | ⟨j,x,vz,pb⟩
    · exact .inl pos
    · exact .inr eq
    have h := mz.1.1.2 j x
    change 0 ≤ v j x - a * b j x at h
    rw [vz] at h
    exact ((mul_pos pa pb).not_ge (sub_nonneg.mp h)).elim
  rcases better with pos|⟨zero,opp⟩
  · exact (mini z mz).not_gt (change.trans_lt (sub_lt_self _ (mul_pos pa pos)))
  rw [zero,mul_zero,sub_zero] at change
  have k := maxi z mz change
  unfold z at k
  rw [norm_change] at k
  have y := mul_pos (sq_pos_of_pos pa) (norm_pos b non)
  have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a by positivity) opp
  linarith


def Delete (n : ℕ) (g : Fin m) :=
  ∀ z : Table n m, (∀ i x, 0 ≤ z i x) → ∀ i, ∃ σ : Seats n m,
    bundle_of σ i = {g} ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
      additive_valuation (z j) ((bundle_of σ k).erase x) ≤ additive_valuation (z j) (bundle_of σ j)

lemma ordinary (hd : Delete n g) (sv : Std g S v) (f : Feas S w)
    (nw : ¬ ∃ σ, is_efx_goods w σ) (pr : Preserves v w) (i : Fin n) :
    ∃ x, x ≠ g ∧ 0 < v i x := by
  by_contra! nz
  obtain ⟨σ,sing,h⟩ := hd w f.2 i
  have hg : σ g = i := (mem_filter.mp
    (show g ∈ bundle_of σ i by rw [sing]; simp)).2
  apply nw
  refine ⟨σ,?_⟩
  intro j k jk x hx
  by_cases ji : j = i
  · subst j
    let D := (bundle_of σ k).erase x
    have vd : additive_valuation (v i) D = 0 := by
      apply sum_eq_zero
      intro y hy
      have yk : σ y = k := (mem_filter.mp (mem_erase.mp hy).2).2
      exact le_antisymm (nz y (fun eq => jk (hg.symm.trans ((congrArg σ eq).symm.trans yk)))) (sv.1.2 i y)
    have a : 0 < score v (i,bundle_of σ i,D) := by
      change 0 < additive_valuation (v i) (bundle_of σ i) - additive_valuation (v i) D
      rw [vd,sing]; simp [additive_valuation,sv.2]
    exact (sub_pos.mp (pr _ a)).le
  by_cases ki : k = i
  · subst k
    rw [sing] at hx ⊢
    rw [mem_singleton.mp hx,erase_singleton]
    simpa [additive_valuation] using (show 0 ≤ additive_valuation (w j) (bundle_of σ j)
      from sum_nonneg fun _ _ => f.2 _ _)
  exact h j k ji ki jk x hx

def Label (w v : Table n m) (i : Fin n) (σ : Seats n m) :=
  is_efx_goods v σ ∧ (∀ k, k ≠ i → ∀ j, k ≠ j → ∀ x ∈ bundle_of σ j,
    additive_valuation (w k) ((bundle_of σ j).erase x) ≤ additive_valuation (w k) (bundle_of σ k))

def Ask (p w v : Table n m) (g : Fin m) (i : Fin n) :=
  ∀ b : Fin m → ℝ, b ≠ 0 → b g = 0 → (∀ x, w i x = 0 → b x = 0) →
    (0 < dotProduct (p i) b ∨ (dotProduct (p i) b = 0 ∧ dotProduct (v i) b ≤ 0) ∨ (∃ x, v i x = 0 ∧ 0 < b x)) →
    ∃ σ, Label w v i σ ∧ ∀ j x, i ≠ j → x ∈ bundle_of σ j →
      0 < score w (tag σ i j x) → score v (tag σ i j x) = 0 ∧
      additive_valuation b (bundle_of σ i) < additive_valuation b ((bundle_of σ j).erase x)

lemma row {p : Table n m} (small : MinSupport g S) (sv : Std g S v)
    (mini : ∀ z ∈ Side g S, cost p v ≤ cost p z)
    (maxi : ∀ z ∈ Side g S, cost p z = cost p v → norm2 z ≤ norm2 v)
    (f : Feas S w) (gw : ∀ i, 0 < w i g) (pr : Preserves v w)
    (i : Fin n) : Ask p w v g i := by
  intro b nb bg bz up
  let a : Table n m := fun k => if k = i then b else 0
  have ai : a i = b := if_pos rfl
  have ne : a ≠ 0 := fun eq => nb (ai.symm.trans (congrFun eq i))
  have oa : On S a := by
    intro j x h
    by_cases ji : j = i
    · subst j; rw [ai]; exact bz x (f.1 i x h)
    simp [a,ji]
  have ag (j) : a j g = 0 := by by_cases h : j = i <;> simp [a,h,bg]
  have c (z : Table n m) : cost z a = dotProduct (z i) b := by
    unfold cost
    rw [sum_eq_single i]
    · rw [ai]; rfl
    · intro j _ ji; simp [a,ji]
    · simp
  obtain ⟨σ,s,r⟩ := force small sv mini maxi f gw pr a ne oa ag (by
    rw [c,c]
    rcases up with pos | z | ⟨x,z,hx⟩
    · exact .inl pos
    · exact .inr (.inl z)
    exact .inr (.inr ⟨i,x,z,by rw [ai]; exact hx⟩))
  refine ⟨σ,⟨s,?_⟩,?_⟩
  · intro k ki j kj x hx
    by_contra! gt
    have h := (r k j x kj hx (sub_pos.mpr gt)).2
    simp [score,a,ki,additive_valuation] at h
  intro j x ij hx h
  obtain ⟨eq,hit⟩ := r i j x ij hx h
  refine ⟨eq,?_⟩
  change 0 < additive_valuation (a i) _ - additive_valuation (a i) _ at hit
  rw [ai] at hit
  exact sub_pos.mp hit

lemma necessary {i : Fin n} {σ} (no : ¬ ∃ ρ, is_efx_goods w ρ) (l : Label w v i σ) :
    ∃ j x, i ≠ j ∧ x ∈ bundle_of σ j ∧ 0 < score w (tag σ i j x) := by
  obtain ⟨k,j,x,kj,hx,p⟩ := violation (show ¬ is_efx_goods w σ from fun f => no ⟨σ,f⟩)
  by_cases ki : k = i
  · subst k; exact ⟨j,x,kj,hx,p⟩
  exact (p.not_ge (sub_nonpos.mpr (l.2 k ki j kj x hx))).elim

lemma holder {i : Fin n} {p : Table n m} (hp : ∀ i x, 0 < p i x)
    (sv : Std g S v) (nz : ∀ x, w i x = 0 → v i x = 0)
    (off : ∃ x, x ≠ g ∧ 0 < v i x) (nw : ¬ ∃ σ, is_efx_goods w σ)
    (q : Ask p w v g i) : ∃ σ, Label w v i σ ∧ σ g = i := by
  let b (x : Fin m) := if x = g then (0 : ℝ) else v i x
  obtain ⟨a,ag,va⟩ := off
  have ba : 0 < b a := by simpa [b,ag] using va
  have bn (x) : 0 ≤ b x := by unfold b; split <;> [exact le_rfl; exact sv.1.2 i x]
  have nb : b ≠ 0 := fun h => ba.ne' (congrFun h a)
  have pb : 0 < dotProduct (p i) b := sum_pos'
    (fun x _ => mul_nonneg (hp i x).le (bn x)) ⟨a,mem_univ _,mul_pos (hp i a) ba⟩
  obtain ⟨σ,l,h⟩ := q b nb (by simp [b]) (fun x z => by simp [b,nz x z]) (.inl pb)
  refine ⟨σ,l,?_⟩
  by_contra ng
  obtain ⟨j,x,ij,hx,hit⟩ := necessary nw l
  have eq : additive_valuation b (bundle_of σ i) = additive_valuation (v i) (bundle_of σ i) := by
    apply sum_congr rfl
    intro y hy
    exact if_neg (show y ≠ g from fun eq => ng ((congrArg σ eq.symm).trans (mem_filter.mp hy).2))
  have hb := (h j x ij hx hit).2
  rw [eq] at hb
  apply hb.not_ge
  refine le_trans ?_ (l.1 i j ij x hx)
  exact sum_le_sum fun y _ => by unfold b; split <;> [exact sv.1.2 i y; exact le_rfl]

lemma target {i : Fin n} {p : Table n m} (hp : ∀ i x, 0 < p i x)
    (q : Ask p w v g i) {y} (gy : y ≠ g) (hy : 0 < w i y) :
    ∃ σ, Label w v i σ ∧ ∀ j x, i ≠ j → x ∈ bundle_of σ j →
      0 < score w (tag σ i j x) → y ∈ (bundle_of σ j).erase x := by
  let b (x : Fin m) := if x = y then (1 : ℝ) else 0
  have byy : 0 < b y := by simp [b]
  have bn (x) : 0 ≤ b x := by unfold b; split <;> simp
  have nb : b ≠ 0 := fun h => byy.ne' (congrFun h y)
  have pb : 0 < dotProduct (p i) b := sum_pos'
    (fun x _ => mul_nonneg (hp i x).le (bn x)) ⟨y,mem_univ _,mul_pos (hp i y) byy⟩
  obtain ⟨σ,l,h⟩ := q b nb (if_neg gy.symm) (fun x z =>
    if_neg (show x ≠ y from fun eq => hy.ne' (eq ▸ z))) (.inl pb)
  refine ⟨σ,l,?_⟩
  intro j x ij hx hit
  by_contra no
  have z : additive_valuation b ((bundle_of σ j).erase x) = 0 :=
    sum_eq_zero fun a ha => if_neg (show a ≠ y from fun eq => no (eq ▸ ha))
  exact (h j x ij hx hit).2.not_ge (z.trans_le (sum_nonneg fun a _ => bn a))

end EfxFrontier

open EfxFrontier EfxIntegerGrid Finset

theorem efx_column_boundary_ties {n m : ℕ} (u : Fin n → Fin m → ℝ) (g : Fin m)
    (hu : ∀ i x, 0 ≤ u i x) (ug : ∀ i, 0 < u i g) (no : ¬ ∃ σ, is_efx_goods u σ)
    (hd : ∀ z : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ z i x) → ∀ i, ∃ σ : Fin m → Fin n,
      bundle_of σ i = {g} ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
        additive_valuation (z j) ((bundle_of σ k).erase x) ≤ additive_valuation (z j) (bundle_of σ j))
    (p : Fin n → Fin m → ℝ) (hp : ∀ i x, 0 < p i x) :
    ∃ w v : Fin n → Fin m → ℝ,
      (∀ i x, 0 ≤ w i x) ∧ (∀ i, 0 < w i g) ∧ (¬ ∃ σ, is_efx_goods w σ) ∧
      (∀ z : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ z i x) → (∀ i, 0 < z i g) →
        (Finset.univ.filter fun a : Fin n × Fin m => 0 < z a.1 a.2).card <
        (Finset.univ.filter fun a : Fin n × Fin m => 0 < w a.1 a.2).card → ∃ σ, is_efx_goods z σ) ∧
      (∀ i x, 0 ≤ v i x) ∧ (∀ i, v i g = 1) ∧
      (∀ i A B, additive_valuation (v i) A < additive_valuation (v i) B →
        additive_valuation (w i) A < additive_valuation (w i) B) ∧
      let label := fun i (σ : Fin m → Fin n) =>
        is_efx_goods v σ ∧ ∀ k, k ≠ i → ∀ j, k ≠ j → ∀ x ∈ bundle_of σ j,
          additive_valuation (w k) ((bundle_of σ j).erase x) ≤ additive_valuation (w k) (bundle_of σ k)
      let d := fun (r : Fin m → ℝ) (σ : Fin m → Fin n) i j x =>
        additive_valuation r ((bundle_of σ j).erase x) - additive_valuation r (bundle_of σ i)
      ∀ i, (∃ σ, label i σ ∧ σ g = i) ∧
        (∀ y, y ≠ g → 0 < w i y → ∃ σ, label i σ ∧ ∀ j x, i ≠ j → x ∈ bundle_of σ j →
          0 < d (w i) σ i j x → y ∈ (bundle_of σ j).erase x) ∧
        (∀ b : Fin m → ℝ, b ≠ 0 → b g = 0 → (∀ x, w i x = 0 → b x = 0) →
          (0 < dotProduct (p i) b ∨ (dotProduct (p i) b = 0 ∧ dotProduct (v i) b ≤ 0) ∨ (∃ x, v i x = 0 ∧ 0 < b x)) →
          ∃ σ, label i σ ∧ ∀ j x, i ≠ j → x ∈ bundle_of σ j →
            0 < d (w i) σ i j x → d (v i) σ i j x = 0 ∧
            additive_valuation b (bundle_of σ i) < additive_valuation b ((bundle_of σ j).erase x)) := by
  obtain ⟨S,small,ne⟩ := start g hu ug no
  obtain ⟨v,mem,lo,hi⟩ := best p hp ne
  obtain ⟨w,f,gw,hit,pr⟩ := both mem
  have nw := forced hit
  have eq := smaller gw small f nw
  have nz (i x) (zero : w i x = 0) : v i x = 0 := by
    apply mem.1.1.1 i x
    rw [← eq]
    exact fun h => (mem_filter.mp h).2.ne' zero
  refine ⟨w,v,f.2,gw,nw,?_,mem.1.1.2,mem.1.2,?_,?_⟩
  · intro z nn pg lt
    exact small z nn pg (lt.trans_eq (congrArg Finset.card eq))
  · intro i A B lt
    exact sub_pos.mp (pr (i,B,A) (sub_pos.mpr lt))
  intro label d i
  have q := row small mem.1 lo hi f gw pr i
  have off := ordinary hd mem.1 f nw pr i
  exact ⟨holder hp mem.1 (nz i) off nw q,fun _ gy hy => target hp q gy hy,q⟩
