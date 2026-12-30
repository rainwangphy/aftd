import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.FairEf1NecklaceOfConvexScore
import AFTD.Kb.GameTheoryEconomics.NecklaceFairRoundingDiscrepancy

/-!
# necklace_slot_rebalancing

Topic: fair_division   Node: 19332b3e9e05

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Question 6.1. Slot permutation lemma for the sparse fractional columns.

There are n slots, n objects indexed by the same set, and t recipients. Each slot is assigned to a recipient. Each index has a key in the disjoint union of k shared labels and n additional labels. A fractional matching is a nonnegative doubly stochastic matrix x supported on slot-object pairs of equal key. If W≥0 and object values are in [0,W], there is a key-preserving permutation matching slots to objects such that the sum of values of the objects in each recipient's slots differs by at most W from that recipient's fractional sum, computed using x. New matches may use previously zero entries.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4500

namespace NeckSlot
noncomputable section
open Finset
variable {n k t : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
def Mix (v : Fin n → ℝ) (x : Mat n) (i : Fin n) := ∃ a b, 0 < x i a ∧ 0 < x i b ∧ v a < v b
variable {g : Fin n → Fin k ⊕ Fin n} {v : Fin n → ℝ} {x : Mat n}
lemma partner (hx : ∀ i j, 0 ≤ x i j) (hr : ∀ i, ∑ j, x i j = 1)
    (hc : ∀ j, ∑ i, x i j = 1) (hg : ∀ i j, 0 < x i j → g i = g j)
    {i : Fin n} (hi : Mix v x i) :
    ∃ j, j ≠ i ∧ g j = g i ∧ Mix v x j ∧
      (∃ a b, 0 < x i a ∧ 0 < x j b ∧ v a < v b) ∧
      (∃ a b, 0 < x j a ∧ 0 < x i b ∧ v a < v b) := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hi
  let S := univ.filter fun c : Fin n => g i = g c ∧ v a < v c
  let w : Fin n → ℝ := fun r => ∑ c ∈ S, x r c
  have splitRow (r : Fin n) : w r + (∑ c ∈ Sᶜ, x r c) = 1 :=
    (sum_add_sum_compl S (x r)).trans (hr r)
  have bounds : ∀ r ∈ (univ : Finset (Fin n)), 0 ≤ w r ∧ w r ≤ 1 := by
    intro r _
    have h : 0 ≤ ∑ c ∈ Sᶜ, x r c := sum_nonneg fun c _ => hx r c
    exact ⟨sum_nonneg (fun c _ => hx r c), (le_add_of_nonneg_right h).trans (splitRow r).le⟩
  have hbS : b ∈ S := mem_filter.mpr ⟨mem_univ _, hg i b hb, hab⟩
  have haS : a ∈ Sᶜ := by simp [S]
  have wi : 0 < w i ∧ w i < 1 := by
    have h : 0 < ∑ c ∈ Sᶜ, x i c :=
      sum_pos' (fun c _ => hx i c) ⟨a, haS, ha⟩
    exact ⟨sum_pos' (fun c _ => hx i c) ⟨b, hbS, hb⟩,
      (lt_add_of_pos_right _ h).trans_eq (splitRow i)⟩
  have total : ∑ r, w r = (S.card : ℝ) := by
    dsimp only [w]
    rw [sum_comm]
    simp [hc]
  obtain ⟨j, _, hji, hj, hj'⟩ :=
    NecklacePivot.twin (f := w) (mem_univ i) bounds wi total
  have witness (T : Finset (Fin n)) (h : 0 < ∑ c ∈ T, x j c) :
      ∃ c ∈ T, 0 < x j c := by
    by_contra! hn
    exact h.not_ge (sum_nonpos hn)
  obtain ⟨d, hdS, hd⟩ := witness S hj
  have hcomp : 0 < ∑ c ∈ Sᶜ, x j c := by linarith only [splitRow j, hj']
  obtain ⟨c, hcS, hcx⟩ := witness Sᶜ hcomp
  obtain ⟨hgid, had⟩ := (mem_filter.mp hdS).2
  have hgj : g j = g i := (hg j d hd).trans hgid.symm
  have hca : v c ≤ v a := by
    apply le_of_not_gt
    intro h
    exact (mem_compl.mp hcS) (mem_filter.mpr ⟨mem_univ _, hgj.symm.trans (hg j c hcx), h⟩)
  exact ⟨j, hji, hgj, ⟨c, d, hcx, hd, hca.trans_lt had⟩,
    ⟨a, d, ha, hd, had⟩, ⟨c, b, hcx, hb, hca.trans_lt hab⟩⟩

def mean (v : Fin n → ℝ) (x : Mat n) (i : Fin n) := ∑ b, x i b * v b
def total (σ : Fin n → Fin t) (v : Fin n → ℝ) (x : Mat n) (r : Fin t) :=
  ∑ i ∈ bundle_of σ r, mean v x i
def delta {m : ℕ} (a i : Fin m) : ℝ := if a = i then 1 else 0
def Proper (g : Fin n → Fin k ⊕ Fin n) (x : Mat n) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j = 1) ∧
    ∀ i j, g i ≠ g j → x i j = 0

lemma Proper.allowed (h : Proper g x) (i j) (he : 0 < x i j) : g i = g j :=
  Classical.byContradiction fun hh => he.ne' (h.2.2.2 i j hh)

def Dir (g : Fin n → Fin k ⊕ Fin n) (v : Fin n → ℝ) (x d : Mat n) :=
  (∀ i j, x i j = 0 → 0 ≤ d i j) ∧
  (∀ i, ∑ j, d i j = 0) ∧ (∀ j, ∑ i, d i j = 0) ∧
  (∀ i j, g i ≠ g j → d i j = 0) ∧ ∀ i, ¬ Mix v x i → ∀ j, d i j = 0

variable {d e f h : Mat n} {σ : Fin n → Fin t}

lemma Dir.plus (hd : Dir g v x d) (he : Dir g v x e) : Dir g v x (d+e) := by
  obtain ⟨a,b,c,p,q⟩ := hd
  obtain ⟨a',b',c',p',q'⟩ := he
  refine ⟨fun i j hz => add_nonneg (a i j hz) (a' i j hz),?_,?_,?_,?_⟩
  · simp [sum_add_distrib,b,b']
  · simp [sum_add_distrib,c,c']
  · intro i j hj; simp [p _ _ hj,p' _ _ hj]
  · intro i hi j; simp [q _ hi,q' _ hi]

def PairDir (g : Fin n → Fin k ⊕ Fin n) (v : Fin n → ℝ) (x d e : Mat n) :=
  Dir g v x d ∧ Dir g v x e ∧ ∀ i, mean v e i = -mean v d i

lemma mean_add (v : Fin n → ℝ) (d e : Mat n) (i) :
    mean v (d+e) i = mean v d i + mean v e i := by simp [mean,add_mul,sum_add_distrib]
lemma total_add (σ : Fin n → Fin t) (v : Fin n → ℝ) (d e : Mat n) (r) :
    total σ v (d+e) r = total σ v d r + total σ v e r := by simp [total,mean_add,sum_add_distrib]

lemma PairDir.plus (hd : PairDir g v x d e) (hf : PairDir g v x f h) :
    PairDir g v x (d+f) (e+h) := by
  refine ⟨hd.1.plus hf.1, hd.2.1.plus hf.2.1, fun i => ?_⟩
  rw [mean_add,mean_add,hd.2.2,hf.2.2]; ring

lemma transfer (hx : Proper g x) {i j : Fin n} (eq : g j = g i)
    (hi : Mix v x i) (hj : Mix v x j) (cross : ∃ a b, 0 < x i a ∧ 0 < x j b ∧ v a < v b) :
    ∃ d : Mat n, Dir g v x d ∧ ∀ u, mean v d u = delta i u - delta j u := by
  obtain ⟨a,b,ha,hb,hv⟩ := cross
  have ia := hx.allowed _ _ ha
  have jb := hx.allowed _ _ hb
  let w := (v b - v a)⁻¹
  have pw : 0 < w := inv_pos.mpr (sub_pos.mpr hv)
  let d (u l : Fin n) := (delta i u - delta j u) * ((delta b l - delta a l) * w)
  have sum (u : Fin n) : ∑ l, delta u l = 1 := by simp [delta]
  refine ⟨d, ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro u l hz
    have h1 : i = u → a ≠ l := by rintro rfl rfl; exact ha.ne' hz
    have h2 : j = u → b ≠ l := by rintro rfl rfl; exact hb.ne' hz
    by_cases hi : i = u
    · simp only [d,delta,if_pos hi,if_neg (h1 hi)]
      split_ifs <;> linarith
    by_cases hj : j = u
    · simp only [d,delta,if_neg hi,if_pos hj,if_neg (h2 hj)]
      split_ifs <;> linarith
    simp [d,delta,hi,hj]
  · intro u
    simp only [d,← mul_sum,← sum_mul,sum_sub_distrib,sum,sub_self,zero_mul,mul_zero]
  · intro l
    simp only [d,← sum_mul,sum_sub_distrib,sum,sub_self,zero_mul]
  · intro u l ne
    by_cases h : i = u ∨ j = u
    · have hi : g u = g i := by rcases h with rfl|rfl; exact rfl; exact eq
      have h1 : a ≠ l := fun e => ne (by rw [← e,hi,ia])
      have h2 : b ≠ l := fun e => ne (by rw [← e,hi,← eq,jb])
      simp [d,delta,h1,h2]
    push Not at h
    simp [d,delta,h.1,h.2]
  · intro u h l
    have ni : i ≠ u := fun e => h (e ▸ hi)
    have nj : j ≠ u := fun e => h (e ▸ hj)
    simp [d,delta,ni,nj]
  · intro u
    have sumv : ∑ l, (delta b l - delta a l) * v l = v b - v a := by
      simp [sub_mul,sum_sub_distrib,delta,ite_mul]
    calc
      mean v d u = ((delta i u - delta j u) * w) *
          ∑ l, (delta b l - delta a l) * v l := by
        rw [mul_sum]; exact sum_congr rfl fun l _ => by unfold d; ring
      _ = _ := by
        unfold w
        rw [sumv,mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hv).ne',mul_one]

lemma two (hx : Proper g x) {i : Fin n} (hi : Mix v x i) :
    ∃ (j : Fin n) (d e : Mat n), j ≠ i ∧ Mix v x j ∧ PairDir g v x d e ∧
       (∀ u, mean v d u = delta i u - delta j u) ∧
       ∀ r, total σ v d r = delta (σ i) r - delta (σ j) r := by
  obtain ⟨j,hj,eq,mj,p,q⟩ := partner hx.1 hx.2.1 hx.2.2.1 hx.allowed hi
  obtain ⟨d,hd,ed⟩ := transfer hx eq hi mj p
  obtain ⟨e,he,ee⟩ := transfer hx eq.symm mj hi q
  refine ⟨j,d,e,hj,mj,⟨hd,he,fun u => by rw [ed,ee];ring⟩,ed,?_⟩
  intro r
  simp [total,ed,sum_sub_distrib,delta,bundle_of]


def Closed (σ : Fin n → Fin t) (v : Fin n → ℝ) (R : Finset (Fin t)) (d : Mat n) :=
  (∀ r ∈ R, total σ v d r = 0) ∧ ∃ a, mean v d a ≠ 0

def Loose (σ : Fin n → Fin t) (v : Fin n → ℝ) (x : Mat n) (R S : Finset (Fin t)) (i : Fin n) (d : Mat n) :=
  ∃ j, Mix v x j ∧ (σ j ∈ S ∨ σ j ∉ R) ∧ σ j ≠ σ i ∧
    (∀ r, total σ v d r = delta (σ i) r - delta (σ j) r) ∧
    (∀ u, σ u ∈ S → mean v d u = -delta j u) ∧ mean v d i = 1

def Thin (σ : Fin n → Fin t) (v : Fin n → ℝ) (x : Mat n) (R : Finset (Fin t)) :=
  ∃ i, σ i ∈ R ∧ Mix v x i ∧ ∀ j, σ j = σ i → Mix v x j → j = i

lemma walk (hx : Proper g x) {R : Finset (Fin t)} (hn : ¬ Thin σ v x R)
    (m : ℕ) (S : Finset (Fin t)) (hm : t ≤ S.card+m)
    (i : Fin n) (hi : Mix v x i) (hs : σ i ∉ S) :
    ∃ d e, PairDir g v x d e ∧ (Closed σ v R d ∨ Loose σ v x R S i d) := by
  induction m generalizing i S with
  | zero =>
    have u := card_le_univ (insert (σ i) S)
    rw [card_insert_of_notMem hs,Fintype.card_fin] at u
    omega
  | succ m ih =>
    obtain ⟨j,d,e,hj,mj,pair,c,cost⟩ := two (σ := σ) hx hi
    have ei : mean v d i = 1 := by simp [c,delta,hj]
    by_cases h : σ j = σ i
    · exact ⟨d,e,pair,Or.inl ⟨fun r _ => by rw [cost,h,sub_self],i,by rw [ei];norm_num⟩⟩
    by_cases ht : σ j ∈ S ∨ σ j ∉ R
    · refine ⟨d,e,pair,Or.inr ⟨j,mj,ht,h,cost,?_,ei⟩⟩
      intro u hu
      have ne : i ≠ u := fun e => hs (e.symm ▸ hu)
      simp [c,delta,ne]
    push Not at ht
    obtain ⟨a,ha,ma,na⟩ : ∃ a, σ a = σ j ∧ Mix v x a ∧ a ≠ j := by
      by_contra! he
      exact hn ⟨j,ht.2,mj,he⟩
    have he : σ a ∉ insert (σ i) S := by simp [ha,h,ht.1]
    obtain ⟨f,w,pf,b⟩ := ih (insert (σ i) S) (by rw [card_insert_of_notMem hs];omega) a ma he
    rcases b with b|⟨z,mz,zs,_,zf,zm,za⟩
    · exact ⟨f,w,pf,Or.inl b⟩
    have sum (r) : total σ v (d+f) r = delta (σ i) r - delta (σ z) r := by
      rw [total_add,cost,zf,ha]; ring
    refine ⟨d+f,e+w,pair.plus pf,?_⟩
    by_cases same : σ z = σ i
    · have nai : i ≠ a := by rintro rfl; exact h ha.symm
      exact Or.inl ⟨fun r _ => by rw [sum,same,sub_self],a,
        by simp [mean_add,za,c,delta,nai,na.symm]⟩
    have ne : z ≠ i := fun u => same (congrArg σ u)
    refine Or.inr ⟨z,mz,?_,same,sum,?_,?_⟩
    · simpa [same] using zs
    · intro u hu
      have ne1 : i ≠ u := fun e => hs (e.symm ▸ hu)
      have ne2 : j ≠ u := fun e => ht.1 (e.symm ▸ hu)
      rw [mean_add,c,zm u (mem_insert_of_mem hu)]
      simp [delta,ne1,ne2]
    · rw [mean_add,ei,zm i (mem_insert_self _ _)]
      simp [delta,ne]

lemma loop (hx : Proper g x) (R : Finset (Fin t)) (hn : ¬ Thin σ v x R)
    (hm : ∃ i, Mix v x i) :
    ∃ d e, PairDir g v x d e ∧ Closed σ v R d := by
  by_cases outside : ∃ i, Mix v x i ∧ σ i ∉ R
  · obtain ⟨i,hi,ni⟩ := outside
    obtain ⟨d,e,p,b⟩ := walk hx hn t ∅ (by simp) i hi (by simp)
    refine ⟨d,e,p,?_⟩
    rcases b with b|⟨j,_,hj,_,eq,_,h⟩
    · exact b
    have nj : σ j ∉ R := by simpa using hj
    refine ⟨?_,i,by rw [h];norm_num⟩
    intro r hr
    have ne : σ i ≠ r := fun u => ni (u.symm ▸ hr)
    have ne' : σ j ≠ r := fun u => nj (u.symm ▸ hr)
    simp [eq,delta,ne,ne']
  · obtain ⟨i,hi⟩ := hm
    obtain ⟨d,e,p,b⟩ := walk hx hn t ∅ (by simp) i hi (by simp)
    refine ⟨d,e,p,?_⟩
    rcases b with b|⟨j,mj,hj,_⟩
    · exact b
    exact (outside ⟨j,mj,by simpa using hj⟩).elim


def quality (v : Fin n → ℝ) (x : Mat n) := ∑ i, (mean v x i)^2
def slice (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t) (v : Fin n → ℝ)
    (x : Mat n) (R : Finset (Fin t)) : Set (Mat n) :=
  {y | Proper g y ∧ (∀ i, ¬ Mix v x i → ∀ j, y i j = x i j) ∧
    ∀ r ∈ R, total σ v y r = total σ v x r}

lemma compactSlice (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t)
    (v : Fin n → ℝ) (x : Mat n) (R : Finset (Fin t)) :
    IsCompact (slice g σ v x R) := by
  apply (show IsCompact (Set.Icc (0 : Mat n) 1) from isCompact_Icc).of_isClosed_subset
  · unfold slice Proper
    simp only [Set.setOf_and,Set.setOf_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals
      first
      | apply isClosed_le
        all_goals fun_prop
      | apply isClosed_eq
        all_goals simp only [total,mean] <;> fun_prop
      | apply isClosed_eq
        all_goals fun_prop
  · intro y hy
    refine ⟨hy.1.1,fun i j => ?_⟩
    exact (single_le_sum (fun b _ => hy.1.1 i b) (mem_univ j)).trans_eq (hy.1.2.1 i)

def shift (x d : Mat n) (a : ℝ) : Mat n := fun i j => x i j + a * d i j

lemma mean_shift (v : Fin n → ℝ) (x d : Mat n) (a : ℝ) (i) :
    mean v (shift x d a) i = mean v x i + a * mean v d i := by
  simp [mean,shift,add_mul,mul_assoc,sum_add_distrib,mul_sum]

open Filter Topology

lemma near (hx : Proper g x) (hd : Dir g v x d) :
    ∀ᶠ a in nhds (0:ℝ), 0 ≤ a → ∀ i j, 0 ≤ shift x d a i j := by
  have h : ∀ i j, ∀ᶠ a in nhds (0:ℝ), 0 ≤ a → 0 ≤ shift x d a i j := by
    intro i j
    rcases (hx.1 i j).eq_or_lt with hz|hp
    · exact Filter.Eventually.of_forall fun a ha =>
        add_nonneg (hx.1 _ _) (mul_nonneg ha (hd.1 i j hz.symm))
    · have cnt : Continuous (fun a => shift x d a i j) := by unfold shift; fun_prop
      have hp' : 0 < shift x d 0 i j := by simpa [shift] using hp
      exact ((isOpen_lt continuous_const cnt).eventually_mem hp').mono
        (fun a ha _ => le_of_lt ha)
  have u : ∀ᶠ a in nhds (0:ℝ), ∀ i j, 0 ≤ a → 0 ≤ shift x d a i j := by
    simp only [Filter.eventually_all]
    exact h
  exact u.mono fun a ha h0 i j => ha i j h0

lemma stay {y : Mat n} {R : Finset (Fin t)} (hy : y ∈ slice g σ v x R)
    (hd : Dir g v y d) (hz : ∀ r ∈ R, total σ v d r = 0) (a : ℝ)
    (hp : ∀ i j, 0 ≤ shift y d a i j) : shift y d a ∈ slice g σ v x R := by
  obtain ⟨h,eq,tot⟩ := hy
  obtain ⟨_,dr,dc,dg,fixed⟩ := hd
  refine ⟨⟨hp,?_,?_,?_⟩,?_,?_⟩
  · simp [shift,sum_add_distrib,← mul_sum,dr,h.2.1]
  · simp [shift,sum_add_distrib,← mul_sum,dc,h.2.2.1]
  · intro i j ne; simp [shift,h.2.2.2 _ _ ne,dg _ _ ne]
  · intro i hi j
    have nh : ¬ Mix v y i := by simpa [Mix,eq i hi] using hi
    simp [shift,eq i hi,fixed i nh]
  · intro r hr
    unfold total
    simp only [mean_shift,sum_add_distrib,← mul_sum]
    change total σ v y r + a * total σ v d r = total σ v x r
    rw [tot r hr,hz r hr,mul_zero,add_zero]

lemma maximize (hx : Proper g x) (σ : Fin n → Fin t) (v : Fin n → ℝ)
    (R : Finset (Fin t)) :
    ∃ y ∈ slice g σ v x R, (∃ i, Mix v y i) → Thin σ v y R := by
  have cont : Continuous (quality v) := by unfold quality mean; fun_prop
  obtain ⟨y,hy,best⟩ := (compactSlice g σ v x R).exists_isMaxOn
    ⟨x,hx,fun _ _ _ => rfl,fun _ _ => rfl⟩ cont.continuousOn
  refine ⟨y,hy,fun hm => ?_⟩
  by_contra hn
  obtain ⟨d,e,⟨hd,he,neg⟩,bal,i,hi⟩ := loop hy.1 R hn hm
  have be (r) (hr : r ∈ R) : total σ v e r = 0 := by
    simp only [total,neg,sum_neg_distrib]
    exact neg_eq_zero.mpr (bal r hr)
  obtain ⟨a,ha,pa,qa⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ a in nhdsWithin (0:ℝ) (Set.Ioi 0), a ∈ Set.Ioi 0)
    (((near hy.1 hd).and (near hy.1 he)).filter_mono nhdsWithin_le_nhds)).exists
  have pos : 0 < a := ha
  have bd := best (stay hy hd bal a (pa pos.le))
  have bE := best (stay hy he be a (qa pos.le))
  have improve : quality v y + quality v y <
      quality v (shift y d a) + quality v (shift y e a) := by
    unfold quality
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · rw [mean_shift,mean_shift,neg]
      nlinarith [sq_nonneg (a * mean v d j)]
    · rw [mean_shift,mean_shift,neg]
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero pos.ne' hi)]
  exact improve.not_ge (add_le_add bd bE)


lemma frozen (hx : Proper g x) {i : Fin n} (hi : ¬ Mix v x i)
    {j : Fin n} (hj : 0 < x i j) : v j = mean v x i := by
  calc
    v j = (∑ u, x i u) * v j := by rw [hx.2.1,one_mul]
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun u _ => by
        rcases (hx.1 i u).eq_or_lt with h|h
        · rw [← h,zero_mul,zero_mul]
        have eq : v j = v u := le_antisymm
          (not_lt.mp (fun l => hi ⟨u,j,h,hj,l⟩))
          (not_lt.mp (fun l => hi ⟨j,u,hj,h,l⟩))
        rw [eq]

lemma round (σ : Fin n → Fin t) {W : ℝ} (hv : ∀ b, 0 ≤ v b ∧ v b ≤ W) (hW : 0 ≤ W)
    (hx : Proper g x) (m : ℕ) (R : Finset (Fin t)) (hR : R.card ≤ m) :
    ∃ e : Fin n ≃ Fin n, (∀ i, g i = g (e i)) ∧ (∀ i, ¬ Mix v x i → v (e i) = mean v x i) ∧
      ∀ r ∈ R, |(∑ i ∈ bundle_of σ r, v (e i)) - total σ v x r| ≤ W := by
  induction m using Nat.strong_induction_on generalizing x R with
  | h m ih =>
    obtain ⟨y,hy,thin⟩ := maximize hx σ v R
    obtain ⟨py,fix,tot⟩ := hy
    have stable (i) (hi : ¬ Mix v x i) : ¬ Mix v y i ∧ mean v y i = mean v x i := by
      exact ⟨by simpa [Mix,mean,fix i hi] using hi, by simp [mean,fix i hi]⟩
    by_cases hm : ∃ i, Mix v y i
    · obtain ⟨b,hb,_,uniq⟩ := thin hm
      have lt : (R.erase (σ b)).card < m := (card_erase_lt_of_mem hb).trans_le hR
      obtain ⟨e,eg,ef,ec⟩ := ih _ lt py _ le_rfl
      refine ⟨e,eg,fun i hi => (ef i (stable i hi).1).trans (stable i hi).2,?_⟩
      intro r hr
      rw [← tot r hr]
      by_cases er : r = σ b
      · subst r
        have h : (∑ i ∈ bundle_of σ (σ b), v (e i)) - total σ v y (σ b) =
            v (e b) - mean v y b := by
          unfold total
          rw [← sum_sub_distrib,sum_eq_single b]
          · intro i hi hn
            exact sub_eq_zero.mpr (ef i (fun mix => hn (uniq i (mem_filter.mp hi).2 mix)))
          · simp [bundle_of]
        have high : mean v y b ≤ W := by
          calc
            _ ≤ ∑ j, y b j * W := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (py.1 _ _)
            _ = W := by rw [← sum_mul,py.2.1,one_mul]
        have low : 0 ≤ mean v y b := sum_nonneg fun j _ => mul_nonneg (py.1 _ _) (hv j).1
        rw [h,abs_le]; constructor <;> linarith [(hv (e b)).1,(hv (e b)).2]
      exact ec r (mem_erase.mpr ⟨er,hr⟩)
    push Not at hm
    obtain ⟨e,he⟩ := NeckHall.threshold y (ε := 0) rfl le_rfl (by simp) py.1 py.2.1 py.2.2.1
    have eq (i) := frozen py (hm i) (he i)
    refine ⟨e,fun i => py.allowed _ _ (he i),fun i h => (eq i).trans (stable i h).2,?_⟩
    intro r hr
    rw [← tot r hr]
    simpa [eq,total] using hW

end
end NeckSlot

open Finset in
theorem necklace_slot_rebalancing {n k t : ℕ} (g : Fin n → Fin k ⊕ Fin n) (σ : Fin n → Fin t)
    (v : Fin n → ℝ) (W : ℝ) (hv : ∀ b, 0 ≤ v b ∧ v b ≤ W)
    (x : Fin n → Fin n → ℝ) (hx : ∀ i j, 0 ≤ x i j) (hr : ∀ i, ∑ j, x i j = 1)
    (hc : ∀ j, ∑ i, x i j = 1) (hg : ∀ i j, 0 < x i j → g i = g j) (hW : 0 ≤ W) :
    ∃ e : Fin n ≃ Fin n, (∀ i, g i = g (e i)) ∧
      ∀ r, |(∑ i ∈ bundle_of σ r, v (e i)) - ∑ i ∈ bundle_of σ r, ∑ j, x i j * v j| ≤ W := by
  have prop : NeckSlot.Proper g x := by
    refine ⟨hx,hr,hc,fun i j ne => le_antisymm ?_ (hx i j)⟩
    exact not_lt.mp (fun h => ne (hg _ _ h))
  obtain ⟨e,he,_,eb⟩ := NeckSlot.round σ hv hW prop _ univ le_rfl
  exact ⟨e,he,fun r => eb r (mem_univ r)⟩
