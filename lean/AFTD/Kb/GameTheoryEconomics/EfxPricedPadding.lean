import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxMaximalBonusMatching
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientSpareMatching
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_priced_padding

Topic: fair_division   Node: 2da933e30631

Provenance: helper lemma. OP-7, IN-4034. Steps 72, 80–84 and efx_efficient_spare_matching. Fixed extensions in arXiv:2503.01368 §5, charity in arXiv:2102.10654 §4, price comparisons in https://hexagonmath.org/pdf/2612.00534v1#page=13 and https://hexagonmath.org/pdf/2612.11073v1#page=3. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103132 and 103137.

Suppose a positive market with n agents, m goods, EFX pairs, efficiency for the multiset of sizes, and s spares each covering all envy gaps, has an envy edge and all enviers belong to a set of at most k agents. Suppose any feasible single-bonus extension leaves at least l goods unused and gives no bonus to any member of that set. The same properties can be achieved for n+1 agents and m+2 goods.
-/

set_option maxHeartbeats 1400000
namespace EfxInert
open Finset EfxTwin EfxOffer EfxRound EfxRelay

def Bad (n m k s l : ℕ) : Prop :=
  ∃ (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m) (T : Finset (Fin n)),
    (∀ i g, 0 < u i g) ∧ is_partial_allocation X ∧
    (∀ i, (X i).card = 2) ∧ (∀ i, Disjoint U (X i)) ∧
    (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧ U.card = s ∧
    (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) ∧
    FullEff u X univ ∧ Covers u X U ∧ T.card ≤ k ∧
    (∀ i j, EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (X j) → i ∈ T) ∧
    (∃ i j, EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (X j)) ∧
    ∀ B, Fits u X U B → l ≤ (Leftover U B).card ∧ ∀ i ∈ T, B i = ∅

end EfxInert

namespace EfxInert
open Finset EfxTwin EfxOffer EfxRound EfxRelay

variable {m n : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m} {U : Bag m}
  {c : Fin n → ℝ}

def lift (g : Fin m) := g.succ.succ
def up (S : Bag m) : Bag (m+1+1) := S.image lift
def down (S : Bag (m+1+1)) : Bag m := univ.filter fun g => lift g ∈ S
def pair (m : ℕ) : Bag (m+1+1) := {0,(0 : Fin (m+1)).succ}
def seats (X : Fin n → Bag m) : Fin (n+1) → Bag (m+1+1) :=
  Fin.cases (pair m) fun i => up (X i)
noncomputable def val (u : Fin n → Fin m → ℝ) (c : Fin n → ℝ) :
    Fin (n+1) → Fin (m+1+1) → ℝ :=
  Fin.cases (fun x => if x ∈ pair m then 1 else 1/2)
    (fun i => Fin.cases (c i) (Fin.cases (c i) (u i)))

lemma inj : Function.Injective (@lift m) :=
  (Fin.succ_injective _).comp (Fin.succ_injective _)

lemma up_size (S : Bag m) : (up S).card = S.card := card_image_of_injective _ inj

lemma outside (S : Bag m) : Disjoint (up S) (pair m) := by
  apply disjoint_left.mpr
  intro g hg hm
  obtain ⟨x,_,rfl⟩ := mem_image.mp hg
  rcases mem_insert.mp hm with z|z
  · exact Fin.succ_ne_zero _ z
  exact Fin.succ_ne_zero _ (Fin.succ_injective _ (mem_singleton.mp z))

lemma back {S : Bag (m+1+1)} (h : Disjoint S (pair m)) : up (down S) = S := by
  have a : 0 ∉ S := disjoint_right.mp h (by simp [pair])
  have b : (0 : Fin (m+1)).succ ∉ S := disjoint_right.mp h (by simp [pair])
  ext x
  cases x using Fin.cases
  · simp [up,lift,a]
  case succ x =>
    cases x using Fin.cases
    · exact iff_of_false (fun h' => disjoint_left.mp (outside (down S)) h'
        (mem_insert_of_mem (mem_singleton_self _))) b
    case succ y =>
      change lift y ∈ up (down S) ↔ lift y ∈ S
      simp only [up,mem_image,inj.eq_iff,exists_eq_right,down,mem_filter,mem_univ,true_and]

lemma up_dis {S T : Bag m} (h : Disjoint S T) : Disjoint (up S) (up T) := by
  apply disjoint_left.mpr
  intro _ hx hy
  obtain ⟨x,hs,eq⟩ := mem_image.mp hx
  obtain ⟨y,ht,e⟩ := mem_image.mp hy
  exact disjoint_left.mp h hs (inj (e.trans eq.symm) ▸ ht)

lemma project {Z : Fin (n+1) → Bag (m+1+1)} (dis : is_partial_allocation Z) :
    is_partial_allocation (fun i : Fin n => down (Z i.succ)) := by
  intro i j ne
  exact disjoint_left.mpr fun g a b => disjoint_left.mp
    (dis _ _ ((Fin.succ_injective _).ne ne)) (mem_filter.mp a).2 (mem_filter.mp b).2

@[simp] lemma seatsZero : seats X 0 = pair m := by simp [seats]
@[simp] lemma seatsOld (i : Fin n) : seats X i.succ = up (X i) := by simp [seats]
@[simp] lemma valZero (g : Fin (m+1+1)) :
    val u c 0 g = if g ∈ pair m then 1 else 1/2 := by simp [val]
@[simp] lemma valOld (i : Fin n) (g : Fin m) :
    val u c i.succ (lift g) = u i g := by simp [val,lift]

@[simp] lemma pairSize (m : ℕ) : (pair m).card = 2 := by simp [pair]

lemma sizes (sz : ∀ i, (X i).card = 2) (i) : (seats X i).card = 2 := by
  cases i using Fin.cases <;> simp [up_size,sz]

@[simp] lemma sumUp (i : Fin n) (S : Bag m) :
    EfxTwin.V (val u c i.succ) (up S) = EfxTwin.V (u i) S := by
  unfold EfxTwin.V additive_valuation up
  rw [sum_image inj.injOn]
  simp

@[simp] lemma sumNew (i : Fin n) : EfxTwin.V (val u c i.succ) (pair m) = 2 * c i := by
  rw [EfxTwin.V,additive_valuation,pair,sum_pair (Fin.succ_ne_zero _).symm,two_mul]
  simp only [val,Fin.cases_zero,Fin.cases_succ]

@[simp] lemma sumOwn : EfxTwin.V (val u c 0) (pair m) = 2 := by
  norm_num [EfxTwin.V,additive_valuation,pair]

lemma firstPay (sz : ∀ i, (X i).card = 2) (z : Fin (n+1)) :
    EfxTwin.V (val u c 0) (seats X z) ≤ 2 := by
  calc
    _ ≤ ∑ _g ∈ seats X z, (1:ℝ) :=
      sum_le_sum fun g _ => by rw [valZero]; split <;> norm_num
    _ = _ := by rw [sum_const,sizes sz]; norm_num

lemma forced (S : Bag (m+1+1)) (sz : S.card = 2)
    (paid : 2 ≤ EfxTwin.V (val u c 0) S) : S = pair m := by
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp sz
  rw [e,EfxTwin.V,additive_valuation,sum_pair ne,valZero,valZero] at paid
  apply eq_of_subset_of_card_le _ (by rw [pairSize,sz])
  rw [e,insert_subset_iff,singleton_subset_iff]
  split_ifs at paid <;> first | exact ⟨by assumption,by assumption⟩ | norm_num at paid

lemma efficient (sz : ∀ i, (X i).card = 2) (opt : FullEff u X univ) :
    FullEff (val u c) (seats X) univ := by
  intro Z p dis _ count paid
  have size (i) : (Z i).card = 2 := (count i).trans (sizes sz _)
  have h := paid 0
  rw [seatsZero,sumOwn] at h
  have z := forced _ (size 0) h
  let Y (i : Fin n) := down (Z i.succ)
  have old (i : Fin n) : Z i.succ = up (Y i) :=
    (back (z ▸ dis i.succ 0 (Fin.succ_ne_zero _))).symm
  have keep := opt Y (Equiv.refl _) (project dis) (fun _ => subset_univ _)
    (fun i => (up_size _).symm.trans (by rw [← old,size,sz])) (by
      intro i
      have a := paid i.succ
      rwa [seatsOld,old,sumUp,sumUp] at a)
  intro i
  cases i using Fin.cases
  · rw [z,seatsZero]
  case succ i =>
    rw [old,seatsOld,sumUp,sumUp]
    exact keep i

lemma pull {B : Fin (n+1) → Bag (m+1+1)} (r : Fits (val u c) (seats X) (up U) B) :
    ∃ Y, Fits u X U Y ∧ ∀ i : Fin n, B i.succ = up (Y i) := by
  let Y (i : Fin n) := down (B i.succ)
  have old (i : Fin n) : B i.succ = up (Y i) :=
    (back ((outside U).mono_left (r.2.1 _))).symm
  have tot (i : Fin n) : seats X i.succ ∪ B i.succ = up (X i ∪ Y i) := by
    rw [seatsOld,old,up,up,up,image_union]
  refine ⟨Y,⟨project r.1,?_,?_,?_⟩,old⟩
  · intro i g hg
    have a := r.2.1 i.succ (mem_filter.mp hg).2
    obtain ⟨y,hy,e⟩ := mem_image.mp a
    exact inj e ▸ hy
  · intro i
    rw [← up_size,← old]
    exact r.2.2.1 i.succ
  intro i j ne g hg
  have a := r.2.2.2 i.succ j.succ ((Fin.succ_injective _).ne ne) (lift g)
    (by rw [tot]; exact mem_image_of_mem _ hg)
  rw [tot,tot,show (up (X j ∪ Y j)).erase (lift g) = up ((X j ∪ Y j).erase g) from
    (image_erase inj _ _).symm,sumUp,sumUp] at a
  exact a

lemma leftover {B : Fin (n+1) → Bag (m+1+1)} {Y : Fin n → Bag m}
    (z : B 0 = ∅) (old : ∀ i : Fin n, B i.succ = up (Y i)) :
    Leftover (up U) B = up (Leftover U Y) := by
  ext x
  constructor
  · intro hx
    obtain ⟨xu,none⟩ := mem_filter.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp xu
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hg,fun i hi => none i.succ ?_⟩)
    rw [old]
    exact mem_image_of_mem _ hi
  intro hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
  obtain ⟨gu,none⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨mem_image_of_mem _ gu,?_⟩
  intro i gi
  cases i using Fin.cases
  · simp [z] at gi
  case succ i =>
    rw [old] at gi
    obtain ⟨y,hy,e⟩ := mem_image.mp gi
    exact none i (inj e ▸ hy)

lemma passUp (i : Fin n) {S T : Bag m} (pass : Pass (u i) S T) :
    Pass (val u c i.succ) (up S) (up T) := by
  intro x hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
  rw [show (up T).erase (lift g) = up (T.erase g) from (image_erase inj _ _).symm,sumUp,sumUp]
  exact pass g hg

lemma halfPrice (hu : ∀ i g, 0 < u i g) (sz : ∀ i, (X i).card = 2)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j)) (i j : Fin n) :
    0 < EfxTwin.V (u i) (X j) / 2 ∧
      EfxTwin.V (u i) (X j) / 2 ≤ EfxTwin.V (u i) (X i) := by
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp (sz j)
  have pay : EfxTwin.V (u i) (X j) = u i x + u i y := by
    rw [e,EfxTwin.V,additive_valuation,sum_pair ne]
  rw [pay]
  refine ⟨half_pos (add_pos (hu _ _) (hu _ _)),?_⟩
  by_cases eq : i = j
  · subst j
    linarith only [pay,hu i x,hu i y]
  have h := fair i j eq
  rw [e] at h
  have hx := h x (mem_insert_self _ _)
  have hy := h y (mem_insert_of_mem (mem_singleton_self _))
  simp [EfxTwin.V,additive_valuation,ne,ne.symm] at hx hy
  unfold EfxTwin.V additive_valuation
  linarith only [hx,hy]

end EfxInert
open Finset EfxTwin EfxOffer EfxRound EfxRelay EfxInert

theorem efx_priced_padding {n m k s l : ℕ} (h : EfxInert.Bad n m k s l) :
    EfxInert.Bad (n+1) (m+1+1) k s l := by
  classical
  obtain ⟨u,X,U,T,hu,dis,sz,free,all,num,fair,opt,prices,cap,tail,⟨a,b,env⟩,hard⟩ := h
  let d (i : Fin n) := if i = a then b else i
  let c (i : Fin n) := EfxTwin.V (u i) (X (d i)) / 2
  have pc (i) : 0 < c i ∧ c i ≤ EfxTwin.V (u i) (X i) := halfPrice hu sz fair i (d i)
  have eq (i) : 2 * c i = EfxTwin.V (u i) (X (d i)) := by unfold c; ring
  have pos (i) (x) : 0 < val u c i x := by
    cases i using Fin.cases
    · rw [valZero]; split <;> norm_num
    case succ i =>
      cases x using Fin.cases
      · simpa only [EfxInert.val,Fin.cases_zero,Fin.cases_succ] using (pc i).1
      case succ x =>
        cases x using Fin.cases <;> simp only [EfxInert.val,Fin.cases_zero,Fin.cases_succ,hu,(pc i).1]
  have apart (i) : Disjoint (up U) (seats X i) := by
    cases i using Fin.cases
    · rw [seatsZero]; exact outside _
    case succ i => rw [seatsOld]; exact up_dis (free i)
  have covers : Covers (val u c) (seats X) (up U) := by
    intro i j x hx
    obtain ⟨g,gu,rfl⟩ := mem_image.mp hx
    cases i using Fin.cases
    · rw [seatsZero,sumOwn]
      exact (firstPay sz j).trans (le_add_of_nonneg_right (pos _ _).le)
    case succ i =>
      rw [seatsOld,sumUp,valOld]
      cases j using Fin.cases
      · rw [seatsZero,sumNew,eq]
        exact prices _ _ _ gu
      case succ j =>
        rw [seatsOld,sumUp]
        exact prices _ _ _ gu
  have raised : EfxTwin.V (val u c a.succ) (seats X a.succ) <
      EfxTwin.V (val u c a.succ) (seats X 0) := by
    rw [seatsOld,seatsZero,sumUp,sumNew,eq]
    simpa [d] using env
  refine ⟨val u c,seats X,up U,T.image Fin.succ,pos,?_,sizes sz,apart,?_,
    (up_size _).trans num,?_,efficient sz opt,covers,
    (card_image_le.trans cap),?_,⟨_,_,raised⟩,?_⟩
  · intro i j ij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ij rfl).elim
    · rw [seatsZero,seatsOld]; exact (outside _).symm
    · rw [seatsOld,seatsZero]; exact outside _
    case succ.succ i j =>
      rw [seatsOld,seatsOld]
      exact up_dis (dis _ _ (fun e => ij (congrArg Fin.succ e)))
  · intro x
    cases x using Fin.cases
    · exact .inr ⟨0,by simp [pair]⟩
    case succ x =>
      cases x using Fin.cases
      · exact .inr ⟨0,by simp [pair]⟩
      case succ x =>
        rcases all x with xu|⟨i,xi⟩
        · exact .inl (mem_image_of_mem lift xu)
        exact .inr ⟨i.succ,by rw [seatsOld];exact mem_image_of_mem lift xi⟩
  · intro i j ij
    cases i using Fin.cases
    · intro x _
      rw [seatsZero,sumOwn]
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset x _) (fun y _ _ => (pos 0 y).le)).trans
        (firstPay sz j)
    case succ i =>
      rw [seatsOld]
      cases j using Fin.cases
      · rw [seatsZero]
        intro x hx
        have single := card_eq_one.mp (show ((pair m).erase x).card = 1 by
          rw [card_erase_of_mem hx,pairSize])
        obtain ⟨y,hy⟩ := single
        have ym := (mem_erase.mp (show y ∈ (pair m).erase x by simp [hy])).2
        rw [hy,sumUp,EfxTwin.V,additive_valuation,sum_singleton]
        rcases mem_insert.mp ym with rfl|r
        · simpa only [EfxInert.val,Fin.cases_zero,Fin.cases_succ] using (pc i).2
        rw [mem_singleton.mp r]
        simpa only [EfxInert.val,Fin.cases_zero,Fin.cases_succ] using (pc i).2
      case succ j =>
        rw [seatsOld]
        exact passUp _ (fair _ _ (fun e => ij (congrArg Fin.succ e)))
  · intro i j lt
    cases i using Fin.cases
    · rw [seatsZero,sumOwn] at lt
      exact ((firstPay sz j).not_gt lt).elim
    case succ i =>
      apply mem_image_of_mem
      rw [seatsOld,sumUp] at lt
      cases j using Fin.cases
      · rw [seatsZero,sumNew,eq] at lt
        exact tail _ _ lt
      case succ j =>
        rw [seatsOld,sumUp] at lt
        exact tail _ _ lt
  intro B r
  obtain ⟨Y,y,old⟩ := pull r
  obtain ⟨lost,none⟩ := hard Y y
  have no (i : Fin n) (hi : i ∈ T) : B i.succ = ∅ := by simp [old,none _ hi,up]
  have seen : EfxTwin.V (val u c a.succ) (seats X a.succ ∪ B a.succ) <
      EfxTwin.V (val u c a.succ) (seats X 0) := by
    rw [no _ (tail _ _ env),union_empty]
    exact raised
  have z := (EfxRelay.noPrice apart r covers seen (Fin.succ_ne_zero _).symm).1
  refine ⟨?_,?_⟩
  · rw [leftover z old,up_size]
    exact lost
  intro i hi
  obtain ⟨j,jt,rfl⟩ := mem_image.mp hi
  exact no j jt
