import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPricedPadding
import AFTD.Kb.GameTheoryEconomics.EfxEfficientPricedLeftovers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientBlockedSharp
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientSpareMatching
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxMaximalBonusMatching

/-!
# efx_priced_cyclic_lower

Topic: fair_division   Node: baede213fff9

Provenance: helper lemma. OP-7, IN-4034. Steps 72, 80–84 and efx_efficient_spare_matching. Fixed extensions in arXiv:2503.01368 §5, charity in arXiv:2102.10654 §4, price comparisons in https://hexagonmath.org/pdf/2612.00534v1#page=13 and https://hexagonmath.org/pdf/2612.11073v1#page=3. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103132 and 103137.

For t≥2 and d≥0 one can achieve the obstruction EfxInert.Bad for 2t+d agents and 5t−1+3d goods with at most t agents having outgoing envy, t−1+d spares and at least t−1 leftovers under any feasible retaining one-bonus round.
-/

set_option maxHeartbeats 1400000
namespace EfxReserves
open Finset EfxTwin EfxTightSpareCycle
variable {t a : ℕ}

abbrev Row (t a : ℕ) := Fin (t+t+a)
abbrev Goods (t a : ℕ) := Fin ((t+t+(t+t)+(t-1))+(a+a+a))
def co (a : ℕ) (i : Agent t) : Row t a := Fin.castAdd a i
def aux (t : ℕ) (i : Fin a) : Row t a := Fin.natAdd (t+t) i
def old (a : ℕ) (x : Item t) : Goods t a := Fin.castAdd (a+a+a) x
def extra (t : ℕ) (x : Fin (a+a+a)) : Goods t a := Fin.natAdd _ x
def lft (t : ℕ) (i : Fin a) : Goods t a := extra t (Fin.castAdd a (Fin.castAdd a i))
def rgt (t : ℕ) (i : Fin a) : Goods t a := extra t (Fin.castAdd a (Fin.natAdd a i))
def red (t : ℕ) (i : Fin a) : Goods t a := extra t (Fin.natAdd (a+a) i)
def lift (a : ℕ) (S : Finset (Item t)) : Finset (Goods t a) := S.image (old a)
def down (S : Finset (Goods t a)) : Finset (Item t) := univ.filter fun x => old a x ∈ S
def seat (t a : ℕ) : Row t a → Finset (Goods t a) :=
  Fin.addCases (fun i => lift a (X t i)) (fun i => {lft t i,rgt t i})
def pool (t a : ℕ) : Finset (Goods t a) :=
  lift a (U t) ∪ univ.image (red t : Fin a → Goods t a)

lemma oi (a : ℕ) : Function.Injective (old (t:=t) a) := by
  intro i j h
  simpa only [old,Fin.castAdd_inj] using h
lemma ci (a : ℕ) : Function.Injective (co (t:=t) a) := by
  intro i j h
  simpa only [co,Fin.castAdd_inj] using h
lemma ai (t : ℕ) : Function.Injective (aux (a:=a) t) := by
  intro i j h
  simpa only [aux,Fin.natAdd_inj] using h
lemma ri (t : ℕ) : Function.Injective (red (a:=a) t) := by
  intro i j h
  simpa only [red,extra,Fin.natAdd_inj] using h

lemma diff (i : Agent t) (j : Fin a) : co a i ≠ aux t j := by
  simp only [co,aux,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega
lemma oe (x : Item t) (y : Fin (a+a+a)) : old a x ≠ extra t y := by
  simp only [old,extra,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega
lemma lr (t : ℕ) (i j : Fin a) : lft t i ≠ rgt t j := by
  simp only [lft,rgt,extra,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega
lemma redL (t : ℕ) (i j : Fin a) : red t i ≠ lft t j := by
  simp only [red,lft,extra,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega
lemma redR (t : ℕ) (i j : Fin a) : red t i ≠ rgt t j := by
  simp only [red,rgt,extra,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega

@[simp] lemma memLift (x : Item t) (S : Finset (Item t)) :
    old a x ∈ lift a S ↔ x ∈ S := by
  simp only [lift,mem_image,(oi a).eq_iff,exists_eq_right]
@[simp] lemma noLift (y : Fin (a+a+a)) (S : Finset (Item t)) :
    extra t y ∉ lift a S := by simp [lift,oe]
@[simp] lemma memDown (x : Item t) (S : Finset (Goods t a)) :
    x ∈ down S ↔ old a x ∈ S := by simp [down]
lemma liftDis {S T : Finset (Item t)} (q : Disjoint S T) :
    Disjoint (lift a S) (lift a T) := by
  refine disjoint_left.mpr ?_
  intro g h h'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact disjoint_left.mp q hx ((memLift _ _).mp h')
lemma downDis {S T : Finset (Goods t a)} (q : Disjoint S T) :
    Disjoint (down S) (down T) :=
  disjoint_left.mpr fun _ h k => disjoint_left.mp q ((memDown _ _).mp h) ((memDown _ _).mp k)

@[simp] lemma seatCo (i : Agent t) : seat t a (co a i) = lift a (X t i) := by simp [seat,co]
@[simp] lemma seatAux (i : Fin a) : seat t a (aux t i) = {lft t i,rgt t i} := by simp [seat,aux]
lemma liftCard (a : ℕ) (S : Finset (Item t)) : (lift a S).card = S.card :=
  card_image_of_injective _ (oi a)
lemma size (i : Row t a) : (seat t a i).card = 2 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change (seat t a (co a j)).card = 2
    rw [seatCo,liftCard,pairs]
  · change (seat t a (aux t j)).card = 2
    simp [lr]
lemma apart (i : Agent t) (j : Fin a) : Disjoint (seat t a (co a i)) (seat t a (aux t j)) := by
  simp [lft,rgt]
lemma dis (t a : ℕ) : is_partial_allocation (seat t a) := by
  intro i j ne
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i b c
    change Disjoint (seat t a (co a b)) (seat t a (co a c))
    rw [seatCo,seatCo]
    exact liftDis (separate _ _ _ (fun e => ne (congrArg (co a) e)))
  · exact apart _ _
  · exact (apart _ _).symm
  rename_i b c
  change Disjoint (seat t a (aux t b)) (seat t a (aux t c))
  have bc : b ≠ c := fun e => ne (congrArg (aux t) e)
  have l : lft t b ≠ lft t c := by simp [lft,extra,bc]
  have r : rgt t b ≠ rgt t c := by simp [rgt,extra,bc]
  simp [l.symm,r.symm,lr,(lr t b c).symm]
lemma spare (i : Row t a) : Disjoint (pool t a) (seat t a i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change Disjoint (pool t a) (seat t a (co a j))
    rw [seatCo]
    refine disjoint_union_left.mpr ⟨liftDis (free _),disjoint_left.mpr ?_⟩
    intro x hx hx'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact noLift _ _ hx'
  change Disjoint (pool t a) (seat t a (aux t j))
  rw [seatAux]
  refine disjoint_union_left.mpr ⟨by simp [lft,rgt],disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  simp [redL,redR] at hx'
lemma full (g : Goods t a) : g ∈ pool t a ∨ ∃ i, g ∈ seat t a i := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) g
  · change old a x ∈ pool t a ∨ ∃ i, old a x ∈ seat t a i
    rcases cover x with h|⟨j,h⟩
    · exact .inl (mem_union_left _ ((memLift _ _).mpr h))
    exact .inr ⟨co a j,by simpa using h⟩
  refine Fin.addCases (fun y => ?_) (fun y => ?_) x
  · refine Fin.addCases (fun z => ?_) (fun z => ?_) y
    · exact .inr ⟨aux t z,by rw [seatAux]; exact mem_insert_self _ _⟩
    exact .inr ⟨aux t z,by rw [seatAux]; exact mem_insert_of_mem (mem_singleton_self _)⟩
  exact .inl (mem_union_right _ (mem_image_of_mem (red t) (mem_univ y)))
lemma countPool (t a : ℕ) : (pool t a).card = t - 1 + a := by
  have h : Disjoint (lift a (U t)) (univ.image (red t : Fin a → Goods t a)) := by
    apply disjoint_left.mpr
    intro g hg hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact noLift _ _ hg
  rw [pool,card_union_of_disjoint h,liftCard,number,card_image_of_injective _ (ri t),
    card_univ,Fintype.card_fin]

variable [NeZero t]

def highItems (t : ℕ) := univ.image (L : Agent t → Item t)
def testRow (t a : ℕ) : Goods t a → ℝ :=
  Fin.addCases (fun x => if x ∈ highItems t then 7 else 1) (fun _ => 4)
noncomputable def vals (t a : ℕ) [NeZero t] : Row t a → Goods t a → ℝ :=
  Fin.addCases (fun i => Fin.addCases (fun x => u t i x + 2) (fun _ => 2))
    (fun _ => testRow t a)
@[simp] lemma vo (i : Agent t) (x : Item t) :
    vals t a (co a i) (old a x) = u t i x + 2 := by simp [vals,co,old]
@[simp] lemma ve (i : Agent t) (x : Fin (a+a+a)) :
    vals t a (co a i) (extra t x) = 2 := by simp [vals,co,extra]
@[simp] lemma vd (i : Fin a) (x : Goods t a) :
    vals t a (aux t i) x = testRow t a x := by simp [vals,aux]

omit [NeZero t] in
@[simp] lemma te (x : Fin (a+a+a)) : testRow t a (extra t x) = 4 := by simp [testRow,extra]
omit [NeZero t] in
@[simp] lemma tl (i : Agent t) : testRow t a (old a (L i)) = 7 := by
  have h : L i ∈ highItems t := mem_image_of_mem _ (mem_univ _)
  simp [testRow,old,h]
omit [NeZero t] in
@[simp] lemma tr (i : Agent t) : testRow t a (old a (R i)) = 1 := by
  have h : R i ∉ highItems t := by simp [highItems,LR]
  simp [testRow,old,h]
omit [NeZero t] in
lemma ts {x : Item t} (h : x ∈ U t) : testRow t a (old a x) = 1 := by
  have no : x ∉ highItems t := by
    intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp (free j) h (mem_insert_self _ _)
  simp [testRow,old,no]
omit [NeZero t] in
lemma testBounds (x : Goods t a) : 0 < testRow t a x ∧ testRow t a x < 8 := by
  refine Fin.addCases (fun y => ?_) (fun y => ?_) x
  · change 0 < testRow t a (old a y) ∧ testRow t a (old a y) < 8
    simp only [testRow,old,Fin.addCases_left]
    split <;> norm_num
  change 0 < testRow t a (extra t y) ∧ testRow t a (extra t y) < 8
  rw [te]; norm_num

lemma smallSet (i : Agent t) (S : Finset (Item t)) :
    EfxTwin.V (vals t a (co a i)) (lift a S) = EfxTwin.V (u t i) S + S.card * (2:ℝ) := by
  unfold EfxTwin.V additive_valuation lift
  rw [sum_image (oi a).injOn]
  simp [sum_add_distrib]

lemma project (i : Agent t) (S : Finset (Goods t a)) :
    EfxTwin.V (vals t a (co a i)) S =
      EfxTwin.V (u t i) (down S) + S.card * (2:ℝ) := by
  let w x := vals t a (co a i) x - 2
  have sub : lift a (down S) ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (memDown _ _).mp hy
  have z : ∑ x ∈ lift a (down S), w x = ∑ x ∈ S, w x := by
    refine sum_subset sub ?_
    intro g
    refine Fin.addCases (fun y => ?_) (fun y => ?_) g
    · change old a y ∈ S → old a y ∉ lift a (down S) → _
      simp; tauto
    change extra t y ∈ S → extra t y ∉ lift a (down S) → w (extra t y) = 0
    simp [w]
  have e : EfxTwin.V (u t i) (down S) = ∑ x ∈ S, w x := by
    rw [← z,lift,sum_image (oi a).injOn]
    simp [w,EfxTwin.V,additive_valuation]
  rw [e]
  simp [w,EfxTwin.V,additive_valuation,sum_sub_distrib]
lemma vc (i j : Agent t) :
    EfxTwin.V (vals t a (co a i)) (seat t a (co a j)) = EfxTwin.V (u t i) (X t j) + 4 := by
  rw [seatCo,smallSet,pairs]
  norm_num
lemma va (i : Agent t) (j : Fin a) :
    EfxTwin.V (vals t a (co a i)) (seat t a (aux t j)) = 4 := by
  rw [seatAux,EfxTwin.V,additive_valuation,sum_pair (lr _ _ _),lft,rgt,ve,ve]
  norm_num

omit [NeZero t] in
lemma testPay (i : Row t a) : EfxTwin.V (testRow t a) (seat t a i) = 8 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change EfxTwin.V (testRow t a) (seat t a (co a j)) = 8
    rw [seatCo,lift,X,image_insert,image_singleton,EfxTwin.V,additive_valuation,
      sum_pair ((oi a).ne (LR _ _)),tl,tr]
    norm_num
  change EfxTwin.V (testRow t a) (seat t a (aux t j)) = 8
  rw [seatAux,EfxTwin.V,additive_valuation,sum_pair (lr _ _ _),lft,rgt,te,te]
  norm_num

lemma vaTest (i : Fin a) : vals t a (aux t i) = testRow t a := funext (vd _)
lemma priceFloor (i : Agent t) (x : Goods t a) : 2 ≤ vals t a (co a i) x := by
  refine Fin.addCases (fun y => ?_) (fun y => ?_) x
  · change 2 ≤ vals t a (co a i) (old a y)
    rw [vo]
    linarith [(bounds i y).1]
  exact (ve i y).ge

lemma both (i : Row t a) (x : Goods t a) :
    0 < vals t a i x ∧ vals t a i x < EfxTwin.V (vals t a i) (seat t a i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change 0 < vals t a (co a j) x ∧ vals t a (co a j) x <
      EfxTwin.V (vals t a (co a j)) (seat t a (co a j))
    refine ⟨by linarith [priceFloor j x],?_⟩
    rw [vc]
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x
    · change vals t a (co a j) (old a y) < _
      rw [vo]
      linarith [(bounds j y).2]
    change vals t a (co a j) (extra t y) < _
    rw [ve,own]
    linarith [dlarge t,Plarge t]
  change 0 < vals t a (aux t j) x ∧ vals t a (aux t j) x <
    EfxTwin.V (vals t a (aux t j)) (seat t a (aux t j))
  rw [vaTest,testPay]
  exact testBounds x
lemma baseFair (i j : Row t a) : Pass (vals t a i) (seat t a i) (seat t a j) := by
  intro x hx
  obtain ⟨g,e⟩ := card_eq_one.mp (show ((seat t a j).erase x).card = 1 by
    rw [card_erase_of_mem hx,size])
  rw [e,EfxTwin.V,additive_valuation,sum_singleton]
  exact (both i g).2.le

lemma optimal (a : ℕ) (ht : 2 ≤ t) : EfxRound.FullEff (vals t a) (seat t a) univ := by
  intro Y p sep _ count rich
  have sz (i) : (Y i).card = 2 := (count i).trans (size _)
  have part : is_partial_allocation (fun i => down (Y (co a i))) :=
    fun i j ne => downDis (sep _ _ ((ci a).ne ne))
  have gains (i : Agent t) :
      EfxTwin.V (u t i) (X t i) ≤ EfxTwin.V (u t i) (down (Y (co a i))) := by
    have h := rich (co a i)
    rw [vc,project,sz] at h
    push_cast at h
    linarith
  have keep (i : Agent t) : seat t a (co a i) = Y (co a i) := by
    refine eq_of_subset_of_card_le ?_ (by rw [sz,size])
    rw [seatCo]
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (memDown _ _).mp (preserve ht _ part gains i hz)
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change EfxTwin.V (vals t a (co a i)) (Y (co a i)) ≤
      EfxTwin.V (vals t a (co a i)) (seat t a (co a i))
    rw [keep]
  change EfxTwin.V (vals t a (aux t i)) (Y (aux t i)) ≤
      EfxTwin.V (vals t a (aux t i)) (seat t a (aux t i))
  rw [vaTest,testPay]
  have small (x) (hx : x ∈ Y (aux t i)) : testRow t a x ≤ 4 := by
    revert hx
    refine Fin.addCases (fun z => ?_) (fun z => ?_) x
    · change old a z ∈ Y (aux t i) → testRow t a (old a z) ≤ 4
      intro hz
      rcases cover z with h|⟨k,h⟩
      · rw [ts h]; norm_num
      have e : old a z ∈ Y (co a k) := by rw [← keep,seatCo,memLift]; exact h
      exact (disjoint_left.mp (sep _ _ (diff k i)) e hz).elim
    exact fun _ => (te z).le
  exact (sum_le_card_nsmul _ _ _ small).trans (by rw [sz];norm_num)

def observers (t a : ℕ) := univ.image fun i : Fin t => co a (A i)

lemma source (i j : Row t a) (loss :
    EfxTwin.V (vals t a i) (seat t a i) < EfxTwin.V (vals t a i) (seat t a j)) :
    ∃ v : Fin t, i = co a (A v) ∧ j = co a (B v) := by
  revert loss
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i
  · refine Fin.addCases (fun y => ?_) (fun y => ?_) j
    · change EfxTwin.V (vals t a (co a x)) (seat t a (co a x)) <
        EfxTwin.V (vals t a (co a x)) (seat t a (co a y)) → _
      rw [vc,vc,add_lt_add_iff_right,envy]
      intro h
      let v : Fin t := ⟨x.val,h.1⟩
      have p : x = A v := Fin.ext rfl
      have q : y = B v := Fin.ext h.2
      exact ⟨v,congrArg (co a) p,congrArg (co a) q⟩
    change EfxTwin.V (vals t a (co a x)) (seat t a (co a x)) <
        EfxTwin.V (vals t a (co a x)) (seat t a (aux t y)) → _
    rw [vc,va,own]
    intro h
    linarith [dlarge t,Plarge t]
  change EfxTwin.V (vals t a (aux t x)) (seat t a (aux t x)) <
      EfxTwin.V (vals t a (aux t x)) (seat t a j) → _
  rw [vaTest,testPay,testPay]
  exact fun h => (lt_irrefl _ h).elim

lemma gaps (t a : ℕ) [NeZero t] : EfxRelay.Covers (vals t a) (seat t a) (pool t a) := by
  intro i j g _
  rcases le_or_gt (EfxTwin.V (vals t a i) (seat t a j))
      (EfxTwin.V (vals t a i) (seat t a i)) with le|lt
  · exact le.trans (le_add_of_nonneg_right (both i g).1.le)
  obtain ⟨v,rfl,rfl⟩ := source _ _ lt
  rw [vc,vc,own,EfxTwin.V,additive_valuation,X,sum_pair (LR _ _),
    priceA v (show L (B v) ∈ X t (B v) by simp [X]),
    priceA v (show R (B v) ∈ X t (B v) by simp [X])]
  linarith [priceFloor (A v) g]

variable {Z : Row t a → Finset (Goods t a)}

lemma redMiss (fit : EfxOffer.Fits (vals t a) (seat t a) (pool t a) Z)
    (i : Agent t) (k : Fin a) (got : red t k ∈ Z (co a i)) :
    ∃ j : Fin a, ∀ b, red t b ∉ Z (aux t j) := by
  by_contra! all
  choose f hf using all
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    exact disjoint_left.mp (fit.1 _ _ ((ai t).ne ne)) (hf x)
      (by rw [eq];exact hf y)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj k
  exact disjoint_left.mp (fit.1 _ _ (diff i j)) got (by rw [← hj]; exact hf j)

lemma noRed (fit : EfxOffer.Fits (vals t a) (seat t a) (pool t a) Z)
    (i : Agent t) (k : Fin a) : red t k ∉ Z (co a i) := by
  intro got
  obtain ⟨j,low⟩ := redMiss fit i k got
  have cheap (x) (hx : x ∈ Z (aux t j)) : testRow t a x ≤ 1 := by
    rcases mem_union.mp (fit.2.1 _ hx) with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (ts hy).le
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact (low b hx).elim
  have pay : EfxTwin.V (testRow t a) (seat t a (aux t j) ∪ Z (aux t j)) ≤ 9 := by
    have price : EfxTwin.V (testRow t a) (Z (aux t j)) ≤ 1 := by
      apply (sum_le_card_nsmul _ _ _ cheap).trans
      rw [nsmul_eq_mul,mul_one]
      exact_mod_cast fit.2.2.1 (aux t j)
    have add : EfxTwin.V (testRow t a) (seat t a (aux t j) ∪ Z (aux t j)) =
        EfxTwin.V (testRow t a) (seat t a (aux t j)) + EfxTwin.V (testRow t a) (Z (aux t j)) :=
      sum_union ((spare _).mono_left (fit.2.1 _)).symm
    rw [add,testPay]
    linarith
  have h : old a (R i) ∈ seat t a (co a i) := by simp [X]
  have before := fit.2.2.2 _ _ (diff i j).symm _ (mem_union_left _ h)
  rw [vaTest] at before
  have sub : {old a (L i),red t k} ⊆
      (seat t a (co a i) ∪ Z (co a i)).erase (old a (R i)) := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_erase.mpr ⟨(oi a).ne (LR _ _),mem_union_left _ (by simp [X])⟩
    exact mem_erase.mpr ⟨(oe _ _).symm,mem_union_right _ got⟩
  have q : EfxTwin.V (testRow t a) {old a (L i),red t k} ≤ 9 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => (testBounds y).1.le)).trans
      (before.trans pay)
  rw [EfxTwin.V,additive_valuation,red,sum_pair (oe _ _),tl,te] at q
  norm_num at q

lemma oldOnly (fit : EfxOffer.Fits (vals t a) (seat t a) (pool t a) Z)
    (i : Agent t) (ne : Z (co a i) ≠ ∅) : ∃ g ∈ U t, Z (co a i) = {old a g} := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
  rcases mem_union.mp (fit.2.1 _ hx) with h|h
  · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact ⟨g,hg,eq_singleton_iff_unique_mem.mpr ⟨hx,fun b hb =>
      card_le_one.mp (fit.2.2.1 _) _ hb _ hx⟩⟩
  obtain ⟨b,_,rfl⟩ := mem_image.mp h
  exact (noRed fit i b hx).elim

lemma force (fit : EfxOffer.Fits (vals t a) (seat t a) (pool t a) Z)
    (i j : Agent t) (ne : i ≠ j)
    (bad : ∀ g ∈ U t, ¬ Pass (u t i) (X t i) (insert g (X t j)))
    (same : Z (co a i) = ∅) : Z (co a j) = ∅ := by
  by_contra diff
  obtain ⟨g,gu,held⟩ := oldOnly fit j diff
  have h := fit.2.2.2 _ _ ((ci a).ne ne)
  rw [same,union_empty,held,union_comm (seat _ _ _),singleton_union,seatCo j] at h
  apply bad g gu
  intro x hx
  have eq : insert (old a g) (lift a (X t j)) = lift a (insert g (X t j)) := by
    simp [lift]
  rw [eq] at h
  have q := h (old a x) ((memLift _ _).mpr hx)
  have er : (lift a (insert g (X t j))).erase (old a x) = lift a ((insert g (X t j)).erase x) := by
    ext y
    refine Fin.addCases (fun z => ?_) (fun z => ?_) y
    · change old a z ∈ _ ↔ old a z ∈ _
      simp [(oi a).eq_iff]
    change extra t z ∈ _ ↔ extra t z ∈ _
    simp
  rw [er,vc,smallSet,card_erase_of_mem hx,
    card_insert_of_notMem (disjoint_left.mp (free j) gu),pairs] at q
  norm_num at q
  linarith

open scoped Fin.CommRing in
lemma unchanged (ht : 2 ≤ t) (fit : EfxOffer.Fits (vals t a) (seat t a) (pool t a) Z) :
    ∀ i, Z (co a i) = ∅ := by
  have bToA (i : Fin t) : Z (co a (B i)) = ∅ → Z (co a (A (i+1))) = ∅ :=
    force fit _ _ (AB _ _).symm (fun _ h => failA i h)
  have aToB (i : Fin t) : Z (co a (A i)) = ∅ → Z (co a (B i)) = ∅ :=
    force fit _ _ (AB _ _) (fun _ h => failB i h)
  have some : ∃ i : Fin t, Z (co a (B i)) = ∅ := by
    by_contra! no
    apply short ht (fun j => down (Z (co a j)))
      (fun i j ne => downDis (fit.1 _ _ ((ci a).ne ne)))
    intro i
    obtain ⟨g,gu,hg⟩ := oldOnly fit _ (nonempty_iff_ne_empty.mp (no i))
    exact ⟨g,gu,(memDown _ _).mpr (by rw [hg]; simp)⟩
  obtain ⟨i,hi⟩ := some
  have all := cycle (fun j => Z (co a (B j)) = ∅) (fun j h => aToB _ (bToA j h)) (i:=i) hi
  intro j
  rcases casesAB j with ⟨j,rfl⟩|⟨j,rfl⟩
  · simpa using bToA (j-1) (all _)
  exact all j

end EfxReserves
open Finset EfxTwin EfxTightSpareCycle EfxReserves

theorem efx_priced_cyclic_lower (t d : ℕ) (ht : 2 ≤ t) :
    EfxInert.Bad (t+t+d) (t+t+(t+t)+(t-1)+(d+d+d)) t (t-1+d) (t-1) := by
  let : NeZero t := ⟨by omega⟩
  refine ⟨vals t d,seat t d,pool t d,observers t d,fun i g => (both i g).1,
    dis _ _,size,spare,full,countPool _ _,fun i j _ => baseFair i j,optimal d ht,gaps _ _,?_,?_,?_,?_⟩
  · unfold observers
    exact card_image_le.trans (by simp)
  · intro i j lt
    obtain ⟨v,rfl,_⟩ := source i j lt
    exact mem_image_of_mem _ (mem_univ v)
  · refine ⟨co d (A 0),co d (B 0),?_⟩
    rw [vc,vc]
    linarith only [high (0 : Fin t)]
  intro Z fit
  have empty := unchanged ht fit
  constructor
  · have sub : univ.image (co (t:=t) d) ⊆ EfxRelay.EmptySeats Z := by
      intro j h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,empty i⟩
    have bound := card_le_card sub
    rw [card_image_of_injective _ (ci d),card_univ,Fintype.card_fin] at bound
    have left := EfxRelay.leftCount fit
    rw [countPool] at left
    omega
  intro i h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact empty _
