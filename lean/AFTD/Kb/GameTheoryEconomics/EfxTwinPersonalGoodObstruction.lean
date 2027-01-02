import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMustSplit
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.NotEfxOneActiveCompletion
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_personal_good_obstruction

Topic: fair_division   Node: 9021f9b60aa7

Provenance: helper lemma. OP-7, IN-3967. Obstruction to a fixed assignment of personal goods after finding private pairs. Finite verification follows not_efx_one_active_completion. This example allows unrestricted completion.

There are three positive additive rows with distinct subset sums on R={0,1,2,3,4} and T={5,6}. The floors F exceed the value of T for the first two rows and equal it for the third. No subset of R is worth exactly its row floor. The first two helpers can split R in mutual EFX strictly above their floors. For every mutual EFX split of R by two helpers strictly above their floors, the missing helper prefers a deletion of a seat to her floor. For any mutual EFX pair in R at floors with a spare good g in R, a holder fails a deletion test against T+g. There are no two seats with a spare good in R such that two distinct helpers could each hold the same seat in mutual EFX at floors against the third on the other seat. Every singleton falls below each floor. For each helper i, combining either 3 or 4 with personal good i strictly pays her floor, while pairing it with either other helper's personal good falls short. A complete EFX allocation at floors on R and T exists, but none assigns all three personal goods to their respective helpers.
-/

set_option maxHeartbeats 1800000
namespace EfxAssigned
open EfxSpare EfxTwin EfxThreeFree Finset

def n : I → Fin 7 → ℕ :=
  ![![1025,258,260,3848,3600,2592,1600],
    ![1025,1538,1028,2568,2576,288,3392],
    ![769,770,1284,2312,2320,3104,320]]
def f : I → ℕ := ![4480,3968,3424]
noncomputable def u : Rows 7 := fun i g => n i g
noncomputable def F : I → ℝ := fun i => f i
def R : Bag 7  := {0,1,2,3,4}
def T : Bag 7 := {5,6}
def whole : Bag 7 := {0,1,2,3,4,5,6}
def val (i : I) (P : Bag 7) := ∑ g ∈ P, n i g

lemma num (i : I) (P : Bag 7) : EfxTwin.V (u i) P = (val i P : ℝ) := by
  simp [EfxTwin.V,additive_valuation,u,val]

lemma positive : ∀ i, Pos (u i) := by
  have p : ∀ i g, 0 < n i g := by decide
  intro i g
  exact Nat.cast_pos.mpr (p _ _)

lemma inside (X : Bag 7) : X ⊆ whole := by
  intro g _
  fin_cases g <;> decide

lemma noTie (i : I) (X : Bag 7) (s : X ⊆ R) : EfxTwin.V (u i) X ≠ F i := by
  have p : ∀ j, ∀ Y ∈ R.powerset, val j Y ≠ f j := by decide +kernel
  rw [num,F]
  exact fun e => p i X (mem_powerset.mpr s) (Nat.cast_injective e)

def good (i : I) (X Y : Bag 7) := ∀ g ∈ Y, val i (Y.erase g) ≤ val i X
instance (i : I) (X Y : Bag 7) : Decidable (good i X Y) := by unfold good; infer_instance
lemma pass (i : I) (X Y : Bag 7) : Pass (u i) X Y ↔ good i X Y := by
  simp only [Pass,good,num,Nat.cast_le]

end EfxAssigned
namespace EfxAssigned
open EfxSpare EfxTwin EfxThreeFree Finset

lemma generic : ∀ i, Function.Injective (EfxTwin.V (u i)) := by
  have residue : ∀ (i : I) (g : Fin 7), n i g % 256 = 2 ^ g.val := by decide +kernel
  have binary (i : I) (X : Bag 7) :
      val i X % 256 = ∑ k ∈ X.image Fin.val, (2 : ℕ) ^ k := by
    have bound : (∑ g ∈ X, (2 : ℕ) ^ g.val) < 256 := by
      calc
        _ ≤ ∑ g ∈ whole, (2 : ℕ) ^ g.val := sum_le_sum_of_subset (inside X)
        _ < 256 := by decide +kernel
    rw [sum_image Fin.val_injective.injOn, val, Finset.sum_nat_mod]
    simp only [residue, Nat.mod_eq_of_lt bound]
  intro i X Y h
  rw [num, num] at h
  have e : val i X = val i Y := Nat.cast_injective h
  apply Finset.image_injective (Fin.val_injective (n := 7))
  apply Finset.geomSum_injective (n := 2) le_rfl
  exact (binary i X).symm.trans ((congrArg (fun t : ℕ => t % 256) e).trans (binary i Y))

end EfxAssigned
namespace EfxAssigned
open EfxSpare EfxTwin EfxThreeFree Finset

lemma starter : ∃ P Q, Support u R F 0 1 P Q := by
  refine ⟨{0,3},{1,2,4},⟨by decide,by decide⟩,?_,?_,?_,?_⟩
  · rw [num,F,Nat.cast_lt]
    decide
  · rw [num,F,Nat.cast_lt]
    decide
  · rw [pass]
    decide
  · rw [pass]
    decide

lemma blocked : ∀ i j k P Q, Apart i j k → Support u R F i j P Q →
    F k < score (u k) P Q := by
  have check : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      ∀ P ∈ R.powerset, f i < val i P → f j < val j (R \ P) →
        good i P (R \ P) → good j (R \ P) P →
        (∃ g ∈ P, f k < val k (P.erase g)) ∨
        (∃ g ∈ R \ P, f k < val k ((R \ P).erase g)) := by
    decide +kernel
  intro i j k P Q d s
  obtain ⟨⟨pq,tot⟩,fi,fj,ip,jq⟩ := s
  have sub : P ⊆ R := by rw [← tot]; exact subset_union_left
  have eq : R \ P = Q := by
    rw [← tot]
    ext t
    simp only [mem_sdiff,mem_union]
    exact ⟨fun t => t.1.resolve_left t.2,fun h => ⟨.inr h,disjoint_left.mp pq.symm h⟩⟩
  have cert := check i j k d.1 d.2.1 d.2.2 P (mem_powerset.mpr sub)
  rw [eq] at cert
  rw [num,F,Nat.cast_lt] at fi fj
  unfold score
  rcases cert fi fj ((pass i P Q).mp ip) ((pass j Q P).mp jq) with ⟨g,hg,v⟩|⟨g,hg,v⟩
  · refine lt_of_lt_of_le ?_ ((erasePrice hg).trans (le_max_left _ _))
    rw [num,F,Nat.cast_lt]
    exact v
  · refine lt_of_lt_of_le ?_ ((erasePrice hg).trans (le_max_right _ _))
    rw [num,F,Nat.cast_lt]
    exact v

-- With a spare outside good the two floor tests alone suffice.
lemma omitted : Omit u F R T := by
  have check : ∀ i j : I, i ≠ j →
      ∀ X ∈ R.powerset, f i ≤ val i X →
      ∀ Y ∈ (R \ X).powerset, f j ≤ val j Y →
      ∀ g ∈ R \ (X ∪ Y), good i X (insert g T) → good j Y (insert g T) → False := by
    decide +kernel
  intro i j X Y g ne xy sub gg ax byy px py
  have xs : X ⊆ R := subset_union_left.trans sub
  have ys : Y ⊆ R \ X := subset_sdiff.mpr ⟨subset_union_right.trans sub,xy.symm⟩
  have fi := ax.1
  have fj := byy.1
  rw [num,F,Nat.cast_le] at fi fj
  exact check i j ne X (mem_powerset.mpr xs) fi Y (mem_powerset.mpr ys) fj g gg
    ((pass _ _ _).mp px) ((pass _ _ _).mp py)

end EfxAssigned
namespace EfxAssigned
open EfxSpare EfxTwin EfxThreeFree Finset

def fits (i : I) (X Y Z : Bag 7) :=
  f i ≤ val i X ∧ good i X Y ∧ good i X Z

lemma flip {i : I} {X Y Z : Bag 7} (h : fits i X Y Z) : fits i X Z Y :=
  ⟨h.1,h.2.2,h.2.1⟩

lemma checked : ∀ Z ∈ whole.powerset, 2 ∈ Z → f 2 ≤ val 2 Z →
    ∀ X ∈ (whole \ Z).powerset, 0 ∈ X → f 0 ≤ val 0 X →
    let Y := (whole \ Z) \ X
    1 ∈ Y → f 1 ≤ val 1 Y →
    good 0 X Y → good 0 X Z → good 1 Y X → good 1 Y Z →
    good 2 Z X → good 2 Z Y → False := by
  decide +kernel

lemma fixed {X Y Z : Bag 7}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (e : X ∪ Y ∪ Z = whole)
    (ma : 0 ∈ X) (mb : 1 ∈ Y) (mc : 2 ∈ Z)
    (a : fits 0 X Y Z) (b : fits 1 Y X Z) (c : fits 2 Z X Y) : False := by
  have eq : (whole \ Z) \ X = Y := by
    ext g
    rw [← e]
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => (h.1.1.resolve_right h.1.2).resolve_left h.2,
      fun h => ⟨⟨Or.inl (Or.inr h), disjoint_left.mp yz h⟩,disjoint_left.mp xy.symm h⟩⟩
  have h := checked Z (mem_powerset.mpr (inside _)) mc c.1 X
    (mem_powerset.mpr (subset_sdiff.mpr ⟨inside _,xz⟩)) ma a.1
  dsimp only at h
  rw [eq] at h
  exact h mb b.1 a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2

lemma fit {i : I} {X Y Z : Bag 7} (h : Take u F i X Y) (p : Pass (u i) X Z) :
    fits i X Y Z := by
  have low := h.1
  rw [F,num,Nat.cast_le] at low
  exact ⟨low,(pass _ _ _).mp h.2,(pass _ _ _).mp p⟩

lemma unshared (i j k : I) (X Y : Bag 7) (s : Shared u F R X Y i j k) : False := by
  have cert : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      ∀ P ∈ R.powerset, f a ≤ val a P → f b ≤ val b P →
      ∀ Q ∈ (R \ P).powerset, f c ≤ val c Q → (R \ (P ∪ Q)).Nonempty → False := by
    decide +kernel
  have pi := s.left.1
  have pj := s.right.1
  have qk := s.lone.1
  rw [F,num,Nat.cast_le] at pi pj qk
  exact cert i j k s.apart.1 s.apart.2.1 s.apart.2.2 X
    (mem_powerset.mpr (subset_union_left.trans s.sub)) pi pj Y
    (mem_powerset.mpr (subset_sdiff.mpr ⟨subset_union_right.trans s.sub,s.xy.symm⟩)) qk s.spare

lemma freeMove : Complete u F (R ∪ T) := by
  refine ⟨0,1,2,{4,6},{1,2,3},{0,5},⟨by decide,by decide,by decide⟩,by decide,by decide,
    by decide,by decide,⟨?_,?_⟩,?_,⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩ <;>
    first | (rw [F,num,Nat.cast_le]; decide) | (rw [pass]; decide)

end EfxAssigned
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_personal_good_obstruction :
    ∃ (u : Rows 7) (F : I → ℝ) (R T : Bag 7),
    R = {0,1,2,3,4} ∧ T = {5,6} ∧ ActiveData u F R T 0 1 2 ∧
    (∀ i j k X Y, ¬ Shared u F R X Y i j k) ∧
    (∀ (i : I) (g : Fin 7), u i g < F i) ∧
    (∀ (i j : I) (b : Fin 7), i ≠ j → b ∈ ({3,4} : Bag 7) →
      EfxTwin.V (u i) {j.castLE (by decide : 3 ≤ 7),b} < F i ∧
      F i < EfxTwin.V (u i) {i.castLE (by decide : 3 ≤ 7),b}) ∧
    Complete u F (R ∪ T) ∧
    ¬ ∃ X Y Z : Bag 7, 0 ∈ X ∧ 1 ∈ Y ∧ 2 ∈ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧
      Disjoint Y Z ∧ X ∪ Y ∪ Z = R ∪ T ∧ Take u F 0 X Y ∧ Pass (u 0) X Z ∧
      Take u F 1 Y X ∧ Pass (u 1) Y Z ∧ Take u F 2 Z X ∧ Pass (u 2) Z Y := by
  refine ⟨EfxAssigned.u,EfxAssigned.F,EfxAssigned.R,EfxAssigned.T,rfl,rfl,⟨⟨by decide,by decide,by decide⟩,EfxAssigned.positive,EfxAssigned.generic,
      ⟨5,by decide⟩,by decide,?_,?_,?_,EfxAssigned.noTie,EfxAssigned.starter,EfxAssigned.blocked,EfxAssigned.omitted⟩,EfxAssigned.unshared,?_,?_,EfxAssigned.freeMove,?_⟩
  · rw [EfxAssigned.num,EfxAssigned.F,Nat.cast_lt]; decide
  · rw [EfxAssigned.num,EfxAssigned.F,Nat.cast_lt]; decide
  · rw [EfxAssigned.num,EfxAssigned.F]
    exact congrArg Nat.cast (by decide : EfxAssigned.val 2 EfxAssigned.T = EfxAssigned.f 2)
  · simp only [EfxAssigned.u,EfxAssigned.F,Nat.cast_lt]
    decide +kernel
  · simp only [EfxAssigned.num,EfxAssigned.F,Nat.cast_lt]
    decide +kernel
  rintro ⟨X,Y,Z,ma,mb,mc,xy,xz,yz,tot,a,az,b,bz,c,cy⟩
  exact EfxAssigned.fixed xy xz yz (tot.trans (by decide)) ma mb mc
    (EfxAssigned.fit a az) (EfxAssigned.fit b bz) (EfxAssigned.fit c cy)
