import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# not_efx_one_active_completion

Topic: fair_division   Node: 7df741225693

Provenance: helper lemma. OP-7, IN-3918. The one-active case isolated in efx_twin_coverage_of_one_active. Compare arXiv:2612.45371, Proposition D.3, which uses two active helpers.

Negation of the following claim for all finite sets of goods. Let R,T be disjoint sets of goods with T nonempty. Three helpers a,b,c have positive additive values with distinct subset sums in each row. The prescribed floors exceed the values of T to a and b and equal the value of T to c. No floor is attained by any subset of R for that row. Helpers a,b can divide R in mutual EFX strictly above their floors. In every such division by any two helpers the missing helper values an occupied deletion strictly above her floor. Whenever any two helpers receive disjoint parts of R in mutual EFX meeting their floors, for every unused good g of R at least one helper fails a deletion test against T with g added. Then there is a complete EFX division of R and T among the three meeting those floors.
-/

set_option maxHeartbeats 1800000
namespace EfxSevenActive
open EfxSpare EfxTwin EfxThreeFree Finset

def n : I → Fin 7 → ℕ :=
  ![![13057,2050,260,15624,7184,4896,1344],
    ![513,1282,8708,10248,5136,3104,320],
    ![4609,2050,4100,3080,3600,3360,1600]]
def f : I → ℕ := ![14976,9856,8560]
noncomputable def u : Rows 7 := fun i g => n i g
noncomputable def F : I → ℝ := fun i => f i
def R : Bag 7 := {0,1,2,3}
def T : Bag 7 := {4,5,6}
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

end EfxSevenActive
namespace EfxSevenActive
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

end EfxSevenActive
namespace EfxSevenActive
open EfxSpare EfxTwin EfxThreeFree Finset

lemma starter : ∃ P Q, Support u R F 0 1 P Q := by
  refine ⟨{0,1,2},{3},⟨by decide,by decide⟩,?_,?_,?_,?_⟩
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

end EfxSevenActive
namespace EfxSevenActive
open EfxSpare EfxTwin EfxThreeFree Finset

def fits (i : I) (X Y Z : Bag 7) :=
  f i ≤ val i X ∧ good i X Y ∧ good i X Z

lemma flip {i : I} {X Y Z : Bag 7} (h : fits i X Y Z) : fits i X Z Y :=
  ⟨h.1,h.2.2,h.2.1⟩

lemma checked : ∀ Z ∈ whole.powerset, f 2 ≤ val 2 Z →
    ∀ X ∈ (whole \ Z).powerset, f 0 ≤ val 0 X →
    let Y := (whole \ Z) \ X
    f 1 ≤ val 1 Y →
    good 0 X Y → good 0 X Z → good 1 Y X → good 1 Y Z →
    good 2 Z X → good 2 Z Y → False := by
  decide +kernel

lemma fixed {X Y Z : Bag 7}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (e : X ∪ Y ∪ Z = whole)
    (a : fits 0 X Y Z) (b : fits 1 Y X Z) (c : fits 2 Z X Y) : False := by
  have eq : (whole \ Z) \ X = Y := by
    ext g
    rw [← e]
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => (h.1.1.resolve_right h.1.2).resolve_left h.2,
      fun h => ⟨⟨Or.inl (Or.inr h), disjoint_left.mp yz h⟩,disjoint_left.mp xy.symm h⟩⟩
  have h := checked Z (mem_powerset.mpr (inside _)) c.1 X
    (mem_powerset.mpr (subset_sdiff.mpr ⟨inside _,xz⟩)) a.1
  dsimp only at h
  rw [eq] at h
  exact h b.1 a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2

lemma fit {i : I} {X Y Z : Bag 7} (h : Take u F i X Y) (p : Pass (u i) X Z) :
    fits i X Y Z := by
  have low := h.1
  rw [F,num,Nat.cast_le] at low
  exact ⟨low,(pass _ _ _).mp h.2,(pass _ _ _).mp p⟩

lemma no : ¬ Complete u F (R ∪ T) := by
  rintro ⟨i,j,k,X,Y,Z,d,xy,xz,yz,e,h,p,l,q,m,r⟩
  have a := fit h p
  have b := fit l q
  have c := fit m r
  have eq := e.trans (show R ∪ T = whole by decide)
  have ord : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ k=1 ∧ j=2) ∨
      (j=0 ∧ i=1 ∧ k=2) ∨ (j=0 ∧ k=1 ∧ i=2) ∨
      (k=0 ∧ i=1 ∧ j=2) ∨ (k=0 ∧ j=1 ∧ i=2) := by decide
  rcases ord i j k d.1 d.2.1 d.2.2 with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fixed xy xz yz eq a b c
  · exact fixed xz xy yz.symm (by rw [union_right_comm,eq]) (flip a) c b
  · exact fixed xy.symm yz xz (by rw [union_comm Y X,eq]) b a (flip c)
  · exact fixed yz xy.symm xz.symm (by rw [union_comm _ X,← union_assoc,eq]) (flip b) (flip c) a
  · exact fixed xz.symm yz.symm xy (by rw [union_comm Z X,union_right_comm,eq]) c (flip a) (flip b)
  exact fixed yz.symm xz.symm xy.symm (by rw [union_comm Z Y,union_comm _ X,← union_assoc,eq])
    (flip c) (flip b) (flip a)

end EfxSevenActive
open EfxSpare EfxTwin EfxThreeFree EfxSevenActive Finset

theorem not_efx_one_active_completion : ¬ (∀ m : ℕ, EfxSpare.ActiveCompletion m) := by
  intro all
  apply EfxSevenActive.no
  refine all 7 EfxSevenActive.u EfxSevenActive.F EfxSevenActive.R EfxSevenActive.T 0 1 2
    ⟨by decide,by decide,by decide⟩ EfxSevenActive.positive EfxSevenActive.generic ⟨4,by decide⟩ (by decide)
    ?_ ?_ ?_ EfxSevenActive.noTie EfxSevenActive.starter EfxSevenActive.blocked EfxSevenActive.omitted
  · rw [EfxSevenActive.num,EfxSevenActive.F,Nat.cast_lt]; decide
  · rw [EfxSevenActive.num,EfxSevenActive.F,Nat.cast_lt]; decide
  rw [EfxSevenActive.num,EfxSevenActive.F]; exact congrArg Nat.cast (by decide : EfxSevenActive.val 2 EfxSevenActive.T = EfxSevenActive.f 2)
