import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EnvyPathToChoice
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# efx_partition_of_separate_jumps

Topic: fair_division   Node: 9440f097f4db

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Adapt the envy and champion edges of arXiv:2102.10654 Section 3 to ties, maximizing only over positive nonempty holdings. Compare arbitrary monotone nonexistence in arXiv:2604.18216.

With positive agent count and arbitrary nonnegative monotone bundle values, call g a possible strict improvement for i from A if g is outside A, the value of A is positive and at least the singleton value of g, and some bundle B disjoint from A and avoiding g is worth at most A but replacing one of its goods by g beats A. If no good has such improvements for two distinct agents from disjoint starting bundles, a complete EFX partition exists.
-/

namespace JointEFX
open Finset
open scoped Classical
variable {n m : ℕ}
abbrev Parts (n m : ℕ) := Fin n → Finset (Fin m)
abbrev Profile (n m : ℕ) := Fin n → Finset (Fin m) → ℝ

def Partial (v : Profile n m) (X : Parts n m) : Prop :=
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
  (∀ i j, i ≠ j → ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i))

def Clean (v : Profile n m) (X : Parts n m) : Prop :=
  Partial v X ∧ ∀ i, X i = ∅ ∨ 0 < v i (X i)

def Best (v : Profile n m) (X : Parts n m) : Prop :=
  Clean v X ∧ ∀ Y, Clean v Y → (∀ i, v i (X i) ≤ v i (Y i)) →
    (∀ i, v i (Y i) ≤ v i (X i)) ∧ (∀ i, (X i).card ≤ (Y i).card →
      (∀ j, j ≠ i → Y j = X j) → (Y i).card ≤ (X i).card)

theorem best_exists (v : Profile n m) : ∃ X : Parts n m, Best v X := by
  let A := univ.filter (Clean v)
  have h : A.Nonempty :=
    ⟨fun _ => ∅, mem_filter.mpr ⟨mem_univ _, by simp [Clean, Partial]⟩⟩
  let w (X : Parts n m) := ∑ i, v i (X i)
  obtain ⟨Z,hz,hw⟩ := exists_max_image A w h
  obtain ⟨X,hx,hc⟩ := exists_max_image (A.filter fun X => w X = w Z) (fun Y => ∑ i, (Y i).card)
    ⟨Z, mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨xa,xe⟩ := mem_filter.mp hx
  refine ⟨X, (mem_filter.mp xa).2, ?_⟩
  intro Y hy hle
  have ya : Y ∈ A := mem_filter.mpr ⟨mem_univ _, hy⟩
  have hsum : w X = w Y := le_antisymm (sum_le_sum (fun i _ => hle i)) (xe.symm ▸ hw Y ya)
  constructor
  · intro i
    by_contra! hlt
    exact hsum.not_lt (sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,hlt⟩)
  · intro i hi he
    by_contra! hlt
    have small : ∑ j, (X j).card < ∑ j, (Y j).card := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,hlt⟩
      by_cases h : j = i
      · exact h ▸ hi
      · rw [he j h]
    exact small.not_ge (hc Y (mem_filter.mpr ⟨ya, hsum.symm.trans xe⟩))

variable {v : Profile n m} {X : Parts n m}

def Spare (X : Parts n m) (g : Fin m) : Prop := ∀ j, g ∉ X j
def Safe (v : Profile n m) (X : Parts n m) (W : Finset (Fin m)) : Prop :=
  ∀ i, ∀ g ∈ W, v i (W.erase g) ≤ v i (X i)

theorem change_one (hv : ∀ i, is_monotone_valuation (v i)) (h : Partial v X) (p : Equiv.Perm (Fin n)) (i : Fin n)
    (W : Finset (Fin m)) (ds : ∀ j, j ≠ i → Disjoint W (X (p j)))
    (safe : Safe v X W) (ge : v i (X i) ≤ v i W)
    (move : ∀ j, j ≠ i → v j (X j) ≤ v j (X (p j))) :
    let Y := Function.update (fun j => X (p j)) i W
    Partial v Y ∧ ∀ j, v j (X j) ≤ v j (Y j) := by
  intro Y
  have yi : Y i = W := Function.update_self _ _ _
  have yo (j) (ne : j ≠ i) : Y j = X (p j) := Function.update_of_ne ne _ _
  have gain (j) : v j (X j) ≤ v j (Y j) := by
    by_cases e : j = i
    · subst j; rwa [yi]
    · rw [yo _ e]; exact move j e
  refine ⟨⟨?_, ?_⟩, gain⟩
  · intro j k ne
    by_cases je : j = i
    · subst j; rw [yi, yo k ne.symm]; exact ds k ne.symm
    by_cases ke : k = i
    · subst k; rw [yi, yo j je]; exact (ds j je).symm
    rw [yo j je,yo k ke]
    exact h.1 _ _ (p.injective.ne ne)
  · intro j k ne g hg
    refine le_trans ?_ (gain j)
    by_cases ke : k = i
    · subst k; rw [yi] at hg ⊢; exact safe j g hg
    rw [yo k ke] at hg ⊢
    by_cases eq : j = p k
    · rw [← eq]
      exact (hv j).2 _ _ (erase_subset _ _)
    exact h.2 _ _ eq g hg

theorem no_better (hv : ∀ i, is_monotone_valuation (v i)) (h : Best v X)
    (p : Equiv.Perm (Fin n)) (i : Fin n) (W : Finset (Fin m))
    (ds : ∀ j, j ≠ i → Disjoint W (X (p j))) (safe : Safe v X W)
    (move : ∀ j, j ≠ i → j = p j ∨ v j (X j) < v j (X (p j))) :
    v i W ≤ v i (X i) := by
  by_contra! gain
  have hmove (j) (ne : j ≠ i) : v j (X j) ≤ v j (X (p j)) := by
    rcases move j ne with eq|lt
    · exact le_of_eq (congrArg (fun k => v j (X k)) eq)
    · exact lt.le
  let Y := Function.update (fun j => X (p j)) i W
  have yi : Y i = W := Function.update_self _ _ _
  obtain ⟨hy,ge⟩ := change_one hv h.1.1 p i W ds safe gain.le hmove
  have yc : Clean v Y := by
    refine ⟨hy, ?_⟩
    intro j
    have nz := (hv j).1.trans ((hv j).2 _ _ (empty_subset (X j)))
    by_cases je : j = i
    · subst j; rw [yi]; exact Or.inr (nz.trans_lt gain)
    have yo : Y j = X (p j) := Function.update_of_ne je _ _
    rw [yo]
    rcases move j je with eq|lt
    · rw [← eq]; exact h.1.2 j
    · exact Or.inr (nz.trans_lt lt)
  exact gain.not_ge (yi ▸ (h.2 Y yc ge).1 i)

theorem no_cycle (hv : ∀ i, is_monotone_valuation (v i)) (h : Best v X) :
    ¬ ∃ p : Equiv.Perm (Fin n),
      (∀ a, p a = a ∨ v a (X a) < v a (X (p a))) ∧ ∃ a, v a (X a) < v a (X (p a)) := by
  rintro ⟨p,move,i,hi⟩
  refine hi.not_ge (no_better hv h p i (X (p i))
    (fun j ne => h.1.1.1 _ _ (p.injective.ne ne.symm)) ?_ (fun j _ => (move j).imp_left Eq.symm))
  intro j g hg
  by_cases je : j = p i
  · rw [← je]; exact (hv j).2 _ _ (erase_subset _ _)
  exact h.1.1.2 _ _ je g hg

theorem spare_le (hv : ∀ i, is_monotone_valuation (v i)) (h : Best v X)
    (U : Finset (Fin m)) (hu : ∀ g ∈ U, Spare X g) (j : Fin n) : v j U ≤ v j (X j) := by
  by_contra! improve
  let A := U.powerset.filter fun W => ∃ k, v k (X k) < v k W
  have ha : A.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),j,improve⟩⟩
  obtain ⟨W,hw,hmin⟩ := exists_min_image A card ha
  obtain ⟨ws,i,good⟩ := mem_filter.mp hw
  have sw := mem_powerset.mp ws
  apply good.not_ge
  apply no_better hv h 1 i _ _ _ (fun j _ => Or.inl rfl)
  · intro k _
    exact disjoint_left.mpr fun g hg => hu g (sw hg) k
  · intro k g hg
    by_contra! better
    have sub := (erase_subset g W).trans sw
    exact (card_erase_lt_of_mem hg).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr sub, k, better⟩))
end JointEFX

namespace JointEFX
open Finset
open scoped Classical
variable {n m : ℕ} {v : Profile n m} {X : Parts n m}

def Jump (u : Finset (Fin m) → ℝ) (g : Fin m) (A : Finset (Fin m)) : Prop :=
  g ∉ A ∧ 0 < u A ∧ u {g} ≤ u A ∧
  ∃ B, Disjoint A B ∧ g ∉ B ∧ u B ≤ u A ∧ ∃ b ∈ B, u A < u (insert g (B.erase b))

theorem fill_empty (hv : ∀ i, is_monotone_valuation (v i)) (h : Best v X)
    (s : Fin n) (hs : X s = ∅) :
    ∃ Y, Partial v Y ∧ ∀ g, ∃ j, g ∈ Y j := by
  let U := univ.filter (Spare X)
  have hu : ∀ g ∈ U, Spare X g := fun _ hg => (mem_filter.mp hg).2
  have le : v s (X s) ≤ v s U := by rw [hs]; exact (hv s).2 _ _ (empty_subset _)
  have safe : Safe v X U := fun i g _ => ((hv i).2 _ _ (erase_subset g U)).trans
    (spare_le hv h U hu i)
  refine ⟨_, (change_one hv h.1.1 1 s U ?_ safe le (fun _ _ => le_rfl)).1, ?_⟩
  · intro j _
    exact disjoint_left.mpr fun g hg => hu g hg j
  · intro g
    by_cases hg : Spare X g
    · exact ⟨s, by rw [Function.update_self]; exact mem_filter.mpr ⟨mem_univ _,hg⟩⟩
    · unfold Spare at hg
      push Not at hg
      obtain ⟨j, hj⟩ := hg
      have ne : j ≠ s := by rintro rfl; simp [hs] at hj
      exact ⟨j, by rw [Function.update_of_ne ne]; exact hj⟩

theorem cannot_insert (hv : ∀ i, is_monotone_valuation (v i)) (h : Best v X)
    (pos : ∀ i, 0 < v i (X i)) (s : Fin n) (g : Fin m) (hg : Spare X g) :
    ¬Safe v X (insert g (X s)) := by
  intro safe
  let W := insert g (X s)
  have ge : v s (X s) ≤ v s W := (hv s).2 _ _ (subset_insert _ _)
  have ds (j) (ne : j ≠ s) : Disjoint W (X j) := by
    dsimp [W]
    rw [disjoint_insert_left]
    exact ⟨hg j, h.1.1.1 _ _ ne.symm⟩
  obtain ⟨hy, hi⟩ := change_one hv h.1.1 1 s W ds safe ge (fun _ _ => le_rfl)
  let Y := Function.update X s W
  have yc : Clean v Y := ⟨hy, fun i => Or.inr ((pos i).trans_le (hi i))⟩
  have gt : (X s).card < (Y s).card := by
    dsimp [Y,W]
    rw [Function.update_self,card_insert_of_notMem (hg s)]
    omega
  exact gt.not_ge ((h.2 Y yc hi).2 s gt.le (fun j ne => Function.update_of_ne ne _ _))

theorem second_jump (hv : ∀ i, is_monotone_valuation (v i)) (h : Best v X)
    (pos : ∀ i, 0 < v i (X i)) (g : Fin m) (hg : Spare X g) (i : Fin n) :
    ∃ j, j ≠ i ∧ Jump (v j) g (X j) := by
  let E (j k : Fin n) := v j (X j) < v j (X k)
  obtain ⟨p,move,src⟩ := envy_path_to_choice E i (no_cycle hv h)
  let s := p i
  have low (j) : v j (X s) ≤ v j (X j) := le_of_not_gt (src j)
  let Z := insert g (X s)
  have fail : ¬ Safe v X Z := cannot_insert hv h pos s g hg
  unfold Safe at fail
  push Not at fail
  obtain ⟨k,b,hb,gain⟩ := fail
  let A := Z.powerset.filter fun W => ∃ j, v j (X j) < v j W
  have ha : Z.erase b ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (erase_subset _ _),k,gain⟩
  obtain ⟨W, hw, best⟩ := exists_min_image A card ⟨_,ha⟩
  obtain ⟨wz,j,prof⟩ := mem_filter.mp hw
  have sw := mem_powerset.mp wz
  have safe : Safe v X W := by
    intro a c hc
    by_contra! hlt
    exact (card_erase_lt_of_mem hc).not_ge (best _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sw), a, hlt⟩))
  have ds (l) (ne : l ≠ s) : Disjoint W (X l) := by
    refine Disjoint.mono_left sw ?_
    exact disjoint_insert_left.mpr ⟨hg l, h.1.1.1 _ _ ne.symm⟩
  have js : j ≠ s := by
    rintro rfl
    exact prof.not_ge (no_better hv h 1 _ _ ds safe (fun _ _ => Or.inl rfl))
  have ji : j ≠ i := by
    intro eq
    subst j
    exact prof.not_ge (no_better hv h p i W
      (fun l ne => ds (p l) (p.injective.ne ne)) safe
      (fun l ne => (move l ne).imp_left Eq.symm))
  have small := (best _ ha).trans_lt (card_erase_lt_of_mem hb)
  obtain ⟨c,cz,cw⟩ := exists_mem_notMem_of_card_lt_card small
  have sub := subset_erase.mpr ⟨sw,cw⟩
  have better := prof.trans_le ((hv j).2 _ _ sub)
  have cg : c ≠ g := by
    intro eq
    subst c
    dsimp [Z] at better
    rw [erase_insert (hg s)] at better
    exact better.not_ge (low j)
  have cs : c ∈ X s := (mem_insert.mp cz).resolve_left cg
  have vg := spare_le hv h {g} (by simpa using hg) j
  refine ⟨j,ji,hg j,pos j,vg,X s,h.1.1.1 _ _ js,hg s,low j,c,cs,?_⟩
  dsimp [Z] at better
  rwa [erase_insert_of_ne cg.symm] at better

end JointEFX

open JointEFX

theorem efx_partition_of_separate_jumps {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (sep : ∀ (g : Fin m) (i j : Fin n), i ≠ j → ∀ (A B : Finset (Fin m)), Disjoint A B →
      Jump (v i) g A → ¬Jump (v j) g B) :
    ∃ X : Fin n → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ g, ∃ i, g ∈ X i) ∧
      ∀ i j, i ≠ j → ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i) := by
  obtain ⟨X,h⟩ := best_exists v
  by_cases empty : ∃ s, X s = ∅
  · obtain ⟨s,hs⟩ := empty
    obtain ⟨Y,hy,hf⟩ := fill_empty hv h s hs
    exact ⟨Y,hy.1,hf,hy.2⟩
  have pos (s) := (h.1.2 s).resolve_left (fun he => empty ⟨s,he⟩)
  refine ⟨X,h.1.1.1,?_,h.1.1.2⟩
  intro g
  by_contra! hg
  obtain ⟨i,_,hi⟩ := second_jump hv h pos g hg ⟨0,hn⟩
  obtain ⟨j,ne,hj⟩ := second_jump hv h pos g hg i
  exact sep g i j ne.symm _ _ (h.1.1.1 _ _ ne.symm) hi hj
