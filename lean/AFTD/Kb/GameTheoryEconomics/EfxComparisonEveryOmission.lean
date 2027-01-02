import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparisonExists
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_comparison_every_omission

Topic: fair_division   Node: 4bb31b557542

Provenance: helper lemma. OP-7, IN-4063. Experiments 104224, 104230, 104245, 104258 and 104285. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md. Builds on efx_release_comparison and the crossed offers proof.

Use the three agents and six goods of EfxCyclic.u. Agent i values A i at 22 and each other A at 1, B i at 2 and each other B at 11. These values are strictly positive. For any choice of omitted agent e there is a Pareto maximum of the regular payments over full tables with nonempty mutually EFX regular seats and some regular weakly preferring the free pile to her own seat, using scopeBest with own values as scores. Every such maximum has such a willing regular. For every such willing h there is a j distinct from e and h such that h earns 22, j earns 34, A j belongs to the seat of j, and e values that seat after deleting A j strictly more than both the entire free pile and the entire seat of h.
-/

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxRelease
namespace EfxCyclic

abbrev A (i : Fin 3) : Fin 6 := i.castAdd 3
def B (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

def w (i : Fin 3) (x : Fin 6) : ℕ :=
  if x = A i then 22 else if x = B i then 2 else if x.val < 3 then 1 else 11
noncomputable def u (i : Fin 3) (x : Fin 6) : ℝ := w i x
def cash (i : Fin 3) (S : Bag 6) : ℕ := ∑ x ∈ S, w i x

lemma aa (i j : Fin 3) : A i = A j ↔ i = j := by
  simp [A,Fin.ext_iff]
lemma bb (i j : Fin 3) : B i = B j ↔ i = j := by
  simp [B,Fin.ext_iff]
lemma ab (i j : Fin 3) : A i ≠ B j := by
  simp [A,B,Fin.ext_iff] <;> omega

lemma pos (i : Fin 3) (x : Fin 6) : 0 < u i x := by
  unfold u w
  split_ifs <;> norm_num

lemma wa (i j : Fin 3) : w i (A j) = if j = i then 22 else 1 := by
  have lt : (A j).val < 3 := j.isLt
  simp [w,aa,ab,lt]

lemma wb (i j : Fin 3) : w i (B j) = if j = i then 2 else 11 := by
  have ge : ¬ (B j).val < 3 := by simp [B]
  simp [w,bb,(ab i j).symm,ge]

lemma ua (i j : Fin 3) : u i (A j) = if j = i then 22 else 1 := by
  unfold u
  rw [wa]
  split <;> norm_num
lemma ub (i j : Fin 3) : u i (B j) = if j = i then 2 else 11 := by
  unfold u
  rw [wb]
  split <;> norm_num

lemma rows (e h j : Fin 3) (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h) (i : Fin 3) :
    i = e ∨ i = h ∨ i = j := by omega

lemma goods (e h j : Fin 3) (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h) :
    ({A e, A h, A j, B e, B h, B j} : Bag 6) = univ := by
  ext x
  simp only [mem_insert,mem_singleton,mem_univ,iff_true,Fin.ext_iff,A,B,
    Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma coins (i : Fin 3) (S : Bag 6) : EfxRelease.val u i S = (cash i S : ℝ) := by
  simp [u,cash,EfxRelease.val,EfxTwin.V,additive_valuation]
lemma order (i : Fin 3) {D E : Bag 6} (le : EfxRelease.val u i D ≤ EfxRelease.val u i E) :
    cash i D ≤ cash i E := by
  simpa only [coins,Nat.cast_le] using le

def bit (S : Bag 6) (x : Fin 6) : ℕ := if x ∈ S then 1 else 0
lemma binary (S : Bag 6) (x : Fin 6) : bit S x ≤ 1 := by
  unfold bit
  split <;> omega
lemma on {S : Bag 6} {x : Fin 6} : bit S x = 1 ↔ x ∈ S := by simp [bit]
lemma off {S : Bag 6} {x : Fin 6} : bit S x = 0 ↔ x ∉ S := by simp [bit]

lemma formula (e h j : Fin 3) (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h)
    (i : Fin 3) (S : Bag 6) :
    cash i S = w i (A e) * bit S (A e) + w i (A h) * bit S (A h) +
      w i (A j) * bit S (A j) + w i (B e) * bit S (B e) +
      w i (B h) * bit S (B h) + w i (B j) * bit S (B j) := by
  have full : ({A e,A h,A j,B e,B h,B j} : Bag 6).filter (· ∈ S) = S := by
    rw [goods e h j he je jh]
    ext
    simp
  unfold cash
  conv_lhs => rw [← full, sum_filter]
  simp only [sum_insert,mem_insert,mem_singleton,aa,bb,ab,he.symm,je.symm,jh.symm,or_false,not_false_eq_true,sum_singleton]
  simp [bit,mul_ite,add_assoc]

lemma total {X : Table 3 6} (all : allGoods X) (e h j : Fin 3)
    (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h) (i : Fin 3) :
    cash i (X e) + cash i (X h) + cash i (X j) = 48 := by
  have full : X e ∪ X h ∪ X j = univ := by
    ext x
    simp only [mem_union,mem_univ,iff_true]
    obtain ⟨k,hk⟩ := all.2 x
    rcases rows e h j he je jh k with rfl|rfl|rfl <;> tauto
  have budget : cash i univ = 48 := by
    rw [formula e h j he je jh]
    rcases rows e h j he je jh i with rfl|rfl|rfl <;>
      norm_num [wa,wb,bit,he,je,jh,he.symm,je.symm,jh.symm]
  unfold cash at budget ⊢
  rw [← full,sum_union (disjoint_union_left.mpr ⟨all.1 _ _ je.symm,all.1 _ _ jh.symm⟩),
    sum_union (all.1 _ _ he.symm)] at budget
  exact budget

lemma bounds (a b c d f g x : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (db : 2*x + (a + 22*b + c + 11*d + 2*f + 11*g) ≤ 48)
    (pr : b = 0 → x + (a + 22*b + c + 11*d + 2*f + 11*g) ≤ 26)
    (no : a = 1 → c = 1 → x ≠ 23)
    (test : c = 1 → a + 22*b + c + 11*d + 2*f + 11*g ≤ x+1) :
    let y := a + b + 22*c + 11*d + 11*f + 2*g
    (x < 34 ∧ y ≤ 22) ∨
    (x ≤ 22 ∧ y ≤ 34 ∧ (x = 22 → y = 34 → a = 1 ∧ c = 1 ∧ f = 1)) := by
  dsimp only
  by_cases C : c = 1 <;> by_cases D : d = 1 <;> by_cases U : b = 1 <;> by_cases V : f = 1 <;> omega
lemma attain (e h j : Fin 3) (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h) :
    ∃ Y, occupied u e Y ∧ scopeTest (EfxRelease.val u) e Y ∧
      EfxRelease.val u h (Y h) = 22 ∧ EfxRelease.val u j (Y j) = 34 := by
  let Y : Table 3 6 := fun i =>
    if i = e then {B e,B j} else if i = h then {A h} else {A e,A j,B h}
  have ye : Y e = {B e,B j} := if_pos rfl
  have yh : Y h = {A h} := by simp [Y,he]
  have yj : Y j = {A e,A j,B h} := by simp [Y,je,jh]
  have ba (a b : Fin 3) : B a ≠ A b := (ab b a).symm
  have deh : Disjoint (Y e) (Y h) := by
    simp [ye,yh,disjoint_insert_left,disjoint_singleton_left,ab,ba]
  have dej : Disjoint (Y e) (Y j) := by
    simp [ye,yj,disjoint_insert_left,disjoint_singleton_left,ab,ba,bb,he,jh.symm]
  have dhj : Disjoint (Y h) (Y j) := by
    simp [yh,yj,disjoint_singleton_left,aa,ab,he,jh.symm]
  have all : allGoods Y := by
    constructor
    · intro a b ne
      have ax := rows e h j he je jh a
      have bx := rows e h j he je jh b
      rcases ax with a1|a1|a1 <;> subst a <;>
        rcases bx with b1|b1|b1 <;> subst b <;>
        first | exact (ne rfl).elim | exact deh | exact dej | exact dhj |
          exact deh.symm | exact dej.symm | exact dhj.symm
    intro x
    have mem : x ∈ ({A e,A h,A j,B e,B h,B j} : Bag 6) := by
      rw [goods e h j he je jh]
      exact mem_univ _
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨j,by simp [yj]⟩
    · exact ⟨h,by simp [yh]⟩
    · exact ⟨j,by simp [yj]⟩
    · exact ⟨e,by simp [ye]⟩
    · exact ⟨j,by simp [yj]⟩
    exact ⟨e,by simp [ye]⟩
  have vh : EfxRelease.val u h (Y h) = 22 := by
    norm_num [yh,EfxRelease.val,EfxTwin.V,additive_valuation,ua]
  have vj : EfxRelease.val u j (Y j) = 34 := by
    norm_num [yj,EfxRelease.val,EfxTwin.V,additive_valuation,ua,ub,aa,ab,je.symm,jh.symm]
  have ve : EfxRelease.val u h (Y e) = 22 := by
    norm_num [ye,EfxRelease.val,EfxTwin.V,additive_valuation,ub,bb,je.symm,he.symm,jh]
  have hj : EfxRelease.val u h (Y j) ≤ EfxRelease.val u h (Y h) := by
    rw [vh]
    norm_num [yj,EfxRelease.val,EfxTwin.V,additive_valuation,ua,ub,aa,ab,je.symm,he.symm,jh]
  have jh' : EfxRelease.val u j (Y h) ≤ EfxRelease.val u j (Y j) := by
    rw [vj]
    norm_num [yh,EfxRelease.val,EfxTwin.V,additive_valuation,ua,jh.symm]
  have reg (a : Fin 3) (ae : a ≠ e) : a = h ∨ a = j :=
    (rows e h j he je jh a).resolve_left ae
  refine ⟨Y,⟨all,?_,?_⟩,⟨h,he,by rw [vh,ve]⟩,vh,vj⟩
  · intro a ae
    rcases reg a ae with e1|e1 <;> subst a
    · exact ⟨A h,by simp [yh]⟩
    exact ⟨A j,by simp [yj]⟩
  intro a ae b be x _
  refine (EfxRelease.monotone pos a (erase_subset x (Y b))).trans ?_
  rcases reg a ae with a1|a1 <;> subst a <;> rcases reg b be with b1|b1 <;> subst b
  · exact le_rfl
  · exact hj
  · exact jh'
  exact le_rfl

variable {X : Table 3 6} {e h j : Fin 3}

lemma choices (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h)
    (oc : occupied u e X) (pref : cash h (X h) ≤ cash h (X e)) :
    (cash h (X h) < 34 ∧ cash j (X j) ≤ 22) ∨
    (cash h (X h) ≤ 22 ∧ cash j (X j) ≤ 34 ∧
      (cash h (X h) = 22 → cash j (X j) = 34 → A e ∈ X j ∧ A j ∈ X j ∧ B h ∈ X j)) := by
  have budget := total oc.1 e h j he je jh h
  have pr (no : A h ∉ X j) : cash h (X h) + cash h (X j) ≤ 26 := by
    have big (T : Bag 6) (atT : A h ∈ T) : 22 ≤ cash h T := by
      have pay := order h (EfxRelease.monotone pos h (singleton_subset_iff.mpr atT))
      simpa [cash,wa] using pay
    obtain ⟨k,hk⟩ := oc.1.2 (A h)
    have hit : A h ∈ X e ∨ A h ∈ X h := by
      rcases rows e h j he je jh k with rfl|rfl|rfl
      · exact .inl hk
      · exact .inr hk
      exact (no hk).elim
    rcases hit with H|H <;> have := big _ H <;> omega
  have no (a : A e ∈ X j) (c : A j ∈ X j) : cash h (X h) ≠ 23 := by
    have d := disjoint_left.mp (oc.1.1 j h jh)
    have dx := off.mpr (d a)
    have dy := off.mpr (d c)
    have lim := binary (X h) (B h)
    rw [formula e h j he je jh]
    simp only [wa,wb,if_neg he.symm,if_neg jh,if_true,dx,dy]
    omega
  have test (c : A j ∈ X j) : cash h (X j) ≤ cash h (X h) + 1 := by
    have le := order h (D := (X j).erase (A j)) (E := X h) (oc.2.2 h he j je _ c)
    have add : cash h ((X j).erase (A j)) + 1 = cash h (X j) := by
      simpa [cash,wa,jh] using sum_erase_add (X j) (w h) c
    omega
  have hcost := formula e h j he je jh h (X j)
  have jcost := formula e h j he je jh j (X j)
  simp only [wa,wb,if_neg he.symm,if_neg jh,if_neg jh.symm,if_neg je.symm,
    if_true,one_mul] at hcost jcost
  rw [jcost,← on,← on,← on]
  apply bounds _ _ _ _ _ _ _ (binary _ _) (binary _ _) (binary _ _) (binary _ _) (binary _ _) (binary _ _)
  · rw [← hcost]
    omega
  · rw [← hcost,off]
    exact pr
  · simpa only [on] using no
  rw [← hcost,on]
  exact test

lemma improve (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h)
    (opt : scopeBest (EfxRelease.val u) u e X)
    (lh : cash h (X h) ≤ 22) (lj : cash j (X j) ≤ 34) :
    cash h (X h) = 22 ∧ cash j (X j) = 34 := by
  obtain ⟨Y,oy,sy,hy,jy⟩ := attain e h j he je jh
  rw [coins] at hy jy
  have hh : cash h (Y h) = 22 := by exact_mod_cast hy
  have jj : cash j (Y j) = 34 := by exact_mod_cast jy
  by_contra bad
  apply opt.2.2 Y oy sy
  constructor
  · intro i ie
    rw [coins,coins,Nat.cast_le]
    rcases (rows e h j he je jh i).resolve_left ie with rfl|rfl <;> omega
  by_cases eq : cash h (X h) = 22
  · refine ⟨j,je,?_⟩
    rw [coins,coins,Nat.cast_lt]
    omega
  refine ⟨h,he,?_⟩
  rw [coins,coins,Nat.cast_lt]
  omega

lemma payments (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h)
    (opt : scopeBest (EfxRelease.val u) u e X)
    (will : EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e)) :
    cash h (X h) = 22 ∧ cash j (X j) = 34 ∧
      A e ∈ X j ∧ A j ∈ X j ∧ B h ∈ X j := by
  rcases choices he je jh opt.1 (order h will) with ⟨lt,le⟩|⟨lh,lj,hits⟩
  · have hq := improve je he jh.symm opt le lt.le
    omega
  obtain ⟨x,y⟩ := improve he je jh opt lh lj
  exact ⟨x,y,hits x y⟩

lemma outside (he : h ≠ e) (je : j ≠ e) (jh : j ≠ h)
    (opt : scopeBest (EfxRelease.val u) u e X)
    (will : EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e)) :
    EfxRelease.val u h (X h) = 22 ∧ EfxRelease.val u j (X j) = 34 ∧ A j ∈ X j ∧
    max (EfxRelease.val u e (X e)) (EfxRelease.val u e (X h)) < EfxRelease.val u e ((X j).erase (A j)) := by
  obtain ⟨x,y,p,q,r⟩ := payments he je jh opt will
  refine ⟨by rw [coins,x];norm_num,by rw [coins,y];norm_num,q,?_⟩
  have cost : 33 ≤ cash e ((X j).erase (A j)) := by
    have sub : ({A e,B h} : Bag 6) ⊆ (X j).erase (A j) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_erase]
      exact ⟨⟨fun eq => je ((aa _ _).mp eq).symm,p⟩,⟨(ab _ _).symm,r⟩⟩
    have rich := order e (EfxRelease.monotone pos e sub)
    norm_num [cash,wa,wb,ab,he] at rich
    exact rich
  have all := total opt.1.1 e h j he je jh e
  have ge := order e (EfxRelease.monotone pos e (erase_subset (A j) (X j)))
  rw [max_lt_iff,coins,coins,coins,Nat.cast_lt,Nat.cast_lt]
  omega
end EfxCyclic

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxRelease

theorem efx_comparison_every_omission :
    let u := EfxCyclic.u
    (∀ i g, 0 < u i g) ∧
    ∀ e : Fin 3, (∃ X, scopeBest (EfxRelease.val u) u e X) ∧
      ∀ X, scopeBest (EfxRelease.val u) u e X →
        (∃ h, h ≠ e ∧ EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e)) ∧
        ∀ h, h ≠ e → EfxRelease.val u h (X h) ≤ EfxRelease.val u h (X e) →
          ∃ j, j ≠ e ∧ j ≠ h ∧ EfxRelease.val u h (X h) = 22 ∧
            EfxRelease.val u j (X j) = 34 ∧ EfxCyclic.A j ∈ X j ∧
            max (EfxRelease.val u e (X e)) (EfxRelease.val u e (X h)) <
              EfxRelease.val u e ((X j).erase (EfxCyclic.A j)) := by
  intro u
  refine ⟨EfxCyclic.pos,?_⟩
  intro e
  obtain ⟨Y,oy,_⟩ := efx_release_comparison_exists (by decide : 2 ≤ 3) (by decide : 3 ≤ 6)
    u EfxCyclic.pos e (EfxRelease.val u)
    (fun i => fun _ _ sub => EfxRelease.monotone EfxCyclic.pos i sub)
  refine ⟨⟨Y,oy⟩,?_⟩
  intro X opt
  refine ⟨opt.2.1,?_⟩
  intro h he will
  have other : ∃ j : Fin 3, j ≠ e ∧ j ≠ h := by
    by_contra! bad
    have b0 := bad 0
    have b1 := bad 1
    have b2 := bad 2
    omega
  obtain ⟨j,je,jh⟩ := other
  exact ⟨j,je,jh,EfxCyclic.outside he je jh opt will⟩
