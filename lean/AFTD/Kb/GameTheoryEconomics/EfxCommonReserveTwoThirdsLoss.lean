import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeExactHalfLoss
import AFTD.Kb.GameTheoryEconomics.EfxFourEnvyFreeFloorFailure
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_common_reserve_two_thirds_loss

Topic: fair_division   Node: d4294f6601c4

Provenance: original. Related work: OP-7, IN-3640. Compare the three-agent guarantees of arXiv:2612.45371, Theorems 9(i) and 11, and the welfare obstruction of arXiv:2002.05119, Section 5. This changes the separate locks of efx_envy_free_exact_half_loss to identical reserve rows and uses its projected lemma and reindexing argument.

For every natural n at least four there are nonnegative additive real item values u for n agents on 2*n+2 goods, a disjoint partial allocation X leaving exactly one good unused, a set F of n-3 agents and a real number b(i) for each agent i. For each i in F, b(i)=3. Every agent i values her own bundle at least b(i), each other bundle at most b(i), every single-good deletion from any initial bundle including her own at most b(i), and X(j) at exactly b(i) for every j in F. For every d in F there exists a complete EFX allocation in which d gets utility exactly 2 and every other agent gets at least her own initial utility. For every complete EFX allocation there is some i in F receiving utility at most 2. Use is_partial_allocation X, is_efx_goods u σ and additive_valuation (u i) (bundle_of σ i) with real-valued u.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 3500
namespace EfxCommon
open Finset Sum
open EfxHalf (sep sat score allGoods)
abbrev A (k : ℕ) := Fin 3 ⊕ Fin k
abbrev G (k : ℕ) := Fin 8 ⊕ (Fin k × Bool)
variable {k : ℕ}
def oi (i : Fin 3) : Fin 4 := i.castSucc
def og (g : Fin 8) : Fin 10 := g.castAdd 2
def low (i : Fin 3) (g : Fin 8) := EfxFresh.v (oi i) (og g)
def high (i : Fin 3) := EfxFresh.v (oi i) 8
def price : G k → ℕ
  | inl _ => 0
  | inr (_,t) => if t then 2 else 1
def w : A k → G k → ℕ
  | inl i, inl g => low i g
  | inl i, inr (_,t) => if t then high i else 1
  | inr _, g => price g
def old (S : Finset (Fin 8)) : Finset (G k) := S.image inl
def pair (i : Fin k) : Finset (G k) := {inr (i,true),inr (i,false)}
def start : Fin 3 → Finset (Fin 8) := ![{0,5},{1,6},{2,3,4}]
def X : A k → Finset (G k)
  | inl i => old (start i)
  | inr i => pair i
abbrev val (i : A k) := score w i
def base (i : A k) := match i with
  | inl j => high j + 1
  | inr _ => 3
lemma inj : Function.Injective (inl : Fin 8 → G k) := fun _ _ h => Sum.inl.inj h
@[simp] lemma mo {g : Fin 8} {S} : (inl g : G k) ∈ old S ↔ g ∈ S := by simp [old]
@[simp] lemma ro {g : Fin k × Bool} {S} : inr g ∉ old S := by simp [old]
lemma oo (i : Fin 3) (S : Finset (Fin 8)) :
    val (inl i : A k) (old S) = score low i S := by
  unfold val score old
  rw [sum_image inj.injOn]
  rfl
lemma po (i : Fin k) (S : Finset (Fin 8)) : val (inr i) (old S) = 0 := by
  unfold val score old
  rw [sum_image inj.injOn]
  simp [w,price]
lemma value (i : A k) (j : Fin k) : val i (X (inr j)) = base i := by
  cases i <;> simp [X,val,score,pair,w,base,price]
lemma sepX : sep (X (k:=k)) := by
  intro i j ne g hg hh
  rcases i with i|i <;> rcases j with j|j <;> rcases g with g|⟨g,b⟩ <;>
    simp [X,pair] at ne hg hh
  · exact (by decide : ∀ i j, i ≠ j → ∀ g ∈ start i, g ∉ start j) i j ne g hg hh
  · rcases hg with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [ne] at hh
lemma spare : ∃ z, ∀ g, (∀ i, g ∉ X (k:=k) i) ↔ g = z := by
  refine ⟨inl 7,?_⟩
  rintro (g|⟨j,t⟩)
  · have h : ∀ x, (∀ i, x ∉ start i) ↔ x = 7 := by decide
    simp [Sum.forall,X,pair,h]
  exact iff_of_false (fun h => h (inr j) (by cases t <;> simp [X,pair])) (by simp)
lemma utility (i : A k) : base i ≤ val i (X i) := by
  rcases i with i|i
  · rw [X,oo]; exact (by decide : ∀ i, high i + 1 ≤ score low i (start i)) i
  exact (value _ _).ge
lemma envy (i j : A k) (ne : i ≠ j) : val i (X j) ≤ base i := by
  rcases j with j|j
  · rcases i with i|i
    · rw [X,oo]
      exact (by decide : ∀ i j, i ≠ j → score low i (start j) ≤ high i + 1)
        i j (fun h => ne (congrArg inl h))
    rw [X,po]; exact Nat.zero_le _
  exact (value _ _).le
lemma del (i j : A k) (g) (hg : g ∈ X j) : val i ((X j).erase g) ≤ base i := by
  by_cases h : i = j
  · subst j
    rcases i with i|i
    · rcases g with g|g
      · change val (inl i) ((old (start i)).erase (inl g)) ≤ _
        unfold old
        rw [← image_erase inj]
        exact (oo (k:=k) i _).trans_le ((by decide : ∀ i, ∀ g ∈ start i,
          score low i ((start i).erase g) ≤ high i + 1) i g (mo.mp hg))
      exact (ro hg).elim
    exact le_trans (sum_le_sum_of_subset (erase_subset _ _)) (value _ _).le
  exact le_trans (sum_le_sum_of_subset (erase_subset _ _)) (envy _ _ h)

def keys (S : Finset (G k)) (t : Bool) := univ.filter (fun j : Fin k => inr (j,t) ∈ S)
lemma formula (i : Fin k) (S : Finset (G k)) :
    val (inr i) S = 2 * (keys S true).card + (keys S false).card := by
  have eq (g : G k) : w (inr i) g =
      (∑ j : Fin k, if g = inr (j,true) then 2 else 0) +
      (∑ j : Fin k, if g = inr (j,false) then 1 else 0) := by
    rcases g with g|⟨j,b⟩
    · simp [w,price]
    cases b <;> simp [w,price]
  unfold val score
  simp_rw [eq]
  rw [sum_add_distrib,sum_comm, sum_comm (s:=S)]
  simp [keys,sum_ite_eq',← sum_filter,mul_comm]
variable {Y : A k → Finset (G k)}
lemma total (dis : sep Y) (t : Bool) :
    ∑ j : Fin k, (keys (Y (inr j)) t).card ≤ k := by
  have pd : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j => keys (Y (inr j)) t) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy =>
      dis _ _ (by simp [ne]) _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [← card_biUnion pd]
  simpa using card_le_univ (univ.biUnion fun j => keys (Y (inr j)) t)

lemma force (dis : sep Y) (keep : ∀ j, 3 ≤ val (inr j) (Y (inr j))) :
    (∀ i : Fin 3, ∀ x : Fin k × Bool, inr x ∉ Y (inl i)) ∧
    ∀ j : Fin k, ∀ t : Bool, ∃ l, inr (l,t) ∈ Y (inr j) := by
  have many (i) : 2 ≤ (keys (Y (inr i)) true).card + (keys (Y (inr i)) false).card := by
    have h := keep i;rw [formula] at h;omega
  have le := total dis true
  have le' := total dis false
  have lb : 2 * k ≤ (∑ j : Fin k, (keys (Y (inr j)) true).card) +
      ∑ j : Fin k, (keys (Y (inr j)) false).card := by
    rw [← sum_add_distrib]
    simpa [mul_comm] using (sum_le_sum (s:=univ) (fun i _ => many i))
  have eq (t : Bool) : ∑ j : Fin k, (keys (Y (inr j)) t).card = k := by cases t <;> omega
  have hi (i : Fin k) : 1 ≤ (keys (Y (inr i)) true).card := by
    by_contra! hn
    have bad := keep i; rw [formula] at bad
    have lt := sum_lt_sum (s:=univ) (f:=fun _ => 2)
      (g:=fun j => (keys (Y (inr j)) true).card + (keys (Y (inr j)) false).card)
      (fun j _ => many j) ⟨i,mem_univ _,by omega⟩
    rw [sum_add_distrib,eq,eq] at lt
    simp at lt
    omega
  have one (i : Fin k) : (keys (Y (inr i)) true).card = 1 := by
    by_contra hn
    have lt := sum_lt_sum (s:=univ) (fun j _ => hi j) ⟨i,mem_univ _,lt_of_le_of_ne (hi i) (Ne.symm hn)⟩
    rw [eq] at lt
    simp at lt
  constructor
  · intro i x hx
    rcases x with ⟨j,t⟩
    have pd : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun l => keys (Y (inr l)) t) := by
      intro a _ b _ ne
      exact disjoint_left.mpr fun z hz hw =>
        dis _ _ (by simp [ne]) _ (mem_filter.mp hz).2 (mem_filter.mp hw).2
    have all : (univ.biUnion fun l => keys (Y (inr l)) t) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_biUnion pd,eq,card_univ,Fintype.card_fin]
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (show j ∈ univ.biUnion fun l => keys (Y (inr l)) t by rw [all];simp)
    exact dis (inl i) (inr l) (by simp) _ hx (mem_filter.mp hl).2
  intro j t
  have pos : 0 < (keys (Y (inr j)) t).card := by
    have v := many j
    rw [one] at v
    cases t
    · omega
    rw [one];decide
  obtain ⟨l,hl⟩ := card_pos.mp pos
  exact ⟨l,(mem_filter.mp hl).2⟩

def part (Y : A k → Finset (G k)) (i : Fin 3) := univ.filter fun g : Fin 8 => inl g ∈ Y (inl i)
def Z (Y : A k → Finset (G k)) : EfxFresh.Slots :=
  ![(part Y 0).image og,(part Y 1).image og,(part Y 2).image og,{8,9}]
lemma zoi (i) : Z Y (oi i) = (part Y i).image og := by fin_cases i <;> rfl
lemma rangeI : ∀ i : Fin 4, (∃ j, i = oi j) ∨ i = 3 := by decide
lemma rangeG : ∀ g : Fin 10, (∃ h, g = og h) ∨ g = 8 ∨ g = 9 := by decide
lemma avoid : ∀ g, og g ≠ 8 ∧ og g ≠ 9 := by decide
lemma idg : Function.Injective og := by
  intro i j he; exact Fin.ext (congrArg (@Fin.val 10) he)
lemma idi : Function.Injective oi := by
  intro i j he; exact Fin.ext (congrArg (@Fin.val 4) he)
lemma lifted (i : Fin 3) (S) : EfxFresh.a (oi i) (Finset.image og S) = score low i S := by
  unfold EfxFresh.a
  rw [sum_image idg.injOn];rfl
lemma lose (hk : 0 < k) (dis : sep Y) (all : allGoods Y) (hy : sat w Y) :
    ∃ j : Fin k, val (inr j) (Y (inr j)) ≤ 2 := by
  by_contra! keep
  obtain ⟨fixed,haveKeys⟩ := force dis keep
  have rep (i : Fin 3) : Y (inl i) = old (part Y i) := by
    ext g
    rcases g with g|x
    · simp [part]
    exact iff_of_false (fixed i x) ro
  have own (i : Fin 3) : val (inl i) (Y (inl i)) = EfxFresh.a (oi i) (Z Y (oi i)) := by
    rw [zoi,lifted,rep,oo]
  have avail (j : Fin k) (i : Fin 3) :
      ∃ l, inr (l,true) ∈ Y (inr j) ∧ ∃ r, inr (r,false) ∈ Y (inr j) ∧
        val (inl i) ((Y (inr j)).erase (inr (r,false))) ≤ EfxFresh.a (oi i) (Z Y (oi i)) := by
    obtain ⟨l,hl⟩ := haveKeys j true
    obtain ⟨r,hr⟩ := haveKeys j false
    exact ⟨l,hl,r,hr,(hy (inl i) (inr j) (by simp) _ hr).trans_eq (own i)⟩
  have hi (i : Fin 3) : high i ≤ EfxFresh.a (oi i) (Z Y (oi i)) := by
    let j : Fin k := ⟨0,hk⟩
    obtain ⟨l,hl,r,hr,lt⟩ := avail j i
    apply le_trans _ lt
    have sub : ({inr (l,true)} : Finset (G k)) ⊆ (Y (inr j)).erase (inr (r,false)) := by simp [hl]
    exact le_trans (by simp [w] : high i ≤ ∑ x ∈ ({inr (l,true)} : Finset (G k)), w (inl i) x)
      (sum_le_sum_of_subset sub)
  have out : EfxFresh.Out (Z Y) := by
    intro i j ne g hi' hj
    rcases rangeI i with ⟨i,rfl⟩|rfl <;> rcases rangeI j with ⟨j,rfl⟩|rfl
    · rw [zoi] at hi' hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
      obtain ⟨y,hy,eq⟩ := mem_image.mp hj
      have e := idg eq;subst y
      exact dis (inl i) (inl j) (fun e => ne (congrArg oi (Sum.inl.inj e)))
        _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    · rw [zoi] at hi'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi'
      change og x ∈ ({8,9} : Finset (Fin 10)) at hj
      simp [(avoid x).1,(avoid x).2] at hj
    · rw [zoi] at hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hj
      change og x ∈ ({8,9} : Finset (Fin 10)) at hi'
      simp [(avoid x).1,(avoid x).2] at hi'
    exact ne rfl
  have m8 : 8 ∈ Z Y 3 := by change (8 : Fin 10) ∈ ({8,9} : Finset (Fin 10)); decide
  have m9 : 9 ∈ Z Y 3 := by change (9 : Fin 10) ∈ ({8,9} : Finset (Fin 10)); decide
  refine EfxFresh.projected (Z Y) out ?_ m8 m9 ?_
  · intro i j ne g hg
    rcases rangeI i with ⟨i,rfl⟩|rfl
    · rcases rangeI j with ⟨j,rfl⟩|rfl
      · rw [zoi] at hg
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
        have b := hy (inl i) (inl j) (fun e => ne (congrArg oi (Sum.inl.inj e)))
          (inl x) (mem_filter.mp hx).2
        rw [zoi j,← image_erase idg,lifted,← own]
        change val (inl i) _ ≤ val (inl i) _ at b
        rw [rep j,show (old (k:=k) (part Y j)).erase (inl x) =
          old ((part Y j).erase x) from (image_erase inj ..).symm,oo] at b
        exact b
      exact le_trans ((by decide : ∀ a, ∀ x ∈ ({8,9} : Finset (Fin 10)),
        EfxFresh.a (oi a) (({8,9} : Finset (Fin 10)).erase x) ≤ high a) i g hg) (hi i)
    have l : 200 ≤ EfxFresh.a 3 (Z Y 3) :=
      (by decide : 200 ≤ EfxFresh.a 3 {8,9}).trans (EfxFresh.mono 3 (by simp [insert_subset_iff,m8,m9]))
    refine le_trans ?_ l
    apply EfxFresh.below {8,9} (by decide)
    simp [out 3 j ne _ m8,out 3 j ne _ m9]
  intro g g8 g9
  rcases rangeG g with ⟨x,rfl⟩|eq|eq
  · obtain ⟨j,hj⟩ := all (inl x)
    rcases j with j|j
    · have present : og x ∈ Z Y (oi j) := by
        rw [zoi];exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
      fin_cases j
      · exact Or.inl present
      · exact Or.inr (Or.inl present)
      exact Or.inr (Or.inr (Or.inl present))
    have pressure (i : Fin 3) : high i + EfxFresh.v (oi i) (og x) ≤ EfxFresh.a (oi i) (Z Y (oi i)) := by
      obtain ⟨l,hl,r,hr,lt⟩ := avail j i
      have sub : ({inr (l,true),inl x} : Finset (G k)) ⊆ (Y (inr j)).erase (inr (r,false)) := by
        simp [insert_subset_iff,hl,hj]
      apply le_trans _ lt
      exact le_trans (by simp [w,low] : high i + EfxFresh.v (oi i) (og x) ≤
        ∑ a ∈ ({inr (l,true),inl x} : Finset (G k)), w (inl i) a) (sum_le_sum_of_subset sub)
    exact Or.inr (Or.inr (Or.inr ⟨pressure 0,pressure 1⟩))
  · exact (g8 eq).elim
  exact (g9 eq).elim
end EfxCommon

namespace EfxCommon
open Finset Sum
open EfxHalf (sep sat score allGoods)
variable {k : ℕ}
def plan : Fin 3 → Finset (Fin 8) := ![{0,5,6},{7},{2,3,4}]
def Y (d : Fin k) : A k → Finset (G k)
  | inl i => if i = 0 then insert (inr (d,false)) (old (plan i)) else old (plan i)
  | inr j => if j = d then {inl 1, inr (d,true)} else pair j
lemma key_in (d j : Fin k) (b : Bool) (i : A k) :
    inr (j,b) ∈ Y d i ↔ (if j = d ∧ b = false then inl (0 : Fin 3) else inr j) = i := by
  rcases i with i|i
  · by_cases e : i = 0 <;> by_cases a : j = d <;> cases b <;> simp [Y,e,a,eq_comm] <;> grind
  by_cases e : i = d <;> by_cases a : j = d <;> cases b <;>
    simp_all [Y,pair,eq_comm]
lemma orig (d : Fin k) (g : Fin 8) (i : A k) :
    inl g ∈ Y d i ↔ (![inl 0,inr d,inl 2,inl 2,inl 2,inl 0,inl 0,inl 1] : Fin 8 → A k) g = i := by
  rcases i with i|i
  · fin_cases i <;> fin_cases g <;> simp [Y,plan]
  by_cases e : i = d
  · subst i;fin_cases g <;> simp [Y]
  fin_cases g <;> simp [Y,e,pair,Ne.symm e]
lemma complete (d : Fin k) : sep (Y d) ∧ allGoods (Y d) := by
  refine ⟨?_,?_⟩
  · intro i j ne g hi hj
    rcases g with g|⟨x,t⟩
    · exact ne (((orig _ _ _).mp hi).symm.trans ((orig _ _ _).mp hj))
    exact ne (((key_in _ _ _ _).mp hi).symm.trans ((key_in _ _ _ _).mp hj))
  rintro (g|⟨x,t⟩)
  · exact ⟨_,(orig _ _ _).mpr rfl⟩
  exact ⟨_,(key_in _ _ _ _).mpr rfl⟩

lemma regular (d : Fin k) (i : Fin 3) : val (inl i : A k) (X (inl i)) ≤ val (inl i) (Y d (inl i)) := by
  rw [X,oo,Y]
  split
  · subst i
    have eq : ∀ j : Fin 3, val (inl j) (insert (inr (d,false)) (old (plan 0))) =
        1 + score low j (plan 0) := by
      intro j
      unfold val score
      rw [sum_insert ro]
      exact congrArg (1 + ·) (oo (k:=k) j _)
    rw [eq]; decide
  rw [oo]; exact (by decide : ∀ i, i ≠ 0 → score low i (start i) ≤ score low i (plan i)) i (by assumption)
lemma holder (d j : Fin k) : 2 ≤ val (inr j) (Y d (inr j)) := by
  by_cases h : j = d
  · subst j; simp [Y,val,score,w,price]
  rw [Y,if_neg h]; exact (show 2 ≤ base (inr j : A k) from by change 2 ≤ 3; decide).trans (value _ j).ge

lemma verify (d : Fin k) : sat w (Y d) := by
  intro i j ne g hg
  change val i _ ≤ val i _
  have sub : val i ((Y d j).erase g) ≤ val i (Y d j) := sum_le_sum_of_subset (erase_subset _ _)
  rcases i with i|i
  · apply le_trans _ (regular d i)
    rcases j with j|j
    · rw [X,oo]
      by_cases a : j = 1
      · subst j
        have e : Y d (inl 1) = {inl 7} := by simp [Y,old,plan]
        rw [e] at hg ⊢
        rw [mem_singleton.mp hg,erase_singleton];simp [val,score]
      apply sub.trans
      rw [Y]
      split
      · subst j
        have e : val (inl i) (insert (inr (d,false)) (old (plan 0))) =
            1 + score low i (plan 0) := by
          unfold val score; rw [sum_insert ro]; exact congrArg (1 + ·) (oo (k:=k) i _)
        rw [e]
        exact (by decide : ∀ i, i ≠ 0 → 1 + score low i (plan 0) ≤ score low i (start i))
          i (fun e => ne (congrArg inl e))
      rw [oo];exact (by decide : ∀ i j, i ≠ j → j ≠ 1 → j ≠ 0 →
        score low i (plan j) ≤ score low i (start i)) i j (fun e => ne (congrArg inl e)) a (by assumption)
    by_cases h : j = d
    · subst j
      apply le_trans _ (utility _)
      simp [Y] at hg ⊢
      rcases hg with rfl | rfl <;> simp [val,score,w,base,erase_insert_of_ne] <;>
        exact (by decide : ∀ i, low i 1 ≤ high i + 1) i
    rw [Y,if_neg h]
    exact (sum_le_sum_of_subset (erase_subset _ _)).trans
      ((value (inl i) j).le.trans (utility _))
  apply le_trans _ (holder d i)
  rcases j with j|j
  · apply sub.trans
    rw [Y]; split
    · unfold val score
      rw [sum_insert ro]
      have h := po i (plan j)
      change 1 + val (inr i) (old (plan j)) ≤ 2
      rw [h]; decide
    rw [po];decide
  by_cases a : j = d
  · subst j
    apply sub.trans
    simp [Y,val,score,w,price]
  simp [Y,a,pair] at hg ⊢
  rcases hg with rfl|rfl <;> simp [val,score,w,price,erase_insert_of_ne]
end EfxCommon

namespace EfxCommonIndex
open Finset
open EfxHalf (sep sat score allGoods)
variable {R G : Type} {n m : ℕ}
lemma reindex_mem {A B : Type} [DecidableEq B] (b : A ≃ B) (S : Finset A)
    (g : A) : b g ∈ S.image b ↔ g ∈ S := by
  constructor
  · intro h
    obtain ⟨h', hh', heq⟩ := mem_image.mp h
    rw [← b.injective heq]
    exact hh'
  · exact fun h => mem_image_of_mem b h

lemma reindex_score (a : R ≃ Fin n) (b : G ≃ Fin m)
    (w : R → G → ℕ) (u : Fin n → Fin m → ℝ)
    (h : ∀ i g, u (a i) (b g) = (w i g : ℝ)) (i : R) (S : Finset G) :
    additive_valuation (u (a i)) (S.image b) = (score w i S : ℝ) := by
  unfold additive_valuation score
  rw [Finset.sum_image b.injective.injOn, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun g _ => h i g)

lemma reindex_forward (a : R ≃ Fin n) (b : G ≃ Fin m)
    (Y : R → Finset G) (hs : sep Y) (ha : allGoods Y) :
    ∃ σ : Fin m → Fin n, ∀ i, bundle_of σ (a i) = (Y i).image b := by
  have own : ∀ g, ∃ i, g ∈ Y i := ha
  choose f hf using own
  let σ : Fin m → Fin n := fun g => a (f (b.symm g))
  refine ⟨σ, fun i => ?_⟩
  ext g
  obtain ⟨x, rfl⟩ := b.surjective g
  rw [reindex_mem]
  simp only [bundle_of, mem_filter, mem_univ, true_and, σ, Equiv.symm_apply_apply]
  constructor
  · intro h
    rw [← a.injective h]
    exact hf x
  · intro h
    apply congrArg a
    by_contra ne
    exact hs (f x) i ne x (hf x) h

lemma reindex_backward [DecidableEq G] (a : R ≃ Fin n) (b : G ≃ Fin m)
    (σ : Fin m → Fin n) :
    ∃ Y : R → Finset G, sep Y ∧ allGoods Y ∧
      ∀ i, bundle_of σ (a i) = (Y i).image b := by
  let Y (i : R) := (bundle_of σ (a i)).image b.symm
  have rep (i : R) : bundle_of σ (a i) = (Y i).image b := by
    simp [Y, Finset.image_image, Function.comp_def]
  have own (i : R) (g : G) : g ∈ Y i ↔ σ (b g) = a i := by
    rw [← reindex_mem b (Y i) g, ← rep]
    simp [bundle_of]
  refine ⟨Y, ?_, ?_, rep⟩
  · intro i j ne g hi hj
    exact ne (a.injective (((own i g).mp hi).symm.trans ((own j g).mp hj)))
  · intro g
    refine ⟨a.symm (σ (b g)), ?_⟩
    rw [own, Equiv.apply_symm_apply]

lemma reindex_efx [DecidableEq G] (a : R ≃ Fin n) (b : G ≃ Fin m)
    (w : R → G → ℕ) (u : Fin n → Fin m → ℝ)
    (h : ∀ i g, u (a i) (b g) = (w i g : ℝ))
    (Y : R → Finset G) (σ : Fin m → Fin n)
    (rep : ∀ i, bundle_of σ (a i) = (Y i).image b) :
    is_efx_goods u σ ↔ sat w Y := by
  have val := reindex_score a b w u h
  constructor
  · intro hs i j ne g hg
    have hm : b g ∈ bundle_of σ (a j) := by
      rw [rep]
      exact mem_image_of_mem b hg
    have le := hs (a i) (a j) (fun eq => ne (a.injective eq)) (b g) hm
    rw [rep j, rep i, ← Finset.image_erase b.injective, val, val] at le
    exact_mod_cast le
  · intro hs i j
    obtain ⟨r, rfl⟩ := a.surjective i
    obtain ⟨s, rfl⟩ := a.surjective j
    intro ne g
    obtain ⟨x, rfl⟩ := b.surjective g
    intro hg
    rw [rep s, reindex_mem] at hg
    rw [rep s, rep r, ← Finset.image_erase b.injective, val, val]
    exact_mod_cast hs r s (fun eq => ne (congrArg a eq)) x hg

end EfxCommonIndex
open Finset Sum EfxCommon EfxCommonIndex

theorem efx_common_reserve_two_thirds_loss (n : ℕ) (hn : 4 ≤ n) :
    ∃ (u : Fin n → Fin (2 * n + 2) → ℝ) (X : Fin n → Finset (Fin (2 * n + 2)))
      (F : Finset (Fin n)) (b : Fin n → ℝ),
      (∀ i g, 0 ≤ u i g) ∧ is_partial_allocation X ∧
      (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧ F.card = n - 3 ∧
      (∀ i ∈ F, b i = 3) ∧
      (∀ i, b i ≤ additive_valuation (u i) (X i)) ∧
      (∀ i j, i ≠ j → additive_valuation (u i) (X j) ≤ b i) ∧
      (∀ i j, ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤ b i) ∧
      (∀ i, ∀ j ∈ F, additive_valuation (u i) (X j) = b i) ∧
      (∀ d ∈ F, ∃ σ, is_efx_goods u σ ∧ additive_valuation (u d) (bundle_of σ d) = 2 ∧
        ∀ i, i ≠ d → additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ∧
      ∀ σ, is_efx_goods u σ → ∃ i ∈ F, additive_valuation (u i) (bundle_of σ i) ≤ 2 := by
  classical
  let k := n - 3
  have hk : 0 < k := by unfold k;omega
  let a : A k ≃ Fin n := Fintype.equivFinOfCardEq (by simp [A,k];omega)
  let b : G k ≃ Fin (2*n+2) := Fintype.equivFinOfCardEq (by simp [G,k];omega)
  let u (i : Fin n) (g : Fin (2*n+2)) : ℝ := w (a.symm i) (b.symm g)
  let T (i : Fin n) := (X (a.symm i)).image b
  let F := univ.image (fun j : Fin k => a (inr j))
  have p (j : Fin k) : a (inr j) ∈ F := mem_image_of_mem _ (mem_univ _)
  have huv (i : A k) (g : G k) : u (a i) (b g) = (w i g : ℝ) := by simp [u]
  have ht (i : A k) : T (a i) = (X i).image b := by simp [T]
  have hm (i : A k) (g : G k) : b g ∈ T (a i) ↔ g ∈ X i := by rw [ht,reindex_mem]
  have v := reindex_score a b w u huv
  refine ⟨u,T,F,(fun i => base (a.symm i)),fun _ _ => Nat.cast_nonneg _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    obtain ⟨r,rfl⟩ := a.surjective i
    obtain ⟨s,rfl⟩ := a.surjective j
    intro ne
    apply disjoint_left.mpr
    intro g
    obtain ⟨x,rfl⟩ := b.surjective g
    exact fun hr hs => sepX r s (fun eq => ne (congrArg a eq)) x ((hm r x).mp hr) ((hm s x).mp hs)
  · obtain ⟨z,hz⟩ := spare (k:=k)
    refine ⟨b z,fun g => ?_⟩
    obtain ⟨x,rfl⟩ := b.surjective g
    constructor
    · exact fun h => congrArg b ((hz x).mp fun i hi => h (a i) ((hm i x).mpr hi))
    intro h i
    obtain ⟨r,rfl⟩ := a.surjective i
    exact fun hg => (hz x).mpr (b.injective h) r ((hm r x).mp hg)
  · have inj : Function.Injective (fun j : Fin k => a (inr j)) := fun _ _ h => Sum.inr.inj (a.injective h)
    unfold F
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [base]
  · intro i
    obtain ⟨r,rfl⟩ := a.surjective i
    simp only [ht,v,Equiv.symm_apply_apply]
    exact_mod_cast utility r
  · intro i j
    obtain ⟨r,rfl⟩ := a.surjective i
    obtain ⟨s,rfl⟩ := a.surjective j
    intro ne
    simp only [ht,v,Equiv.symm_apply_apply]
    exact_mod_cast envy r s (fun eq => ne (congrArg a eq))
  · intro i j
    obtain ⟨r,rfl⟩ := a.surjective i
    obtain ⟨s,rfl⟩ := a.surjective j
    intro g
    obtain ⟨x,rfl⟩ := b.surjective g
    intro hg
    simp only [ht,← image_erase b.injective,v,Equiv.symm_apply_apply]
    exact_mod_cast del r s x ((hm s x).mp hg)
  · intro i j hj
    obtain ⟨r,rfl⟩ := a.surjective i
    obtain ⟨s,_,rfl⟩ := mem_image.mp hj
    simp only [ht,v,Equiv.symm_apply_apply]
    exact_mod_cast value r s
  · intro i hi
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    obtain ⟨hs,ha⟩ := complete d
    obtain ⟨σ,rep⟩ := reindex_forward a b (Y d) hs ha
    refine ⟨σ,(reindex_efx a b w u huv _ σ rep).mpr (verify d),?_,?_⟩
    · rw [rep,v]
      simp [Y,EfxHalf.score,w,price]
    intro i
    obtain ⟨r,rfl⟩ := a.surjective i
    intro ne
    rw [ht,rep,v,v]
    rcases r with r|r
    · exact_mod_cast regular d r
    have nd : r ≠ d := fun eq => ne (congrArg a (congrArg inr eq))
    rw [Y,if_neg nd]
    exact le_rfl
  intro σ hσ
  obtain ⟨Z,hs,ha,rep⟩ := reindex_backward a b σ
  obtain ⟨j,hj⟩ := lose hk hs ha ((reindex_efx a b w u huv Z σ rep).mp hσ)
  refine ⟨a (inr j),p j,?_⟩
  rw [rep,v]
  exact_mod_cast hj
