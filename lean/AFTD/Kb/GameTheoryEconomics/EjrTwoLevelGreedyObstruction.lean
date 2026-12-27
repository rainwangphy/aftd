import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_two_level_greedy_obstruction

Topic: social_choice   Node: 1dd37f1a5c66

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare the greedy cohesive group construction for one size and the adjacent pair in arXiv:2302.01989 Proposition 8. AFTD experiments 83707, 83710, 83719, 83733 and 83740 lead from an abstract service obstruction to the full electorate example.

There is an approval profile on 37200 voters and 394 candidates and a set D of 150 candidates with all of the following properties. No positive cohesive demand exceeds two at size 155 or three at size 233. Every 2-cohesive group at 155 has 480 voters and exactly two common approved candidates. Any two such groups are disjoint or equal. A candidate belongs to D exactly if it is approved by every voter in some such group. There exist nested EJR committees of sizes 155 and 233, but no such pair has D contained in the smaller committee.
-/

open Finset
namespace EJRArms
private abbrev V := Fin 37200
private abbrev C := Fin 394
private abbrev Zone := Fin 4
private abbrev Point := Fin 40
private abbrev Arm := Fin 80
private abbrev Row := Fin 75
private def block {m : ℕ} (a b : ℕ) : Finset (Fin m) :=
  univ.filter fun i => a ≤ i.val ∧ i.val < b
private def rows (j : Row) : Finset V := block (480*j.val) (480*j.val+480)
private def high (a : Arm) : Finset V :=
  univ.filter fun i => i.val < 35920 ∧ i.val % 80 = a.val
private def low (i : Point) : Finset V := block (36000+30*i.val) (36030+30*i.val)
private def region (z : Zone) : Finset V := block (36000+300*z.val) (36300+300*z.val)
private def point (a : Arm) : Point := ⟨a.val/2,by omega⟩
private def arm (i : Point) (k : Fin 2) : Arm := ⟨2*i.val+k.val,by omega⟩
private def zone (i : Point) : Zone := ⟨i.val/10,by omega⟩
private def voters (a : Arm) := high a ∪ low (point a)
private def W : Finset C := block 0 150
private def pair (j : Row) : Finset C := block (2*j.val) (2*j.val+2)
private def priv (z : Zone) : C := ⟨150+z.val,by omega⟩
private def triple (a : Arm) : Finset C := block (154+3*a.val) (157+3*a.val)
private def six (i : Point) : Finset C := block (154+6*i.val) (160+6*i.val)
private def localSeats (z : Zone) : Finset C := block (154+60*z.val) (214+60*z.val)
private def A (v : V) : Finset C :=
  univ.filter fun c => (∃ j, v ∈ rows j ∧ c ∈ pair j) ∨
    (∃ z, v ∈ region z ∧ c = priv z) ∨ (∃ a, v ∈ voters a ∧ c ∈ triple a)

private lemma sizeBlock {m : ℕ} {a b : ℕ} (hz : b ≤ m) : (block (m:=m) a b).card = b-a := by
  have he : (block (m:=m) a b).image Fin.val = Ico a b := by
    ext k
    simp only [block, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hk
      exact ⟨⟨k,hk.2.trans_le hz⟩,hk,rfl⟩
  rw [← card_image_of_injective (block (m:=m) a b) Fin.val_injective, he, Nat.card_Ico]

private lemma memB {m : ℕ} {v : Fin m} {a b : ℕ} :
    v ∈ block a b ↔ a ≤ v.val ∧ v.val < b := by
  simp only [block, mem_filter, mem_univ, true_and]

private lemma sizeW : W.card = 150 := by
  rw [W, sizeBlock] <;> omega

private lemma sizeRows (j : Row) : (rows j).card = 480 := by
  rw [rows, sizeBlock] <;> omega

private lemma sizeReg (z : Zone) : (region z).card = 300 := by
  rw [region, sizeBlock] <;> omega

private lemma sizeLow (i : Point) : (low i).card = 30 := by
  rw [low, sizeBlock] <;> omega

private lemma sizeHigh (a : Arm) : (high a).card = 449 := by
  let f (i : Fin 449) : V := ⟨80*i.val + a.val,by omega⟩
  have inj : Function.Injective f := by
    intro i j hij
    have h := congrArg Fin.val hij
    change 80*i.val + a.val = 80*j.val + a.val at h
    exact Fin.ext (by omega)
  have eq : high a = univ.image f := by
    ext v
    simp only [high, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨small,residue⟩
      refine ⟨⟨v.val / 80,by omega⟩,?_⟩
      apply Fin.ext
      change 80*(v.val / 80) + a.val = v.val
      rw [← residue]
      exact Nat.div_add_mod _ _
    · rintro ⟨i,rfl⟩
      change 80*i.val + a.val < 35920 ∧ (80*i.val + a.val) % 80 = a.val
      omega
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma sizeVoters (a : Arm) : (voters a).card = 479 := by
  have hd : Disjoint (high a) (low (point a)) := by
    rw [disjoint_left]
    intro v hv hl
    simp only [high, mem_filter, mem_univ, true_and] at hv
    rw [low, memB] at hl
    omega
  rw [voters, card_union_of_disjoint hd, sizeHigh, sizeLow]

private lemma sizePair (j : Row) : (pair j).card = 2 := by
  rw [pair, sizeBlock] <;> omega

private lemma sizeTriple (a : Arm) : (triple a).card = 3 := by
  rw [triple, sizeBlock] <;> omega

private lemma memHigh (v : V) (a : Arm) : v ∈ high a ↔ v.val < 35920 ∧ v.val % 80 = a.val := by
  simp only [high, mem_filter, mem_univ, true_and]

private lemma armsBallot (v : V) (c : C) :
    c ∈ A v ↔ (∃ j, v ∈ rows j ∧ c ∈ pair j) ∨
      (∃ z, v ∈ region z ∧ c = priv z) ∨ (∃ a, v ∈ voters a ∧ c ∈ triple a) := by
  simp only [A, mem_filter, mem_univ, true_and]

private lemma highHits (v : V) (a : Arm) (hv : v ∈ high a) :
    ∃ j, A v = pair j ∪ triple a := by
  have hn := (memHigh v a).mp hv
  let j : Row := ⟨v.val / 480,by omega⟩
  have hr : v ∈ rows j := by
    rw [rows, memB]
    dsimp only [j]
    omega
  refine ⟨j,?_⟩
  ext c
  rw [armsBallot, mem_union]
  constructor
  · rintro (⟨l,hl,hc⟩ | ⟨z,hz,_⟩ | ⟨b,hb,hc⟩)
    · have e : l = j := by
        rw [rows, memB] at hr hl
        exact Fin.ext (by omega)
      exact Or.inl (e ▸ hc)
    · rw [region, memB] at hz
      omega
    · rcases mem_union.mp hb with hhi|hlo
      · rw [memHigh] at hhi
        have e : b = a := Fin.ext (by omega)
        exact Or.inr (e ▸ hc)
      · rw [low, memB] at hlo
        omega
  · rintro (hc|hc)
    · exact Or.inl ⟨j,hr,hc⟩
    · exact Or.inr (Or.inr ⟨a,mem_union.mpr (Or.inl hv),hc⟩)

private lemma lowHits (v : V) (i : Point) (hv : v ∈ low i) :
    A v = insert (priv (zone i)) (six i) := by
  have hi := hv
  rw [low, memB] at hi
  have hr : v ∈ region (zone i) := by
    rw [region, memB]
    dsimp only [zone]
    omega
  ext c
  rw [armsBallot, mem_insert]
  constructor
  · rintro (⟨j,hj,_⟩ | ⟨z,hz,hc⟩ | ⟨a,ha,hc⟩)
    · rw [rows, memB] at hj
      omega
    · have e : z = zone i := by
        rw [region, memB] at hz hr
        exact Fin.ext (by omega)
      exact Or.inl (e ▸ hc)
    · rcases mem_union.mp ha with hhi|hlo
      · rw [memHigh] at hhi
        omega
      · right
        rw [low, memB] at hlo
        dsimp only [point] at hlo
        rw [triple, memB] at hc
        rw [six, memB]
        omega
  · rintro (hc|hc)
    · exact Or.inr (Or.inl ⟨zone i,hr,hc⟩)
    · rw [six, memB] at hc
      let a : Arm := ⟨(c.val - 154) / 3,by omega⟩
      have eq : point a = i := by
        apply Fin.ext
        dsimp only [point,a]
        omega
      have ha : v ∈ voters a :=
        mem_union.mpr (Or.inr (show v ∈ low (point a) by rw [eq]; exact hv))
      refine Or.inr (Or.inr ⟨a,ha,?_⟩)
      rw [triple, memB]
      dsimp only [a]
      omega

private lemma regHits (v : V) (z : Zone) (hv : v ∈ region z) :
    priv z ∈ A v ∧ A v \ {priv z} ⊆ localSeats z := by
  rw [region, memB] at hv
  let i : Point := ⟨(v.val - 36000) / 30,by omega⟩
  have hi : v ∈ low i := by
    rw [low, memB]
    dsimp only [i]
    omega
  have val : i.val / 10 = z.val := by
    rw [low, memB] at hi
    omega
  have e : zone i = z := Fin.ext val
  rw [lowHits v i hi, e]
  refine ⟨mem_insert_self ..,?_⟩
  intro c hc
  obtain ⟨hin,hne⟩ := mem_sdiff.mp hc
  have hs := (mem_insert.mp hin).resolve_left (fun h => hne (mem_singleton.mpr h))
  rw [six, memB] at hs
  rw [localSeats, memB]
  omega

private lemma supp (c : C) :
    (∃ j, c ∈ pair j ∧ ∀ v, c ∈ A v ↔ v ∈ rows j) ∨
    (∃ z, c = priv z ∧ ∀ v, c ∈ A v ↔ v ∈ region z) ∨
    (∃ a, c ∈ triple a ∧ ∀ v, c ∈ A v ↔ v ∈ voters a) := by
  by_cases h : c.val < 150
  · let j : Row := ⟨c.val / 2,by omega⟩
    have hj : c ∈ pair j := by
      rw [pair, memB]
      dsimp only [j]
      omega
    refine Or.inl ⟨j,hj,?_⟩
    intro v
    rw [armsBallot]
    constructor
    · rintro (⟨l,hl,hc⟩ | ⟨z,_,hc⟩ | ⟨a,_,hc⟩)
      · have e : l = j := by
          rw [pair, memB] at hc hj
          exact Fin.ext (by omega)
        exact e ▸ hl
      · simp only [priv, Fin.ext_iff] at hc
        omega
      · rw [triple, memB] at hc
        omega
    · exact fun hv => Or.inl ⟨j,hv,hj⟩
  right
  by_cases g : c.val < 154
  · let z : Zone := ⟨c.val - 150,by omega⟩
    have hz : c = priv z := by
      apply Fin.ext
      dsimp only [priv,z]
      omega
    refine Or.inl ⟨z,hz,?_⟩
    intro v
    rw [armsBallot]
    constructor
    · rintro (⟨j,_,hc⟩ | ⟨y,hy,hc⟩ | ⟨a,_,hc⟩)
      · rw [pair, memB] at hc
        omega
      · have e : y = z := by
          simp only [priv, Fin.ext_iff] at hc hz
          exact Fin.ext (by omega)
        exact e ▸ hy
      · rw [triple, memB] at hc
        omega
    · exact fun hv => Or.inr (Or.inl ⟨z,hv,hz⟩)
  · let a : Arm := ⟨(c.val - 154) / 3,by omega⟩
    have ha : c ∈ triple a := by
      rw [triple, memB]
      dsimp only [a]
      omega
    refine Or.inr ⟨a,ha,?_⟩
    intro v
    rw [armsBallot]
    constructor
    · rintro (⟨j,_,hc⟩ | ⟨z,_,hc⟩ | ⟨b,hb,hc⟩)
      · rw [pair, memB] at hc
        omega
      · simp only [priv, Fin.ext_iff] at hc
        omega
      · have e : b = a := by
          rw [triple, memB] at hc ha
          exact Fin.ext (by omega)
        exact e ▸ hb
    · exact fun hv => Or.inr (Or.inr ⟨a,hv,ha⟩)

private lemma cohVoters (a : Arm) : is_ejr_cohesive_group A 233 3 (voters a) := by
  constructor
  · rw [sizeVoters] <;> decide
  · apply (sizeTriple a).ge.trans
    apply card_le_card
    intro c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro v hv
    exact (armsBallot v c).mpr (Or.inr (Or.inr ⟨a,hv,hc⟩))

end EJRArms

namespace EJRArms
open Finset

private def regionWinners (U : Finset C) (z : Zone) :=
  U ∩ insert (priv z) (localSeats z)

private def servedIn (U : Finset C) (z : Zone) :=
  (region z).filter fun v => 1 ≤ (A v ∩ U).card

private lemma regionCount (U : Finset C) (jr : is_ejr_committee A 155 U) (z : Zone) :
    61 ≤ (servedIn U z).card := by
  by_contra! few
  have sub : servedIn U z ⊆ region z := filter_subset _ _
  have co : is_ejr_cohesive_group A 155 1 (region z \ servedIn U z) := by
    constructor
    · rw [card_sdiff_of_subset sub,sizeReg]
      omega
    · apply card_pos.mpr
      refine ⟨priv z,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro v hv
      exact (regHits v z (mem_sdiff.mp hv).1).1
  obtain ⟨v,hv,ok⟩ := jr.2 1 le_rfl _ co
  obtain ⟨reg,no⟩ := mem_sdiff.mp hv
  exact no (mem_filter.mpr ⟨reg,ok⟩)

private lemma regionWitness (U : Finset C) (z : Zone) (v : V) (hv : v ∈ servedIn U z) :
    ∃ c ∈ regionWinners U z, c ∈ A v := by
  obtain ⟨reg,hit⟩ := mem_filter.mp hv
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (A v ∩ U).card from hit)
  obtain ⟨ca,cu⟩ := mem_inter.mp hc
  refine ⟨c,mem_inter.mpr ⟨cu,mem_insert.mpr ?_⟩,ca⟩
  by_cases eq : c = priv z
  · exact Or.inl eq
  · exact Or.inr ((regHits v z reg).2 (mem_sdiff.mpr ⟨ca,fun e => eq (mem_singleton.mp e)⟩))

private lemma regionRange (U : Finset C) (z : Zone) (c : C) (hc : c ∈ regionWinners U z) :
    c.val = 150 + z.val ∨ (154+60*z.val ≤ c.val ∧ c.val < 214+60*z.val) := by
  rcases mem_insert.mp (mem_inter.mp hc).2 with rfl | e
  · exact Or.inl rfl
  · exact Or.inr (memB.mp e)

private lemma regionBudget (U : Finset C) (w : W ⊆ U) (jr : is_ejr_committee A 155 U)
    (z : Zone) : (regionWinners U z).card ≤ 2 := by
  have positive (i : Zone) : 1 ≤ (regionWinners U i).card := by
    obtain ⟨v,hv⟩ := card_pos.mp ((show 0 < 61 by decide).trans_le (regionCount U jr i))
    obtain ⟨c,hc,_⟩ := regionWitness U i v hv
    exact card_pos.mpr ⟨c,hc⟩
  have dis (i j : Zone) (ne : i ≠ j) : Disjoint (regionWinners U i) (regionWinners U j) := by
    apply disjoint_left.mpr
    intro c hi hj
    have ri := regionRange U i c hi
    have rj := regionRange U j c hj
    apply ne
    apply Fin.ext
    omega
  have sub : univ.biUnion (regionWinners U) ⊆ U \ W := by
    intro c hc
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    refine mem_sdiff.mpr ⟨(mem_inter.mp hi).1,?_⟩
    intro mem
    have hi' := regionRange U i c hi
    have lo : c.val < 150 := (memB.mp mem).2
    omega
  have bound := card_le_card sub
  rw [card_biUnion (fun i _ j _ ne => dis i j ne),card_sdiff_of_subset w,jr.1,sizeW,
    ← sum_erase_add _ _ (mem_univ z)] at bound
  have rest : (∑ _i ∈ univ.erase z, (1 : ℕ)) ≤
      ∑ i ∈ univ.erase z, (regionWinners U i).card := sum_le_sum fun i _ => positive i
  rw [sum_const,card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at rest
  omega

private lemma localCount (z : Zone) (c : C) (hc : c ∈ localSeats z) :
    ((region z).filter fun v => c ∈ A v).card ≤ 30 := by
  have lo : 154+60*z.val ≤ c.val := (memB.mp hc).1
  rcases supp c with ⟨j,hj,_⟩ | ⟨k,rfl,_⟩ | ⟨a,_,ha⟩
  · have hi : c.val < 2*j.val+2 := (memB.mp hj).2
    omega
  · change 154+60*z.val ≤ 150+k.val at lo
    omega
  · refine (card_le_card ?_).trans (sizeLow (point a)).le
    intro v hv
    obtain ⟨reg,app⟩ := mem_filter.mp hv
    rcases mem_union.mp ((ha v).mp app) with top | bot
    · have left : 36000+300*z.val ≤ v.val := (memB.mp reg).1
      have right := (memHigh v a).mp top
      omega
    · exact bot

private lemma forced (U : Finset C) (w : W ⊆ U) (jr : is_ejr_committee A 155 U)
    (z : Zone) : priv z ∈ U := by
  by_contra absent
  let cover := fun c : C => (region z).filter fun v => c ∈ A v
  have sub : servedIn U z ⊆ (regionWinners U z).biUnion cover := by
    intro v hv
    obtain ⟨c,hc,ca⟩ := regionWitness U z v hv
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨(mem_filter.mp hv).1,ca⟩⟩
  have small (c : C) (hc : c ∈ regionWinners U z) : (cover c).card ≤ 30 := by
    apply localCount z c
    obtain ⟨mem,h⟩ := mem_inter.mp hc
    rcases mem_insert.mp h with rfl | fixed
    · exact (absent mem).elim
    · exact fixed
  have upper := (card_le_card sub).trans
    (card_biUnion_le_card_mul (regionWinners U z) cover 30 small)
  have lower := regionCount U jr z
  have budget := regionBudget U w jr z
  omega

end EJRArms

namespace EJRArms
open Finset

private lemma minSix (T : Finset C) (ej : is_ejr_committee A 233 T) (i : Point) :
    2 ≤ (T ∩ six i).card := by
  by_contra! small
  have hit (k : Fin 2) : ∃ c ∈ T, c ∈ triple (arm i k) := by
    obtain ⟨v,hv,good⟩ := ej.2 3 (by decide) _ (cohVoters (arm i k))
    rcases mem_union.mp hv with hi|lo
    · obtain ⟨j,eq⟩ := highHits _ _ hi
      by_contra! fail
      have sub : A v ∩ T ⊆ pair j := by
        rw [eq]
        intro c hc
        obtain ⟨hc,tc⟩ := mem_inter.mp hc
        exact (mem_union.mp hc).resolve_right (fail c tc)
      have cost := good.trans (card_le_card sub)
      rw [sizePair] at cost
      omega
    · have idp : point (arm i k) = i := by
        apply Fin.ext
        simp only [point,arm]
        omega
      rw [idp] at lo
      have sub : A v ∩ T ⊆ insert (priv (zone i)) (T ∩ six i) := by
        rw [lowHits v i lo]
        intro c hc
        obtain ⟨hc,tc⟩ := mem_inter.mp hc
        rcases mem_insert.mp hc with hc|hc
        · exact mem_insert.mpr (Or.inl hc)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨tc,hc⟩)
      have cost := good.trans ((card_le_card sub).trans (card_insert_le _ _))
      omega
  obtain ⟨c,hc,lc⟩ := hit 0
  obtain ⟨d,hd,ld⟩ := hit 1
  have both : c ∈ six i ∧ d ∈ six i ∧ c ≠ d := by
    simp only [triple,arm,memB,six,Fin.val_zero,Fin.val_one] at lc ld ⊢
    refine ⟨by omega,by omega,?_⟩
    rintro rfl
    omega
  have two : 1 < (T ∩ six i).card := one_lt_card.mpr
    ⟨c,mem_inter.mpr ⟨hc,both.1⟩,d,mem_inter.mpr ⟨hd,both.2.1⟩,both.2.2⟩
  omega

private lemma obstruction (U T : Finset C) (wc : W ⊆ U) (ut : U ⊆ T)
    (ea : is_ejr_committee A 155 U) (eb : is_ejr_committee A 233 T) : False := by
  let S := fun i => T ∩ six i
  have dis : (↑(univ : Finset Point) : Set Point).PairwiseDisjoint S := by
    intro i _ j _ ij
    apply disjoint_left.mpr
    intro c hi hj
    have ni : i.val ≠ j.val := fun eq => ij (Fin.ext eq)
    simp only [S,mem_inter,six,memB] at hi hj
    omega
  have lower : 80 ≤ (univ.biUnion S).card := by
    rw [card_biUnion dis]
    have z : (∑ _ : Point, (2 : ℕ)) ≤ ∑ i : Point, (S i).card :=
      sum_le_sum fun i _ => minSix T eb i
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using z
  let E := univ.image priv
  have inj : Function.Injective priv := by
    intro x y eq
    have := congrArg Fin.val eq
    apply Fin.ext
    simp only [priv] at this
    omega
  have es : E.card = 4 := by
    simp only [E,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have d : Disjoint W E := by
    apply disjoint_left.mpr
    intro c hw he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    simp only [W,memB,priv] at hw
    omega
  have d' : Disjoint (W ∪ E) (univ.biUnion S) := by
    apply disjoint_left.mpr
    intro c hwe hs
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hs
    have big := (mem_inter.mp h).2
    simp only [six,memB] at big
    rcases mem_union.mp hwe with hw|he
    · simp only [W,memB] at hw
      omega
    · obtain ⟨z,_,rfl⟩ := mem_image.mp he
      simp only [priv] at big
      omega
  have sub : W ∪ E ∪ (univ.biUnion S) ⊆ T := by
    intro c hc
    rcases mem_union.mp hc with hwe|hs
    · apply ut
      rcases mem_union.mp hwe with hw|he
      · exact wc hw
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      exact forced U wc ea z
    · obtain ⟨_,_,hi⟩ := mem_biUnion.mp hs
      exact (mem_inter.mp hi).1
  have bound := card_le_card sub
  rw [card_union_of_disjoint d',card_union_of_disjoint d,sizeW,es,eb.1] at bound
  omega

end EJRArms

namespace EJRArms
open Finset

private lemma colMax (G : Finset V) (c : C) (common : ∀ v ∈ G, c ∈ A v) :
    G.card ≤ 479 ∨ ∃ j, G ⊆ rows j ∧ c ∈ pair j := by
  rcases supp c with ⟨j,h,e⟩|⟨z,_,e⟩|⟨a,_,e⟩
  · exact Or.inr ⟨j,fun v hv => (e v).mp (common v hv),h⟩
  · have sub : G ⊆ region z := fun v hv => (e v).mp (common v hv)
    exact Or.inl ((card_le_card sub).trans ((sizeReg z).le.trans (by decide)))
  · have sub : G ⊆ voters a := fun v hv => (e v).mp (common v hv)
    exact Or.inl ((card_le_card sub).trans (sizeVoters a).le)

private lemma globalBound (k r : ℕ) (hr : 1 ≤ r) (G : Finset V)
    (co : is_ejr_cohesive_group A k r G) : G.card ≤ 480 := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card
    from hr.trans co.2)
  rcases colMax _ _ (mem_filter.mp hc).2 with h|⟨j,sub,_⟩
  · omega
  exact (card_le_card sub).trans (sizeRows j).le

private lemma rowDis (j k : Row) (ne : j ≠ k) : Disjoint (rows j) (rows k) := by
  apply disjoint_left.mpr
  intro v hj hk
  have neq : j.val ≠ k.val := fun e => ne (Fin.ext e)
  simp only [rows,memB] at hj hk
  omega

private lemma rowCo (j : Row) : is_ejr_cohesive_group A 155 2 (rows j) := by
  constructor
  · rw [sizeRows] <;> decide
  · rw [← sizePair j]
    apply card_le_card
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,fun v hv =>
      mem_filter.mpr ⟨mem_univ _, Or.inl ⟨j,hv,hc⟩⟩⟩

private lemma largeRow (G : Finset V) (co : is_ejr_cohesive_group A 155 2 G) :
    ∃ j, G = rows j := by
  have high : 2*37200 ≤ G.card*155 := co.1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card
    from (by decide : 0 < 2).trans_le co.2)
  rcases colMax _ _ (mem_filter.mp hc).2 with h|⟨j,sub,_⟩
  · omega
  exact ⟨j,eq_of_subset_of_card_le sub (by rw [sizeRows];omega)⟩

private lemma sharedRow (j : Row) :
    (univ.filter fun c => ∀ i ∈ rows j, c ∈ A i) = pair j := by
  apply eq_of_subset_of_card_le _ ((sizePair j).le.trans (rowCo j).2)
  intro c hc
  rcases colMax _ _ (mem_filter.mp hc).2 with small|⟨k,h,ch⟩
  · rw [sizeRows] at small
    omega
  by_cases eq : j = k
  · exact eq.symm ▸ ch
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (rows j).card by rw [sizeRows] <;> decide)
  exact False.elim (disjoint_left.mp (rowDis j k eq) hv (h hv))

end EJRArms

namespace EJRArms
open Finset

private def seedSeat (a : Arm) (k : Fin 2) : C :=
  ⟨154 + 3*a.val + k.val, by omega⟩

private def seedWave (k : Fin 2) : Finset C :=
  univ.image fun a => seedSeat a k

private def seedPrefix : Finset C := insert (seedSeat 0 1) (seedWave 0)
private def seedFull : Finset C := seedWave 0 ∪ seedWave 1

private lemma seedMem (a : Arm) (k : Fin 2) : seedSeat a k ∈ seedWave k :=
  mem_image.mpr ⟨a, mem_univ _, rfl⟩

private lemma seedBound (k : Fin 2) : (seedWave k).card ≤ 80 := by
  unfold seedWave
  exact card_image_le.trans (by simp [Arm])

private lemma seedUnique {a b : Arm} {k l : Fin 2} (h : seedSeat a k = seedSeat b l) :
    a = b ∧ k = l := by
  have hx := congrArg Fin.val h
  change 154 + 3*a.val + k.val = 154 + 3*b.val + l.val at hx
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma seedLikes {a : Arm} {v : V} (hv : v ∈ voters a) (k : Fin 2) :
    seedSeat a k ∈ A v := by
  refine mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨a,hv,?_⟩)⟩
  unfold triple
  rw [memB]
  change 154 + 3*a.val ≤ 154 + 3*a.val + k.val ∧
    154 + 3*a.val + k.val < 157 + 3*a.val
  omega

private lemma seedDouble {a : Arm} {v : V} {D : Finset C} (hv : v ∈ voters a)
    (h₀ : seedSeat a 0 ∈ D) (h₁ : seedSeat a 1 ∈ D) : 2 ≤ (A v ∩ D).card := by
  have hne : seedSeat a 0 ≠ seedSeat a 1 :=
    fun e => (show (0 : Fin 2) ≠ 1 by decide) (seedUnique e).2
  have sub : ({seedSeat a 0, seedSeat a 1} : Finset C) ⊆ A v ∩ D := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_inter.mpr ⟨seedLikes hv 0,h₀⟩, mem_inter.mpr ⟨seedLikes hv 1,h₁⟩⟩
  have h := card_le_card sub
  rwa [card_pair_eq_two_iff.mpr hne] at h

private lemma seedLow (a : Arm) {T : Finset C} (hT : seedFull ⊆ T) :
    ∃ v ∈ voters a, 3 ≤ (A v ∩ T).card := by
  let i := point a
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (low i).card by rw [sizeLow]; omega)
  refine ⟨v,mem_union.mpr (Or.inr hv),?_⟩
  have onArm (k : Fin 2) : v ∈ voters (arm i k) := by
    have hi : point (arm i k) = i := by
      apply Fin.ext
      change (2*i.val+k.val)/2 = i.val
      omega
    unfold voters
    rw [hi]
    exact mem_union.mpr (Or.inr hv)
  have sep : arm i 0 ≠ arm i 1 := by
    intro he
    have hh := congrArg Fin.val he
    change 2*i.val+0 = 2*i.val+1 at hh
    omega
  let x := seedSeat (arm i 0) 0
  let y := seedSeat (arm i 0) 1
  let z := seedSeat (arm i 1) 0
  have hxy : x ≠ y := fun e => (show (0 : Fin 2) ≠ 1 by decide) (seedUnique e).2
  have hxz : x ≠ z := fun e => sep (seedUnique e).1
  have hyz : y ≠ z := fun e => sep (seedUnique e).1
  have sub : ({x,y,z} : Finset C) ⊆ A v ∩ T := by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_inter.mpr ⟨seedLikes (onArm 0) 0, hT (mem_union.mpr (Or.inl (seedMem (arm i 0) 0)))⟩,
      mem_inter.mpr ⟨seedLikes (onArm 0) 1, hT (mem_union.mpr (Or.inr (seedMem (arm i 0) 1)))⟩,
      mem_inter.mpr ⟨seedLikes (onArm 1) 0, hT (mem_union.mpr (Or.inl (seedMem (arm i 1) 0)))⟩⟩
  have count : ({x,y,z} : Finset C).card = 3 := by
    have hn : x ∉ ({y,z} : Finset C) := by simp [hxy,hxz]
    rw [card_insert_of_notMem hn, card_pair_eq_two_iff.mpr hyz]
  exact count.ge.trans (card_le_card sub)

private lemma seedCovered (G : Finset V) (hG : 80 < G.card) :
    ∃ v ∈ G, ∃ a, v ∈ voters a := by
  have hsize : (block (m:=37200) 35920 36000).card = 80 := by
    rw [sizeBlock] <;> omega
  obtain ⟨v,hv,hex⟩ := exists_mem_notMem_of_card_lt_card (hsize.trans_lt hG)
  refine ⟨v,hv,?_⟩
  rw [memB] at hex
  by_cases h : v.val < 35920
  · let a : Arm := ⟨v.val % 80, by omega⟩
    exact ⟨a,mem_union.mpr (Or.inl ((memHigh v a).mpr ⟨h,rfl⟩))⟩
  · let i : Point := ⟨(v.val-36000)/30, by omega⟩
    refine ⟨arm i 0,mem_union.mpr (Or.inr ?_)⟩
    have hi : point (arm i 0) = i := by
      apply Fin.ext
      change (2*i.val+0)/2 = i.val
      omega
    rw [hi]
    unfold low
    rw [memB]
    change 36000 + 30*((v.val-36000)/30) ≤ v.val ∧
      v.val < 36030 + 30*((v.val-36000)/30)
    omega

private lemma seedRow (j : Row) : ∃ v ∈ rows j, v ∈ voters 0 := by
  let v : V := ⟨480*j.val, by omega⟩
  refine ⟨v,?_,mem_union.mpr (Or.inl ?_)⟩
  · unfold rows
    rw [memB]
    change 480*j.val ≤ 480*j.val ∧ 480*j.val < 480*j.val + 480
    omega
  · rw [memHigh]
    change 480*j.val < 35920 ∧ 480*j.val % 80 = 0
    omega

private lemma seedLarge {k r : ℕ} {G : Finset V} (hr : 1 ≤ r) (hg : 479 ≤ G.card)
    (hc : is_ejr_cohesive_group A k r G) :
    (∃ j, G ⊆ rows j ∧ r ≤ 2) ∨ (∃ a, G = voters a) := by
  by_cases he : ∃ a, G ⊆ voters a
  · obtain ⟨a,ha⟩ := he
    exact Or.inr ⟨a,eq_of_subset_of_card_le ha (by rw [sizeVoters]; exact hg)⟩
  let B : Finset C := univ.filter fun c => ∀ v ∈ G, c ∈ A v
  have hb : r ≤ B.card := hc.2
  have inPair (c : C) (h : c ∈ B) : ∃ j, c ∈ pair j ∧ G ⊆ rows j := by
    have ha : ∀ v ∈ G, c ∈ A v := (mem_filter.mp h).2
    rcases supp c with ⟨j,hj,hs⟩ | ⟨z,_,hs⟩ | ⟨a,_,hs⟩
    · exact ⟨j,hj,fun v hv => (hs v).mp (ha v hv)⟩
    · have sub : G ⊆ region z := fun v hv => (hs v).mp (ha v hv)
      have bound := card_le_card sub
      rw [sizeReg] at bound
      omega
    · exact (he ⟨a,fun v hv => (hs v).mp (ha v hv)⟩).elim
  obtain ⟨c,hcB⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨j,_,hj⟩ := inPair c hcB
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
  have sub : B ⊆ pair j := by
    intro d hd
    obtain ⟨l,hl,hgl⟩ := inPair d hd
    have hjv := hj hv
    have hlv := hgl hv
    unfold rows at hjv hlv
    rw [memB] at hjv hlv
    have heq : l = j := Fin.ext (by omega)
    rwa [← heq]
  exact Or.inl ⟨j,hj,(hb.trans (card_le_card sub)).trans_eq (sizePair j)⟩

private lemma seedEarly {U : Finset C} (hU : seedPrefix ⊆ U) (hu : U.card = 155) :
    is_ejr_committee A 155 U := by
  refine ⟨hu,?_⟩
  intro r hr G hc
  have hs : r * 37200 ≤ G.card * 155 := hc.1
  by_cases h : r ≤ 1
  · obtain ⟨v,hv,a,ha⟩ := seedCovered G (by omega)
    have hx : seedSeat a 0 ∈ A v ∩ U :=
      mem_inter.mpr ⟨seedLikes ha 0,hU (mem_insert_of_mem (seedMem a 0))⟩
    exact ⟨v,hv,h.trans (card_pos.mpr ⟨_,hx⟩)⟩
  rcases seedLarge (G:=G) hr (by omega) hc with ⟨j,hj,le⟩ | ⟨a,ha⟩
  · have eq := eq_of_subset_of_card_le hj (by rw [sizeRows]; omega)
    obtain ⟨v,hv,ha⟩ := seedRow j
    rw [eq]
    exact ⟨v,hv,le.trans (seedDouble ha (hU (mem_insert_of_mem (seedMem 0 0)))
      (hU (mem_insert_self _ _)))⟩
  · rw [ha,sizeVoters] at hs
    omega

private lemma seedLate {T : Finset C} (hT : seedFull ⊆ T) (ht : T.card = 233) :
    is_ejr_committee A 233 T := by
  refine ⟨ht,?_⟩
  intro r hr G hc
  have hs : r * 37200 ≤ G.card * 233 := hc.1
  by_cases h : r ≤ 2
  · obtain ⟨v,hv,a,ha⟩ := seedCovered G (by omega)
    exact ⟨v,hv,h.trans (seedDouble ha (hT (mem_union.mpr (Or.inl (seedMem a 0))))
      (hT (mem_union.mpr (Or.inr (seedMem a 1)))))⟩
  rcases seedLarge (G:=G) hr (by omega) hc with ⟨_,_,le⟩ | ⟨a,ha⟩
  · exact (h le).elim
  · rw [ha,sizeVoters] at hs
    obtain ⟨v,hv,hit⟩ := seedLow a hT
    rw [ha]
    exact ⟨v,hv,(show r ≤ 3 by omega).trans hit⟩

private lemma possible : ∃ U T, is_ejr_committee A 155 U ∧ is_ejr_committee A 233 T ∧ U ⊆ T := by
  have narrow : seedPrefix.card ≤ 155 := by
    unfold seedPrefix
    exact (card_insert_le _ _).trans (by have := seedBound 0; omega)
  have wide : seedFull.card ≤ 233 := by
    unfold seedFull
    exact (card_union_le _ _).trans (by have h₀ := seedBound 0; have h₁ := seedBound 1; omega)
  have sub : seedPrefix ⊆ seedFull := by
    intro c hc
    rcases mem_insert.mp hc with he|hm
    · subst c
      exact mem_union.mpr (Or.inr (seedMem 0 1))
    · exact mem_union.mpr (Or.inl hm)
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ seedFull) wide
    (show 233 ≤ (univ : Finset C).card by simp [C])
  obtain ⟨U,hU,huT,hu⟩ := exists_subsuperset_card_eq (sub.trans hT) narrow
    (by rw [ht]; omega)
  exact ⟨U,T,seedEarly hU hu,seedLate hT ht,huT⟩
end EJRArms

open Finset EJRArms in

theorem ejr_two_level_greedy_obstruction :
    ∃ (B : Fin 37200 → Finset (Fin 394)) (D : Finset (Fin 394)),
      D.card = 150 ∧
      (∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group B 155 r G → r ≤ 2) ∧
      (∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group B 233 r G → r ≤ 3) ∧
      (∀ G, is_ejr_cohesive_group B 155 2 G →
        G.card = 480 ∧ (univ.filter fun c => ∀ i ∈ G, c ∈ B i).card = 2) ∧
      (∀ G H, is_ejr_cohesive_group B 155 2 G → is_ejr_cohesive_group B 155 2 H →
        G = H ∨ Disjoint G H) ∧
      (∀ c, c ∈ D ↔ ∃ G, is_ejr_cohesive_group B 155 2 G ∧ ∀ i ∈ G, c ∈ B i) ∧
      (∃ U T, is_ejr_committee B 155 U ∧ is_ejr_committee B 233 T ∧ U ⊆ T) ∧
      ¬ ∃ U T, D ⊆ U ∧ U ⊆ T ∧ is_ejr_committee B 155 U ∧ is_ejr_committee B 233 T := by
  refine ⟨A,W,sizeW,?_,?_,?_,?_,?_,possible,?_⟩
  · intro r hr G co
    have lim := globalBound _ _ hr G co
    have z := co.1
    omega
  · intro r hr G co
    have lim := globalBound _ _ hr G co
    have z := co.1
    omega
  · intro G h
    obtain ⟨j,rfl⟩ := largeRow G h
    rw [sharedRow]
    exact ⟨sizeRows j,sizePair j⟩
  · intro G H g h
    obtain ⟨j,rfl⟩ := largeRow G g
    obtain ⟨k,rfl⟩ := largeRow H h
    by_cases eq : j = k
    · exact Or.inl (congrArg rows eq)
    exact Or.inr (rowDis _ _ eq)
  · intro c
    constructor
    · intro hc
      simp only [W,memB] at hc
      let j : Row := ⟨c.val/2,by omega⟩
      refine ⟨rows j,rowCo _,?_⟩
      have h : c ∈ pair j := by simp only [pair,memB,j]; omega
      rw [← sharedRow] at h
      exact (mem_filter.mp h).2
    · rintro ⟨G,co,h⟩
      obtain ⟨j,rfl⟩ := largeRow G co
      have hc : c ∈ pair j := by rw [← sharedRow]; exact mem_filter.mpr ⟨mem_univ _,h⟩
      simp only [W,pair,memB] at hc ⊢
      omega
  · rintro ⟨U,T,h1,h2,h3,h4⟩
    exact obstruction U T h1 h2 h3 h4
