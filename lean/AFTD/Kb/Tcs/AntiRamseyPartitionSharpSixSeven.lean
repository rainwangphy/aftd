import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# anti_ramsey_partition_sharp_six_seven

Topic: combinatorics   Node: 29deabe8f59a

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r = 6 and r = 7. Direct proof by counting minimum representatives.

For r = 6 and r = 7 the number of colours in a rainbow-partition-free colouring is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARSmall.Data
open Finset
variable {r c : ℕ}

lemma layer_subsets (d : Data r c) (a : ℕ) :
    d.layer a ⊆ powersetCard a (univ : Finset (Fin r)) :=
  fun _ h => mem_powersetCard.mpr ⟨subset_univ _, (d.at_layer h).1⟩

-- Identify the chosen singleton vertices. Each pair retains an endpoint
-- whose singleton colour recovers the identified endpoint.
lemma pairs_singletons (d : Data r c) :
    (d.layer 2).card ≤ (r + 1 - (d.layer 1).card).choose 2 := by
  let W := (univ : Finset (Fin r)).filter fun x => {x} ∈ d.layer 1
  have hw (x) : x ∈ W ↔ {x} ∈ d.layer 1 := by simp [W]
  have size : W.card = (d.layer 1).card := by
    have eq : W.image (fun x => ({x} : Finset (Fin r))) = d.layer 1 := by
      ext S
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (hw _).mp hx
      intro h
      obtain ⟨x,rfl⟩ := card_eq_one.mp (d.at_layer h).1
      exact mem_image.mpr ⟨x,(hw x).mpr h,rfl⟩
    rw [← eq,card_image_of_injective _ singleton_injective]
  have hr := d.hr
  let z : Fin r := ⟨0,by omega⟩
  have h1 : (d.R (d.vertex z)).card = 1 := by
    have h := d.one z
    have h' := card_pos.mpr (d.rank (d.vertex z)).1
    omega
  obtain ⟨w,ew⟩ := card_eq_one.mp h1
  have hW : w ∈ W :=
    (hw w).mpr (mem_image.mpr ⟨d.vertex z,mem_filter.mpr ⟨mem_univ _,h1⟩,ew⟩)
  let U := insert w Wᶜ
  let g := fun x => if x ∈ W then w else x
  have gu (x) : g x ∈ U := by
    by_cases h : x ∈ W <;> simp [U,g,h]
  have recover {x y} (e : g x = g y) (a : d.vertex x = d.vertex y) : x = y := by
    by_cases hx : x ∈ W
    · by_cases hy : y ∈ W
      · have l := (d.at_layer ((hw _).mp hx)).2
        have u := (d.at_layer ((hw _).mp hy)).2
        unfold vertex at a
        exact singleton_injective (l.symm.trans ((congrArg d.R a).trans u))
      simp only [g,if_pos hx,if_neg hy] at e
      exact (hy (e ▸ hW)).elim
    by_cases hy : y ∈ W
    · simp only [g,if_neg hx,if_pos hy] at e
      exact (hx (e.symm ▸ hW)).elim
    simpa only [g,if_neg hx,if_neg hy] using e
  have inside {A} (ha : A ∈ d.layer 2) : Set.InjOn g (A : Set (Fin r)) :=
    fun x hx y hy e => recover e (d.endpoints ha x hx y hy)
  have count : (d.layer 2).card ≤ (powersetCard 2 U).card := by
    apply card_le_card_of_injOn (fun A : Finset (Fin r) => A.image g)
    · intro A ha
      refine mem_powersetCard.mpr ⟨?_,(card_image_of_injOn (inside ha)).trans (d.at_layer ha).1⟩
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact gu _
    intro A ha B hb eq
    change A.image g = B.image g at eq
    have more : 1 < (A.image g).card := by
      rw [card_image_of_injOn (inside ha),(d.at_layer ha).1]
      decide
    obtain ⟨t,ht,nt⟩ := exists_mem_ne more w
    have ht' : t ∈ B.image g := eq ▸ ht
    obtain ⟨x,hx,ex⟩ := mem_image.mp ht
    obtain ⟨y,hy,ey⟩ := mem_image.mp ht'
    have val (a) (h : g a = t) : a = t := by
      by_cases e : a ∈ W
      · exact (nt (by simpa only [g,if_pos e] using h.symm)).elim
      simpa only [g,if_neg e] using h
    have xy := (val _ ex).trans (val _ ey).symm
    refine eq_of_subset_of_card_le ?_ ((d.at_layer hb).1.trans (d.at_layer ha).1.symm).le
    intro a ha'
    obtain ⟨b,hb',eg⟩ := mem_image.mp
      (eq ▸ (mem_image_of_mem g ha') : g a ∈ B.image g)
    have v : d.vertex b = d.vertex a :=
      (d.endpoints hb b hb' y hy).trans
        ((congrArg d.vertex xy.symm).trans (d.endpoints ha x hx a ha'))
    exact recover eg v ▸ hb'
  have n : U.card = r+1-(d.layer 1).card := by
    have hn := card_le_univ W
    rw [Fintype.card_fin] at hn
    unfold U
    rw [card_insert_of_notMem (by simpa using hW : w ∉ Wᶜ),
      card_compl,Fintype.card_fin,← size]
    omega
  rwa [card_powersetCard,n] at count

abbrev Block (r : ℕ) := Finset (Fin r)

def disPairs (P Q : Finset (Block r)) :=
  (P ×ˢ Q).filter fun z => Disjoint z.1 z.2

lemma disPairs_card (P Q : Finset (Block r)) :
    (disPairs P Q).card = ∑ A ∈ P, (Q.filter fun B => Disjoint A B).card := by
  simp only [disPairs,card_filter,sum_product]

lemma disPairs_symm (P Q : Finset (Block r)) :
    (disPairs P Q).card = (disPairs Q P).card := by
  rw [disPairs_card,disPairs_card]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  by_cases h : Disjoint B A
  · rw [if_pos h,if_pos h.symm]
  rw [if_neg h,if_neg (show ¬ Disjoint A B from fun e => h e.symm)]

lemma disPairs_degree (P : Finset (Block r))
    (hp : P ⊆ powersetCard 2 (univ : Block r)) :
    (disPairs P (powersetCard 2 (univ : Block r))).card = P.card * (r-2).choose 2 := by
  rw [disPairs_card]
  have h (A) (ha : A ∈ P) :
      ((powersetCard 2 (univ : Block r)).filter fun B => Disjoint A B).card =
        (r-2).choose 2 := by
    have eq : ((powersetCard 2 (univ : Block r)).filter fun B => Disjoint A B) =
        powersetCard 2 Aᶜ := by
      ext B
      simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
      constructor
      · exact fun e => ⟨fun _ hx => mem_compl.mpr (disjoint_right.mp e.2 hx),e.1⟩
      exact fun e => ⟨e.2,disjoint_right.mpr fun _ hx => mem_compl.mp (e.1 hx)⟩
    rw [eq,card_powersetCard,card_compl,Fintype.card_fin,(mem_powersetCard.mp (hp ha)).2]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,Nat.cast_id]

lemma disPairs_floor (P : Finset (Block r))
    (hp : P ⊆ powersetCard 2 (univ : Block r)) :
    P.card * (r-2).choose 2 ≤ (disPairs P P).card +
      (r.choose 2-P.card) * (r-2).choose 2 := by
  let E := powersetCard 2 (univ : Block r)
  have cov : disPairs P E ⊆ disPairs P P ∪ disPairs P (E \ P) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    obtain ⟨s,t⟩ := mem_product.mp a
    by_cases zP : z.2 ∈ P
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨s,zP⟩,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨s,mem_sdiff.mpr ⟨t,zP⟩⟩,b⟩)
  have a := (card_le_card cov).trans (card_union_le _ _)
  have b : disPairs (E \ P) P ⊆ disPairs (E \ P) E := by
    intro z hz
    obtain ⟨h,u⟩ := mem_filter.mp hz
    obtain ⟨s,t⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨s,hp t⟩,u⟩
  have l := card_le_card b
  rw [disPairs_symm P (E \ P)] at a
  have deg : (disPairs (E \ P) E).card = (r.choose 2-P.card) * (r-2).choose 2 := by
    unfold E
    rw [disPairs_degree _ sdiff_subset,card_sdiff_of_subset hp,
      card_powersetCard,card_univ,Fintype.card_fin]
  rw [deg] at l
  have h : (disPairs P E).card = P.card * (r-2).choose 2 := disPairs_degree _ hp
  rw [h] at a
  exact a.trans (Nat.add_le_add_left l _)

-- The complementary set identifies the two representatives in the order
-- with its own colour first.
def remSet (z : Block r × Block r) := (z.1 ∪ z.2)ᶜ

def decode (d : Data r c) (Y : Block r) : Block r × Block r :=
  (d.R (d.f Y),d.R (d.f (d.R (d.f Y) ∪ Y)))

lemma decode_disjoint (d : Data r c) {A B : Block r}
    (hb : d.R (d.f B) = B) (dj : Disjoint A B)
    (e : d.R (d.f (A ∪ B)ᶜ) = A) : d.decode (A ∪ B)ᶜ = (A,B) := by
  have eq : A ∪ (A ∪ B)ᶜ = Bᶜ := by
    ext x
    have h : x ∈ A → x ∉ B := fun t => disjoint_left.mp dj t
    simp only [mem_union,mem_compl]
    tauto
  unfold decode
  rw [e,eq,d.flip,hb]

lemma distinct_colours (d : Data r c) {A B : Block r} {a b}
    (ha : A ∈ d.layer a) (hb : B ∈ d.layer b) (dj : Disjoint A B) :
    d.f A ≠ d.f B := by
  intro e
  have q := (d.at_layer ha).2.symm.trans ((congrArg d.R e).trans (d.at_layer hb).2)
  obtain ⟨x,hx⟩ := (d.rank (d.f A)).1
  rw [(d.at_layer ha).2] at hx
  exact disjoint_left.mp dj hx (q ▸ hx)

lemma disPairs_upper (d : Data r c) (hr : 6 ≤ r) :
    (disPairs (d.layer 2) (d.layer 2)).card ≤ (r.choose (r-4) - (d.layer (r-4)).card)*2 := by
  let P := d.layer 2
  let D := disPairs P P
  let L := powersetCard (r-4) (univ : Block r) \ d.layer (r-4)
  let code (z : Block r × Block r) : Block r × Bool :=
    (remSet z,decide (d.R (d.f (remSet z)) = z.1))
  let read (s : Block r × Bool) :=
    if s.2 = true then d.decode s.1 else (d.decode s.1).swap
  have data (z) (hz : z ∈ D) : remSet z ∈ L ∧ read (code z) = z := by
    rcases z with ⟨A,B⟩
    obtain ⟨m,dj⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp m
    change A ∈ d.layer 2 at ha
    change B ∈ d.layer 2 at hb
    change Disjoint A B at dj
    obtain ⟨ca,ra⟩ := d.at_layer ha
    obtain ⟨cb,rb⟩ := d.at_layer hb
    have na := card_pos.mp (show 0 < A.card by omega)
    have nb := card_pos.mp (show 0 < B.card by omega)
    have cu : (A ∪ B).card = 4 := by rw [card_union_of_disjoint dj,ca,cb]
    have cc : (A ∪ B)ᶜ.card = r-4 := by rw [card_compl,Fintype.card_fin,cu]
    have col := (d.tri A B na nb dj (lt_univ (by omega))).resolve_left
      (d.distinct_colours ha hb dj)
    change (A ∪ B)ᶜ ∈ L ∧ read (code (A,B)) = (A,B)
    have different : A ≠ B := fun e => d.distinct_colours ha hb dj (congrArg d.f e)
    rcases col with col|col
    · have q : d.R (d.f (A ∪ B)ᶜ) = A := by rw [d.flip,col,ra]
      refine ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cc⟩,?_⟩,?_⟩
      · intro h
        obtain ⟨x,hx⟩ := na
        have eq := q.symm.trans (d.at_layer h).2
        exact (mem_compl.mp (eq ▸ hx : x ∈ (A ∪ B)ᶜ)) (mem_union_left _ hx)
      change (if decide (d.R (d.f (A ∪ B)ᶜ) = A) = true
        then d.decode (A ∪ B)ᶜ else (d.decode (A ∪ B)ᶜ).swap) = (A,B)
      rw [if_pos (decide_eq_true q)]
      exact d.decode_disjoint rb dj q
    have q : d.R (d.f (A ∪ B)ᶜ) = B := by rw [d.flip,col,rb]
    refine ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cc⟩,?_⟩,?_⟩
    · intro h
      obtain ⟨x,hx⟩ := nb
      have eq := q.symm.trans (d.at_layer h).2
      exact (mem_compl.mp (eq ▸ hx : x ∈ (A ∪ B)ᶜ)) (mem_union_right _ hx)
    have nq : d.R (d.f (A ∪ B)ᶜ) ≠ A := fun e => different (e.symm.trans q)
    have h := d.decode_disjoint ra dj.symm (show d.R (d.f (B ∪ A)ᶜ) = B by
      rw [union_comm]; exact q)
    rw [union_comm B A] at h
    change (if decide (d.R (d.f (A ∪ B)ᶜ) = A) = true
      then d.decode (A ∪ B)ᶜ else (d.decode (A ∪ B)ᶜ).swap) = (A,B)
    have no : decide (d.R (d.f (A ∪ B)ᶜ) = A) ≠ true :=
      fun e => nq (of_decide_eq_true e)
    rw [if_neg no,h,Prod.swap_prod_mk]
  have up : D.card ≤ (L ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · exact fun z hz => mem_product.mpr ⟨(data z hz).1,mem_univ _⟩
    intro x hx y hy e
    exact (data x hx).2.symm.trans ((congrArg read e).trans (data y hy).2)
  unfold L at up
  rw [card_product,card_sdiff_of_subset (d.layer_subsets _),
    card_powersetCard,card_univ,card_univ,Fintype.card_fin,Fintype.card_bool] at up
  exact up

lemma pairs_six (d : Data 6 c) : (d.layer 2).card ≤ 8 := by
  have lower := disPairs_floor _ (d.layer_subsets 2)
  have upper := d.disPairs_upper (by decide)
  change (d.layer 2).card * 6 ≤ (disPairs (d.layer 2) (d.layer 2)).card +
    (15-(d.layer 2).card) * 6 at lower
  change (disPairs (d.layer 2) (d.layer 2)).card ≤ (15-(d.layer 2).card)*2 at upper
  omega

lemma pairs_seven (d : Data 7 c) : (d.layer 2).card ≤ 14 := by
  have lower := disPairs_floor _ (d.layer_subsets 2)
  have upper := d.disPairs_upper (by decide)
  change (d.layer 2).card * 10 ≤ (disPairs (d.layer 2) (d.layer 2)).card +
    (21-(d.layer 2).card) * 10 at lower
  change (disPairs (d.layer 2) (d.layer 2)).card ≤ (35-(d.layer 3).card)*2 at upper
  omega

lemma pairs_budget_seven (d : Data 7 c) :
    (d.layer 2).card + (∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card) ≤
      ((powersetCard 2 (univ : Finset (Fin 7))).filter fun A => 2 ≤ (d.R (d.f A)).card).card := by
  let P := d.layer 2
  let D := disPairs P (d.layer 3)
  let L := (powersetCard 2 (univ : Block 7)).filter fun A => 2 ≤ (d.R (d.f A)).card
  have incl : P ⊆ L := by
    intro A ha
    exact mem_filter.mpr ⟨d.layer_subsets 2 ha,by rw [(d.at_layer ha).2,(d.at_layer ha).1]⟩
  have facts (z) (hz : z ∈ D) : remSet z ∈ L \ P ∧ d.decode (remSet z) = z := by
    rcases z with ⟨A,T⟩
    obtain ⟨m,dj⟩ := mem_filter.mp hz
    obtain ⟨a,t⟩ := mem_product.mp m
    change A ∈ d.layer 2 at a
    change T ∈ d.layer 3 at t
    change Disjoint A T at dj
    obtain ⟨ca,ra⟩ := d.at_layer a
    obtain ⟨ct,rt⟩ := d.at_layer t
    have na := card_pos.mp (show 0 < A.card by omega)
    have nt := card_pos.mp (show 0 < T.card by omega)
    have cu : (A ∪ T).card = 5 := by rw [card_union_of_disjoint dj,ca,ct]
    have cc : (A ∪ T)ᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,cu]
    have col := (d.tri A T na nt dj (lt_univ (by omega))).resolve_left
      (d.distinct_colours a t dj)
    have q : d.R (d.f (A ∪ T)ᶜ) = A := by
      rcases col with e|e
      · rw [d.flip,e,ra]
      have small := d.least (A ∪ T)ᶜ (card_pos.mp (by omega)) (lt_univ (by omega))
      rw [d.flip,e,rt] at small
      omega
    refine ⟨mem_sdiff.mpr ⟨?_,?_⟩,d.decode_disjoint rt dj q⟩
    · change (A ∪ T)ᶜ ∈ L
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cc⟩,by rw [q,ca]⟩
    intro h
    obtain ⟨x,hx⟩ := na
    have eq : A = (A ∪ T)ᶜ := q.symm.trans (d.at_layer h).2
    have rest : x ∈ (A ∪ T)ᶜ := (congrArg (fun S : Block 7 => x ∈ S) eq).mp hx
    exact mem_compl.mp rest (mem_union_left _ hx)
  have sz : D.card ≤ (L \ P).card := by
    apply card_le_card_of_injOn remSet
    · exact fun z hz => (facts z hz).1
    intro x hx y hy e
    exact (facts x hx).2.symm.trans ((congrArg d.decode e).trans (facts y hy).2)
  change P.card + _ ≤ L.card
  rw [← disPairs_card]
  exact (Nat.add_le_add_left sz P.card).trans_eq
    ((Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card incl))

-- All singleton-triple pairs give collisions. The separator has size two
-- if the singleton lies in the triple, and size r-4 otherwise.
def sep (z : Block r × Block r) :=
  if z.1 ⊆ z.2 then z.2 \ z.1 else (z.1 ∪ z.2)ᶜ

def sepRead (d : Data r c) (C : Block r) : Block r × Block r :=
  if (d.R (d.f C)).card = 1 then d.decode C else (d.decode C).swap

lemma sep_data (d : Data r c) (hr : 6 ≤ r) (hu : r ≤ 7) (z : Block r × Block r)
    (hz : z ∈ d.layer 1 ×ˢ d.layer 3) :
    (((sep z).card = 2 ∧ (d.R (d.f (sep z))).card = 1) ∨
     ((sep z).card = 3 ∧ sep z ∉ d.layer 3)) ∧ d.sepRead (sep z) = z := by
  rcases z with ⟨A,T⟩
  obtain ⟨a,t⟩ := mem_product.mp hz
  change A ∈ d.layer 1 at a
  change T ∈ d.layer 3 at t
  obtain ⟨ca,ra⟩ := d.at_layer a
  obtain ⟨ct,rt⟩ := d.at_layer t
  have na := card_pos.mp (show 0 < A.card by omega)
  have nt := card_pos.mp (show 0 < T.card by omega)
  have diff : d.f T ≠ d.f A := by
    intro e
    have eq := rt.symm.trans ((congrArg d.R e).trans ra)
    rw [eq] at ct
    omega
  by_cases sub : A ⊆ T
  · have cs : (T \ A).card = 2 := by rw [card_sdiff_of_subset sub,ct,ca]
    have ns := card_pos.mp (show 0 < (T \ A).card by omega)
    have eq := union_sdiff_of_subset sub
    have h := d.tri A (T \ A) na ns disjoint_sdiff_self_right
      (by rw [eq]; exact lt_univ (by omega))
    rw [eq] at h
    have same : d.f (T \ A) = d.f A := by
      rcases h with e|e|e
      · exact e.symm
      · exact (diff e).elim
      have le := d.least _ ns (lt_univ (by omega))
      rw [← e,rt] at le
      omega
    simp only [sep,if_pos sub]
    refine ⟨Or.inl ⟨cs,by rw [same,ra,ca]⟩,?_⟩
    have first : (d.R (d.f (T \ A))).card = 1 := by rw [same,ra,ca]
    rw [sepRead,if_pos first,decode,same,ra,eq,rt]
  have dj : Disjoint A T := by
    obtain ⟨x,hx⟩ := card_eq_one.mp ca
    rw [hx] at sub ⊢
    simpa using sub
  have cu : (A ∪ T).card = 4 := by rw [card_union_of_disjoint dj,ca,ct]
  have cc : (A ∪ T)ᶜ.card = r-4 := by rw [card_compl,Fintype.card_fin,cu]
  have col := (d.tri A T na nt dj (lt_univ (by omega))).resolve_left diff.symm
  simp only [sep,if_neg sub]
  rcases col with e|e
  · have q : d.R (d.f (A ∪ T)ᶜ) = A := by rw [d.flip,e,ra]
    have first : (d.R (d.f (A ∪ T)ᶜ)).card = 1 := by rw [q,ca]
    refine ⟨?_,by rw [sepRead,if_pos first]; exact d.decode_disjoint rt dj q⟩
    by_cases h : (A ∪ T)ᶜ.card = 2
    · exact Or.inl ⟨h,first⟩
    refine Or.inr ⟨by omega,?_⟩
    intro h'
    rw [(d.at_layer h').2,(d.at_layer h').1] at first
    omega
  have q : d.R (d.f (A ∪ T)ᶜ) = T := by rw [d.flip,e,rt]
  have small := d.least (A ∪ T)ᶜ (card_pos.mp (by omega)) (lt_univ (by omega))
  rw [q] at small
  refine ⟨Or.inr ⟨by omega,?_⟩,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := nt
    have eq := q.symm.trans (d.at_layer h).2
    exact (mem_compl.mp (eq ▸ hx : x ∈ (A ∪ T)ᶜ)) (mem_union_right _ hx)
  have h := d.decode_disjoint ra dj.symm (show d.R (d.f (T ∪ A)ᶜ) = T by
    rw [union_comm]; exact q)
  rw [union_comm T A] at h
  have second : (d.R (d.f (A ∪ T)ᶜ)).card ≠ 1 := by rw [q,ct]; decide
  rw [sepRead,if_neg second,h,Prod.swap_prod_mk]

lemma sep_count (d : Data r c) (hr : 6 ≤ r) (hu : r ≤ 7) (L : Finset (Block r))
    (hL : ∀ C : Block r,
      ((C.card = 2 ∧ (d.R (d.f C)).card = 1) ∨ (C.card = 3 ∧ C ∉ d.layer 3)) →
        (C.card = 2 ∨ C.card = r-4) → C ∈ L) :
    (d.layer 1).card * (d.layer 3).card ≤ L.card := by
  rw [← card_product]
  apply card_le_card_of_injOn sep
  · intro z hz
    refine hL _ (d.sep_data hr hu z hz).1 ?_
    obtain ⟨a,b⟩ := mem_product.mp hz
    have ca := (d.at_layer a).1
    have cb := (d.at_layer b).1
    unfold sep
    split
    next sub => exact Or.inl (by rw [card_sdiff_of_subset sub,ca,cb])
    next sub =>
      have dj : Disjoint z.1 z.2 := by
        obtain ⟨x,hx⟩ := card_eq_one.mp ca
        rw [hx] at sub ⊢
        simpa using sub
      exact Or.inr (by rw [card_compl,Fintype.card_fin,card_union_of_disjoint dj,ca,cb])
  intro x hx y hy e
  exact (d.sep_data hr hu x hx).2.symm.trans
    ((congrArg d.sepRead e).trans (d.sep_data hr hu y hy).2)

lemma triple_budget_six (d : Data 6 c) :
    (d.layer 2).card + (d.layer 1).card * (d.layer 3).card ≤ 15 := by
  let E := powersetCard 2 (univ : Block 6)
  have h := d.sep_count (by decide) (by decide) (E \ d.layer 2) (by
    intro C hc h
    have cs : C.card = 2 := h.elim id id
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cs⟩,?_⟩
    intro he
    have a := (d.at_layer he).2
    rcases hc with hc|hc
    · rw [a,cs] at hc
      omega
    omega)
  have e : (E \ d.layer 2).card + (d.layer 2).card = E.card :=
    card_sdiff_add_card_eq_card (d.layer_subsets 2)
  unfold E at e h
  rw [card_powersetCard,card_univ,Fintype.card_fin,show Nat.choose 6 2 = 15 by decide] at e
  omega

lemma triple_budget_seven (d : Data 7 c) :
    (d.layer 2).card + (∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card) +
      (d.layer 1).card * (d.layer 3).card + (d.layer 3).card ≤ 56 := by
  let E := powersetCard 2 (univ : Block 7)
  let L := E.filter fun A => 2 ≤ (d.R (d.f A)).card
  let G := powersetCard 3 (univ : Block 7)
  have h := d.sep_count (by decide) (by decide) ((E \ L) ∪ (G \ d.layer 3)) (by
    intro C hc _
    rcases hc with ⟨cs,ca⟩|⟨cs,ca⟩
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cs⟩,?_⟩)
      intro hm
      have ge : 2 ≤ (d.R (d.f C)).card := (mem_filter.mp hm).2
      omega
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cs⟩,ca⟩))
  have low := h.trans (card_union_le _ _)
  have eq : (E \ L).card + L.card = 21 := by
    rw [card_sdiff_add_card_eq_card (show L ⊆ E from filter_subset _ _)]
    unfold E
    rw [card_powersetCard,card_univ,Fintype.card_fin] <;> decide
  have eq' : (G \ d.layer 3).card + (d.layer 3).card = 35 := by
    rw [card_sdiff_add_card_eq_card (show d.layer 3 ⊆ G from d.layer_subsets 3)]
    unfold G
    rw [card_powersetCard,card_univ,Fintype.card_fin] <;> decide
  have upper : (d.layer 2).card +
      (∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card) ≤ L.card :=
    d.pairs_budget_seven
  omega

end ARSmall.Data

namespace ARSmall.Var
open Finset

abbrev Patch (r : ℕ) := Finset (Fin r)
abbrev Fam (r : ℕ) := Finset (Patch r)
def allsets (r j : ℕ) : Fam r := powersetCard j univ

variable {r : ℕ}

def inc (T A : Patch r) : ℤ := if A ⊆ T then 1 else 0

lemma total_inc (T U : Patch r) :
    ∑ A ∈ powersetCard 2 U, inc T A = ((T ∩ U).card.choose 2 : ℤ) := by
  have eq : (powersetCard 2 U).filter (fun A => A ⊆ T) = powersetCard 2 (T ∩ U) := by
    ext A
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  unfold inc
  rw [sum_boole,eq,card_powersetCard]

lemma product_inc (T U : Patch r) :
    ∑ A ∈ allsets r 2, inc T A * inc U A = ((T ∩ U).card.choose 2 : ℤ) := by
  have h (A : Patch r) : inc T A * inc U A = inc (T ∩ U) A := by
    by_cases t : A ⊆ T <;> by_cases u : A ⊆ U <;> simp [inc,subset_inter_iff,t,u]
  simp_rw [h]
  unfold allsets
  rw [total_inc,inter_univ]

lemma complement_sizes {T U : Patch r} (t : T.card = 3) (u : U.card = 3) :
    (T ∩ Uᶜ).card = 3-(T ∩ U).card ∧
    (Tᶜ ∩ U).card = 3-(T ∩ U).card ∧
    (Tᶜ ∩ Uᶜ).card = r+(T ∩ U).card-6 := by
  have h := card_sdiff_add_card_inter T U
  have l := card_sdiff_add_card_inter U T
  rw [sdiff_eq_inter_compl] at h
  rw [sdiff_eq_inter_compl,inter_comm U T,inter_comm U Tᶜ] at l
  have ct := card_union_add_card_inter T U
  rw [← Finset.compl_union,card_compl,Fintype.card_fin]
  omega

lemma meet_size {T U : Patch r} (t : T.card = 3) (u : U.card = 3) :
    (T ∩ U).card ≤ 3 ∧ ((T ∩ U).card = 3 ↔ T = U) := by
  have l := card_le_card (show T ∩ U ⊆ T from inter_subset_left)
  refine ⟨by omega,?_,?_⟩
  · intro h
    have a := eq_of_subset_of_card_le (show T ∩ U ⊆ T from inter_subset_left) (by omega)
    have b := eq_of_subset_of_card_le (show T ∩ U ⊆ U from inter_subset_right) (by omega)
    exact a.symm.trans b
  rintro rfl
  rw [inter_self,t]

/-- Third-order alternating contrast of two triples on seven points. -/
def w (j : ℕ) : ℤ := if j = 3 then 24 else if j = 1 then 4 else -6
def v (T U : Patch 7) := w (T ∩ U).card
def g (T A : Patch 7) := 3 - 15 * inc T A - 5 * inc Tᶜ A

lemma expand_v {T U : Patch 7} (t : T.card = 3) (u : U.card = 3) :
    v T U = (if T = U then 60 else 0) + ∑ A ∈ powersetCard 2 U, g T A := by
  have b := (complement_sizes t u).2.1
  obtain ⟨le,e⟩ := meet_size t u
  unfold g v
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,u,
      ← mul_sum,← mul_sum,total_inc,total_inc,b]
  simp only [← e]
  generalize (T ∩ U).card = j at le ⊢
  interval_cases j <;> decide

/-- Each pair occurs in five triples, and the contrast sums to zero over those five. -/
lemma zero_pair {T A : Patch 7} (t : T.card = 3) (a : A.card = 2) :
    ∑ Y ∈ allsets 7 3, (if A ⊆ Y then v T Y else 0) = 0 := by
  let L := (allsets 7 3).filter (A ⊆ ·)
  have bij : (∑ x ∈ Aᶜ, v T (insert x A)) = ∑ Y ∈ L, v T Y := by
    refine sum_bij (fun x _ => insert x A) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem (mem_compl.mp hx),a]⟩,subset_insert _ _⟩
    · intro x hx y hy eq
      have m : x ∈ insert y A := eq ▸ mem_insert_self x A
      exact (mem_insert.mp m).resolve_right (mem_compl.mp hx)
    · intro Y hy
      obtain ⟨hy,sub⟩ := mem_filter.mp hy
      have c := (mem_powersetCard.mp hy).2
      have e : (Y \ A).card = 1 := by rw [card_sdiff_of_subset sub,c,a]
      obtain ⟨x,hx⟩ := card_eq_one.mp e
      have m := mem_sdiff.mp (show x ∈ Y \ A by rw [hx] <;> simp)
      refine ⟨x,mem_compl.mpr m.2,?_⟩
      rw [← singleton_union,← hx,sdiff_union_of_subset sub]
  have step (x : Fin 7) (hx : x ∈ Aᶜ) :
      v T (insert x A) = w (T ∩ A).card +
        (if x ∈ T then w ((T ∩ A).card+1) - w (T ∩ A).card else 0) := by
    unfold v
    by_cases xt : x ∈ T
    · have e : T ∩ insert x A = insert x (T ∩ A) := by
        ext i; simp only [mem_inter,mem_insert]; grind
      rw [e,card_insert_of_notMem (fun h => mem_compl.mp hx (mem_inter.mp h).2),if_pos xt]
      ring
    have e : T ∩ insert x A = T ∩ A := by
      ext i; simp only [mem_inter,mem_insert]; grind
    rw [e,if_neg xt,add_zero]
  have f : Aᶜ.filter (fun x => x ∈ T) = T \ A := by ext; simp [and_comm]
  have s := card_sdiff_add_card_inter T A
  have b := card_le_card (show T ∩ A ⊆ A from inter_subset_right)
  have y : (T \ A).card = 3 - (T ∩ A).card := by omega
  rw [← sum_filter]
  change ∑ Y ∈ L, v T Y = 0
  rw [← bij,sum_congr rfl step,sum_add_distrib,sum_const,nsmul_eq_mul,card_compl,
    Fintype.card_fin,a,← sum_filter,sum_const,nsmul_eq_mul,f,y]
  rw [a] at b
  generalize (T ∩ A).card = j at b ⊢
  interval_cases j <;> decide

lemma gram {T U : Patch 7} (t : T.card = 3) (u : U.card = 3) :
    ∑ Y ∈ allsets 7 3, v T Y * v U Y = 60 * v T U := by
  have swap (Y : Patch 7) :
      (∑ A ∈ powersetCard 2 Y, g U A) =
        ∑ A ∈ allsets 7 2, if A ⊆ Y then g U A else 0 := by
    rw [← sum_filter]
    have eq : (allsets 7 2).filter (· ⊆ Y) = powersetCard 2 Y := by
      ext A; simp [allsets,and_comm]
    rw [eq]
  have e (Y) (hy : Y ∈ allsets 7 3) :
      v T Y * v U Y = (if U = Y then 60 * v T Y else 0) +
        ∑ A ∈ allsets 7 2, (if A ⊆ Y then v T Y else 0) * g U A := by
    rw [expand_v u (mem_powersetCard.mp hy).2,swap,mul_add,mul_sum]
    congr 1
    · split <;> ring
    exact sum_congr rfl (fun A _ => by split <;> ring)
  have z (A) (ha : A ∈ allsets 7 2) :
      ∑ Y ∈ allsets 7 3, (if A ⊆ Y then v T Y else 0) * g U A = 0 := by
    rw [← sum_mul,zero_pair t (mem_powersetCard.mp ha).2,zero_mul]
  have um : U ∈ allsets 7 3 := mem_powersetCard.mpr ⟨subset_univ _,u⟩
  rw [sum_congr rfl e,sum_add_distrib,sum_comm,sum_eq_zero z,add_zero,
    sum_eq_single_of_mem U um]
  · rw [if_pos rfl]
  exact fun Y _ h => if_neg (Ne.symm h)

lemma square_identity {α β : Type} (X : Finset α) (Y : Finset β) (f : α → β → ℤ) :
    (∑ y ∈ Y, (∑ x ∈ X, f x y)^2) = ∑ x ∈ X, ∑ z ∈ X, ∑ y ∈ Y, f x y * f z y := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma positive (H : Fam 7) (hs : ∀ T ∈ H, T.card = 3) :
    0 ≤ ∑ T ∈ H, ∑ U ∈ H, v T U := by
  have h : 0 ≤ ∑ Y ∈ allsets 7 3, (∑ T ∈ H, v T Y)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [square_identity] at h
  have e : (∑ T ∈ H, ∑ U ∈ H, ∑ Y ∈ allsets 7 3, v T Y * v U Y) =
      60 * ∑ T ∈ H, ∑ U ∈ H, v T U := by
    simp_rw [mul_sum]
    exact sum_congr rfl (fun T t => sum_congr rfl (fun U u => gram (hs T t) (hs U u)))
  rw [e] at h
  omega

def score (a b : ℤ) (T A : Patch r) := a * inc T A + b * inc Tᶜ A

lemma score_sum {T : Patch r} (t : T.card = 3) (a b : ℤ) :
    ∑ A ∈ allsets r 2, score a b T A =
      a * (Nat.choose 3 2 : ℤ) + b * ((r-3).choose 2 : ℤ) := by
  unfold score allsets
  rw [sum_add_distrib,← mul_sum,← mul_sum,total_inc,total_inc,inter_univ,inter_univ,
    card_compl,Fintype.card_fin,t]

lemma score_dot {T U : Patch r} (t : T.card = 3) (u : U.card = 3) (a b : ℤ) :
    ∑ A ∈ allsets r 2, score a b T A * score a b U A =
      a*a*((T ∩ U).card.choose 2 : ℤ) +
      (a*b+b*a)*((3-(T ∩ U).card).choose 2 : ℤ) +
      b*b*((r+(T ∩ U).card-6).choose 2 : ℤ) := by
  have h (A : Patch r) : score a b T A * score a b U A =
      a*a*(inc T A * inc U A) + a*b*(inc T A * inc Uᶜ A) +
      b*a*(inc Tᶜ A * inc U A) + b*b*(inc Tᶜ A * inc Uᶜ A) := by unfold score; ring
  obtain ⟨l,m,n⟩ := complement_sizes t u
  simp_rw [h,sum_add_distrib,← mul_sum,product_inc,l,m,n]
  ring

/-- For distinct triples the two possible nonzero intersection sizes
give the same entry after adding the contrast. -/
lemma dot_seven {T U : Patch 7} (t : T.card = 3) (u : U.card = 3)
    (i : ¬Disjoint T U) :
    2 * (∑ A ∈ allsets 7 2, score 3 2 T A * score 3 2 U A) + v T U =
      36 + (if T = U then 90 else 0) ∧
    10 * (∑ A ∈ allsets 7 2, inc T A * inc U A) + v T U =
      4 + (if T = U then 50 else 0) := by
  have lo : 0 < (T ∩ U).card := card_pos.mpr (by
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp i
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
  obtain ⟨le,e⟩ := meet_size t u
  unfold v
  rw [score_dot t u,product_inc]
  simp only [← e]
  generalize (T ∩ U).card = j at le lo ⊢
  interval_cases j <;> decide

lemma dot_six {T U : Patch 6} (t : T.card = 3) (u : U.card = 3)
    (i : ¬Disjoint T U) :
    (∑ A ∈ allsets 6 2, score 1 1 T A * score 1 1 U A) =
      2 + (if T = U then 4 else 0) := by
  have lo : 0 < (T ∩ U).card := card_pos.mpr (by
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp i
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
  obtain ⟨le,e⟩ := meet_size t u
  rw [score_dot t u]
  simp only [← e]
  generalize (T ∩ U).card = j at le lo ⊢
  interval_cases j <;> decide

lemma aggregate {α β : Type} [DecidableEq α] (X : Finset α) (Y : Finset β)
    (a b l : ℤ) (f : α → β → ℤ) (V : α → α → ℤ)
    (dot : ∀ x ∈ X, ∀ z ∈ X, l * (∑ y ∈ Y, f x y * f z y) + V x z =
      a + if x = z then b else 0) (pv : 0 ≤ ∑ x ∈ X, ∑ z ∈ X, V x z) :
    l * (∑ y ∈ Y, (∑ x ∈ X, f x y)^2) ≤ X.card * (a*X.card + b) := by
  have h : (∑ x ∈ X, ∑ z ∈ X, (l * (∑ y ∈ Y, f x y * f z y) + V x z)) =
      X.card * (a*X.card + b) := by
    have inner (x) (hx : x ∈ X) :
        (∑ z ∈ X, (l * (∑ y ∈ Y, f x y * f z y) + V x z)) = a*X.card + b := by
      rw [sum_congr rfl (dot x hx),sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ a]
      have eq : (∑ z ∈ X, if x = z then b else 0) = b := by
        rw [sum_eq_single_of_mem x hx]
        · exact if_pos rfl
        exact fun z _ e => if_neg e.symm
      rw [eq]
    rw [sum_congr rfl inner,sum_const,nsmul_eq_mul]
  simp_rw [sum_add_distrib,← mul_sum] at h
  rw [square_identity]
  exact (le_add_of_nonneg_right pv).trans_eq h

lemma support_bound {α : Type} [DecidableEq α] {P L : Finset α} (sub : P ⊆ L)
    (X : α → ℤ) (zero : ∀ A ∈ P, X A = 0) :
    (∑ A ∈ L, X A)^2 ≤ ((L.card : ℤ) - P.card) * ∑ A ∈ L, (X A)^2 := by
  have e : (∑ A ∈ L \ P, X A) = ∑ A ∈ L, X A := by
    have h := sum_sdiff sub (f := X)
    rw [sum_eq_zero zero,add_zero] at h
    exact h
  have f : (∑ A ∈ L \ P, (X A)^2) = ∑ A ∈ L, (X A)^2 := by
    have h := sum_sdiff sub (f := fun A => (X A)^2)
    rw [sum_eq_zero (show ∀ A ∈ P, (X A)^2 = 0 from fun A a => by rw [zero A a] <;> norm_num),
      add_zero] at h
    exact h
  have h := sq_sum_le_card_mul_sum_sq (s := L \ P) (f := X)
  rw [e,f,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at h
  exact h

lemma centered_bound {α : Type} [DecidableEq α] {P L : Finset α} (sub : P ⊆ L)
    (X : α → ℤ) (zero : ∑ A ∈ L, X A = 0) :
    (L.card : ℤ) * (∑ A ∈ P, X A)^2 ≤
      (P.card : ℤ) * ((L.card : ℤ) - P.card) * ∑ A ∈ L, (X A)^2 := by
  have e : (∑ A ∈ L \ P, X A) = -(∑ A ∈ P, X A) :=
    eq_neg_of_add_eq_zero_left ((sum_sdiff sub).trans zero)
  have a := sq_sum_le_card_mul_sum_sq (s := L \ P) (f := X)
  have b := sq_sum_le_card_mul_sum_sq (s := P) (f := X)
  rw [e,neg_sq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at a
  have p : 0 ≤ (L.card : ℤ) - P.card := by exact sub_nonneg.mpr (by exact_mod_cast card_le_card sub)
  have m := mul_le_mul_of_nonneg_left a (show 0 ≤ (P.card : ℤ) by positivity)
  have n := mul_le_mul_of_nonneg_left b p
  rw [← sum_sdiff sub (f := fun A => (X A)^2)]
  linarith only [m,n]

lemma center_sum {α : Type} (L : Finset α) (X : α → ℤ) (q : ℤ)
    (sum : ∑ A ∈ L, X A = L.card*q) :
    (∑ A ∈ L, (X A - q)) = 0 ∧
    (∑ A ∈ L, (X A - q)^2) = (∑ A ∈ L, (X A)^2) - L.card*q^2 := by
  constructor
  · rw [sum_sub_distrib,sum,sum_const,nsmul_eq_mul,sub_self]
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum,
    sum_const,nsmul_eq_mul]
  ring

lemma triple_total (H : Fam r) (hs : ∀ T ∈ H, T.card = 3) (a b : ℤ) :
    (∑ A ∈ allsets r 2, ∑ T ∈ H, score a b T A) =
      H.card * (a * (Nat.choose 3 2 : ℤ) + b * ((r-3).choose 2 : ℤ)) := by
  rw [sum_comm,sum_congr rfl (fun T h => score_sum (hs T h) a b),sum_const,nsmul_eq_mul]

lemma all_size (r : ℕ) : (allsets r 2).card = r.choose 2 := by simp [allsets]

/-- Each triple marks six pairs. Any two distinct intersecting triples
mark exactly two common pairs. -/
lemma six {H P : Fam 6} (sub : P ⊆ allsets 6 2) (hs : ∀ T ∈ H, T.card = 3)
    (meet : (H : Set (Patch 6)).Intersecting)
    (zero : ∀ A ∈ P, ∀ T ∈ H, ¬ A ⊆ T ∧ ¬ A ⊆ Tᶜ) :
    (H.card+2)*P.card + 3*H.card ≤ 30 := by
  let X (A) := ∑ T ∈ H, score 1 1 T A
  have z (A) (h : A ∈ P) : X A = 0 := by
    apply sum_eq_zero
    intro T ht
    obtain ⟨l,n⟩ := zero A h T ht
    simp [score,inc,l,n]
  have b := support_bound sub X z
  have sum : (∑ A ∈ allsets 6 2, X A) = H.card*(6:ℤ) := by
    exact (triple_total H hs 1 1).trans (by norm_num [Nat.choose])
  have bd : (∑ A ∈ allsets 6 2, (X A)^2) ≤ (H.card : ℤ) * (2*H.card+4) := by
    have j := aggregate H (allsets 6 2) 2 4 1 (score 1 1) (fun _ _ => 0)
      (by
        intro T t U u
        rw [one_mul,add_zero]
        exact dot_six (hs T t) (hs U u) (meet t u)) (by simp)
    rw [one_mul] at j
    exact j
  have p := card_le_card sub
  rw [all_size,show (6:ℕ).choose 2 = 15 by decide] at p
  rw [sum,all_size,show (6:ℕ).choose 2 = 15 by decide] at b
  rcases Nat.eq_zero_or_pos H.card with e|e
  · rw [e]; omega
  have pos : (0:ℤ) < H.card := by exact_mod_cast e
  have h := b.trans (mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr (by exact_mod_cast p)))
  have a : ((H.card:ℤ)+2)*P.card + 3*H.card ≤ 30 := by
    apply le_of_mul_le_mul_left _ pos
    push_cast at h
    linarith only [h]
  exact_mod_cast a

lemma seven_shadow {H Z : Fam 7} (sub : Z ⊆ allsets 7 2) (hs : ∀ T ∈ H, T.card = 3)
    (meet : (H : Set (Patch 7)).Intersecting) (zero : ∀ A ∈ Z, ∀ T ∈ H, ¬ A ⊆ T) :
    45 * H.card + Z.card * (25+2*H.card) ≤ 21 * (25+2*H.card) := by
  let X (A) := ∑ T ∈ H, inc T A
  have z (A) (h : A ∈ Z) : X A = 0 :=
    sum_eq_zero (fun T ht => if_neg (zero A h T ht))
  have b := support_bound sub X z
  have sum : (∑ A ∈ allsets 7 2, X A) = H.card*(3:ℤ) := by
    have t (T) (h : T ∈ H) : (∑ A ∈ allsets 7 2, inc T A) = 3 := by
      unfold allsets
      rw [total_inc,inter_univ,hs T h] <;> decide
    unfold X
    rw [sum_comm,sum_congr rfl t,sum_const,nsmul_eq_mul]
  have bd : 10*(∑ A ∈ allsets 7 2, (X A)^2) ≤ (H.card : ℤ) * (4*H.card+50) :=
    aggregate H (allsets 7 2) 4 50 10 inc v
      (fun T t U u => (dot_seven (hs T t) (hs U u) (meet t u)).2) (positive H hs)
  have p := card_le_card sub
  rw [all_size,show (7:ℕ).choose 2 = 21 by decide] at p
  rw [sum,all_size,show (7:ℕ).choose 2 = 21 by decide] at b
  rcases Nat.eq_zero_or_pos H.card with e|e
  · rw [e]; omega
  have pos : (0:ℤ) < H.card := by exact_mod_cast e
  have h := mul_le_mul_of_nonneg_left bd
    (show 0 ≤ (21:ℤ) - Z.card by exact sub_nonneg.mpr (by exact_mod_cast p))
  have a : 45*(H.card:ℤ) + Z.card*(25+2*(H.card:ℤ)) ≤ 21 * (25+2*(H.card:ℤ)) := by
    apply le_of_mul_le_mul_left _ pos
    push_cast at b
    linarith only [b,h]
  exact_mod_cast a

def residuals (H P : Fam 7) := ∑ A ∈ P, (H.filter fun T => Disjoint A T).card

/-- On each representative pair the score counts twice the disjoint triples.
At q = 15 every score would have to equal 15, which excludes such a pair. -/
lemma seven_centered {H P : Fam 7} (sub : P ⊆ allsets 7 2)
    (hs : ∀ T ∈ H, T.card = 3) (meet : (H : Set (Patch 7)).Intersecting)
    (zero : ∀ A ∈ P, ∀ T ∈ H, ¬ A ⊆ T) :
    7 * (H.card*P.card - 2*residuals H P)^2 ≤
      H.card * (15-H.card) * P.card * (21-P.card) ∧
    (H.card = 15 → P.card = 0) := by
  let X (A) := ∑ T ∈ H, score 3 2 T A
  let q : ℤ := H.card
  let p : ℤ := P.card
  let u : ℤ := residuals H P
  let L := allsets 7 2
  have l : L.card = 21 := (all_size 7).trans (by decide)
  have sum : (∑ A ∈ L, X A) = L.card*q := by
    rw [l]
    exact (triple_total H hs 3 2).trans (by unfold q; norm_num [Nat.choose] <;> ring)
  have z (A) (h : A ∈ P) :
      X A = 2 * ((H.filter fun T => Disjoint A T).card : ℤ) := by
    have e (T) (ht : T ∈ H) :
        score 3 2 T A = 2 * (if Disjoint A T then (1:ℤ) else 0) := by
      simp [score,inc,zero A h T ht,subset_compl_iff_disjoint_right]
    unfold X
    rw [sum_congr rfl e,← mul_sum,sum_boole]
  have b : 2*(∑ A ∈ L, (X A)^2) ≤ q * (36*q+90) :=
    aggregate H L 36 90 2 (score 3 2) v
      (fun T t U u => (dot_seven (hs T t) (hs U u) (meet t u)).1) (positive H hs)
  obtain ⟨m,n⟩ := center_sum L X q sum
  have var : (∑ A ∈ L, (X A - q)^2) ≤ 3*q*(15-q) := by
    rw [n,l]
    push_cast
    linarith only [b]
  have pp : 0 ≤ p := by unfold p; positivity
  have lim : P.card ≤ 21 := (card_le_card sub).trans l.le
  have pl : 0 ≤ 21 - p := sub_nonneg.mpr (by unfold p; exact_mod_cast lim)
  constructor
  · have cs := centered_bound sub (fun A => X A - q) m
    have sumP : (∑ A ∈ P, (X A - q)) = 2*u-p*q := by
      rw [sum_sub_distrib,sum_congr rfl z,← mul_sum,sum_const,nsmul_eq_mul]
      unfold u p residuals
      rw [Nat.cast_sum]
    rw [sumP,l] at cs
    push_cast at cs
    have h := cs.trans (mul_le_mul_of_nonneg_left var (mul_nonneg pp pl))
    have e : 7 * (q*p - 2*u)^2 ≤ q * (15-q) * p * (21-p) := by linarith only [h]
    by_cases big : 2 * residuals H P ≤ H.card * P.card
    · have hq : H.card ≤ 15 := erdos_ko_rado meet
        (show (H : Set (Patch 7)).Sized 3 from fun T h => hs T h) (by decide)
      zify [big,hq,lim]
      exact e
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge big),zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact Nat.zero_le _
  intro he
  have qe : q = 15 := by unfold q; rw [he] <;> decide
  by_contra h
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have hA := single_le_sum (f := fun B => (X B - q)^2)
    (fun B _ => sq_nonneg _) (sub ha)
  have a : (X A - q)^2 ≤ 3*q*(15-q) := hA.trans var
  have e : X A - q = 0 := by
    rw [qe] at a ⊢
    nlinarith only [a]
  rw [z A ha,qe] at e
  omega

end ARSmall.Var

namespace ARSmall.Data
open Finset ARSmall.Var
variable {r c : ℕ}

lemma member_layer (d : Data r c) (t : ℕ) : d.layer t ⊆ allsets r t := by
  intro A ha
  exact mem_powersetCard.mpr ⟨subset_univ _,(d.at_layer ha).1⟩

lemma no_inside (d : Data r c) {A T : Patch r} (a : A.card = 2)
    (ra : 2 ≤ (d.R (d.f A)).card) (t : T.card = 3)
    (rt : (d.R (d.f T)).card = 3) : ¬ A ⊆ T := by
  intro h
  have hr := d.hr
  have y : (T \ A).card = 1 := by rw [card_sdiff_of_subset h,t,a]
  have yn := card_pos.mp (show 0 < (T \ A).card by omega)
  have l := d.least _ yn (lt_univ (by omega))
  have b := d.least A (card_pos.mp (by omega)) (lt_univ (by omega))
  have m := d.tri A (T \ A) (card_pos.mp (by omega)) yn disjoint_sdiff_self_right
    (by rw [union_sdiff_of_subset h]; exact lt_univ (by omega))
  rw [union_sdiff_of_subset h] at m
  rcases m with e|e|e
  · rw [e] at ra; omega
  · rw [e] at rt; omega
  rw [e] at rt; omega

lemma variance_six (d : Data 6 c) :
    ((d.layer 3).card + 2)*(d.layer 2).card + 3*(d.layer 3).card ≤ 30 := by
  apply Var.six (d.member_layer 2) (fun T h => (d.at_layer h).1)
    (d.inter 3 (by decide) (by decide) (by decide))
  intro A ha T ht
  obtain ⟨a,ea⟩ := d.at_layer ha
  obtain ⟨t,et⟩ := d.at_layer ht
  have ra : 2 ≤ (d.R (d.f A)).card := by rw [ea,a]
  exact ⟨d.no_inside a ra t (by rw [et,t]),d.no_inside a ra
    (by rw [card_compl,Fintype.card_fin,t]) (by rw [d.flip,et,t])⟩

lemma variance_seven (d : Data 7 c)
    (budget : (d.layer 2).card +
      (∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card) ≤
      ((powersetCard 2 (univ : Finset (Fin 7))).filter fun A =>
        2 ≤ (d.R (d.f A)).card).card) :
    let p := (d.layer 2).card
    let q := (d.layer 3).card
    let u := ∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card
    45*q+(p+u)*(25+2*q) ≤ 21*(25+2*q) ∧
    7*(q*p-2*u)^2 ≤ q*(15-q)*p*(21-p) ∧ (q=15 → p=0) := by
  let Z := (allsets 7 2).filter fun A => 2 ≤ (d.R (d.f A)).card
  have hs (T) (h : T ∈ d.layer 3) := (d.at_layer h).1
  have meet := d.inter 3 (by decide) (by decide) (by decide)
  have zero (A) (ha : A ∈ Z) (T) (ht : T ∈ d.layer 3) : ¬ A ⊆ T := by
    obtain ⟨a,r⟩ := mem_filter.mp ha
    obtain ⟨t,et⟩ := d.at_layer ht
    exact d.no_inside (mem_powersetCard.mp a).2 r t (by rw [et,t])
  have sub : Z ⊆ allsets 7 2 := filter_subset _ _
  have b := seven_shadow sub hs meet zero
  refine ⟨?_,seven_centered (d.member_layer 2) hs meet ?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ budget) _) b
  intro A ha
  have z : A ∈ Z := mem_filter.mpr ⟨d.member_layer 2 ha,by
    rw [(d.at_layer ha).2,(d.at_layer ha).1]⟩
  exact zero A z

end ARSmall.Data

namespace ARSmall
open Finset

/-- Both the collision count and the shadow bound limit the number of
disjoint representative pair-triple choices. The variance test is weakest
at the largest permitted number, using truncated subtraction. -/
def allowance (s p q : ℕ) : ℕ :=
  min (56-q-s*q-p) ((21*(25+2*q)-45*q)/(25+2*q)-p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma six_table : ∀ i : Fin 7, ∀ j : Fin 9, ∀ k : Fin 11,
    let s := i.val
    let p := j.val
    let q := k.val
    12 ≤ s+p+q → p ≤ (7-s).choose 2 → p+s*q ≤ 15 →
    (q+2)*p + 3*q ≤ 30 → False := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma seven_table : ∀ i : Fin 8, ∀ j : Fin 15, ∀ k : Fin 16,
    let s := i.val
    let p := j.val
    let q := k.val
    18 ≤ s+p+q → 1 ≤ s → p ≤ (8-s).choose 2 → (q=15 → p=0) →
    p+s*q+q ≤ 56 → 45*q+p*(25+2*q) ≤ 21*(25+2*q) →
    7*(q*p-2*allowance s p q)^2 ≤ q*(15-q)*p*(21-p) → False := by
  decide +kernel

lemma combine_seven {s p q u : ℕ} (sl : 1 ≤ s) (su : s ≤ 7) (pu : p ≤ 14) (qu : q ≤ 15)
    (sp : p ≤ (8-s).choose 2) (sur : p+u+s*q+q ≤ 56)
    (shadow : 45*q+(p+u)*(25+2*q) ≤ 21*(25+2*q))
    (var : 7*(q*p-2*u)^2 ≤ q*(15-q)*p*(21-p)) (last : q=15 → p=0) :
    s+p+q ≤ 17 := by
  have div : p+u ≤ (21*(25+2*q)-45*q)/(25+2*q) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 25+2*q)).mpr (by omega)
  have cap : u ≤ allowance s p q := le_min (by omega) (by omega)
  have weaker : q*p-2*allowance s p q ≤ q*p-2*u := by omega
  by_contra! h
  have m := Nat.mul_le_mul_right (25+2*q) (show p ≤ p+u by omega)
  have cost : p+s*q+q ≤ 56 := by omega
  have shadow' : 45*q+p*(25+2*q) ≤ 21*(25+2*q) :=
    (Nat.add_le_add_left m _).trans shadow
  exact seven_table ⟨s,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ h sl sp last cost
    shadow' ((Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left weaker 2)).trans var)

namespace Data
variable {r c : ℕ}

lemma small_card (d : Data r c) (hr : r ≤ 7) :
    c ≤ (d.layer 1).card + (d.layer 2).card + (d.layer 3).card := by
  let M := d.layer 1 ∪ d.layer 2 ∪ d.layer 3
  have h : (univ : Finset (Fin c)) ⊆ M.image d.f := by
    intro i _
    obtain ⟨a,b,e⟩ := d.rank i
    have positive := card_pos.mpr a
    have t (j : ℕ) (hj : (d.R i).card = j) : d.R i ∈ d.layer j :=
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    refine mem_image.mpr ⟨d.R i,?_,e⟩
    rcases (show (d.R i).card = 1 ∨ (d.R i).card = 2 ∨ (d.R i).card = 3 by omega)
      with x|x|x
    · exact mem_union_left _ (mem_union_left _ (t 1 x))
    · exact mem_union_left _ (mem_union_right _ (t 2 x))
    exact mem_union_right _ (t 3 x)
  have bound := (card_le_card h).trans card_image_le
  rw [card_univ,Fintype.card_fin] at bound
  exact bound.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

lemma singles (d : Data r c) : 1 ≤ (d.layer 1).card ∧ (d.layer 1).card ≤ r := by
  have hr := d.hr
  let i := d.vertex ⟨0,by omega⟩
  have pos : 0 < (d.R i).card := card_pos.mpr (d.rank i).1
  have le : (d.R i).card ≤ 1 := d.one _
  have ne : (d.layer 1).Nonempty :=
    ⟨d.R i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩⟩
  refine ⟨card_pos.mpr ne,?_⟩
  simpa [Var.allsets] using card_le_card (d.member_layer 1)

lemma finish_six (d : Data 6 c)
    (sp : (d.layer 2).card ≤ (6+1-(d.layer 1).card).choose 2)
    (pu : (d.layer 2).card ≤ 8)
    (sur : (d.layer 2).card + (d.layer 1).card * (d.layer 3).card ≤ 15) : c ≤ 11 := by
  have qu : (d.layer 3).card ≤ 10 := erdos_ko_rado
    (d.inter 3 (by decide) (by decide) (by decide))
    (show (d.layer 3 : Set (Finset (Fin 6))).Sized 3 from fun T t => (d.at_layer t).1)
    (by decide)
  have su := d.singles.2
  have m := d.small_card (by decide)
  by_contra! h
  have h' : 12 ≤ (d.layer 1).card + (d.layer 2).card + (d.layer 3).card := by omega
  exact six_table ⟨(d.layer 1).card,by omega⟩ ⟨(d.layer 2).card,by omega⟩
    ⟨(d.layer 3).card,by omega⟩ h' sp sur d.variance_six

lemma finish_seven (d : Data 7 c)
    (sp : (d.layer 2).card ≤ (7+1-(d.layer 1).card).choose 2)
    (pu : (d.layer 2).card ≤ 14)
    (sur : (d.layer 2).card +
      (∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card) +
      (d.layer 1).card * (d.layer 3).card + (d.layer 3).card ≤ 56)
    (budget : (d.layer 2).card +
      (∑ A ∈ d.layer 2, ((d.layer 3).filter fun T => Disjoint A T).card) ≤
      ((powersetCard 2 (univ : Finset (Fin 7))).filter fun A =>
        2 ≤ (d.R (d.f A)).card).card) : c ≤ 17 := by
  have qu : (d.layer 3).card ≤ 15 := erdos_ko_rado
    (d.inter 3 (by decide) (by decide) (by decide))
    (show (d.layer 3 : Set (Finset (Fin 7))).Sized 3 from fun T t => (d.at_layer t).1)
    (by decide)
  obtain ⟨shadow,var,last⟩ := d.variance_seven budget
  exact (d.small_card (by decide)).trans
    (combine_seven d.singles.1 d.singles.2 pu qu sp sur shadow var last)

end Data
end ARSmall

theorem anti_ramsey_partition_sharp_six_seven (r : ℕ) (hr : r = 6 ∨ r = 7) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  rcases hr with rfl | rfl
  · have t := ARSmall.reduce (by decide : 5 ≤ 6) 11
      (fun d => d.finish_six d.pairs_singletons d.pairs_six d.triple_budget_six)
    change anti_ramsey_partition_number 6 ≤ 10 + rainbow_zero_sum_free_number 3
    have u := ARSmall.one_colour (by decide : 3 ≤ 3)
    omega
  have t := ARSmall.reduce (by decide : 5 ≤ 7) 17
    (fun d => d.finish_seven d.pairs_singletons d.pairs_seven d.triple_budget_seven
      d.pairs_budget_seven)
  change anti_ramsey_partition_number 7 ≤ 15 + rainbow_zero_sum_free_number 4
  have u := ARSmall.two_colours
  omega
