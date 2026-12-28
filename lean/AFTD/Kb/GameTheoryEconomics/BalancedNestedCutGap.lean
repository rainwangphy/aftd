import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# balanced_nested_cut_gap

Topic: fair_division   Node: eedf56e98ad3

Provenance: helper lemma. OP-3985, IN-3145. Balanced Fair Division (arXiv:2612.29275), §7. Toward balanced_ef_one_one_arbitrary_valuations_exists via balanced_cut_packing. This step allows a saturated graph of tests and gives a necessary obstruction.

Take n slots, m items and n binary predicates with two distinct rows h and g, where h implies g. A row hits a slot if some signal left after zero or one deletion satisfies the row. Consider complete balanced partitions with a designated slot f deleted from the hit graph, leaving rank n−1. At each remaining slot count a charge if every signal satisfies some row belonging to every deficiency-one set of rows which includes g and touches that slot. Suppose the minimum total is c, and d when also requiring rank n−1 after disabling g. Break ties for each f by minimizing the charges with all deficiency-one sets in the required graph, disabling g for the second tie break. Either some complete balanced partition admits one signal per slot such that each nonempty set of active rows omitting at least one of g and h has more neighbors than rows before clipping, or all three conditions hold together. The value d is c+1, every first minimizer after tie breaking has full original rank n, and no second minimizer after tie breaking has full original rank. Active means true on some selected signal.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)

namespace CutSwitch
variable {n m : ℕ}
abbrev Tests (n m : ℕ) := Fin n → Finset (Fin m) → Prop
abbrev Menu (n m : ℕ) := Fin m → Fin n
def dropRow (p : Tests n m) (g : Fin n) : Tests n m := fun i C => i ≠ g ∧ p i C

def Strict (p : Tests n m) (σ : Menu n m) :=
  ∃ B, (∀ j, near (bundle_of σ j) (B j)) ∧ ∀ S : Finset (Fin n), S.Nonempty →
    (∀ i ∈ S, active p B i) → S.card < (nb (edges p σ) S).card
def Goal (p : Tests n m) (g h : Fin n) :=
  ∃ (σ : Menu n m) (B : Fin n → Finset (Fin m)), balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
    ∀ S : Finset (Fin n), S.Nonempty → (g ∉ S ∨ h ∉ S) →
      (∀ i ∈ S, active p B i) → S.card < (nb (edges p σ) S).card

def Gkey (d : Graph n n) (g i j : Fin n) :=
  ∀ T, gap d T = 1 → g ∈ T → j ∈ nb d T → i ∈ T

noncomputable def bill (p : Tests n m) (g : Fin n) (σ : Menu n m) (f : Fin n) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun j => j ≠ f ∧ ∀ C, near (bundle_of σ j) C →
    ∃ i, p i C ∧ Gkey (clip (edges p σ) f) g i j

lemma bill_iff {p : Tests n m} {g f j : Fin n} {σ : Menu n m} :
    j ∈ bill p g σ f ↔ j ≠ f ∧ ∀ C, near (bundle_of σ j) C →
      ∃ i, p i C ∧ Gkey (clip (edges p σ) f) g i j := by
  classical
  simp [bill]

structure Change (p : Tests n m) (σ τ : Menu n m) (f a : Fin n) (P : Finset (Fin n)) : Prop where
  blk : Block (edges p σ) f 1 P
  at_a : a ∈ nb (edges p σ) P
  off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j
  keep : ∀ T, P ⊆ T → gap (clip (edges p σ) f) T = 1 →
    gap (clip (edges p τ) f) T = 1 ∧ nb (clip (edges p τ) f) T = nb (clip (edges p σ) f) T
  old_charge : a ∈ cost p σ f 1
  low : ∃ C, near (bundle_of τ a) C ∧ ¬ Hit p P C
  lower : (cost p τ f 1).card < (cost p σ f 1).card

end CutSwitch

open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)

namespace CutSwitch
variable {n m : ℕ}

lemma cool_step {p : Tests n m} {σ : Menu n m} {f a : Fin n} {P : Finset (Fin n)}
    (bal : balanced σ) (cap : Cap (clip (edges p σ) f) 1)
    (blk : Block (edges p σ) f 1 P) (ha : a ∈ nb (edges p σ) P)
    (touch : ∀ T, gap (clip (edges p σ) f) T = 1 → a ∈ nb (clip (edges p σ) f) T → P ⊆ T)
    (bad : a ∈ cost p σ f 1) :
    ∃ τ, balanced τ ∧ Cap (clip (edges p τ) f) 1 ∧ Change p σ τ f a P := by
  classical
  obtain ⟨af,forced⟩ := (cost_iff p).mp bad
  have hp := (same cap blk.1 (Subset.refl _)).trans blk.1
  have old : a ∈ nb (clip (edges p σ) f) P := by rw [clip_nb]; exact mem_erase.mpr ⟨af,ha⟩
  have high (C) (hc : near (bundle_of σ a) C) : Hit p P C := by
    obtain ⟨i,hi,ok⟩ := forced _ hc
    exact ⟨i,ok P hp old,hi⟩
  obtain ⟨X,hx,sz,yes,no⟩ := boundary (bundle_of σ a) (bundle_of σ f) (Hit p P)
    (bal a f) (bal f a) high
    (fun C hC hc => avoids cap blk.1 ((accept p).mpr ⟨C,hC,hc⟩))
  obtain ⟨τ,tx,off,size⟩ := rearrange σ af X hx sz
  have bt : balanced τ := by
    intro i j
    rw [size i,size j]
    exact bal i j
  have new : a ∈ nb (clip (edges p τ) f) P := by
    rw [clip_nb]
    refine mem_erase.mpr ⟨af,?_⟩
    rw [accept,tx]
    exact yes
  have fix (i j) (ja : j ≠ a) :
      j ∈ clip (edges p τ) f i ↔ j ∈ clip (edges p σ) f i := by
    by_cases jf : j = f
    · simp [clip,jf]
    simp only [clip,mem_erase,mem_edges,off j ja jf]
  obtain ⟨ct,keep⟩ := retain cap old new fix touch
  obtain ⟨eq,_⟩ := keep P (Subset.refl _) hp
  have lost : a ∉ cost p τ f 1 := by
    obtain ⟨C,hc,neg⟩ := no
    intro h
    obtain ⟨i,pos,ok⟩ := ((cost_iff p).mp h).2 C (tx.symm ▸ hc)
    exact neg ⟨i,ok P eq new,pos⟩
  refine ⟨τ,bt,ct,⟨blk,ha,off,keep,bad,by rwa [tx],?_⟩⟩
  apply card_lt_card
  refine ⟨?_,fun sub => lost (sub bad)⟩
  intro j hj
  have ja : j ≠ a := fun e => lost (e ▸ hj)
  obtain ⟨jf,hotNew⟩ := (cost_iff p).mp hj
  apply (cost_iff p).mpr
  refine ⟨jf,fun C hc => ?_⟩
  rw [off j ja jf] at hotNew
  obtain ⟨i,pos,ok⟩ := hotNew C hc
  exact ⟨i,pos,key_back cap blk keep ((mem_edges p).mpr ⟨C,hc,pos⟩) ok⟩

lemma cool {p : Tests n m} {σ : Menu n m} {f : Fin n} (bal : balanced σ)
    (cap : Cap (clip (edges p σ) f) 1) (defi : ∃ D, gap (edges p σ) D = 1)
    (bad : ¬ Strict p σ) :
    ∃ τ a P, balanced τ ∧ Cap (clip (edges p τ) f) 1 ∧ Change p σ τ f a P := by
  classical
  by_contra stuck
  apply bad
  have unpaid {P : Finset (Fin n)} {a : Fin n} (blk : Block (edges p σ) f 1 P)
      (ha : a ∈ nb (edges p σ) P)
      (touch : ∀ T, gap (clip (edges p σ) f) T = 1 →
        a ∈ nb (clip (edges p σ) f) T → P ⊆ T) : a ∉ cost p σ f 1 := by
    intro paid
    obtain ⟨τ,bt,ct,chg⟩ := cool_step bal cap blk ha touch paid
    exact stuck ⟨τ,a,P,bt,ct,chg⟩
  have chooseB (j) : ∃ C, near (bundle_of σ j) C ∧
      (j ≠ f → j ∉ cost p σ f 1 → ¬Eligible p σ f 1 j C) := by
    by_cases h : j ≠ f ∧ j ∉ cost p σ f 1
    · by_contra! fail
      apply h.2
      exact (cost_iff p).mpr ⟨h.1,fun C hc => (fail C hc).2.2⟩
    exact ⟨_,self_near _,fun jf nc => (h ⟨jf,nc⟩).elim⟩
  choose B bnear free using chooseB
  obtain ⟨D,hd,min⟩ := smallest cap defi
  have deny (P : Finset (Fin n)) (blk : Block (edges p σ) f 1 P)
      (i) (ip : i ∈ P) (act : active p B i)
      (touch : ∀ j ∈ edges p σ i, ∀ T, gap (clip (edges p σ) f) T = 1 →
        j ∈ nb (clip (edges p σ) f) T → P ⊆ T) : False := by
    obtain ⟨j,pos⟩ := act
    have hit := (mem_edges p (σ := σ)).mpr ⟨_,bnear j,pos⟩
    have hj : j ∈ nb (edges p σ) P := mem_biUnion.mpr ⟨i,ip,hit⟩
    have jf : j ≠ f := fun e => avoids cap blk.1 (e ▸ hj)
    exact free j jf (unpaid blk hj (touch j hit)) ⟨i,pos,blk.2 i ip j hit⟩
  have dblk : Block (edges p σ) f 1 D :=
    ⟨hd,fun i hi _ _ T ht _ => min T ht hi⟩
  refine ⟨B,bnear,?_⟩
  intro W ne act
  by_contra! weakW
  let V := W.powerset.filter fun S => S.Nonempty ∧ (nb (edges p σ) S).card ≤ S.card
  obtain ⟨S,hs,mn⟩ := exists_min_image V card
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,weakW⟩⟩
  obtain ⟨hw,ns,weak⟩ := mem_filter.mp hs
  have sw := mem_powerset.mp hw
  have atom (U) (sub : U ⊆ S) (nu : U.Nonempty)
      (weakU : (nb (edges p σ) U).card ≤ U.card) : U = S :=
    eq_of_subset_of_card_le sub (mn U
      (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sw),nu,weakU⟩))
  have ds : Disjoint D S := disjoint_left.mpr fun i id is =>
    deny D dblk i id (act i (sw is)) (fun _ _ T ht _ => min T ht)
  obtain ⟨blk,touch⟩ := component cap hd min ds weak atom
  obtain ⟨i,is⟩ := ns
  exact deny (D ∪ S) blk i (mem_union_right _ is) (act i (sw is))
    (fun j hit => touch j (mem_biUnion.mpr ⟨i,is,hit⟩))

end CutSwitch

open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)

namespace CutSwitch
variable {n m : ℕ}

lemma weak_sub (p : Tests n m) (σ : Menu n m) (g f : Fin n)
    (T : Finset (Fin n)) :
    nb (clip (edges (dropRow p g) σ) f) T ⊆ nb (clip (edges p σ) f) T := by
  rw [clip_nb,clip_nb]
  intro j hj
  obtain ⟨jf,jt⟩ := mem_erase.mp hj
  obtain ⟨C,hC,i,hi,_,v⟩ := (accept (dropRow p g)).mp jt
  exact mem_erase.mpr ⟨jf,(accept p).mpr ⟨C,hC,i,hi,v⟩⟩

lemma restore {p : Tests n m} {σ : Menu n m} {g f : Fin n}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1) :
    Cap (clip (edges p σ) f) 1 := by
  intro T
  have h := cap T
  have le := card_le_card (weak_sub p σ g f T)
  unfold gap at h ⊢
  omega

lemma weak_peak {p : Tests n m} {σ : Menu n m} {g f : Fin n}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1) {T : Finset (Fin n)}
    (ht : gap (clip (edges p σ) f) T = 1) :
    gap (clip (edges (dropRow p g) σ) f) T = 1 ∧
      nb (clip (edges (dropRow p g) σ) f) T = nb (clip (edges p σ) f) T := by
  have bound := cap T
  have eq := eq_of_subset_of_card_le (weak_sub p σ g f T)
    (by unfold gap at ht bound; omega)
  refine ⟨?_,eq⟩
  unfold gap
  rw [eq]
  exact ht

lemma weak_member {p : Tests n m} {σ : Menu n m} {g f : Fin n}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1) {T : Finset (Fin n)}
    (ht : gap (clip (edges p σ) f) T = 1) : g ∈ T := by
  by_contra miss
  have sub : nb (clip (edges (dropRow p g) σ) f) (insert g T) ⊆
      nb (clip (edges (dropRow p g) σ) f) T := by
    rw [clip_nb,clip_nb]
    intro j hj
    obtain ⟨jf,jt⟩ := mem_erase.mp hj
    obtain ⟨C,hC,i,hi,v⟩ := (accept (dropRow p g)).mp jt
    have it := (mem_insert.mp hi).resolve_left v.1
    exact mem_erase.mpr ⟨jf,(accept (dropRow p g)).mpr ⟨C,hC,i,it,v⟩⟩
  have le := card_le_card sub
  have pk := (weak_peak cap ht).1
  have bound := cap (insert g T)
  unfold gap at pk bound
  rw [card_insert_of_notMem miss] at bound
  omega

lemma identical {p : Tests n m} {σ : Menu n m} {g f : Fin n}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1) :
    bill p g σ f = cost p σ f 1 := by
  ext j
  rw [bill_iff,cost_iff]
  constructor
  · rintro ⟨jf,h⟩
    refine ⟨jf,fun C hC => ?_⟩
    obtain ⟨i,v,ok⟩ := h C hC
    exact ⟨i,v,fun T ht jt => ok T ht (weak_member cap ht) jt⟩
  rintro ⟨jf,h⟩
  refine ⟨jf,fun C hC => ?_⟩
  obtain ⟨i,v,ok⟩ := h C hC
  exact ⟨i,v,fun T ht _ jt => ok T ht jt⟩

lemma forget {p : Tests n m} {σ τ : Menu n m} {g f a : Fin n}
    {P : Finset (Fin n)}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1)
    (ch : Change (dropRow p g) σ τ f a P) :
    (bill p g τ f).card ≤ (bill p g σ f).card := by
  classical
  have liftKey {i j : Fin n} (ok : key (clip (edges (dropRow p g) σ) f) 1 i j) :
      Gkey (clip (edges p σ) f) g i j := by
    intro T ht _ jt
    obtain ⟨pk,eq⟩ := weak_peak cap ht
    apply ok T pk
    rw [eq]
    exact jt
  obtain ⟨af,hot⟩ := (cost_iff (dropRow p g)).mp ch.old_charge
  have pk := (same cap ch.blk.1 (Subset.refl _)).trans ch.blk.1
  have old : a ∈ nb (clip (edges (dropRow p g) σ) f) P := by
    rw [clip_nb]
    exact mem_erase.mpr ⟨af,ch.at_a⟩
  have fresh : a ∈ nb (clip (edges (dropRow p g) τ) f) P := by
    rw [(ch.keep P (Subset.refl _) pk).2]
    exact old
  have stable (U : Finset (Fin n)) (pu : P ⊆ U) :
      nb (clip (edges p τ) f) U = nb (clip (edges p σ) f) U := by
    ext j
    by_cases ja : j = a
    · subst j
      exact iff_of_true
        (E3130.mono _ pu (weak_sub p τ g f P fresh))
        (E3130.mono _ pu (weak_sub p σ g f P old))
    rw [clip_nb,clip_nb]
    by_cases jf : j = f
    · simp [jf]
    simp only [mem_erase,accept,ch.off j ja jf]
  apply card_le_card
  intro j hj
  by_cases ja : j = a
  · subst j
    apply bill_iff.mpr
    refine ⟨af,fun C hC => ?_⟩
    obtain ⟨i,v,ok⟩ := hot C hC
    exact ⟨i,v.2,liftKey ok⟩
  obtain ⟨jf,new⟩ := bill_iff.mp hj
  apply bill_iff.mpr
  refine ⟨jf,fun C hC => ?_⟩
  rw [ch.off j ja jf] at new
  obtain ⟨i,v,ok⟩ := new C hC
  refine ⟨i,v,?_⟩
  by_cases ig : i = g
  · subst i
    exact fun _ _ gt _ => gt
  by_cases ip : i ∈ P
  · have hit : j ∈ edges (dropRow p g) σ i :=
      (mem_edges (dropRow p g)).mpr ⟨C,hC,ig,v⟩
    exact liftKey (ch.blk.2 i ip j hit)
  intro T ht gt jt
  obtain ⟨pt,eqt⟩ := weak_peak cap ht
  have pu := (unionEq cap pk pt).1
  have eqp : nb (clip (edges (dropRow p g) σ) f) (P ∪ T) =
      nb (clip (edges p σ) f) (P ∪ T) := by
    apply eq_of_subset_of_card_le (weak_sub p σ g f _)
    apply card_le_card
    intro b hb
    obtain ⟨k,hk,bk⟩ := mem_biUnion.mp hb
    by_cases kg : k = g
    · subst k
      apply E3130.mono _ (show T ⊆ P ∪ T from subset_union_right)
      rw [eqt]
      exact mem_biUnion.mpr ⟨g,gt,bk⟩
    obtain ⟨bf,bk'⟩ := mem_erase.mp bk
    obtain ⟨X,hX,vX⟩ := (mem_edges p).mp bk'
    exact mem_biUnion.mpr ⟨k,hk,mem_erase.mpr
      ⟨bf,(mem_edges (dropRow p g)).mpr ⟨X,hX,kg,vX⟩⟩⟩
  have st := stable (P ∪ T) subset_union_left
  have ut : gap (clip (edges p τ) f) (P ∪ T) = 1 := by
    unfold gap
    rw [st,← eqp]
    exact pu
  have ju : j ∈ nb (clip (edges p τ) f) (P ∪ T) := by
    rw [st]
    exact E3130.mono _ subset_union_right jt
  exact (mem_union.mp (ok _ ut (mem_union_right _ gt) ju)).resolve_left ip

end CutSwitch

open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)

namespace CutSwitch
variable {n m : ℕ}

/-- Clip the slot assigned to the omitted row. Every former clipped peak
containing this row is still a peak, so only the old spare can add a charge. -/
lemma switch {p : Tests n m} {σ : Menu n m} {f : Fin n} (g : Fin n)
    (full : Cap (edges p σ) 0) :
    ∃ b, Cap (clip (edges (dropRow p g) σ) b) 1 ∧
      (bill p g σ b).card ≤ (bill p g σ f).card + 1 := by
  classical
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion (edges p σ)).card := by
    have le := full S
    unfold gap nb at le
    omega
  obtain ⟨u,inj,hu⟩ := (all_card_le_biUnion_card_iff_exists_injective (edges p σ)).mp hall
  let b := u g
  have cap : Cap (clip (edges (dropRow p g) σ) b) 1 := by
    intro S
    have sub : (S.erase g).image u ⊆ nb (clip (edges (dropRow p g) σ) b) S := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨ig,is⟩ := mem_erase.mp hi
      obtain ⟨C,hC,ci⟩ := (mem_edges p).mp (hu i)
      refine mem_biUnion.mpr ⟨i,is,mem_erase.mpr ⟨fun eq => ig (inj eq),?_⟩⟩
      exact (mem_edges (dropRow p g)).mpr ⟨C,hC,ig,ci⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ inj] at le
    unfold gap
    by_cases gs : g ∈ S
    · rw [card_erase_of_mem gs] at le
      omega
    rw [erase_eq_of_notMem gs] at le
    omega
  have keep (T : Finset (Fin n)) (ht : gap (clip (edges p σ) f) T = 1) (gt : g ∈ T) :
      gap (clip (edges p σ) b) T = 1 := by
    have bt : b ∈ nb (edges p σ) T := mem_biUnion.mpr ⟨g,gt,hu g⟩
    have le := full T
    unfold gap at ht le ⊢
    rw [clip_nb] at ht
    rw [clip_nb,card_erase_of_mem bt]
    by_cases ft : f ∈ nb (edges p σ) T
    · rw [card_erase_of_mem ft] at ht
      omega
    rw [erase_eq_of_notMem ft] at ht
    omega
  have sub : bill p g σ b ⊆ insert f (bill p g σ f) := by
    intro j hj
    by_cases jf : j = f
    · exact mem_insert.mpr (Or.inl jf)
    obtain ⟨jb,forced⟩ := bill_iff.mp hj
    refine mem_insert_of_mem (bill_iff.mpr ⟨jf,fun C hc => ?_⟩)
    obtain ⟨i,pos,use⟩ := forced C hc
    refine ⟨i,pos,fun T ht gt jt => use T (keep T ht gt) gt ?_⟩
    rw [clip_nb] at jt ⊢
    exact mem_erase.mpr ⟨jb,(mem_erase.mp jt).2⟩
  exact ⟨b,cap,(card_le_card sub).trans (card_insert_le _ _)⟩

/-- A tight set containing the larger row must also contain the smaller
one. Sets avoiding the larger row inherit strictness after omission. -/
lemma «convert» {p : Tests n m} {σ : Menu n m} {g h : Fin n}
    (bal : balanced σ) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (full : Cap (edges p σ) 0) (good : Strict (dropRow p g) σ) : Goal p g h := by
  obtain ⟨B,hB,strict⟩ := good
  refine ⟨σ,B,bal,hB,?_⟩
  intro S nonempty missing act
  by_cases gs : g ∈ S
  · have hs := missing.resolve_left (not_not.mpr gs)
    have sub : nb (edges p σ) (insert h S) ⊆ nb (edges p σ) S := by
      intro j hj
      obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
      rcases mem_insert.mp hi with rfl|is
      · obtain ⟨C,hC,hit⟩ := (mem_edges p).mp ij
        exact mem_biUnion.mpr ⟨g,gs,(mem_edges p).mpr ⟨C,hC,incl C hit⟩⟩
      exact mem_biUnion.mpr ⟨i,is,ij⟩
    have le := full (insert h S)
    have bound := card_le_card sub
    unfold gap at le
    rw [card_insert_of_notMem hs] at le
    omega
  have act' (i : Fin n) (hi : i ∈ S) : active (dropRow p g) B i := by
    obtain ⟨j,pos⟩ := act i hi
    have ig : i ≠ g := fun e => gs (e ▸ hi)
    exact ⟨j,ig,pos⟩
  refine lt_of_lt_of_le (strict S nonempty act') (card_le_card ?_)
  intro j hj
  obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
  obtain ⟨C,hC,_,hit⟩ := (mem_edges (dropRow p g)).mp ij
  exact mem_biUnion.mpr ⟨i,hi,(mem_edges p).mpr ⟨C,hC,hit⟩⟩

end CutSwitch


namespace CutSwitch
open Finset CutPack E3130
open BDel (near balanced)
variable {m n : ℕ} {p : Tests n m} {g h f a : Fin n} {σ τ : Menu n m} {P : Finset (Fin n)}

lemma same_bill (g : Fin n) (cap : Cap (clip (edges p σ) f) 1) (ch : Change p σ τ f a P) :
    bill p g τ f ⊆ bill p g σ f := by
  intro j hj
  by_cases ja : j = a
  · subst j
    obtain ⟨af,forced⟩ := (cost_iff p).mp ch.old_charge
    refine bill_iff.mpr ⟨af,fun C hc => ?_⟩
    obtain ⟨i,hi,key⟩ := forced C hc
    exact ⟨i,hi,fun T ht _ h => key T ht h⟩
  obtain ⟨jf,force⟩ := bill_iff.mp hj
  rw [ch.off j ja jf] at force
  refine bill_iff.mpr ⟨jf,fun C hc => ?_⟩
  obtain ⟨i,hi,key⟩ := force C hc
  refine ⟨i,hi,fun T ht gt jt => ?_⟩
  by_cases ip : i ∈ P
  · exact ch.blk.2 i ip j ((mem_edges p).mpr ⟨C,hc,hi⟩) T ht jt
  have pk := (same cap ch.blk.1 (Subset.refl _)).trans ch.blk.1
  obtain ⟨e,q⟩ := ch.keep (P ∪ T) subset_union_left (unionEq cap pk ht).1
  have u : j ∈ nb (clip (edges p τ) f) (P ∪ T) := by
    rw [q]
    exact E3130.mono _ subset_union_right jt
  exact (mem_union.mp (key _ e (mem_union_right _ gt) u)).resolve_left ip

lemma fallback (g : Fin n) (bal : balanced σ) (good : Strict p σ) (h : Fin n) : Goal p g h := by
  obtain ⟨B,near,hall⟩ := good
  exact ⟨σ,B,bal,near,fun S hs _ act => hall S hs act⟩

lemma peak_or_full {d : Graph n n} (cap : Cap (clip d f) 1) (no : ¬Cap d 0) :
    ∃ D, gap d D = 1 := by
  by_contra! h
  apply no
  intro T
  have := orig cap T
  have := h T
  omega


def Opt (p q : Tests n m) (g : Fin n) (c : ℕ) :=
  (∃ σ : Menu n m, ∃ f : Fin n, balanced σ ∧ Cap (clip (edges q σ) f) 1 ∧
    (bill p g σ f).card = c) ∧
  ∀ σ : Menu n m, ∀ f : Fin n, balanced σ → Cap (clip (edges q σ) f) 1 →
    c ≤ (bill p g σ f).card

lemma choose_best {q : Tests n m} {c : ℕ} (opt : Opt p q g c) :
    ∃ σ : Menu n m, ∃ f : Fin n, balanced σ ∧ Cap (clip (edges q σ) f) 1 ∧
      (bill p g σ f).card = c ∧
      ∀ τ, balanced τ → Cap (clip (edges q τ) f) 1 → (bill p g τ f).card ≤ c →
        (cost q σ f 1).card ≤ (cost q τ f 1).card := by
  classical
  let W := (univ : Finset (Menu n m × Fin n)).filter fun z =>
    balanced z.1 ∧ Cap (clip (edges q z.1) z.2) 1 ∧ (bill p g z.1 z.2).card ≤ c
  have nw : W.Nonempty := by
    obtain ⟨σ,f,b,cap,e⟩ := opt.1
    exact ⟨(σ,f),mem_filter.mpr ⟨mem_univ _,b,cap,e.le⟩⟩
  obtain ⟨⟨σ,f⟩,w,mn⟩ := exists_min_image W (fun z => (cost q z.1 z.2 1).card) nw
  have m : balanced σ ∧ Cap (clip (edges q σ) f) 1 ∧ (bill p g σ f).card ≤ c := (mem_filter.mp w).2
  refine ⟨σ,f,m.1,m.2.1,le_antisymm m.2.2 (opt.2 σ f m.1 m.2.1),?_⟩
  intro τ b cap le
  exact mn (τ,f) (mem_filter.mpr ⟨mem_univ _,b,cap,le⟩)


lemma lower_bill (cap : Cap (clip (edges (dropRow p g) σ) f) 1) (ch : Change p σ τ f a P) :
    (bill p g τ f).card < (bill p g σ f).card := by
  have bound := restore cap
  have pk := (same bound ch.blk.1 (Subset.refl _)).trans ch.blk.1
  have gp := weak_member cap pk
  obtain ⟨eq,nbEq⟩ := ch.keep P (Subset.refl _) pk
  have old : a ∈ bill p g σ f := by rw [identical cap]; exact ch.old_charge
  apply card_lt_card
  refine ⟨same_bill g bound ch,fun sub => ?_⟩
  obtain ⟨af,hot⟩ := bill_iff.mp (sub old)
  have mem : a ∈ nb (clip (edges p τ) f) P := by
    rw [nbEq,clip_nb]
    exact mem_erase.mpr ⟨af,ch.at_a⟩
  obtain ⟨C,hc,miss⟩ := ch.low
  obtain ⟨i,hi,key⟩ := hot C hc
  exact miss ⟨i,key P eq gp mem,hi⟩

lemma descent (cap : Cap (clip (edges (dropRow p g) σ) f) 1) (bal : balanced σ)
    (bad : ¬ Goal p g h) (no : ¬ Cap (edges p σ) 0) :
    ∃ τ : Menu n m, balanced τ ∧ Cap (clip (edges p τ) f) 1 ∧
      (bill p g τ f).card < (bill p g σ f).card := by
  obtain ⟨τ,a,P,bt,ct,ch⟩ := cool bal (restore cap) (peak_or_full (restore cap) no)
    (fun good => bad (fallback g bal good h))
  exact ⟨τ,bt,ct,lower_bill cap ch⟩

def Final (p q : Tests n m) (g : Fin n) (c : ℕ) (σ : Menu n m) (f : Fin n) :=
  balanced σ ∧ Cap (clip (edges q σ) f) 1 ∧ (bill p g σ f).card = c ∧
    ∀ τ, balanced τ → Cap (clip (edges q τ) f) 1 → (bill p g τ f).card ≤ c →
      (cost q σ f 1).card ≤ (cost q τ f 1).card

lemma must_full {c : ℕ} (bad : ¬ Goal p g h) (best : Final p p g c σ f) :
    Cap (edges p σ) 0 := by
  obtain ⟨bal,cap,e,mn⟩ := best
  by_contra no
  obtain ⟨τ,a,P,bt,ct,ch⟩ := cool bal cap (peak_or_full cap no)
    (fun good => bad (fallback g bal good h))
  exact ch.lower.not_ge (mn τ bt ct ((card_le_card (same_bill g cap ch)).trans e.le))

lemma must_miss {d : ℕ} (bad : ¬ Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g d σ f) : ¬ Cap (edges p σ) 0 := by
  obtain ⟨bal,cap,e,mn⟩ := best
  intro full
  apply bad
  apply «convert» bal ne incl full
  by_contra missing
  have peak : ∃ T, gap (edges (dropRow p g) σ) T = 1 := by
    refine ⟨{g},?_⟩
    have ng : nb (edges (dropRow p g) σ) {g} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨C,hc,i,hi,ng,_⟩ := (accept (dropRow p g)).mp hj
      exact ng (mem_singleton.mp hi)
    simp [gap,ng]
  obtain ⟨τ,a,P,bt,ct,ch⟩ := cool bal cap peak missing
  exact ch.lower.not_ge (mn τ bt ct ((forget cap ch).trans e.le))

end CutSwitch
open CutSwitch

theorem balanced_nested_cut_gap {n m : ℕ} (p : Tests n m) (g h : Fin n)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (c d : ℕ) (oc : Opt p p g c) (od : Opt p (dropRow p g) g d) :
    (∃ (σ : Menu n m) (B : Fin n → Finset (Fin m)), balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ S : Finset (Fin n), S.Nonempty → (g ∉ S ∨ h ∉ S) →
        (∀ i ∈ S, active p B i) → S.card < (nb (edges p σ) S).card) ∨
      (d = c+1 ∧
        (∀ σ f, Final p p g c σ f → Cap (edges p σ) 0) ∧
        (∀ σ f, Final p (dropRow p g) g d σ f → ¬ Cap (edges p σ) 0)) := by
  change Goal p g h ∨ _
  by_cases ok : Goal p g h
  · exact .inl ok
  have upper (σ f) (b : Final p p g c σ f) := must_full ok b
  have lower (σ f) (b : Final p (dropRow p g) g d σ f) := must_miss ok ne incl b
  refine .inr ⟨?_,upper,lower⟩
  obtain ⟨σ,f,bal,cap,e,mn⟩ := choose_best oc
  have full := upper σ f ⟨bal,cap,e,mn⟩
  obtain ⟨b,cb,le⟩ := switch (f := f) g full
  have ub := od.2 σ b bal cb
  obtain ⟨π,a,bp,cp,eq,mnp⟩ := choose_best od
  have no := lower π a ⟨bp,cp,eq,mnp⟩
  obtain ⟨τ,bt,ct,lt⟩ := descent cp bp ok no
  have lb := oc.2 τ a bt ct
  omega
