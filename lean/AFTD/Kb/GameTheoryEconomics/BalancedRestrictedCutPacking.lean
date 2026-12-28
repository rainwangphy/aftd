import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall

/-!
# balanced_restricted_cut_packing

Topic: fair_division   Node: 8057d13f90a1

Provenance: helper lemma. OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the restriction to transversals of item groups as a way to omit some value levels. See experiment 86917. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

Let F be a nonempty family of complete partitions of m items into n slots. Suppose that whenever a predicate holds on all remainders at one slot and on none at another it is possible within F to repartition just those two slots so the first admits both answers. Remainders delete at most one item. For r predicates, define a hit at a slot if any remainder satisfies the predicate. Suppose that in every partition in F some family has row count minus neighboring slot count strictly greater than r minus n. Then some partition in F minimizing maximum deficiency has one remainder per slot such that every nonempty family of predicates each satisfied by some selected remainder has strictly more neighboring slots than rows.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near)
namespace CutSpace
variable {n m r : ℕ}

def Mixes (F : (Fin m → Fin n) → Prop) :=
  ∀ σ, F σ → ∀ a f : Fin n, a ≠ f → ∀ Q : Finset (Fin m) → Prop,
    (∀ C, near (bundle_of σ a) C → Q C) →
    (∀ C, near (bundle_of σ f) C → ¬Q C) →
      ∃ τ, F τ ∧ (∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) ∧
        (∃ C, near (bundle_of τ a) C ∧ Q C) ∧ (∃ C, near (bundle_of τ a) C ∧ ¬Q C)

variable (F : (Fin m → Fin n) → Prop) (p : Fin r → Finset (Fin m) → Prop)
variable {z : ℤ} {P : Finset (Fin r)} {a f : Fin n}

structure Optimum (σ : Fin m → Fin n) (f : Fin n) (z : ℤ) : Prop where
  bal : F σ
  cap : Cap (clip (edges p σ) f) z
  least : ∀ τ, F τ → Cap (clip (edges p τ) f) z →
    (cost p σ f z).card ≤ (cost p τ f z).card

lemma findOpt (hn : ∃ σ, F σ)
    (scarce : ∀ σ : Fin m → Fin n, F σ → ∃ T, (r : ℤ) - n < gap (edges p σ) T) :
    ∃ (σ : Fin m → Fin n) (f : Fin n) (z : ℤ), Optimum F p σ f z ∧ (∃ D, gap (edges p σ) D = z) ∧
      ∀ τ : Fin m → Fin n, F τ → ∃ T, z ≤ gap (edges p τ) T := by
  classical
  obtain ⟨π,hπ⟩ := hn
  have pk (τ : Fin m → Fin n) : ∃ T, Peak (edges p τ) T := by
    obtain ⟨T,h⟩ := has_peak (edges p τ) univ
    exact ⟨T,fun S => h.2 S (subset_univ _)⟩
  choose d hd using pk
  obtain ⟨σ,hσ,lower⟩ := exists_min_image (univ.filter F) (fun τ => gap (edges p τ) (d τ))
    ⟨π,mem_filter.mpr ⟨mem_univ _,hπ⟩⟩
  have bal := (mem_filter.mp hσ).2
  let D := d σ
  have bpk : Peak (edges p σ) D := hd σ
  let z := gap (edges p σ) D
  obtain ⟨U,hU⟩ := scarce σ bal
  have pos : (r : ℤ) - n < z := lt_of_lt_of_le hU (bpk U)
  obtain ⟨f,hf⟩ := free_slot _ _ bpk pos
  have init : Cap (clip (edges p σ) f) z := by
    intro S
    have h := bpk S
    change gap _ S ≤ gap _ D
    by_cases u : f ∈ nb (edges p σ) S
    · have g : gap (edges p σ) S ≠ gap (edges p σ) D := fun e => hf S e u
      unfold gap at h g ⊢
      rw [clip_nb,card_erase_of_mem u]
      omega
    unfold gap
    rw [clip_nb,erase_eq_of_notMem u]
    exact h
  let W := univ.filter fun τ => F τ ∧ Cap (clip (edges p τ) f) z
  obtain ⟨τ,ht,mn⟩ := exists_min_image W (fun π => (cost p π f z).card)
    ⟨σ,mem_filter.mpr ⟨mem_univ _,bal,init⟩⟩
  obtain ⟨bt,ct⟩ := (mem_filter.mp ht).2
  have ext (π : Fin m → Fin n) (bp : F π) : ∃ T, z ≤ gap (edges p π) T := by
    exact ⟨d π,lower π (mem_filter.mpr ⟨mem_univ _,bp⟩)⟩
  obtain ⟨T,gt⟩ := ext τ bt
  exact ⟨τ,f,z,⟨bt,ct,fun π bp cp => mn π (mem_filter.mpr ⟨mem_univ _,bp,cp⟩)⟩,
    ⟨T,le_antisymm (orig ct T) gt⟩,ext⟩

variable {σ : Fin m → Fin n}
lemma avoid (mix : Mixes F) (best : Optimum F p σ f z) (blk : Block (edges p σ) f z P)
    (ha : a ∈ nb (edges p σ) P)
    (touch : ∀ T, gap (clip (edges p σ) f) T = z → a ∈ nb (clip (edges p σ) f) T → P ⊆ T) :
    a ∉ cost p σ f z := by
  classical
  intro bad
  obtain ⟨af,forced⟩ := (cost_iff p).mp bad
  have hp := (same best.cap blk.1 (Subset.refl _)).trans blk.1
  have old : a ∈ nb (clip (edges p σ) f) P := by rw [clip_nb]; exact mem_erase.mpr ⟨af,ha⟩
  have high (C) (hc : near (bundle_of σ a) C) : Hit p P C := by
    obtain ⟨i,hi,ok⟩ := forced _ hc
    exact ⟨i,ok P hp old,hi⟩
  obtain ⟨τ,bal,off,yes,no⟩ := mix σ best.bal a f af (Hit p P) high
    (fun C hC hc => avoids best.cap blk.1 ((accept p).mpr ⟨C,hC,hc⟩))
  have new : a ∈ nb (clip (edges p τ) f) P := by
    rw [clip_nb]
    refine mem_erase.mpr ⟨af,?_⟩
    rw [accept]
    exact yes
  have fix (i j) (ja : j ≠ a) :
      j ∈ clip (edges p τ) f i ↔ j ∈ clip (edges p σ) f i := by
    by_cases jf : j = f
    · simp [clip,jf]
    simp only [clip,mem_erase,mem_edges,off j ja jf]
  obtain ⟨cap,keep⟩ := retain best.cap old new fix touch
  obtain ⟨eq,nbEq⟩ := keep P (Subset.refl _) hp
  have lost : a ∉ cost p τ f z := by
    obtain ⟨C,hc,neg⟩ := no
    intro h
    obtain ⟨i,pos,ok⟩ := ((cost_iff p).mp h).2 C hc
    exact neg ⟨i,ok P eq new,pos⟩
  apply not_lt_of_ge (best.least τ bal cap)
  apply card_lt_card
  refine ⟨?_,fun sub => lost (sub bad)⟩
  intro j hj
  have ja : j ≠ a := fun e => lost (e ▸ hj)
  obtain ⟨jf,hotNew⟩ := (cost_iff p).mp hj
  apply (cost_iff p).mpr
  refine ⟨jf,fun C hc => ?_⟩
  rw [off j ja jf] at hotNew
  obtain ⟨i,pos,ok⟩ := hotNew C hc
  exact ⟨i,pos,key_back best.cap blk keep ((mem_edges p).mpr ⟨C,hc,pos⟩) ok⟩


lemma findStrict (mix : Mixes F) (best : Optimum F p σ f z) (some : ∃ D, gap (edges p σ) D = z) :
    ∃ B, (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ S : Finset (Fin r), S.Nonempty → (∀ i ∈ S, active p B i) →
        S.card < (nb (edges p σ) S).card := by
  classical
  have chooseB (j) : ∃ C, near (bundle_of σ j) C ∧
      (j ≠ f → j ∉ cost p σ f z → ¬Eligible p σ f z j C) := by
    by_cases h : j ≠ f ∧ j ∉ cost p σ f z
    · by_contra! fail
      apply h.2
      exact (cost_iff p).mpr ⟨h.1,fun C hc => (fail C hc).2.2⟩
    exact ⟨_,self_near _,fun jf nc => (h ⟨jf,nc⟩).elim⟩
  choose B bnear free using chooseB
  obtain ⟨D,hd,min⟩ := smallest best.cap some
  have deny (P : Finset (Fin r)) (blk : Block (edges p σ) f z P)
      (i) (ip : i ∈ P) (act : active p B i)
      (touch : ∀ j ∈ edges p σ i, ∀ T, gap (clip (edges p σ) f) T = z →
        j ∈ nb (clip (edges p σ) f) T → P ⊆ T) : False := by
    obtain ⟨j,pos⟩ := act
    have hit := (mem_edges p (σ := σ)).mpr ⟨_,bnear j,pos⟩
    have hj : j ∈ nb (edges p σ) P := mem_biUnion.mpr ⟨i,ip,hit⟩
    have jf : j ≠ f := fun e => avoids best.cap blk.1 (e ▸ hj)
    exact free j jf (avoid F p mix best blk hj (touch j hit)) ⟨i,pos,blk.2 i ip j hit⟩
  have dblk : Block (edges p σ) f z D :=
    ⟨hd,fun i hi _ _ T ht _ => min T ht hi⟩
  refine ⟨B,bnear,?_⟩
  intro W ne act
  by_contra! bad
  let V := W.powerset.filter fun S => S.Nonempty ∧ (nb (edges p σ) S).card ≤ S.card
  obtain ⟨S,hs,mn⟩ := exists_min_image V card
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,bad⟩⟩
  obtain ⟨hw,ns,weak⟩ := mem_filter.mp hs
  have sw := mem_powerset.mp hw
  have atom (U) (sub : U ⊆ S) (nu : U.Nonempty)
      (weakU : (nb (edges p σ) U).card ≤ U.card) : U = S :=
    eq_of_subset_of_card_le sub (mn U
      (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sw),nu,weakU⟩))
  have ds : Disjoint D S := disjoint_left.mpr fun i id is =>
    deny D dblk i id (act i (sw is)) (fun _ _ T ht _ => min T ht)
  obtain ⟨blk,touch⟩ := component best.cap hd min ds weak atom
  obtain ⟨i,is⟩ := ns
  exact deny (D ∪ S) blk i (mem_union_right _ is) (act i (sw is))
    (fun j hit => touch j (mem_biUnion.mpr ⟨i,is,hit⟩))

end CutSpace
open CutSpace

theorem balanced_restricted_cut_packing {n m r : ℕ}
    (F : (Fin m → Fin n) → Prop) (hn : ∃ σ, F σ) (mix : Mixes F)
    (p : Fin r → Finset (Fin m) → Prop)
    (scarce : ∀ σ : Fin m → Fin n, F σ →
      ∃ T, (r : ℤ) - n < gap (edges p σ) T) :
    ∃ (σ : Fin m → Fin n) (B : Fin n → Finset (Fin m)),
      F σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      (∀ S : Finset (Fin r), S.Nonempty → (∀ i ∈ S, ∃ j, p i (B j)) →
        S.card < (nb (edges p σ) S).card) ∧
      ∀ τ : Fin m → Fin n, F τ → ∃ T, ∀ S, gap (edges p σ) S ≤ gap (edges p τ) T := by
  obtain ⟨σ,f,z,best,ex,gl⟩ := findOpt F p hn scarce
  obtain ⟨B,hB,st⟩ := findStrict F p mix best ex
  refine ⟨σ,B,best.bal,hB,st,fun τ bal => ?_⟩
  obtain ⟨T,g⟩ := gl τ bal
  exact ⟨T,fun S => le_trans (orig best.cap S) g⟩
