import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutGap
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedBitTwoChoices
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall

/-!
# balanced_nested_cut_one

Topic: fair_division   Node: 0be3936acc9a

Provenance: helper lemma. OP-3985, IN-3145. Balanced Fair Division (arXiv:2612.29275), §7. Toward balanced_ef_one_one_arbitrary_valuations_exists. This uses an exchange path from balanced_bit_two_choices to address the first possible tie in balanced_nested_cut_gap.

For n binary tests on n slots let h and g be distinct labels with h implying g. Consider complete balanced partitions of the m items with an omitted slot f such that all tests except g can be matched to distinct slots other than f. An edge records that a deletion of at most one item can satisfy the test. In the graph with slot f removed but with all tests included, count a slot j other than f if every deletion outcome at j satisfies some row which belongs to every deficiency-one family containing g and touching j. Suppose the minimum such count is exactly one. Then some complete balanced partition admits one deletion outcome per slot such that every nonempty family of tests, each true on some chosen outcome and with at least one of h and g absent from the family, has strictly more neighboring slots than rows.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near)

namespace CutSwitch
variable {n m : ℕ}

private lemma one_strict {p : Tests n m} {σ : Menu n m} {f : Fin n}
    {B : Fin n → Finset (Fin m)} (bal : balanced σ) (cap : Cap (clip (edges p σ) f) 1)
    (defi : ∃ D, gap (edges p σ) D = 1)
    (stuck : ¬ ∃ τ a P, balanced τ ∧ Cap (clip (edges p τ) f) 1 ∧ Change p σ τ f a P)
    (bnear : ∀ j, near (bundle_of σ j) (B j))
    (free : ∀ j, j ≠ f → j ∉ cost p σ f 1 → ¬Eligible p σ f 1 j (B j)) :
    ∀ S : Finset (Fin n), S.Nonempty → (∀ i ∈ S, active p B i) →
      S.card < (nb (edges p σ) S).card := by
  classical
  have unpaid {P : Finset (Fin n)} {a : Fin n} (blk : Block (edges p σ) f 1 P)
      (ha : a ∈ nb (edges p σ) P)
      (touch : ∀ T, gap (clip (edges p σ) f) T = 1 →
        a ∈ nb (clip (edges p σ) f) T → P ⊆ T) : a ∉ cost p σ f 1 := by
    intro paid
    obtain ⟨τ,bt,ct,chg⟩ := cool_step bal cap blk ha touch paid
    exact stuck ⟨τ,a,P,bt,ct,chg⟩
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

private lemma one_pick {p : Tests n m} {σ : Menu n m} {g f a : Fin n}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1) (charge : bill p g σ f = {a})
    (C : Finset (Fin m)) (hc : near (bundle_of σ a) C) :
    ∃ B : Fin n → Finset (Fin m), (∀ j, near (bundle_of σ j) (B j)) ∧
      (∀ j, j ≠ a → j ≠ f → ¬Eligible p σ f 1 j (B j)) ∧
      (∀ j, j ≠ f → j ∉ cost (dropRow p g) σ f 1 → ¬Eligible (dropRow p g) σ f 1 j (B j)) ∧
      (a ∈ cost (dropRow p g) σ f 1 → B a = C) := by
  classical
  have af : a ≠ f := (bill_iff.mp (show a ∈ bill p g σ f by simp [charge])).1
  have paid : cost p σ f 1 = {a} := (identical cap).symm.trans charge
  have pick (j : Fin n) : ∃ X, near (bundle_of σ j) X ∧
      (j ≠ a → j ≠ f → ¬Eligible p σ f 1 j X) ∧
      (j ≠ f → j ∉ cost (dropRow p g) σ f 1 → ¬Eligible (dropRow p g) σ f 1 j X) ∧
      (j = a → a ∈ cost (dropRow p g) σ f 1 → X = C) := by
    by_cases ja : j = a
    · subst j
      by_cases ac : a ∈ cost (dropRow p g) σ f 1
      · exact ⟨C,hc,fun h => (h rfl).elim,fun _ h => (h ac).elim,fun _ _ => rfl⟩
      have free : ∃ X, near (bundle_of σ a) X ∧ ¬Eligible (dropRow p g) σ f 1 a X := by
        by_contra! fail
        exact ac ((cost_iff (dropRow p g)).mpr ⟨af,fail⟩)
      obtain ⟨X,hX,low⟩ := free
      exact ⟨X,hX,fun h => (h rfl).elim,fun _ _ => low,fun _ h => (ac h).elim⟩
    by_cases jf : j = f
    · exact ⟨_,self_near _,fun _ h => (h jf).elim,fun h => (h jf).elim,fun h => (ja h).elim⟩
    have free : ∃ X, near (bundle_of σ j) X ∧ ¬Eligible p σ f 1 j X := by
      by_contra! fail
      have pos : j ∈ cost p σ f 1 := (cost_iff p).mpr ⟨jf,fail⟩
      rw [paid] at pos
      exact ja (mem_singleton.mp pos)
    obtain ⟨X,hX,low⟩ := free
    refine ⟨X,hX,fun _ _ => low,?_,fun h => (ja h).elim⟩
    rintro _ _ ⟨i,pos,keyi⟩
    apply low
    refine ⟨i,pos.2,fun T ht jt => ?_⟩
    obtain ⟨pk,eq⟩ := weak_peak cap ht
    apply keyi T pk
    rw [eq]
    exact jt
  choose B bnear low free sameB using pick
  exact ⟨B,bnear,low,free,sameB a rfl⟩

private lemma one_signal {p : Tests n m} {σ : Menu n m} {g h f a : Fin n}
    (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    (C : Finset (Fin m)) (hc : near (bundle_of σ a) C) :
    ∃ X, near (bundle_of σ a) X ∧
      (a ∈ cost (dropRow p g) σ f 1 → X = C) ∧
      (a ∉ cost (dropRow p g) σ f 1 → ¬Eligible (dropRow p g) σ f 1 a X) ∧
      (∀ T, gap (clip (edges p σ) f) T = 1 → a ∈ nb (clip (edges p σ) f) T) ∧
      ∀ i, i ≠ h → (∀ T, gap (clip (edges p σ) f) T = 1 → i ∈ T) → p i X := by
  classical
  obtain ⟨bal,cap,e,mn⟩ := best
  have bound := restore cap
  have af : a ≠ f := (bill_iff.mp (show a ∈ bill p g σ f by simp [charge])).1
  obtain ⟨B,bnear,low,free,fixB⟩ := one_pick cap charge C hc
  have root : ∃ T, gap (edges (dropRow p g) σ) T = 1 := by
    refine ⟨{g},?_⟩
    have ng : nb (edges (dropRow p g) σ) {g} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨X,hX,i,hi,ng,_⟩ := (accept (dropRow p g)).mp hj
      exact ng (mem_singleton.mp hi)
    simp [gap,ng]
  have stuck : ¬ ∃ τ b P, balanced τ ∧ Cap (clip (edges (dropRow p g) τ) f) 1 ∧
      Change (dropRow p g) σ τ f b P := by
    rintro ⟨τ,b,P,bt,ct,ch⟩
    exact ch.lower.not_ge (mn τ bt ct ((forget cap ch).trans e.le))
  have strictB := one_strict bal cap root stuck bnear free
  have fail : ∃ S : Finset (Fin n), S.Nonempty ∧ (g ∉ S ∨ h ∉ S) ∧
      (∀ i ∈ S, active p B i) ∧ (nb (edges p σ) S).card ≤ S.card := by
    by_contra no
    apply bad
    refine ⟨σ,B,bal,bnear,?_⟩
    intro S ns missing act
    exact lt_of_not_ge (fun le => no ⟨S,ns,missing,act,le⟩)
  obtain ⟨S,ns,missing,act,weak⟩ := fail
  have gs : g ∈ S := by
    by_contra ng
    have act' (i) (hi : i ∈ S) : active (dropRow p g) B i := by
      obtain ⟨j,pos⟩ := act i hi
      exact ⟨j,fun h => ng (h ▸ hi),pos⟩
    have sub : nb (edges (dropRow p g) σ) S ⊆ nb (edges p σ) S := by
      intro j hj
      obtain ⟨X,hX,i,hi,_,pos⟩ := (accept (dropRow p g)).mp hj
      exact (accept p).mpr ⟨X,hX,i,hi,pos⟩
    exact (strictB S ns act').not_ge ((card_le_card sub).trans weak)
  have hs := missing.resolve_left (not_not.mpr gs)
  have sub : nb (edges p σ) (insert h S) ⊆ nb (edges p σ) S := by
    intro j hj
    obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
    rcases mem_insert.mp hi with rfl|is
    · obtain ⟨X,hX,pos⟩ := (mem_edges p).mp ij
      exact mem_biUnion.mpr ⟨g,gs,(mem_edges p).mpr ⟨X,hX,incl X pos⟩⟩
    exact mem_biUnion.mpr ⟨i,is,ij⟩
  have pk : gap (edges p σ) (insert h S) = 1 := by
    have top := orig bound (insert h S)
    have le := card_le_card sub
    unfold gap at top ⊢
    rw [card_insert_of_notMem hs] at top ⊢
    omega
  obtain ⟨D,hd,small⟩ := smallest bound ⟨_,pk⟩
  have ds := small _ ((same bound pk (Subset.refl _)).trans pk)
  have dc := (same bound hd (Subset.refl _)).trans hd
  have onlyA (i) (ih : i ≠ h) (id : i ∈ D) : p i (B a) := by
    have is : i ∈ S := (mem_insert.mp (ds id)).resolve_left ih
    obtain ⟨j,pos⟩ := act i is
    have jn : j ∈ nb (edges p σ) D :=
      mem_biUnion.mpr ⟨i,id,(mem_edges p).mpr ⟨_,bnear j,pos⟩⟩
    have jf : j ≠ f := fun eq => avoids bound hd (eq ▸ jn)
    have ja : j = a := by
      by_contra ja
      exact low j ja jf ⟨i,pos,fun T ht _ => small T ht id⟩
    exact ja ▸ pos
  have gd := weak_member cap dc
  have ag : a ∈ edges p σ g := (mem_edges p).mpr ⟨_,bnear a,onlyA g ne gd⟩
  have ad : a ∈ nb (clip (edges p σ) f) D :=
    mem_biUnion.mpr ⟨g,gd,mem_erase.mpr ⟨af,ag⟩⟩
  exact ⟨B a,bnear a,fixB,free a af,fun T ht => E3130.mono _ (small T ht) ad,
    fun i ih mem => onlyA i ih (mem D dc)⟩

lemma one_touch {p : Tests n m} {σ : Menu n m} {g h f a : Fin n}
    (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a}) :
    ∀ T, gap (clip (edges p σ) f) T = 1 → a ∈ nb (clip (edges p σ) f) T := by
  obtain ⟨_,_,_,_,touch,_⟩ := one_signal bad ne incl best charge _ (self_near _)
  exact touch

lemma one_pred {p : Tests n m} {σ : Menu n m} {g h f a i : Fin n}
    (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    (ih : i ≠ h) (mem : ∀ T, gap (clip (edges p σ) f) T = 1 → i ∈ T) :
    a ∈ edges p σ i := by
  obtain ⟨X,hX,_,_,_,onX⟩ := one_signal bad ne incl best charge _ (self_near _)
  exact (mem_edges p).mpr ⟨X,hX,onX i ih mem⟩

lemma one_force {p : Tests n m} {σ : Menu n m} {g h f a i : Fin n}
    (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    (ig : i ≠ g) (ih : i ≠ h) (hit : a ∈ edges p σ i)
    (usei : key (clip (edges (dropRow p g) σ) f) 1 i a) :
    a ∈ cost (dropRow p g) σ f 1 ∧ ∀ C, near (bundle_of σ a) C → p i C := by
  have touch := one_touch bad ne incl best charge
  have mem (T) (ht : gap (clip (edges p σ) f) T = 1) : i ∈ T := by
    obtain ⟨pk,eq⟩ := weak_peak best.2.1 ht
    apply usei T pk
    rw [eq]
    exact touch T ht
  obtain ⟨C,hC,_⟩ := (mem_edges p).mp hit
  obtain ⟨X,_,_,low,_,onX⟩ := one_signal bad ne incl best charge C hC
  have paid : a ∈ cost (dropRow p g) σ f 1 := by
    by_contra no
    exact low no ⟨i,⟨ig,onX i ih mem⟩,usei⟩
  refine ⟨paid,fun Y hY => ?_⟩
  obtain ⟨Z,_,fixZ,_,_,onZ⟩ := one_signal bad ne incl best charge Y hY
  rw [← fixZ paid]
  exact onZ i ih mem

end CutSwitch


set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)

namespace CutSwitch
variable {n m : ℕ}

lemma retain_one {p : Tests n m} {σ τ : Menu n m} {g f a i : Fin n}
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1)
    (af : a ≠ f) (ig : i ≠ g) (hit : a ∈ edges p σ i)
    (usei : key (clip (edges (dropRow p g) σ) f) 1 i a)
    (all : ∀ T, gap (clip (edges p σ) f) T = 1 → i ∈ T)
    (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
    (new : a ∈ edges p τ i) :
    Cap (clip (edges (dropRow p g) τ) f) 1 ∧
    key (clip (edges (dropRow p g) τ) f) 1 i a ∧
    bill p g τ f ⊆ insert a (bill p g σ f) ∧
    (edges p σ i = {a} → edges p τ i ⊆ {a,f} →
      cost (dropRow p g) τ f 1 ⊆ insert a (cost (dropRow p g) σ f 1)) ∧
    ∀ T, gap (clip (edges p σ) f) T = 1 →
      gap (clip (edges p τ) f) T = 1 ∧
      nb (clip (edges p τ) f) T = nb (clip (edges p σ) f) T := by
  classical
  have fixed (q : Tests n m) (k j : Fin n) (ja : j ≠ a) :
      j ∈ clip (edges q τ) f k ↔ j ∈ clip (edges q σ) f k := by
    by_cases jf : j = f
    · simp [clip,jf]
    simp only [clip,mem_erase,mem_edges,off j ja jf]
  have single (q : Tests n m) (ρ : Menu n m) (h : a ∈ edges q ρ i) :
      a ∈ nb (clip (edges q ρ) f) {i} :=
    mem_biUnion.mpr ⟨i,mem_singleton_self _,mem_erase.mpr ⟨af,h⟩⟩
  have small (ρ : Menu n m) (h : a ∈ edges p ρ i) :
      a ∈ nb (clip (edges (dropRow p g) ρ) f) {i} := by
    obtain ⟨C,hC,v⟩ := (mem_edges p).mp h
    exact single _ _ ((mem_edges (dropRow p g)).mpr ⟨C,hC,ig,v⟩)
  obtain ⟨bound,keep⟩ := retain cap (small σ hit) (small τ new) (fixed (dropRow p g))
    (fun T ht atT => singleton_subset_iff.mpr (usei T ht atT))
  have full (T : Finset (Fin n)) (ht : gap (clip (edges p σ) f) T = 1) :
      gap (clip (edges p τ) f) T = 1 ∧
      nb (clip (edges p τ) f) T = nb (clip (edges p σ) f) T :=
    (retain (restore cap) (single p σ hit) (single p τ new) (fixed p)
      (fun U hu _ => singleton_subset_iff.mpr (all U hu))).2
      T (singleton_subset_iff.mpr (all T ht)) ht
  refine ⟨bound,?_,?_,?_,full⟩
  · intro T ht atT
    have sub : nb (clip (edges (dropRow p g) σ) f) T ⊆
        nb (clip (edges (dropRow p g) τ) f) T := by
      intro j hj
      by_cases ja : j = a
      · exact ja.symm ▸ atT
      obtain ⟨k,hk,kj⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨k,hk,(fixed _ k j ja).mpr kj⟩
    have eq := eq_of_subset_of_card_le sub (by
      have h := cap T
      unfold gap at ht h
      omega)
    apply usei T
    · unfold gap
      rw [eq]
      exact ht
    rw [eq]
    exact atT
  · intro j hj
    by_cases ja : j = a
    · exact mem_insert.mpr (Or.inl ja)
    obtain ⟨jf,hot⟩ := bill_iff.mp hj
    rw [off j ja jf] at hot
    refine mem_insert.mpr (Or.inr (bill_iff.mpr ⟨jf,fun C hC => ?_⟩))
    obtain ⟨k,v,ok⟩ := hot C hC
    refine ⟨k,v,?_⟩
    intro T ht gt jt
    obtain ⟨pk,eq⟩ := full T ht
    exact ok T pk gt (by rw [eq]; exact jt)
  · intro sole confined j hj
    by_cases ja : j = a
    · exact mem_insert.mpr (Or.inl ja)
    obtain ⟨jf,hot⟩ := (cost_iff (dropRow p g)).mp hj
    refine mem_insert.mpr (Or.inr ((cost_iff (dropRow p g)).mpr ⟨jf,fun C hC => ?_⟩))
    have hC' : near (bundle_of τ j) C := by rw [off j ja jf]; exact hC
    obtain ⟨k,v,ok⟩ := hot C hC'
    have ki : k ≠ i := by
      intro e
      subst k
      have hj' := confined ((mem_edges p).mpr ⟨C,hC',v.2⟩)
      exact jf (mem_singleton.mp ((mem_insert.mp hj').resolve_left ja))
    refine ⟨k,v,?_⟩
    intro T ht jt
    have pk : gap (clip (edges (dropRow p g) σ) f) (insert i T) = 1 := by
      by_cases it : i ∈ T
      · rwa [insert_eq_of_mem it]
      have sub : nb (clip (edges (dropRow p g) σ) f) (insert i T) ⊆
          insert a (nb (clip (edges (dropRow p g) σ) f) T) := by
        intro b hb
        obtain ⟨r,hr,rb⟩ := mem_biUnion.mp hb
        rcases mem_insert.mp hr with ri | rt
        · subst r
          obtain ⟨X,hX,vX⟩ := (mem_edges (dropRow p g)).mp (mem_erase.mp rb).2
          have bi : b ∈ edges p σ i := (mem_edges p).mpr ⟨X,hX,vX.2⟩
          rw [sole] at bi
          exact mem_insert.mpr (Or.inl (mem_singleton.mp bi))
        exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨r,rt,rb⟩))
      have le := (card_le_card sub).trans (card_insert_le _ _)
      have b := cap (insert i T)
      unfold gap at ht b ⊢
      rw [card_insert_of_notMem it] at b ⊢
      omega
    obtain ⟨pk',eq⟩ := keep (insert i T) (singleton_subset_iff.mpr (mem_insert_self _ _)) pk
    have ju : j ∈ nb (clip (edges (dropRow p g) τ) f) (insert i T) := by
      rw [eq]
      exact E3130.mono _ (subset_insert _ _) jt
    exact (mem_insert.mp (ok _ pk' ju)).resolve_left ki

end CutSwitch

namespace CutSwitch
open Finset CutPack E3130
open BDel (near balanced self_near)
variable {n m : ℕ}

/-- Follow the two slots until the first loss of a forced lower cut.
The other slot cannot acquire an upper hit while the first retains a lower hit. -/
lemma first_low {σ : Menu n m} {a f : Fin n} (bal : balanced σ) (_af : a ≠ f)
    (H Q : Finset (Fin m) → Prop) (inc : ∀ X, H X → Q X)
    (hi : ∀ X, near (bundle_of σ a) X → Q X)
    (lo : ∀ X, near (bundle_of σ f) X → ¬Q X)
    (block : ∀ τ : Menu n m, balanced τ →
      (∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) →
      (∃ X, near (bundle_of τ a) X ∧ H X) →
      (∃ X, near (bundle_of τ a) X ∧ ¬H X) →
      (∀ X, near (bundle_of τ a) X → Q X) ∧
      (∀ X, near (bundle_of τ f) X → ¬Q X)) :
    ∃ τ : Menu n m, balanced τ ∧
      (∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) ∧
      (∃ X, near (bundle_of τ a) X ∧ Q X) ∧
      (∃ X, near (bundle_of τ a) X ∧ ¬Q X) ∧
      (∀ X, near (bundle_of τ a) X → ¬H X) ∧
      (∀ X, near (bundle_of τ f) X → ¬H X) := by
  classical
  let I : Finset (Fin n) := {a,f}
  have ha : a ∈ I := by simp [I]
  have hf : f ∈ I := by simp [I]
  have fixed {τ : Menu n m} (u : BitWalk.Walk I σ τ) (j : Fin n)
      (ja : j ≠ a) (jf : j ≠ f) : bundle_of τ j = bundle_of σ j :=
    BitWalk.still u (by simp [I,ja,jf])
  by_contra never
  have advance {ρ τ : Menu n m} (u : BitWalk.Walk I σ ρ) (s : BitWalk.Step I ρ τ)
      (old : (∀ X, near (bundle_of ρ a) X → Q X) ∧
        (∀ X, near (bundle_of ρ f) X → ¬H X)) :
      (∀ X, near (bundle_of τ a) X → Q X) ∧
        (∀ X, near (bundle_of τ f) X → ¬H X) := by
    have off := fixed (u.tail s)
    obtain ⟨A,Aρ,Aτ⟩ := s.2.2.2 a
    obtain ⟨F,Fρ,Fτ⟩ := s.2.2.2 f
    have qa := old.1 A Aρ
    have nf := old.2 F Fρ
    have free (X) (hx : near (bundle_of τ f) X) (pos : H X) : False := by
      let π : Menu n m := fun x => (Equiv.swap a f).symm (τ x)
      have e (j) : bundle_of π j = bundle_of τ (Equiv.swap a f j) :=
        BitWalk.swapped τ a f j
      have bp : balanced π := by
        intro i j
        rw [e,e]
        exact s.2.1 _ _
      have same (j) (ja : j ≠ a) (jf : j ≠ f) : bundle_of π j = bundle_of σ j := by
        rw [e,Equiv.swap_apply_of_ne_of_ne ja jf]
        exact off j ja jf
      have ea : bundle_of π a = bundle_of τ f := by rw [e,Equiv.swap_apply_left]
      have ef : bundle_of π f = bundle_of τ a := by rw [e,Equiv.swap_apply_right]
      have deny := (block π bp same ⟨X,ea.symm ▸ hx,pos⟩ ⟨F,ea.symm ▸ Fτ,nf⟩).2
      exact deny A (ef.symm ▸ Aτ) qa
    refine ⟨?_,free⟩
    intro Y hy
    by_contra neg
    have ny : ¬H Y := fun h => neg (inc Y h)
    have empty (X) (hx : near (bundle_of τ a) X) (pos : H X) : False :=
      neg ((block τ s.2.1 off ⟨X,hx,pos⟩ ⟨Y,hy,ny⟩).1 Y hy)
    exact never ⟨τ,s.2.1,off,⟨A,Aτ,qa⟩,⟨Y,hy,neg⟩,empty,free⟩
  have carry (τ : Menu n m) (u : BitWalk.Walk I σ τ) :
      (∀ X, near (bundle_of τ a) X → Q X) ∧
        (∀ X, near (bundle_of τ f) X → ¬H X) := by
    induction u with
    | refl => exact ⟨hi,fun X hx pos => lo X hx (inc X pos)⟩
    | tail u s ih => exact advance u s ih
  have forced := (carry _ (BitWalk.swap_path bal ha hf)).1
  rw [BitWalk.swapped,Equiv.swap_apply_left] at forced
  exact lo _ (self_near _) (forced _ (self_near _))

end CutSwitch


open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m : ℕ} {p : Tests n m} {σ τ : Menu n m} {g h f a i : Fin n}

lemma sub_jbill (cap : Cap (clip (edges (dropRow p g) σ) f) 1) :
    cost (dropRow p g) σ f 1 ⊆ bill p g σ f := by
  rw [identical cap]
  intro j hj
  obtain ⟨jf,hot⟩ := (cost_iff _).mp hj
  refine (cost_iff _).mpr ⟨jf,fun X hx => ?_⟩
  obtain ⟨i,⟨ig,hx⟩,ok⟩ := hot X hx
  refine ⟨i,hx,fun T ht jt => ?_⟩
  obtain ⟨pk,eq⟩ := weak_peak cap ht
  apply ok T pk
  rwa [eq]

lemma paid_eq (od : Opt p (dropRow p g) g 1) (bal : balanced σ)
    (cap : Cap (clip (edges (dropRow p g) σ) f) 1)
    (sub : bill p g σ f ⊆ {a}) : bill p g σ f = {a} :=
  eq_of_subset_of_card_le sub (by rw [card_singleton]; exact od.2 σ f bal cap)

lemma weak_at (cap : Cap (clip (edges (dropRow p g) σ) f) 1)
    (keyi : key (clip (edges (dropRow p g) σ) f) 1 i a)
    (touch : ∀ T, gap (clip (edges p σ) f) T = 1 → a ∈ nb (clip (edges p σ) f) T) :
    ∀ T, gap (clip (edges p σ) f) T = 1 → i ∈ T := by
  intro T ht
  obtain ⟨pk,eq⟩ := weak_peak cap ht
  apply keyi T pk
  rw [eq]
  exact touch T ht


lemma no_other (od : Opt p (dropRow p g) g 1) (bad : ¬Goal p g h)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    (ig : i ≠ g) (ki : key (clip (edges (dropRow p g) σ) f) 1 i a) : i = h := by
  by_contra ih
  have bal := best.1
  have cap := best.2.1
  have all := weak_at cap ki (one_touch bad ne incl best charge)
  have hit := one_pred bad ne incl best charge ih all
  obtain ⟨paid,fo⟩ := one_force bad ne incl best charge ig ih hit ki
  have af := ((cost_iff _).mp paid).1
  obtain ⟨D,hd,mn⟩ := smallest (restore cap) (peak_or_full (restore cap) (must_miss bad ne incl best))
  have id := all D ((same (restore cap) hd (Subset.refl _)).trans hd)
  have lo : ∀ C, near (bundle_of σ f) C → ¬ p i C :=
    fun C hc hC => avoids (restore cap) hd ((accept p).mpr ⟨C,hc,i,id,hC⟩)
  obtain ⟨X,hx,sz,⟨Y,hy,yes⟩,Z,hz,no⟩ := boundary (bundle_of σ a) (bundle_of σ f)
    (p i) (bal a f) (bal f a) fo lo
  obtain ⟨τ,tx,off,sizes⟩ := rearrange σ af X hx sz
  have bt : balanced τ := by
    intro j k
    rw [sizes,sizes]
    exact bal j k
  have hit' : a ∈ edges p τ i := (mem_edges _).mpr ⟨Y,by rwa [tx],yes⟩
  obtain ⟨ct,ki',sub,_,_⟩ := retain_one cap af ig hit ki all off hit'
  have ch := paid_eq od bt ct (show bill p g τ f ⊆ {a} by simpa [charge] using sub)
  have t : Final p (dropRow p g) g 1 τ f := by
    refine ⟨bt,ct,by rw [ch,card_singleton],fun π b c le => ?_⟩
    have w := card_le_card (sub_jbill ct)
    have q := card_pos.mpr (show (cost (dropRow p g) σ f 1).Nonempty from ⟨a,paid⟩)
    have := best.2.2.2 π b c le
    rw [ch,card_singleton] at w
    omega
  exact no ((one_force bad ne incl t ch ig ih hit' ki').2 Z (by rwa [tx]))


lemma sole (od : Opt p (dropRow p g) g 1) (bad : ¬Goal p g h)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a}) :
    edges p σ h = {a} ∧ key (clip (edges (dropRow p g) σ) f) 1 h a := by
  classical
  let J := clip (edges (dropRow p g) σ) f
  have cap : Cap J 1 := best.2.1
  have hit := one_touch bad ne incl best charge
  have full := restore cap
  obtain ⟨D,hd,mn⟩ := smallest full (peak_or_full full (must_miss bad ne incl best))
  have hd' := (same full hd (Subset.refl _)).trans hd
  obtain ⟨dj,eq⟩ := weak_peak cap hd'
  have da : a ∈ nb J D := by rw [show nb J D = _ from eq]; exact hit D hd'
  let F := univ.filter fun S => gap J S = 1 ∧ a ∈ nb J S
  obtain ⟨S,hs,min⟩ := exists_min_image F card ⟨D,mem_filter.mpr ⟨mem_univ _,dj,da⟩⟩
  obtain ⟨sp,sa⟩ := (mem_filter.mp hs).2
  have gate (i) (is : i ∈ S) : key J 1 i a := by
    intro T ht at'
    have mem : a ∈ nb J (S ∩ T) := by rw [← interNb cap sp ht]; exact mem_inter.mpr ⟨sa,at'⟩
    have e := eq_of_subset_of_card_le inter_subset_left
      (min (S ∩ T) (mem_filter.mpr ⟨mem_univ _,(unionEq cap sp ht).2,mem⟩))
    exact (mem_inter.mp (show i ∈ S ∩ T by rw [e]; exact is)).2
  have rest (i) (is : i ∈ S) (ig : i ≠ g) : i = h := no_other od bad ne incl best charge ig (gate i is)
  obtain ⟨i,is,ij⟩ := mem_biUnion.mp sa
  obtain ⟨af,hit'⟩ := mem_erase.mp ij
  obtain ⟨C,hc,ig,pC⟩ := (mem_edges _).mp hit'
  have e := rest i is ig
  subst i
  have keyh := gate h is
  have hdmem := weak_at cap keyh hit D hd'
  have sz : S.card ≤ 2 := by
    apply le_trans (card_le_card (show S ⊆ {g,h} by
      intro i hi
      by_cases ig : i = g
      · simp [ig]
      simp [rest i hi ig]))
    exact (card_insert_le _ _).trans (by simp)
  have nb' : nb J S = {a} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr sa)
    rw [card_singleton]
    unfold gap at sp
    omega
  refine ⟨?_,keyh⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr ((mem_edges _).mpr ⟨C,hc,pC⟩))
  intro j hj
  have jf : j ≠ f := fun e => avoids full hd (mem_biUnion.mpr ⟨h,hdmem,e ▸ hj⟩)
  obtain ⟨X,hx,yes⟩ := (mem_edges _).mp hj
  rw [← nb']
  exact mem_biUnion.mpr ⟨h,is,mem_erase.mpr ⟨jf,(mem_edges _).mpr ⟨X,hx,ne.symm,yes⟩⟩⟩


lemma low_high (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C) (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    {D : Finset (Fin n)} (hd : gap (edges p σ) D = 1) :
    (∀ X, near (bundle_of σ a) X → Hit p D X) ∧ (∀ X, near (bundle_of σ f) X → ¬Hit p D X) := by
  have bound := restore best.2.1
  have pk := (same bound hd (Subset.refl _)).trans hd
  constructor
  · intro X hx
    obtain ⟨af,fo⟩ := bill_iff.mp (show a ∈ bill p g σ f by simp [charge])
    obtain ⟨i,hi,ki⟩ := fo X hx
    have ja := one_touch bad ne incl best charge D pk
    exact ⟨i,ki D pk (weak_member best.2.1 pk) ja,hi⟩
  exact fun X hx ht => avoids bound hd ((accept p).mpr ⟨X,hx,ht⟩)


lemma no_pair (od : Opt p (dropRow p g) g 1) (bad : ¬Goal p g h)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    {D : Finset (Fin n)} (hd : gap (edges p σ) D = 1)
    (mn : ∀ π, Final p (dropRow p g) g 1 π f → ∀ T, gap (edges p π) T = 1 → D.card ≤ T.card)
    (τ : Menu n m) (bt : balanced τ)
    (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
    (yes : ∃ X, near (bundle_of τ a) X ∧ p h X) (no : ∃ X, near (bundle_of τ a) X ∧ ¬p h X) :
    (∀ X, near (bundle_of τ a) X → Hit p D X) ∧ (∀ X, near (bundle_of τ f) X → ¬Hit p D X) := by
  obtain ⟨one,ki⟩ := sole od bad ne incl best charge
  have af := (bill_iff.mp (show a ∈ bill p g σ f by simp [charge])).1
  have cap := best.2.1
  have all := weak_at cap ki (one_touch bad ne incl best charge)
  have prev : a ∈ edges p σ h := by simp [one]
  obtain ⟨ct,_,sub,costsub,keep⟩ := retain_one cap af ne.symm prev ki all off ((mem_edges _).mpr yes)
  have ch := paid_eq od bt ct (show bill p g τ f ⊆ {a} by simpa [charge] using sub)
  have small : edges p τ h ⊆ {a,f} := by
    intro j hj
    by_contra miss
    simp only [mem_insert,mem_singleton,not_or] at miss
    obtain ⟨X,hx,hit⟩ := (mem_edges _).mp hj
    rw [off j miss.1 miss.2] at hx
    exact miss.1 (mem_singleton.mp (one ▸ ((mem_edges p (σ := σ) (a := j) (i := h)).mpr ⟨X,hx,hit⟩)))
  have gate : nb (clip (edges (dropRow p g) τ) f) {g,h} = {a} := by
    apply Subset.antisymm
    · intro j hj
      obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
      obtain ⟨jf,y⟩ := mem_erase.mp ij
      obtain ⟨C,hc,ig,v⟩ := (mem_edges _).mp y
      have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ig)
      subst i
      have jj := small ((mem_edges _).mpr ⟨C,hc,v⟩)
      exact mem_singleton.mpr ((mem_insert.mp jj).resolve_right (by simpa using jf))
    apply singleton_subset_iff.mpr
    obtain ⟨X,hx,hH⟩ := yes
    exact mem_biUnion.mpr ⟨h,by simp,mem_erase.mpr ⟨af,(mem_edges _).mpr ⟨X,hx,ne.symm,hH⟩⟩⟩
  have unpaid : a ∉ cost (dropRow p g) τ f 1 := by
    intro cost
    obtain ⟨X,hX,hno⟩ := no
    obtain ⟨i,⟨ig,v⟩,key⟩ := ((cost_iff _).mp cost).2 X hX
    have eq : gap (clip (edges (dropRow p g) τ) f) {g,h} = 1 := by simp [gap,gate,ne]
    have iH := key _ eq (show a ∈ _ by rw [gate]; simp)
    have ih := mem_singleton.mp ((mem_insert.mp iH).resolve_left ig)
    exact hno (ih ▸ v)
  have newbest : Final p (dropRow p g) g 1 τ f := by
    refine ⟨bt,ct,by rw [ch,card_singleton],fun π b c le => ?_⟩
    apply le_trans _ (best.2.2.2 π b c le)
    exact card_le_card fun j hj => (mem_insert.mp (costsub one small hj)).resolve_left
      (fun e => unpaid (e ▸ hj))
  obtain ⟨E,he,below⟩ := smallest (restore ct) (peak_or_full (restore ct) (must_miss bad ne incl newbest))
  have subD := below D (keep D ((same (restore cap) hd (Subset.refl _)).trans hd)).1
  have eq := eq_of_subset_of_card_le subD (mn τ newbest E he)
  rw [eq] at he
  exact low_high bad ne incl newbest ch he


lemma clear (od : Opt p (dropRow p g) g 1) (bad : ¬Goal p g h)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g 1 σ f) (charge : bill p g σ f = {a})
    {D : Finset (Fin n)} (hd : gap (edges p σ) D = 1)
    (mn : ∀ π, Final p (dropRow p g) g 1 π f → ∀ T, gap (edges p π) T = 1 → D.card ≤ T.card) :
    False := by
  classical
  have cap := restore best.2.1
  have pk := (same cap hd (Subset.refl _)).trans hd
  obtain ⟨one,kh⟩ := sole od bad ne incl best charge
  have touch := one_touch bad ne incl best charge
  have af := (bill_iff.mp (show a ∈ bill p g σ f by simp [charge])).1
  have hD := weak_at best.2.1 kh touch D pk
  obtain ⟨hi,lo⟩ := low_high bad ne incl best charge hd
  obtain ⟨τ,bt,off,yes,⟨C,hc,neg⟩,na,nf⟩ := first_low best.1 af (p h) (Hit p D)
    (fun X hx => ⟨h,hD,hx⟩) hi lo (no_pair od bad ne incl best charge hd mn)
  have useD (T) (ht : gap (clip (edges p σ) f) T = 1) : D ⊆ T := by
    have hdt := (unionEq cap pk ht).2
    rw [same cap hd inter_subset_left] at hdt
    have eq := eq_of_subset_of_card_le inter_subset_left (mn σ best _ hdt)
    exact (show D ⊆ D ∩ T by rw [eq]).trans inter_subset_right
  have fix (i j) (ja : j ≠ a) : j ∈ clip (edges p τ) f i ↔ j ∈ clip (edges p σ) f i := by
    by_cases jf : j = f
    · simp [clip,jf]
    simp only [clip,mem_erase,mem_edges,off j ja jf]
  have aj : a ∈ nb (clip (edges p τ) f) D := by
    rw [clip_nb]
    exact mem_erase.mpr ⟨af,(accept _).mpr yes⟩
  obtain ⟨ct,keep⟩ := retain cap (touch D pk) aj fix (fun T ht _ => useD T ht)
  have free : bill p g τ f = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨jf,hot⟩ := bill_iff.mp hj
    by_cases ja : j = a
    · subst j
      obtain ⟨i,pos,key⟩ := hot C hc
      exact neg ⟨i,key D (keep D (Subset.refl _) pk).1 (weak_member best.2.1 pk) aj,pos⟩
    have prev : j ∈ bill p g σ f := by
      rw [off _ ja jf] at hot
      refine bill_iff.mpr ⟨jf,fun X hX => ?_⟩
      obtain ⟨i,pos,key⟩ := hot X hX
      refine ⟨i,pos,fun T ht gt jt => ?_⟩
      obtain ⟨e,q⟩ := keep T (useD T ht) ht
      exact key T e gt (by rwa [q])
    exact ja (mem_singleton.mp (charge ▸ prev))
  have clean : cost p τ f 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨jf,hot⟩ := (cost_iff _).mp hj
    have mem : j ∈ bill p g τ f := by
      refine bill_iff.mpr ⟨jf,fun X hX => ?_⟩
      obtain ⟨i,pos,key⟩ := hot X hX
      exact ⟨i,pos,fun T ht _ jt => key T ht jt⟩
    simp [free] at mem
  have full := must_full bad (show Final p p g 0 τ f from
    ⟨bt,ct,by simp [free],fun _ _ _ _ => by simp [clean]⟩)
  have miss : nb (edges p τ) {h} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨i,ih,ij⟩ := mem_biUnion.mp hj
    have eq := mem_singleton.mp ih
    subst i
    obtain ⟨X,hx,hit⟩ := (mem_edges _).mp ij
    by_cases ja : j = a
    · exact na X (ja ▸ hx) hit
    by_cases jf : j = f
    · exact nf X (jf ▸ hx) hit
    rw [off j ja jf] at hx
    exact ja (mem_singleton.mp (one ▸ ((mem_edges p (σ := σ) (a := j) (i := h)).mpr ⟨X,hx,hit⟩)))
  have contra := full {h}
  simp [gap,miss] at contra

end CutSwitch

open CutSwitch

theorem balanced_nested_cut_one {n m : ℕ} (p : Tests n m) (g h : Fin n)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C) (od : Opt p (dropRow p g) g 1) :
    ∃ (σ : Menu n m) (B : Fin n → Finset (Fin m)), balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ S : Finset (Fin n), S.Nonempty → (g ∉ S ∨ h ∉ S) →
        (∀ i ∈ S, active p B i) → S.card < (nb (edges p σ) S).card := by
  classical
  change Goal p g h
  by_contra bad
  obtain ⟨σ,f,best⟩ := choose_best od
  obtain ⟨D,hd⟩ := peak_or_full (restore best.2.1) (must_miss bad ne incl best)
  let W := (univ : Finset (Menu n m × Finset (Fin n))).filter fun z =>
    Final p (dropRow p g) g 1 z.1 f ∧ gap (edges p z.1) z.2 = 1
  obtain ⟨⟨π,T⟩,w,mn⟩ := exists_min_image W (fun z => z.2.card)
    ⟨(σ,D),mem_filter.mpr ⟨mem_univ _,best,hd⟩⟩
  have m : Final p (dropRow p g) g 1 π f ∧ gap (edges p π) T = 1 := (mem_filter.mp w).2
  obtain ⟨a,ha⟩ := card_eq_one.mp m.1.2.2.1
  exact CutSwitch.clear od bad ne incl m.1 ha m.2
    fun τ bt U hu => mn (τ,U) (mem_filter.mpr ⟨mem_univ _,bt,hu⟩)
