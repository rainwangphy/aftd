import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutGap
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutOne
import AFTD.Kb.GameTheoryEconomics.BalancedBitTwoChoices
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_nested_cut_packing

Topic: fair_division   Node: faaab34e606a

Provenance: helper lemma. OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the two-minimum, marked-tight-set argument in the campaign notes marked.md on the first saturated family of cuts. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

Given n predicates on subsets of m items with two distinct indices g and h such that h implies g, there is a complete balanced partition into n slots and one remainder per slot obtained by deleting at most one item. Any nonempty family of predicates that omits at least one of g and h and whose members are each true on some selected remainder has strictly more neighboring slots than predicates. A slot is a neighbor if some member can be made true there by deleting at most one item, possibly a different deletion from the selected one.
-/

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m : ℕ}

structure Atom (p : Tests n m) (g h : Fin n) (σ : Menu n m) (f a : Fin n)
    (S : Finset (Fin n)) : Prop where
  ng : g ∉ S
  nh : h ∉ S
  non : S.Nonempty
  tight : (nb (clip (clip (edges p σ) f) a) S).card = S.card
  atom : ∀ T, T ⊆ S → T.Nonempty → (nb (clip (clip (edges p σ) f) a) T).card ≤ T.card → T = S

def Marked (p : Tests n m) (g h : Fin n) (σ : Menu n m) (f a : Fin n)
    (S : Finset (Fin n)) : Prop :=
  Atom p g h σ f a S ∧ ∃ j ∈ nb (clip (clip (edges p σ) f) a) S,
    ∀ X, near (bundle_of σ j) X → Hit p S X
end CutSwitch

namespace CutSwitch
variable {n m : ℕ}
noncomputable abbrev KK (p : Tests n m) (σ : Menu n m) (f : Fin n) := clip (edges p σ) f
noncomputable abbrev JJ (p : Tests n m) (g : Fin n) (σ : Menu n m) (f : Fin n) := clip (edges (dropRow p g) σ) f
noncomputable abbrev UU (p : Tests n m) (σ : Menu n m) (f a : Fin n) := clip (clip (edges p σ) f) a

structure Core (p : Tests n m) (g h : Fin n) (σ : Menu n m) (f a : Fin n)
    (D : Finset (Fin n)) : Prop where
  cap : Cap (JJ p g σ f) 1
  ne : g ≠ h
  af : a ≠ f
  sole : edges p σ h = {a}
  pk : gap (edges p σ) D = 1
  small : ∀ T, gap (KK p σ f) T = 1 → D ⊆ T
  gd : g ∈ D
  hd : h ∈ D

structure Top (p : Tests n m) (g h : Fin n) (d : ℕ) (σ : Menu n m) (f a : Fin n)
    (D : Finset (Fin n)) : Prop extends Core p g h σ f a D where
  best : Final p (dropRow p g) g d σ f
  cheap : a ∉ cost (dropRow p g) σ f 1

end CutSwitch

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near)

namespace CutSwitch
variable {n m : ℕ}

lemma core_strict {p : Tests n m} {σ : Menu n m} {f : Fin n}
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

variable {p : Tests n m} {σ : Menu n m} {g h f : Fin n} {d : ℕ}

lemma core_active (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g d σ f) (B : Fin n → Finset (Fin m))
    (bnear : ∀ j, near (bundle_of σ j) (B j))
    (free : ∀ j, j ≠ f → j ∉ cost (dropRow p g) σ f 1 →
      ¬ Eligible (dropRow p g) σ f 1 j (B j))
    (i : Fin n) (ih : i ≠ h) (mem : ∀ T, gap (clip (edges p σ) f) T = 1 → i ∈ T) :
    active p B i := by
  classical
  obtain ⟨bal,cap,e,mn⟩ := best
  have bound := restore cap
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
  have strictB := core_strict bal cap root stuck bnear free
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
  have pi := mem (insert h S) ((same bound pk (Subset.refl _)).trans pk)
  exact act i ((mem_insert.mp pi).resolve_left ih)

lemma core_low (q : Tests n m) (ρ : Menu n m) (b : Fin n) :
    ∃ B : Fin n → Finset (Fin m), (∀ j, near (bundle_of ρ j) (B j)) ∧
      ∀ j, j ≠ b → j ∉ cost q ρ b 1 → ¬ Eligible q ρ b 1 j (B j) := by
  classical
  have pick (j : Fin n) : ∃ C, near (bundle_of ρ j) C ∧
      (j ≠ b → j ∉ cost q ρ b 1 → ¬ Eligible q ρ b 1 j C) := by
    by_cases h : j ≠ b ∧ j ∉ cost q ρ b 1
    · by_contra! fail
      exact h.2 ((cost_iff q).mpr ⟨h.1,fun C hc => (fail C hc).2.2⟩)
    exact ⟨_,self_near _,fun jb nc => (h ⟨jb,nc⟩).elim⟩
  choose B bnear free using pick
  exact ⟨B,bnear,free⟩

lemma core_sole (bad : ¬Goal p g h) (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (best : Final p (dropRow p g) g d σ f) :
    ∃ a, edges p σ h = {a} ∧ a ≠ f ∧ a ∉ cost (dropRow p g) σ f 1 := by
  classical
  let J := clip (edges (dropRow p g) σ) f
  have cap := best.2.1
  have full := restore cap
  obtain ⟨B,bnear,free⟩ := core_low (dropRow p g) σ f
  have act := core_active bad ne incl best B bnear free
  obtain ⟨D,hd,mn⟩ := smallest full (peak_or_full full (must_miss bad ne incl best))
  have hd' := (same full hd (Subset.refl _)).trans hd
  obtain ⟨dj,eq⟩ := weak_peak cap hd'
  obtain ⟨b,pb⟩ := act g ne (fun T ht => weak_member cap ht)
  have bd : b ∈ nb (edges p σ) D :=
    mem_biUnion.mpr ⟨g,weak_member cap hd',(mem_edges p).mpr ⟨_,bnear b,pb⟩⟩
  have bj : b ∈ nb J D := by
    rw [show nb J D = _ from eq,clip_nb]
    exact mem_erase.mpr ⟨fun e => avoids full hd (e ▸ bd),bd⟩
  let F := D.powerset.filter fun S => gap J S = 1 ∧ (nb J S).Nonempty
  obtain ⟨S,hs,min⟩ := exists_min_image F card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),dj,⟨b,bj⟩⟩⟩
  obtain ⟨sd,sp,⟨a,sa⟩⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp sd
  have nbf : f ∉ nb (edges (dropRow p g) σ) S := by
    intro hit
    obtain ⟨C,hC,i,hi,_,v⟩ := (accept (dropRow p g)).mp hit
    exact avoids full hd ((accept p).mpr ⟨C,hC,i,sub hi,v⟩)
  have eqS : nb J S = nb (edges (dropRow p g) σ) S := by
    unfold J
    rw [clip_nb,erase_eq_of_notMem nbf]
  have touch (j : Fin n) (sj : j ∈ nb J S) (T : Finset (Fin n)) (ht : gap J T = 1)
      (jt : j ∈ nb J T) : S ⊆ T := by
    have mem : j ∈ nb J (S ∩ T) := by
      rw [← interNb cap sp ht]
      exact mem_inter.mpr ⟨sj,jt⟩
    have int : S ∩ T ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (inter_subset_left.trans sub),(unionEq cap sp ht).2,⟨j,mem⟩⟩
    have e := eq_of_subset_of_card_le inter_subset_left (min (S ∩ T) int)
    exact (show S ⊆ S ∩ T by rw [e]).trans inter_subset_right
  have blk : Block (edges (dropRow p g) σ) f 1 S := by
    refine ⟨?_,fun i si j ij T ht jt => ?_⟩
    · unfold gap
      rw [← eqS]
      exact sp
    have sj : j ∈ nb J S := by rw [eqS]; exact mem_biUnion.mpr ⟨i,si,ij⟩
    exact touch j sj T ht jt si
  have unpaid (j : Fin n) (sj : j ∈ nb J S) : j ∉ cost (dropRow p g) σ f 1 := by
    intro paid
    have old : j ∈ nb (edges (dropRow p g) σ) S := by rw [← eqS]; exact sj
    obtain ⟨τ,bt,ct,ch⟩ := cool_step best.1 cap blk old (touch j sj) paid
    exact ch.lower.not_ge (best.2.2.2 τ bt ct ((forget cap ch).trans best.2.2.1.le))
  have rest (i) (si : i ∈ S) (ig : i ≠ g) : i = h := by
    by_contra ih
    obtain ⟨j,v⟩ := act i ih (fun T ht => mn T ht (sub si))
    have hit : j ∈ edges (dropRow p g) σ i := (mem_edges _).mpr ⟨_,bnear j,ig,v⟩
    have old : j ∈ nb (edges (dropRow p g) σ) S := mem_biUnion.mpr ⟨i,si,hit⟩
    have jf : j ≠ f := fun e => nbf (e ▸ old)
    have sj : j ∈ nb J S := by rw [eqS]; exact old
    exact free j jf (unpaid j sj) ⟨i,⟨ig,v⟩,blk.2 i si j hit⟩
  obtain ⟨i,si,ij⟩ := mem_biUnion.mp sa
  obtain ⟨af,hit'⟩ := mem_erase.mp ij
  obtain ⟨C,hc,ig,pC⟩ := (mem_edges (dropRow p g)).mp hit'
  have e := rest i si ig
  subst i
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
  refine ⟨a,?_,af,unpaid a sa⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr ((mem_edges p).mpr ⟨C,hc,pC⟩))
  intro j hj
  obtain ⟨X,hx,yes⟩ := (mem_edges p).mp hj
  rw [← nb',eqS]
  exact mem_biUnion.mpr ⟨h,si,(mem_edges _).mpr ⟨X,hx,ne.symm,yes⟩⟩

end CutSwitch

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m d : ℕ} {p : Tests n m} {g h a f j i : Fin n}
  {σ τ : Menu n m} {D S T R : Finset (Fin n)}

lemma Core.clipped (r : Core p g h σ f a D) : gap (KK p σ f) D = 1 :=
  (same (restore r.cap) r.pk (Subset.refl _)).trans r.pk

lemma Core.ah (r : Core p g h σ f a D) : a ∈ KK p σ f h :=
  mem_erase.mpr ⟨r.af,by rw [r.sole]; simp⟩

lemma Core.da (r : Core p g h σ f a D) : a ∈ nb (KK p σ f) D :=
  mem_biUnion.mpr ⟨h,r.hd,r.ah⟩

lemma Core.clear_f (r : Core p g h σ f a D) : ∀ X, near (bundle_of σ f) X → ¬Hit p D X :=
  fun X hx ht => avoids (restore r.cap) r.pk ((accept p).mpr ⟨X,hx,ht⟩)

lemma j_edge {b : Fin n} : b ∈ JJ p g σ f i ↔ i ≠ g ∧ b ∈ KK p σ f i := by
  simp only [JJ,KK,clip,mem_erase,mem_edges,dropRow]
  constructor
  · rintro ⟨bf,X,hx,ig,pos⟩
    exact ⟨ig,bf,X,hx,pos⟩
  rintro ⟨ig,bf,X,hx,pos⟩
  exact ⟨bf,X,hx,ig,pos⟩

lemma j_u {b : Fin n} (ng : g ∉ S) (ba : b ≠ a) :
    b ∈ nb (JJ p g σ f) S ↔ b ∈ nb (UU p σ f a) S := by
  rw [UU,clip_nb _ a S,mem_erase,and_iff_right ba]
  constructor
  · exact fun h => weak_sub p σ g f S h
  intro hb
  obtain ⟨i,is,ib⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨i,is,j_edge.mpr ⟨fun e => ng (e ▸ is),ib⟩⟩

lemma Core.pad_nb (r : Core p g h σ f a D) (S : Finset (Fin n)) (ng : g ∉ S) :
    nb (JJ p g σ f) (insert g (insert h S)) = insert a (nb (UU p σ f a) S) := by
  ext b
  by_cases ba : b = a
  · subst b
    exact iff_of_true (mem_biUnion.mpr ⟨h,by simp,j_edge.mpr ⟨r.ne.symm,r.ah⟩⟩) (by simp)
  rw [mem_insert,or_iff_right ba,← j_u ng ba]
  refine ⟨fun hb => ?_,fun hb => E3130.mono (JJ p g σ f) ((subset_insert h S).trans (subset_insert g _)) hb⟩
  obtain ⟨i,hi,ib⟩ := mem_biUnion.mp hb
  have ih : i ≠ h := by
    intro e
    subst i
    have q := (mem_erase.mp (j_edge.mp ib).2).2
    rw [r.sole] at q
    exact ba (mem_singleton.mp q)
  exact mem_biUnion.mpr ⟨i,(mem_insert.mp ((mem_insert.mp hi).resolve_left
    (j_edge.mp ib).1)).resolve_left ih,ib⟩

lemma Core.pad_gap (r : Core p g h σ f a D) (ng : g ∉ S) (nh : h ∉ S) :
    gap (JJ p g σ f) (insert g (insert h S)) = gap (UU p σ f a) S + 1 := by
  have no : a ∉ nb (UU p σ f a) S := by rw [UU,clip_nb]; simp
  have nope : g ∉ insert h S := by simp [ng,r.ne]
  unfold gap
  rw [r.pad_nb _ ng,card_insert_of_notMem nope,card_insert_of_notMem nh,card_insert_of_notMem no]
  omega

lemma Core.u_bound (r : Core p g h σ f a D) (T : Finset (Fin n)) (ng : g ∉ T) (nh : h ∉ T) :
    T.card ≤ (nb (UU p σ f a) T).card := by
  have c := r.cap (insert g (insert h T))
  rw [r.pad_gap ng nh] at c
  unfold gap at c
  omega

lemma Core.u_tight (r : Core p g h σ f a D) :
    (nb (UU p σ f a) ((D.erase g).erase h)).card = ((D.erase g).erase h).card := by
  have eq : insert g (insert h ((D.erase g).erase h)) = D := by
    rw [insert_erase (mem_erase.mpr ⟨r.ne.symm,r.hd⟩),insert_erase r.gd]
  have pk := r.pad_gap (S := (D.erase g).erase h) (by simp) (by simp)
  rw [eq,(weak_peak r.cap r.clipped).1] at pk
  unfold gap at pk
  omega

lemma Atom.pad (s : Atom p g h σ f a S) (r : Core p g h σ f a D) :
    gap (JJ p g σ f) (insert g (insert h S)) = 1 := by
  rw [r.pad_gap s.ng s.nh]
  simp [gap,s.tight]

lemma Atom.inside (s : Atom p g h σ f a S) (r : Core p g h σ f a D)
    (jS : j ∈ nb (UU p σ f a) S) (pk : gap (JJ p g σ f) T = 1)
    (jT : j ∈ nb (JJ p g σ f) T) : S ⊆ T := by
  have ins : j ∈ nb (JJ p g σ f) (insert g (insert h S)) := by
    rw [r.pad_nb _ s.ng]
    exact mem_insert_of_mem jS
  have ex : j ∈ nb (JJ p g σ f) (insert g (insert h S) ∩ T) := by
    rw [← interNb r.cap (s.pad r) pk]
    exact mem_inter.mpr ⟨ins,jT⟩
  have ja : j ≠ a := by rw [UU,clip_nb] at jS; exact (mem_erase.mp jS).1
  obtain ⟨i,hi,ij⟩ := mem_biUnion.mp ex
  obtain ⟨ip,it⟩ := mem_inter.mp hi
  have ih : i ≠ h := by
    intro e
    subst i
    have q := (mem_erase.mp (j_edge.mp ij).2).2
    rw [r.sole] at q
    exact ja (mem_singleton.mp q)
  have is := (mem_insert.mp ((mem_insert.mp ip).resolve_left (j_edge.mp ij).1)).resolve_left ih
  have plus : gap (JJ p g σ f) (insert g (insert h (S ∩ T))) = 1 := by
    have hd := (unionEq r.cap (s.pad r) pk).2
    have dh : gap (JJ p g σ f) (insert g (insert h ∅)) = 1 := by
      rw [r.pad_gap (by simp) (by simp)]
      simp [gap,nb]
    have e : (insert g (insert h S) ∩ T) ∪ insert g (insert h ∅) =
        insert g (insert h (S ∩ T)) := by ext; simp; tauto
    rw [← e]
    exact (unionEq r.cap hd dh).1
  rw [r.pad_gap (fun h => s.ng (mem_inter.mp h).1) (fun h => s.nh (mem_inter.mp h).1)] at plus
  have eq := s.atom _ inter_subset_left ⟨i,mem_inter.mpr ⟨is,it⟩⟩ (by unfold gap UU at plus; omega)
  exact (show S ⊆ S ∩ T by rw [eq]).trans inter_subset_right

lemma Atom.jkey (s : Atom p g h σ f a S) (r : Core p g h σ f a D)
    (is : i ∈ S) (ja : j ≠ a) (ij : j ∈ KK p σ f i) :
    key (JJ p g σ f) 1 i j :=
  fun _ pk jt => s.inside r (mem_biUnion.mpr ⟨i,is,mem_erase.mpr ⟨ja,ij⟩⟩) pk jt is

lemma Atom.kpad (s : Atom p g h σ f a S) (r : Core p g h σ f a D) :
    gap (KK p σ f) (D ∪ S) = 1 := by
  have eq : D ∪ insert g (insert h S) = D ∪ S := by
    ext x
    simp only [mem_union,mem_insert]
    have hxg : x = g → x ∈ D := fun e => e.symm ▸ r.gd
    have hxh : x = h → x ∈ D := fun e => e.symm ▸ r.hd
    tauto
  have jp := (unionEq r.cap (weak_peak r.cap r.clipped).1 (s.pad r)).1
  rw [eq] at jp
  have nbEq : nb (KK p σ f) (D ∪ S) = nb (JJ p g σ f) (D ∪ S) := by
    refine Subset.antisymm ?_ (weak_sub _ _ _ _ _)
    intro j hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    rcases mem_union.mp hi with hi|hi
    · apply E3130.mono _ subset_union_left
      rw [(weak_peak r.cap r.clipped).2]
      exact mem_biUnion.mpr ⟨i,hi,hij⟩
    exact mem_biUnion.mpr ⟨i,mem_union_right _ hi,j_edge.mpr ⟨fun e => s.ng (e ▸ hi),hij⟩⟩
  unfold gap at jp ⊢
  rw [nbEq]
  exact jp

end CutSwitch

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m d : ℕ} {p : Tests n m} {g h a f j i : Fin n}
  {σ τ : Menu n m} {D S T R : Finset (Fin n)}

lemma Atom.charge (s : Atom p g h σ f a S) (r : Core p g h σ f a D)
    (js : j ∈ nb (UU p σ f a) S) (yes : ∀ X, near (bundle_of σ j) X → Hit p S X) :
    j ∈ cost (dropRow p g) σ f 1 ∧ j ∈ bill p g σ f := by
  rw [UU,clip_nb,clip_nb] at js
  obtain ⟨ja,z⟩ := mem_erase.mp js
  have jf := (mem_erase.mp z).1
  suffices ch : j ∈ cost (dropRow p g) σ f 1 from ⟨ch,sub_jbill r.cap ch⟩
  refine (cost_iff _).mpr ⟨jf,fun X hx => ?_⟩
  obtain ⟨i,is,hi⟩ := yes X hx
  have ij : j ∈ KK p σ f i := mem_erase.mpr ⟨jf,(mem_edges p).mpr ⟨X,hx,hi⟩⟩
  exact ⟨i,⟨fun e => s.ng (e ▸ is),hi⟩,s.jkey r is ja ij⟩

lemma Atom.gate (s : Atom p g h σ f a S) (r : Core p g h σ f a D)
    (js : j ∈ nb (UU p σ f a) S) :
    ∃ R, gap (JJ p g σ f) R = 1 ∧ j ∈ nb (JJ p g σ f) R ∧ S ⊆ R ∧
      R ⊆ insert g (insert h S) ∧ ∀ T, gap (JJ p g σ f) T = 1 →
        j ∈ nb (JJ p g σ f) T → R ⊆ T := by
  classical
  let W := univ.filter fun T => gap (JJ p g σ f) T = 1 ∧ j ∈ nb (JJ p g σ f) T
  have jt : j ∈ nb (JJ p g σ f) (insert g (insert h S)) := by
    rw [r.pad_nb _ s.ng]
    exact mem_insert_of_mem js
  obtain ⟨R,hr,mn⟩ := exists_min_image W card
    ⟨_,mem_filter.mpr ⟨mem_univ _,s.pad r,jt⟩⟩
  obtain ⟨pk,jr⟩ := (mem_filter.mp hr).2
  have gate (T) (pt : gap (JJ p g σ f) T = 1) (u : j ∈ nb (JJ p g σ f) T) : R ⊆ T := by
    have it : j ∈ nb (JJ p g σ f) (R ∩ T) := by
      rw [← interNb r.cap pk pt]
      exact mem_inter.mpr ⟨jr,u⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (mn (R ∩ T)
      (mem_filter.mpr ⟨mem_univ _,(unionEq r.cap pk pt).2,it⟩))
    exact (show R ⊆ R ∩ T by rw [eq]).trans inter_subset_right
  exact ⟨R,pk,jr,s.inside r js pk jr,gate _ (s.pad r) jt,gate⟩

lemma mixed_move (bal : balanced σ) (jf : j ≠ f) (Q : Finset (Fin m) → Prop)
    (hi : ∀ X, near (bundle_of σ j) X → Q X)
    (lo : ∃ X, near (bundle_of σ f) X ∧ ¬Q X) :
    ∃ τ : Menu n m, balanced τ ∧ (∀ b, b ≠ j → b ≠ f → bundle_of τ b = bundle_of σ b) ∧
      (∃ X, near (bundle_of τ j) X ∧ Q X) ∧ (∃ X, near (bundle_of τ j) X ∧ ¬Q X) := by
  by_cases yes : ∃ X, near (bundle_of σ f) X ∧ Q X
  · let τ : Menu n m := fun x => (Equiv.swap j f).symm (σ x)
    have e (b) : bundle_of τ b = bundle_of σ (Equiv.swap j f b) := BitWalk.swapped σ j f b
    refine ⟨τ,?_,?_,?_⟩
    · intro u v
      rw [e,e]
      exact bal _ _
    · intro b bj bf
      rw [e,Equiv.swap_apply_of_ne_of_ne bj bf]
    rw [e,Equiv.swap_apply_left]
    exact ⟨yes,lo⟩
  obtain ⟨X,hx,sz,high,low⟩ := boundary (bundle_of σ j) (bundle_of σ f) Q
    (bal j f) (bal f j) hi (fun X hx ok => yes ⟨X,hx,ok⟩)
  obtain ⟨τ,tx,off,sizes⟩ := rearrange σ jf X hx sz
  refine ⟨τ,?_,off,?_⟩
  · intro b c
    rw [sizes,sizes]
    exact bal b c
  rw [tx]
  exact ⟨high,low⟩

lemma Core.restrict_hit (r : Core p g h σ f a D) (sub : R ⊆ insert g (insert h S))
    (ja : j ≠ a) (ig : i ≠ g) (ir : i ∈ R) (ij : j ∈ KK p σ f i) : i ∈ S := by
  have ih : i ≠ h := by
    intro e
    subst i
    have q := (mem_erase.mp ij).2
    rw [r.sole] at q
    exact ja (mem_singleton.mp q)
  exact (mem_insert.mp ((mem_insert.mp (sub ir)).resolve_left ig)).resolve_left ih

lemma Core.persist (r : Core p g h σ f a D) (s : Atom p g h σ f a S)
    (sub : R ⊆ insert g (insert h S))
    (yes : j ∈ nb (JJ p g τ f) R)
    (off : ∀ b, b ≠ j → b ≠ f → bundle_of τ b = bundle_of σ b)
    (js : j ∈ nb (UU p σ f a) S)
    (prior : S ⊆ D ∨ a ∈ bill p g σ f)
    (paid : j ∈ bill p g σ f) : bill p g τ f ⊆ bill p g σ f := by
  have keep (V) (pv : gap (KK p σ f) V = 1) (sv : S ⊆ V) :
      gap (KK p τ f) V = 1 ∧ nb (KK p τ f) V = nb (KK p σ f) V := by
    have dv := r.small _ pv
    have rv : R ⊆ V := sub.trans (insert_subset (dv r.gd) (insert_subset (dv r.hd) sv))
    have mem : j ∈ nb (KK p σ f) S := by
      rw [UU,clip_nb] at js
      exact (mem_erase.mp js).2
    have eq : nb (KK p τ f) V = nb (KK p σ f) V := by
      ext b
      by_cases bj : b = j
      · subst b
        exact iff_of_true (E3130.mono _ rv (weak_sub _ _ _ _ _ yes)) (E3130.mono _ sv mem)
      by_cases bf : b = f
      · simp [KK,clip_nb,bf]
      simp only [KK,clip_nb,mem_erase,accept,off _ bj bf]
    refine ⟨?_,eq⟩
    unfold gap
    rw [eq]
    exact pv
  intro b hb
  by_cases bj : b = j
  · exact bj.symm ▸ paid
  obtain ⟨bf,hot⟩ := bill_iff.mp hb
  by_cases ab : b = a ∧ a ∈ bill p g σ f
  · exact ab.1.symm ▸ ab.2
  rw [off b bj bf] at hot
  refine bill_iff.mpr ⟨bf,fun C hc => ?_⟩
  obtain ⟨i,pos,keyi⟩ := hot C hc
  refine ⟨i,pos,fun V pv gv bv => ?_⟩
  have dv := r.small V pv
  by_cases sv : S ⊆ V
  · obtain ⟨e,u⟩ := keep V pv sv
    exact keyi V e gv (by rwa [u])
  have ba : b ≠ a := fun h => ab ⟨h,prior.resolve_left (fun sd => sv (sd.trans dv))⟩
  by_cases is : i ∈ S
  · obtain ⟨pk,eq⟩ := weak_peak r.cap pv
    exact s.jkey r is ba (mem_erase.mpr ⟨bf,(mem_edges p).mpr ⟨C,hc,pos⟩⟩) V pk (by rwa [eq])
  have un := (unionEq (restore r.cap) pv (s.kpad r)).1
  obtain ⟨e,u⟩ := keep _ un (subset_union_right.trans subset_union_right)
  have ii := keyi _ e (mem_union_left _ gv) (by rw [u]; exact E3130.mono _ subset_union_left bv)
  rcases mem_union.mp ii with ok|other
  · exact ok
  exact dv ((mem_union.mp other).resolve_right is)

end CutSwitch

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m d : ℕ} {p : Tests n m} {g h a f j i : Fin n}
  {σ τ : Menu n m} {D S T R : Finset (Fin n)}

lemma Top.forces (bad : ¬Goal p g h) (incl : ∀ C, p h C → p g C)
    (od : Opt p (dropRow p g) g d)
    (r : Top p g h d σ f a D) (mark : Marked p g h σ f a S)
    (prior : S ⊆ D ∨ a ∈ bill p g σ f) :
    ∀ X, near (bundle_of σ f) X → Hit p S X := by
  classical
  obtain ⟨s,j,js,hi⟩ := mark
  obtain ⟨old,paid⟩ := s.charge r.toCore js hi
  obtain ⟨R,pr,jr,sr,sub,gate⟩ := s.gate r.toCore js
  have jf := (bill_iff.mp paid).1
  have ja : j ≠ a := by rw [clip_nb] at js; exact (mem_erase.mp js).1
  intro X hx
  by_contra no
  let Q := Hit (dropRow p g) R
  have high (C) (hc : near (bundle_of σ j) C) : Q C := by
    obtain ⟨i,is,v⟩ := hi C hc
    exact ⟨i,sr is,fun e => s.ng (e ▸ is),v⟩
  have low : ¬Q X := by
    rintro ⟨i,ir,ig,v⟩
    rcases mem_insert.mp ((mem_insert.mp (sub ir)).resolve_left ig) with ih|is
    · exact r.toCore.clear_f X hx ⟨i,ih.symm ▸ r.hd,v⟩
    exact no ⟨i,is,v⟩
  obtain ⟨τ,bt,off,yes,Z,hZ,miss⟩ := mixed_move r.best.1 jf Q high ⟨X,hx,low⟩
  have hit : j ∈ nb (JJ p g τ f) R := by
    rw [JJ,clip_nb]
    exact mem_erase.mpr ⟨jf,(accept _).mpr yes⟩
  have fix (i k) (kj : k ≠ j) : k ∈ JJ p g τ f i ↔ k ∈ JJ p g σ f i := by
    by_cases kf : k = f
    · simp [JJ,clip,kf]
    simp only [JJ,clip,mem_erase,mem_edges,off k kj kf]
  obtain ⟨bound,keep⟩ := retain r.cap jr hit fix gate
  have le := card_le_card (r.toCore.persist s sub hit off js prior paid)
  have e := r.best.2.2.1
  have be : (bill p g τ f).card = d := le_antisymm (le.trans e.le) (od.2 τ f bt bound)
  have lost : j ∉ cost (dropRow p g) τ f 1 := by
    intro hj
    obtain ⟨i,v,ok⟩ := ((cost_iff _).mp hj).2 Z hZ
    exact miss ⟨i,ok R (keep R (Subset.refl _) pr).1 hit,v⟩
  have subcost : cost (dropRow p g) τ f 1 ⊆ insert a ((cost (dropRow p g) σ f 1).erase j) := by
    intro b hb
    by_cases ba : b = a
    · exact mem_insert.mpr (Or.inl ba)
    have bj : b ≠ j := fun h => lost (h ▸ hb)
    obtain ⟨bf,hot⟩ := (cost_iff _).mp hb
    refine mem_insert_of_mem (mem_erase.mpr ⟨bj,(cost_iff _).mpr ⟨bf,fun C hc => ?_⟩⟩)
    rw [off b bj bf] at hot
    obtain ⟨i,v,ok⟩ := hot C hc
    refine ⟨i,v,?_⟩
    by_cases ir : i ∈ R
    · have ib : b ∈ KK p σ f i := mem_erase.mpr ⟨bf,(mem_edges p).mpr ⟨C,hc,v.2⟩⟩
      exact s.jkey r.toCore (r.toCore.restrict_hit sub ba v.1 ir ib) ba ib
    intro T pt tm
    obtain ⟨eq,w⟩ := keep (R ∪ T) subset_union_left (unionEq r.cap pr pt).1
    have mem : b ∈ nb (JJ p g τ f) (R ∪ T) := by rw [w]; exact E3130.mono _ subset_union_right tm
    exact (mem_union.mp (ok _ eq mem)).resolve_left ir
  have less : ((cost (dropRow p g) σ f 1).erase j).card < (cost (dropRow p g) σ f 1).card :=
    card_erase_lt_of_mem old
  have e2 := (card_le_card subcost).trans (card_insert_le _ _)
  have e3 := r.best.2.2.2 τ bt bound be.le
  have nb : Final p (dropRow p g) g d τ f := by
    refine ⟨bt,bound,be,fun π bp cp lp => ?_⟩
    have := r.best.2.2.2 π bp cp lp
    omega
  obtain ⟨b,one,_,free⟩ := core_sole bad r.ne incl nb
  have ah : a ∈ edges p τ h := by
    rw [mem_edges,off a ja.symm r.af,← mem_edges,r.sole]
    simp
  rw [one] at ah
  have unpaid : a ∉ cost (dropRow p g) τ f 1 := by rwa [mem_singleton.mp ah]
  have le2 := card_le_card (show cost (dropRow p g) τ f 1 ⊆ (cost (dropRow p g) σ f 1).erase j by
    intro x h
    exact (mem_insert.mp (subcost h)).resolve_left (fun e => unpaid (e ▸ h)))
  omega

lemma Core.atom_ex (r : Core p g h σ f a D) (non : ((D.erase g).erase h).Nonempty) :
    ∃ S, S ⊆ D ∧ Atom p g h σ f a S := by
  classical
  let O := (D.erase g).erase h
  let W := O.powerset.filter fun S => S.Nonempty ∧ (nb (UU p σ f a) S).card ≤ S.card
  obtain ⟨S,hs,mn⟩ := exists_min_image W card
    ⟨O,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),non,r.u_tight.le⟩⟩
  obtain ⟨hS,ns,le⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hS
  have ng : g ∉ S := fun x => (mem_erase.mp (mem_erase.mp (sub x)).2).1 rfl
  have nh : h ∉ S := fun x => (mem_erase.mp (sub x)).1 rfl
  refine ⟨S,fun _ hi => (mem_erase.mp (mem_erase.mp (sub hi)).2).2,
    ng,nh,ns,le_antisymm le (r.u_bound _ ng nh),fun T ss nt t => ?_⟩
  exact eq_of_subset_of_card_le ss (mn T
    (mem_filter.mpr ⟨mem_powerset.mpr (ss.trans sub),nt,t⟩))

lemma Top.forced (bad : ¬Goal p g h) (incl : ∀ C, p h C → p g C)
    (od : Opt p (dropRow p g) g d) (r : Top p g h d σ f a D) :
    ∀ X, near (bundle_of σ a) X → Hit p D X := by
  classical
  intro X hx
  by_contra no
  obtain ⟨A,na,free⟩ := core_low (dropRow p g) σ f
  let B (j : Fin n) := if j = a then X else A j
  have bnear (j) : near (bundle_of σ j) (B j) := by
    by_cases ja : j = a
    · simpa [ja,B] using hx
    simpa [B,ja] using na j
  have empty : gap (JJ p g σ f) (insert g (insert h ∅)) = 1 := by
    rw [r.toCore.pad_gap (by simp) (by simp)]
    simp [gap,nb]
  have lo (j) (jf : j ≠ f) (nc : j ∉ cost (dropRow p g) σ f 1) :
      ¬ Eligible (dropRow p g) σ f 1 j (B j) := by
    by_cases ja : j = a
    · subst j
      simp only [B,if_true]
      rintro ⟨i,v,ok⟩
      have e := ok _ empty (by rw [r.toCore.pad_nb _ (by simp)]; simp)
      have ih := mem_singleton.mp ((mem_insert.mp e).resolve_left v.1)
      exact no ⟨i,ih.symm ▸ r.hd,v.2⟩
    simpa [B,ja] using free j jf nc
  have act (i) (id : i ∈ D) (ih : i ≠ h) :
      ∃ j, j ≠ a ∧ j ≠ f ∧ p i (B j) := by
    obtain ⟨j,pos⟩ := core_active bad r.ne incl r.best B bnear lo i ih (fun _ ht => r.small _ ht id)
    refine ⟨j,?_,?_,pos⟩
    · rintro rfl
      exact no ⟨i,id,by simpa [B] using pos⟩
    rintro rfl
    exact r.toCore.clear_f _ (bnear _) ⟨i,id,pos⟩
  have non : ((D.erase g).erase h).Nonempty := by
    by_contra miss
    obtain ⟨j,ja,jf,pos⟩ := act g r.gd r.ne
    have mem : j ∈ nb (JJ p g σ f) D := by
      rw [(weak_peak r.cap r.toCore.clipped).2]
      exact mem_biUnion.mpr ⟨g,r.gd,mem_erase.mpr ⟨jf,(mem_edges p).mpr ⟨_,bnear j,pos⟩⟩⟩
    obtain ⟨i,id,ij⟩ := mem_biUnion.mp mem
    have ih : i ≠ h := by
      rintro rfl
      have hj := (mem_erase.mp (j_edge.mp ij).2).2
      rw [r.sole] at hj
      exact ja (mem_singleton.mp hj)
    exact miss ⟨i,mem_erase.mpr ⟨ih,mem_erase.mpr ⟨(j_edge.mp ij).1,id⟩⟩⟩
  obtain ⟨S,sd,s⟩ := r.toCore.atom_ex non
  obtain ⟨i,is⟩ := s.non
  obtain ⟨j,ja,jf,pos⟩ := act i (sd is) (fun e => s.nh (e ▸ is))
  have ij : j ∈ KK p σ f i := mem_erase.mpr ⟨jf,(mem_edges _).mpr ⟨_,bnear j,pos⟩⟩
  have js : j ∈ nb (UU p σ f a) S := mem_biUnion.mpr ⟨i,is,mem_erase.mpr ⟨ja,ij⟩⟩
  have paid : j ∈ cost (dropRow p g) σ f 1 := by
    by_contra unpaid
    exact lo j jf unpaid ⟨i,⟨fun e => s.ng (e ▸ is),pos⟩,s.jkey r.toCore is ja ij⟩
  have hot (C) (hc : near (bundle_of σ j) C) : Hit p S C := by
    obtain ⟨k,⟨kg,v⟩,ok⟩ := ((cost_iff _).mp paid).2 C hc
    have mem : j ∈ nb (JJ p g σ f) (insert g (insert h S)) := by
      rw [r.toCore.pad_nb _ s.ng]
      exact mem_insert_of_mem js
    have kj : j ∈ KK p σ f k := mem_erase.mpr ⟨jf,(mem_edges p).mpr ⟨C,hc,v⟩⟩
    exact ⟨k,r.toCore.restrict_hit (Subset.refl _) ja kg (ok _ (s.pad r.toCore) mem) kj,v⟩
  obtain ⟨k,ks,v⟩ := r.forces bad incl od ⟨s,j,js,hot⟩ (.inl sd) _ (self_near _)
  exact r.toCore.clear_f _ (self_near _) ⟨k,sd ks,v⟩

lemma Top.paid (bad : ¬Goal p g h) (incl : ∀ C, p h C → p g C)
    (od : Opt p (dropRow p g) g d) (r : Top p g h d σ f a D) :
    a ∈ bill p g σ f := by
  refine bill_iff.mpr ⟨r.af,fun X hx => ?_⟩
  obtain ⟨i,id,hi⟩ := r.forced bad incl od X hx
  exact ⟨i,hi,fun T ht _ _ => r.small T ht id⟩

end CutSwitch

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)

namespace CutSwitch
variable {n m d : ℕ} {p : Tests n m} {σ τ : Menu n m} {g h f a : Fin n}
    {D : Finset (Fin n)}

lemma top_move (od : Opt p (dropRow p g) g d) (bad : ¬Goal p g h)
    (incl : ∀ C, p h C → p g C) (r : Top p g h d σ f a D)
    (paid : a ∈ bill p g σ f)
    (mn : ∀ π, Final p (dropRow p g) g d π f → ∀ T, gap (edges p π) T = 1 → D.card ≤ T.card)
    (bt : balanced τ)
    (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
    (yes : ∃ X, near (bundle_of τ a) X ∧ p h X)
    (no : ∃ X, near (bundle_of τ a) X ∧ ¬p h X) :
    Top p g h d τ f a D := by
  classical
  have ne := r.ne
  have af := r.af
  have one := r.sole
  have cap := r.best.2.1
  have prev : a ∈ edges p σ h := by simp [one]
  have hit : a ∈ edges p τ h := (mem_edges _).mpr yes
  have oldgate : nb (clip (edges (dropRow p g) σ) f) {g,h} = {a} := by
    apply Subset.antisymm
    · intro j hj
      obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
      obtain ⟨C,hc,ig,v⟩ := (mem_edges (dropRow p g)).mp (mem_erase.mp ij).2
      have e := mem_singleton.mp ((mem_insert.mp hi).resolve_left ig)
      subst i
      rw [← one]
      exact (mem_edges p).mpr ⟨C,hc,v⟩
    apply singleton_subset_iff.mpr
    obtain ⟨X,hx,hH⟩ := (mem_edges p).mp prev
    exact mem_biUnion.mpr ⟨h,by simp,mem_erase.mpr ⟨af,(mem_edges _).mpr ⟨X,hx,ne.symm,hH⟩⟩⟩
  have ki : key (clip (edges (dropRow p g) σ) f) 1 h a := by
    intro T ht atT
    have eq : gap (clip (edges (dropRow p g) σ) f) {g,h} = 1 := by simp [gap,oldgate,ne]
    have am : a ∈ nb (clip (edges (dropRow p g) σ) f) ({g,h} ∩ T) := by
      rw [← interNb cap eq ht]
      exact mem_inter.mpr ⟨by rw [oldgate]; simp,atT⟩
    obtain ⟨i,hi,ij⟩ := mem_biUnion.mp am
    obtain ⟨C,hc,ig,v⟩ := (mem_edges (dropRow p g)).mp (mem_erase.mp ij).2
    obtain ⟨pair,it⟩ := mem_inter.mp hi
    have ih := mem_singleton.mp ((mem_insert.mp pair).resolve_left ig)
    exact ih ▸ it
  have all (T) (ht : gap (clip (edges p σ) f) T = 1) : h ∈ T := r.small T ht r.hd
  obtain ⟨ct,_,sub,costsub,keep⟩ := retain_one cap af ne.symm prev ki all off hit
  rw [insert_eq_of_mem paid] at sub
  have ch : (bill p g τ f).card = d :=
    le_antisymm ((card_le_card sub).trans r.best.2.2.1.le) (od.2 τ f bt ct)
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
  have newbest : Final p (dropRow p g) g d τ f := by
    refine ⟨bt,ct,ch,fun π b c le => ?_⟩
    apply le_trans _ (r.best.2.2.2 π b c le)
    exact card_le_card fun j hj => (mem_insert.mp (costsub one small hj)).resolve_left
      (fun e => unpaid (e ▸ hj))
  obtain ⟨E,he,below⟩ := smallest (restore ct) (peak_or_full (restore ct) (must_miss bad ne incl newbest))
  have subD := below D (keep D ((same (restore cap) r.pk (Subset.refl _)).trans r.pk)).1
  have eq := eq_of_subset_of_card_le subD (mn τ newbest E he)
  rw [eq] at he below
  obtain ⟨b,hb,_,_⟩ := core_sole bad ne incl newbest
  have ab := mem_singleton.mp (show a ∈ ({b} : Finset (Fin n)) by rw [← hb]; exact hit)
  have sole' : edges p τ h = {a} := by rw [ab]; exact hb
  exact ⟨⟨ct,ne,af,sole',he,below,r.gd,r.hd⟩,newbest,unpaid⟩

end CutSwitch

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near)

namespace CutSwitch
variable {n m : ℕ} {p : Tests n m} {g h f a : Fin n}
    {σ τ : Menu n m} {D : Finset (Fin n)}

/-- Replace the old retained column by either of the two new columns.
After erasing that column, all neighborhoods agree exactly. -/
lemma q_exit (r : Core p g h σ f a D) (paid : a ∈ bill p g σ f)
    (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
    (ok : ∃ x, (x = a ∨ x = f) ∧ x ∈ nb (edges p τ) D ∧
      ∃ X, near (bundle_of τ x) X ∧ ¬Hit p D X) :
    ∃ b, Cap (clip (edges p τ) b) 1 ∧ (bill p g τ b).card < (bill p g σ f).card := by
  classical
  obtain ⟨x,whereX,hit,low⟩ := ok
  obtain ⟨b,xb,pair⟩ : ∃ b, x ≠ b ∧ ∀ j, (j ≠ a ∧ j ≠ f) ↔ (j ≠ x ∧ j ≠ b) := by
    rcases whereX with rfl | rfl
    · exact ⟨f,r.af,fun _ => Iff.rfl⟩
    · exact ⟨a,r.af.symm,fun _ => and_comm⟩
  have cap : Cap (KK p σ f) 1 := restore r.cap
  have old : a ∈ nb (KK p σ f) D := by
    refine mem_biUnion.mpr ⟨h,r.hd,mem_erase.mpr ⟨r.af,?_⟩⟩
    rw [r.sole]
    exact mem_singleton_self _
  have new : x ∈ nb (KK p τ b) D := by
    rw [KK,clip_nb]
    exact mem_erase.mpr ⟨xb,hit⟩
  have eq (T : Finset (Fin n)) :
      (nb (KK p σ f) T).erase a = (nb (KK p τ b) T).erase x := by
    ext j
    simp only [KK,clip_nb,mem_erase]
    constructor
    · rintro ⟨ja,jf,pos⟩
      obtain ⟨jx,jb⟩ := (pair j).mp ⟨ja,jf⟩
      refine ⟨jx,jb,?_⟩
      rw [accept,off j ja jf]
      exact (accept p).mp pos
    · rintro ⟨jx,jb,pos⟩
      obtain ⟨ja,jf⟩ := (pair j).mpr ⟨jx,jb⟩
      refine ⟨ja,jf,?_⟩
      rw [accept,off j ja jf] at pos
      exact (accept p).mpr pos
  have keep (T) (ht : gap (KK p σ f) T = 1) : gap (KK p τ b) T = 1 := by
    have ad := E3130.mono _ (r.small T ht) old
    have xd := E3130.mono _ (r.small T ht) new
    have sz := congrArg Finset.card (eq T)
    rw [card_erase_of_mem ad,card_erase_of_mem xd] at sz
    have ap := card_pos.mpr (show (nb (KK p σ f) T).Nonempty from ⟨a,ad⟩)
    have xp := card_pos.mpr (show (nb (KK p τ b) T).Nonempty from ⟨x,xd⟩)
    unfold gap at ht ⊢
    omega
  have cap' : Cap (KK p τ b) 1 := by
    intro T
    by_cases ht : gap (KK p σ f) T = 1
    · exact (keep T ht).le
    have sub : (nb (KK p σ f) T).erase a ⊆ nb (KK p τ b) T := by
      rw [eq T]
      exact erase_subset _ _
    have le := card_le_card sub
    have bound := cap T
    unfold gap at bound ht ⊢
    by_cases atT : a ∈ nb (KK p σ f) T
    · rw [card_erase_of_mem atT] at le
      omega
    rw [erase_eq_of_notMem atT] at le
    omega
  have unpaid : x ∉ bill p g τ b := by
    intro charge
    obtain ⟨X,hX,miss⟩ := low
    obtain ⟨i,pos,keyi⟩ := (bill_iff.mp charge).2 X hX
    have dp : gap (KK p σ f) D = 1 :=
      (same cap r.pk (Subset.refl _)).trans r.pk
    exact miss ⟨i,keyi D (keep D dp) r.gd new,pos⟩
  refine ⟨b,cap',card_lt_card ?_⟩
  have away (j) (hj : j ∈ bill p g τ b) : j ≠ a ∧ j ≠ f :=
    (pair j).mpr ⟨fun e => unpaid (e ▸ hj),(bill_iff.mp hj).1⟩
  refine ⟨?_,fun sub => (away a (sub paid)).1 rfl⟩
  intro j hj
  obtain ⟨ja,jf⟩ := away j hj
  obtain ⟨_,forced⟩ := bill_iff.mp hj
  rw [off j ja jf] at forced
  refine bill_iff.mpr ⟨jf,fun X hX => ?_⟩
  obtain ⟨i,pos,keyi⟩ := forced X hX
  refine ⟨i,pos,fun T ht gt jt => keyi T (keep T ht) gt ?_⟩
  have mem : j ∈ (nb (KK p σ f) T).erase a := mem_erase.mpr ⟨ja,jt⟩
  rw [eq T] at mem
  exact (mem_erase.mp mem).2

end CutSwitch

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m d : ℕ} {p : Tests n m} {g h a f j i : Fin n}
  {σ τ : Menu n m} {D S T R : Finset (Fin n)}

lemma atom_off (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) :
    UU p τ f a = UU p σ f a := by
  funext i
  ext b
  by_cases ba : b = a
  · simp [UU,clip,ba]
  by_cases bf : b = f
  · simp [UU,clip,bf]
  simp only [UU,clip,mem_erase,mem_edges,off b ba bf]

lemma mark_off (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
    (mk : Marked p g h σ f a S) : Marked p g h τ f a S := by
  obtain ⟨s,j,js,hot⟩ := mk
  have e := atom_off (p := p) off
  have t : Atom p g h τ f a S := by
    refine ⟨s.ng,s.nh,s.non,?_,fun U sub non ht => ?_⟩
    · change (nb (UU p τ f a) S).card = S.card
      rw [e]
      exact s.tight
    change (nb (UU p τ f a) U).card ≤ U.card at ht
    rw [e] at ht
    exact s.atom U sub non ht
  refine ⟨t,j,?_,?_⟩
  · change j ∈ nb (UU p τ f a) S
    rw [e]
    exact js
  rw [clip_nb,clip_nb] at js
  rw [off j (mem_erase.mp js).1 (mem_erase.mp (mem_erase.mp js).2).1]
  exact hot

lemma Atom.outside (s : Atom p g h σ f a S) (r : Core p g h σ f a D)
    (fs : f ∈ nb (edges p σ) S) (is : i ∈ S) : i ∉ D := by
  intro id
  have h := r.u_bound {i} (by simp [show g ≠ i from fun e => s.ng (e.symm ▸ is)])
    (by simp [show h ≠ i from fun e => s.nh (e.symm ▸ is)])
  rw [card_singleton] at h
  obtain ⟨j,hj⟩ := card_pos.mp h
  have js := E3130.mono _ (singleton_subset_iff.mpr is) hj
  have jd := E3130.mono _ (singleton_subset_iff.mpr id) hj
  have ja : j ≠ a := by rw [UU,clip_nb] at jd; exact (mem_erase.mp jd).1
  have jt : j ∈ nb (JJ p g σ f) D := by
    rw [(weak_peak r.cap r.clipped).2]
    rw [UU,clip_nb] at jd
    exact (mem_erase.mp jd).2
  have sd := s.inside r js (weak_peak r.cap r.clipped).1 jt
  exact avoids (restore r.cap) r.pk (E3130.mono _ sd fs)

lemma reclip_ok {e : Graph n n} (cap : Cap (clip e f) 1) (jf : j ≠ f)
    (back : ∀ T, gap (clip e f) T = 1 → j ∈ nb (clip e f) T → f ∈ nb e T) :
    Cap (clip e j) 1 := by
  intro T
  have b := cap T
  by_cases jt : j ∈ nb e T
  · by_cases ft : f ∈ nb e T
    · unfold gap at b ⊢
      rw [clip_nb,card_erase_of_mem ft] at b
      rw [clip_nb,card_erase_of_mem jt]
      exact b
    have ne : gap (clip e f) T ≠ 1 := fun t =>
      ft (back T t (by rw [clip_nb]; exact mem_erase.mpr ⟨jf,jt⟩))
    unfold gap at b ne ⊢
    rw [clip_nb,erase_eq_of_notMem ft] at b ne
    rw [clip_nb,card_erase_of_mem jt]
    omega
  unfold gap
  rw [clip_nb,erase_eq_of_notMem jt]
  exact orig cap T

lemma mark_exit (r : Core p g h σ f a D) (paid : a ∈ bill p g σ f)
    (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
    (ad : a ∈ nb (edges p τ) D)
    (lo : ∀ X, near (bundle_of τ f) X → ¬Hit p D X)
    (mk : Marked p g h σ f a S)
    (old : f ∈ nb (edges p σ) S) (new : f ∈ nb (edges p τ) S)
    (low : ∃ X, near (bundle_of τ f) X ∧ ¬Hit p S X) :
    ∃ b, Cap (clip (edges p τ) b) 1 ∧ (bill p g τ b).card < (bill p g σ f).card := by
  classical
  obtain ⟨s,j,js,hot⟩ := mk
  have ja : j ≠ a := by rw [clip_nb] at js; exact (mem_erase.mp js).1
  have charge := (s.charge r js hot).2
  have jf := (bill_iff.mp charge).1
  have ad' : a ∈ nb (KK p τ f) D := by
    rw [KK,clip_nb]
    exact mem_erase.mpr ⟨r.af,ad⟩
  have fix (i b) (ba : b ≠ a) : b ∈ KK p τ f i ↔ b ∈ KK p σ f i := by
    by_cases bf : b = f
    · simp [KK,clip,bf]
    simp only [KK,clip,mem_erase,mem_edges,off b ba bf]
  obtain ⟨cap,keep⟩ := retain (restore r.cap) r.da ad' fix (fun T pt _ => r.small T pt)
  have sameD (V) (dv : D ⊆ V) : nb (KK p τ f) V = nb (KK p σ f) V := by
    ext b
    by_cases ba : b = a
    · subst b
      exact iff_of_true (E3130.mono _ dv ad') (E3130.mono _ dv r.da)
    simp only [nb,mem_biUnion,fix _ _ ba]
  have back (T) (pt : gap (KK p τ f) T = 1) (jt : j ∈ nb (KK p τ f) T) :
      f ∈ nb (edges p τ) T := by
    have kdt := (unionEq cap (keep D (Subset.refl _) r.clipped).1 pt).1
    have pk : gap (KK p σ f) (D ∪ T) = 1 := by
      unfold gap at kdt
      rw [sameD _ subset_union_left] at kdt
      exact kdt
    have mem : j ∈ nb (JJ p g σ f) (D ∪ T) := by
      rw [(weak_peak r.cap pk).2,← sameD _ subset_union_left]
      exact E3130.mono _ subset_union_right jt
    have sub := s.inside r js (weak_peak r.cap pk).1 mem
    have st : S ⊆ T := fun _ hi => (mem_union.mp (sub hi)).resolve_left (s.outside r old hi)
    exact E3130.mono _ st new
  refine ⟨j,reclip_ok cap jf back,?_⟩
  have keep2 (V) (pk : gap (KK p σ f) V = 1) (sv : S ⊆ V) :
      gap (KK p τ j) V = 1 := by
    obtain ⟨pnew,eq⟩ := keep V (r.small _ pk) pk
    have fv := E3130.mono _ sv new
    have jv : j ∈ nb (edges p τ) V := by
      have mem : j ∈ nb (KK p τ f) V := by
        rw [eq]
        rw [clip_nb] at js
        exact E3130.mono _ sv (mem_erase.mp js).2
      rw [KK,clip_nb] at mem
      exact (mem_erase.mp mem).2
    unfold gap at pnew ⊢
    rw [KK,clip_nb,card_erase_of_mem fv] at pnew
    rw [KK,clip_nb,card_erase_of_mem jv]
    exact pnew
  have unpaid : f ∉ bill p g τ j := by
    intro t
    obtain ⟨X,hx,neg⟩ := low
    obtain ⟨i,pos,use⟩ := (bill_iff.mp t).2 X hx
    have pk := keep2 _ (s.kpad r) subset_union_right
    have mem : f ∈ nb (KK p τ j) (D ∪ S) := by
      rw [KK,clip_nb]
      exact mem_erase.mpr ⟨jf.symm,E3130.mono _ subset_union_right new⟩
    rcases mem_union.mp (use _ pk (mem_union_left _ r.gd) mem) with id|is
    · exact lo X hx ⟨i,id,pos⟩
    exact neg ⟨i,is,pos⟩
  apply card_lt_card
  refine ⟨?_,fun sub => (bill_iff.mp (sub charge)).1 rfl⟩
  intro b hb
  by_cases ba : b = a
  · exact ba.symm ▸ paid
  have bf : b ≠ f := fun e => unpaid (e ▸ hb)
  obtain ⟨bj,fo⟩ := bill_iff.mp hb
  rw [off b ba bf] at fo
  refine bill_iff.mpr ⟨bf,fun C hc => ?_⟩
  obtain ⟨i,pos,keyi⟩ := fo C hc
  refine ⟨i,pos,fun V pv gv bv => ?_⟩
  by_cases is : i ∈ S
  · obtain ⟨pk,eq⟩ := weak_peak r.cap pv
    exact s.jkey r is ba (mem_erase.mpr ⟨bf,(mem_edges p).mpr ⟨C,hc,pos⟩⟩) V pk (by rwa [eq])
  have pk := (unionEq (restore r.cap) pv (s.kpad r)).1
  have eq := keep2 _ pk (subset_union_right.trans subset_union_right)
  have mem : b ∈ nb (KK p τ j) (V ∪ (D ∪ S)) := by
    rw [KK,clip_nb]
    apply mem_erase.mpr
    refine ⟨bj,E3130.mono _ subset_union_left ?_⟩
    rw [clip_nb] at bv
    rw [accept,off b ba bf,← accept]
    exact (mem_erase.mp bv).2
  rcases mem_union.mp (keyi _ eq (mem_union_left _ gv) mem) with iv|iu
  · exact iv
  exact r.small V pv ((mem_union.mp iu).resolve_right is)

end CutSwitch

end
section
namespace CutSwitch
open Finset CutPack E3130
open BDel (near balanced self_near)
variable {n m : ℕ}

/-- Carry the marked tests through a transposition. A mixed upper slot
restores all the tests at the spare. After the upper hit disappears,
overlap supplies a hit for every marked test on the first failing step. -/
lemma stop_path {σ : Menu n m} {a f : Fin n} (bal : balanced σ) (_af : a ≠ f)
    (H Q : Finset (Fin m) → Prop)
    (P : Finset (Fin n) → Finset (Fin m) → Prop) (marked : Finset (Fin n) → Prop)
    (inc : ∀ X, H X → Q X)
    (hi : ∀ X, near (bundle_of σ a) X → Q X)
    (lo : ∀ X, near (bundle_of σ f) X → ¬Q X)
    (hot : ∀ S, marked S → ∀ X, near (bundle_of σ f) X → P S X)
    (block : ∀ τ : Menu n m, balanced τ →
      (∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) →
      (∃ X, near (bundle_of τ a) X ∧ H X) →
      (∃ X, near (bundle_of τ a) X ∧ ¬H X) →
      (∀ X, near (bundle_of τ a) X → Q X) ∧
      (∀ X, near (bundle_of τ f) X → ¬Q X) ∧
      (∀ S, marked S → ∀ X, near (bundle_of τ f) X → P S X)) :
    ∃ τ : Menu n m, balanced τ ∧
      (∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j) ∧
      (∃ X, near (bundle_of τ a) X ∧ Q X) ∧
      (∀ X, near (bundle_of τ a) X → ¬H X) ∧
      (∀ X, near (bundle_of τ f) X → ¬H X) ∧
      (∀ S, marked S → ∃ X, near (bundle_of τ f) X ∧ P S X) ∧
      ((∃ X, near (bundle_of τ a) X ∧ ¬Q X) ∨
       ((∃ X, near (bundle_of τ f) X ∧ Q X) ∧
        (∃ X, near (bundle_of τ f) X ∧ ¬Q X)) ∨
       ((∀ X, near (bundle_of τ f) X → ¬Q X) ∧
        ∃ S, marked S ∧ ∃ X, near (bundle_of τ f) X ∧ ¬P S X)) := by
  classical
  let I : Finset (Fin n) := {a,f}
  have ha : a ∈ I := by simp [I]
  have hf : f ∈ I := by simp [I]
  have fixed {τ : Menu n m} (u : BitWalk.Walk I σ τ) (j : Fin n)
      (ja : j ≠ a) (jf : j ≠ f) : bundle_of τ j = bundle_of σ j :=
    BitWalk.still u (by simp [I,ja,jf])
  let Inv (ρ : Menu n m) :=
    (∀ X, near (bundle_of ρ a) X → Q X) ∧
    (∀ X, near (bundle_of ρ f) X → ¬H X) ∧
    ((∀ X, near (bundle_of ρ a) X → H X) ∨
     ((∀ X, near (bundle_of ρ f) X → ¬Q X) ∧
      (∀ S, marked S → ∀ X, near (bundle_of ρ f) X → P S X)))
  by_contra never
  have advance {ρ τ : Menu n m} (u : BitWalk.Walk I σ ρ) (s : BitWalk.Step I ρ τ)
      (old : Inv ρ) : Inv τ := by
    have off := fixed (u.tail s)
    obtain ⟨A,Aρ,Aτ⟩ := s.2.2.2 a
    obtain ⟨F,Fρ,Fτ⟩ := s.2.2.2 f
    have qa := old.1 A Aρ
    have nf := old.2.1 F Fρ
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
      have deny := (block π bp same ⟨X,ea.symm ▸ hx,pos⟩ ⟨F,ea.symm ▸ Fτ,nf⟩).2.1
      exact deny A (ef.symm ▸ Aτ) qa
    by_cases hit : ∃ X, near (bundle_of τ a) X ∧ H X
    · by_cases low : ∃ X, near (bundle_of τ a) X ∧ ¬H X
      · have reset := block τ s.2.1 off hit low
        exact ⟨reset.1,free,Or.inr reset.2⟩
      have allH (X) (hx : near (bundle_of τ a) X) : H X := by
        by_contra neg
        exact low ⟨X,hx,neg⟩
      exact ⟨fun X hx => inc X (allH X hx),free,Or.inl allH⟩
    have empty (X) (hx : near (bundle_of τ a) X) (pos : H X) : False :=
      hit ⟨X,hx,pos⟩
    have last := old.2.2.resolve_left (fun h => empty A Aτ (h A Aρ))
    have seen (S) (hs : marked S) : ∃ X, near (bundle_of τ f) X ∧ P S X :=
      ⟨F,Fτ,last.2 S hs F Fρ⟩
    have lower (X) (hx : near (bundle_of τ a) X) : Q X := by
      by_contra neg
      exact never ⟨τ,s.2.1,off,⟨A,Aτ,qa⟩,empty,free,seen,Or.inl ⟨X,hx,neg⟩⟩
    have miss (X) (hx : near (bundle_of τ f) X) (pos : Q X) : False := by
      exact never ⟨τ,s.2.1,off,⟨A,Aτ,qa⟩,empty,free,seen,
        Or.inr (Or.inl ⟨⟨X,hx,pos⟩,⟨F,Fτ,last.1 F Fρ⟩⟩)⟩
    refine ⟨lower,free,Or.inr ⟨miss,?_⟩⟩
    intro S hs X hx
    by_contra neg
    exact never ⟨τ,s.2.1,off,⟨A,Aτ,qa⟩,empty,free,seen,
      Or.inr (Or.inr ⟨miss,S,hs,X,hx,neg⟩)⟩
  have carry (τ : Menu n m) (u : BitWalk.Walk I σ τ) : Inv τ := by
    induction u with
    | refl => exact ⟨hi,fun X hx pos => lo X hx (inc X pos),Or.inr ⟨lo,hot⟩⟩
    | tail u s ih => exact advance u s ih
  have forced := (carry _ (BitWalk.swap_path bal ha hf)).1
  rw [BitWalk.swapped,Equiv.swap_apply_left] at forced
  exact lo _ (self_near _) (forced _ (self_near _))

end CutSwitch

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near)

namespace CutSwitch
variable {n m : ℕ} {p : Tests n m} {g h f a b : Fin n} {τ : Menu n m}

/-- At a minimum, cooling a block containing the distinguished row would
strictly lower the bill. -/
private lemma no_paid_block {P : Finset (Fin n)} {j : Fin n}
    (bal : balanced τ) (cap : Cap (clip (edges p τ) b) 1)
    (min : ∀ π : Menu n m, balanced π → Cap (clip (edges p π) b) 1 →
      (bill p g τ b).card ≤ (bill p g π b).card)
    (blk : Block (edges p τ) b 1 P) (gp : g ∈ P) (jp : j ∈ nb (edges p τ) P)
    (touch : ∀ T, gap (clip (edges p τ) b) T = 1 → j ∈ nb (clip (edges p τ) b) T → P ⊆ T)
    (paid : j ∈ cost p τ b 1) : False := by
  obtain ⟨π,bt,ct,ch⟩ := cool_step bal cap blk jp touch paid
  have pk := (same cap blk.1 (Subset.refl _)).trans blk.1
  obtain ⟨eq,nbEq⟩ := ch.keep P (Subset.refl _) pk
  have old : j ∈ bill p g τ b := by
    obtain ⟨jb,forced⟩ := (cost_iff p).mp paid
    refine bill_iff.mpr ⟨jb,fun C hc => ?_⟩
    obtain ⟨i,hi,k⟩ := forced C hc
    exact ⟨i,hi,fun T ht _ jt => k T ht jt⟩
  apply not_lt_of_ge (min π bt ct)
  apply card_lt_card
  refine ⟨same_bill g cap ch,fun sub => ?_⟩
  obtain ⟨jb,hot⟩ := bill_iff.mp (sub old)
  have mem : j ∈ nb (clip (edges p π) b) P := by
    rw [nbEq,clip_nb]
    exact mem_erase.mpr ⟨jb,jp⟩
  obtain ⟨C,hc,miss⟩ := ch.low
  obtain ⟨i,hi,k⟩ := hot C hc
  exact miss ⟨i,k P eq gp mem,hi⟩

/-- A minimal active set that fails strict Hall either admits a bill
decrease or remains a marked atom after both columns are deleted. -/
lemma endgame (bad : ¬Goal p g h) (ne : g ≠ h) (bal : balanced τ)
    (cap : Cap (clip (edges p τ) b) 1)
    (min : ∀ π : Menu n m, balanced π → Cap (clip (edges p π) b) 1 →
      (bill p g τ b).card ≤ (bill p g π b).card)
    (empty : edges p τ h = ∅)
    (bound : ∀ T : Finset (Fin n), g ∉ T → h ∉ T →
      T.card ≤ (nb (clip (clip (edges p τ) f) a) T).card)
    (mark : ∀ S, Marked p g h τ f a S → f ∈ nb (edges p τ) S) : False := by
  classical
  clear ne
  have noH (j : Fin n) (X : Finset (Fin m)) (hx : near (bundle_of τ j) X)
      (pos : p h X) : False := by
    have e := (mem_edges p (σ := τ)).mpr ⟨X,hx,pos⟩
    rw [empty] at e
    exact notMem_empty _ e
  have root : gap (edges p τ) {h} = 1 := by simp [gap,nb,empty]
  have least (T) (ht : gap (clip (edges p τ) b) T = 1) :
      ({h} : Finset (Fin n)) ⊆ T := by
    have pk := (same cap root (Subset.refl _)).trans root
    have eq := (unionEq cap pk ht).2
    apply singleton_subset_iff.mpr
    by_contra miss
    have dis : Disjoint ({h} : Finset (Fin n)) T :=
      disjoint_left.mpr fun i hi it => miss ((mem_singleton.mp hi) ▸ it)
    rw [disjoint_iff_inter_eq_empty.mp dis] at eq
    simp [gap,nb] at eq
  have chooseB (j) : ∃ C, near (bundle_of τ j) C ∧
      (j ≠ b → j ∉ cost p τ b 1 → ¬Eligible p τ b 1 j C) := by
    by_cases hj : j ≠ b ∧ j ∉ cost p τ b 1
    · by_contra! fail
      apply hj.2
      exact (cost_iff p).mpr ⟨hj.1,fun C hc => (fail C hc).2.2⟩
    exact ⟨_,self_near _,fun jb nc => (hj ⟨jb,nc⟩).elim⟩
  choose B bnear free using chooseB
  apply bad
  refine ⟨τ,B,bal,bnear,?_⟩
  intro W nw _ act
  by_contra! weakW
  let V := W.powerset.filter fun S => S.Nonempty ∧ (nb (edges p τ) S).card ≤ S.card
  obtain ⟨S,hs,mn⟩ := exists_min_image V card
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),nw,weakW⟩⟩
  obtain ⟨hw,ns,weak⟩ := mem_filter.mp hs
  have sw := mem_powerset.mp hw
  have atom (U) (sub : U ⊆ S) (nu : U.Nonempty)
      (weakU : (nb (edges p τ) U).card ≤ U.card) : U = S :=
    eq_of_subset_of_card_le sub (mn U
      (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sw),nu,weakU⟩))
  have nh : h ∉ S := by
    intro ht
    obtain ⟨j,v⟩ := act h (sw ht)
    exact noH j _ (bnear j) v
  have dis : Disjoint ({h} : Finset (Fin n)) S :=
    disjoint_left.mpr fun i hi is => nh ((mem_singleton.mp hi) ▸ is)
  obtain ⟨blk,touch⟩ := component cap root least dis weak atom
  obtain ⟨i,is⟩ := ns
  obtain ⟨j,pos⟩ := act i (sw is)
  have hit := (mem_edges p (σ := τ)).mpr ⟨_,bnear j,pos⟩
  have js : j ∈ nb (edges p τ) S := mem_biUnion.mpr ⟨i,is,hit⟩
  have jp : j ∈ nb (edges p τ) ({h} ∪ S) := E3130.mono _ subset_union_right js
  have jb : j ≠ b := fun e => avoids cap blk.1 (e ▸ jp)
  have paid : j ∈ cost p τ b 1 := by
    by_contra nc
    exact free j jb nc ⟨i,pos,blk.2 i (mem_union_right _ is) j hit⟩
  by_cases gs : g ∈ S
  · exact no_paid_block bal cap min blk (mem_union_right _ gs) jp (touch j js) paid
  have sz := bound S gs nh
  have eqN : nb (clip (clip (edges p τ) f) a) S = nb (edges p τ) S := by
    apply eq_of_subset_of_card_le _ (weak.trans sz)
    rw [clip_nb,clip_nb]
    exact (erase_subset a _).trans (erase_subset f _)
  have restrict (T) (sub : T ⊆ S) :
      nb (clip (clip (edges p τ) f) a) T = nb (edges p τ) T := by
    rw [clip_nb,clip_nb]
    refine Subset.antisymm ((erase_subset a _).trans (erase_subset f _)) ?_
    intro k kt
    have ks := E3130.mono (edges p τ) sub kt
    rw [← eqN,clip_nb,clip_nb] at ks
    obtain ⟨ka,ks⟩ := mem_erase.mp ks
    exact mem_erase.mpr ⟨ka,mem_erase.mpr ⟨(mem_erase.mp ks).1,kt⟩⟩
  have ff : f ∉ nb (edges p τ) S := by
    intro fs
    rw [← eqN,clip_nb,clip_nb] at fs
    exact (mem_erase.mp (mem_erase.mp fs).2).1 rfl
  apply ff
  apply mark S
  refine ⟨⟨gs,nh,⟨i,is⟩,le_antisymm ?_ sz,?_⟩,j,?_,?_⟩
  · rw [eqN]
    exact weak
  · intro T sub nt le
    rw [restrict T sub] at le
    exact atom T sub nt le
  · rw [eqN]
    exact js
  intro X hx
  have pk := (same cap blk.1 (Subset.refl _)).trans blk.1
  have jc : j ∈ nb (clip (edges p τ) b) ({h} ∪ S) := by
    rw [clip_nb]
    exact mem_erase.mpr ⟨jb,jp⟩
  obtain ⟨k,v,ok⟩ := ((cost_iff p).mp paid).2 X hx
  refine ⟨k,(mem_union.mp (ok _ pk jc)).resolve_left ?_,v⟩
  intro kh
  exact noH j X hx ((mem_singleton.mp kh) ▸ v)

end CutSwitch

end
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Finset E3130 CutPack
open BDel (balanced near self_near boundary rearrange start)
namespace CutSwitch
variable {n m d : ℕ} {p : Tests n m} {g h a f j i : Fin n}
  {σ τ : Menu n m} {D S T R : Finset (Fin n)}

lemma best_top (od : Opt p (dropRow p g) g d) (bad : ¬Goal p g h)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C) :
    ∃ σ f a D, Top p g h d σ f a D ∧
      ∀ π, Final p (dropRow p g) g d π f → ∀ T, gap (edges p π) T = 1 → D.card ≤ T.card := by
  classical
  obtain ⟨ρ,f,best⟩ := choose_best od
  obtain ⟨E,he⟩ := peak_or_full (restore best.2.1) (must_miss bad ne incl best)
  let W := (univ : Finset (Menu n m × Finset (Fin n))).filter fun z =>
    Final p (dropRow p g) g d z.1 f ∧ gap (edges p z.1) z.2 = 1
  obtain ⟨⟨σ,D⟩,w,mn⟩ := exists_min_image W (fun z => z.2.card)
    ⟨(ρ,E),mem_filter.mpr ⟨mem_univ _,best,he⟩⟩
  have ws : Final p (dropRow p g) g d σ f ∧ gap (edges p σ) D = 1 := (mem_filter.mp w).2
  have m (π) (bp : Final p (dropRow p g) g d π f) (T) (ht : gap (edges p π) T = 1) :
      D.card ≤ T.card := mn (π,T) (mem_filter.mpr ⟨mem_univ _,bp,ht⟩)
  obtain ⟨a,one,af,unpaid⟩ := core_sole bad ne incl ws.1
  have cap := ws.1.2.1
  have bound := restore cap
  have pk := (same bound ws.2 (Subset.refl _)).trans ws.2
  have sm (T) (pt : gap (KK p σ f) T = 1) : D ⊆ T := by
    have pi := (unionEq bound pk pt).2
    rw [same bound ws.2 inter_subset_left] at pi
    have e := eq_of_subset_of_card_le inter_subset_left (m σ ws.1 _ pi)
    exact (show D ⊆ D ∩ T by rw [e]).trans inter_subset_right
  have gd := weak_member cap pk
  have hd : h ∈ D := by
    by_contra no
    have ss : nb (edges p σ) (insert h D) ⊆ nb (edges p σ) D := by
      intro b hb
      obtain ⟨i,hi,ib⟩ := mem_biUnion.mp hb
      rcases mem_insert.mp hi with rfl|id
      · obtain ⟨C,hC,pos⟩ := (mem_edges _).mp ib
        exact mem_biUnion.mpr ⟨g,gd,(mem_edges p).mpr ⟨C,hC,incl C pos⟩⟩
      exact mem_biUnion.mpr ⟨i,id,ib⟩
    have le := card_le_card ss
    have c := orig bound (insert h D)
    have e := ws.2
    unfold gap at e c
    rw [card_insert_of_notMem no] at c
    omega
  exact ⟨σ,f,a,D,⟨⟨cap,ne,af,one,ws.2,sm,gd,hd⟩,ws.1,unpaid⟩,m⟩

lemma resolve_tie {c : ℕ} (bad : ¬Goal p g h)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C)
    (oc : Opt p p g c) (od : Opt p (dropRow p g) g (c+1)) : False := by
  classical
  obtain ⟨σ,f,a,D,r,mn⟩ := best_top od bad ne incl
  have paid := r.paid bad incl od
  have forced (S) (mk : Marked p g h σ f a S) :=
    r.forces bad incl od mk (Or.inr paid)
  have block (τ) (bt : balanced τ) (off : ∀ j, j ≠ a → j ≠ f → bundle_of τ j = bundle_of σ j)
      (yes : ∃ X, near (bundle_of τ a) X ∧ p h X) (no : ∃ X, near (bundle_of τ a) X ∧ ¬p h X) :
      (∀ X, near (bundle_of τ a) X → Hit p D X) ∧
      (∀ X, near (bundle_of τ f) X → ¬Hit p D X) ∧
      (∀ S, Marked p g h σ f a S → ∀ X, near (bundle_of τ f) X → Hit p S X) := by
    have t := top_move od bad incl r paid mn bt off yes no
    exact ⟨t.forced bad incl od,t.toCore.clear_f,fun S mk =>
      t.forces bad incl od (mark_off off mk) (Or.inr (t.paid bad incl od))⟩
  obtain ⟨τ,bt,off,yes,na,nf,seen,stop⟩ := stop_path r.best.1 r.af (p h) (Hit p D)
    (Hit p) (Marked p g h σ f a) (fun X hx => ⟨h,r.hd,hx⟩)
    (r.forced bad incl od) r.toCore.clear_f forced block
  have none : edges p τ h = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨X,hx,pos⟩ := (mem_edges p).mp hj
    by_cases ja : j = a
    · exact na X (ja ▸ hx) pos
    by_cases jf : j = f
    · exact nf X (jf ▸ hx) pos
    rw [off _ ja jf] at hx
    have old : j ∈ edges p σ h := (mem_edges p).mpr ⟨X,hx,pos⟩
    rw [r.sole] at old
    exact ja (mem_singleton.mp old)
  have ad := (accept p (σ := τ) (a := a) (D := D)).mpr yes
  have exit_case : ∃ b, Cap (clip (edges p τ) b) 1 ∧
      (bill p g τ b).card < (bill p g σ f).card := by
    rcases stop with low | ⟨hit,low⟩ | ⟨lo,S,mk,no⟩
    · exact q_exit r.toCore paid off ⟨a,Or.inl rfl,ad,low⟩
    · exact q_exit r.toCore paid off ⟨f,Or.inr rfl,(accept p).mpr hit,low⟩
    have fs : f ∈ nb (edges p σ) S := (accept p).mpr ⟨_,self_near _,forced _ mk _ (self_near _)⟩
    exact mark_exit r.toCore paid off ad lo mk fs ((accept p).mpr (seen _ mk)) no
  obtain ⟨b,cap,lt⟩ := exit_case
  have mn' (π) (bp : balanced π) (cp : Cap (clip (edges p π) b) 1) :
      (bill p g τ b).card ≤ (bill p g π b).card := by
    have e := r.best.2.2.1
    have lb := oc.2 π b bp cp
    omega
  apply endgame (f := f) (a := a) bad ne bt cap mn' none
  · intro T ng nh
    rw [show clip (clip (edges p τ) f) a = UU p σ f a from atom_off off]
    exact r.toCore.u_bound T ng nh
  intro S ms
  exact (accept p).mpr (seen S (mark_off (fun b ba bf => (off b ba bf).symm) ms))

lemma opt_exists {q : Tests n m} (p : Tests n m) (g : Fin n) (bal : balanced σ)
    (cap : Cap (clip (edges q σ) f) 1) : ∃ c, Opt p q g c := by
  classical
  let W := (univ : Finset (Menu n m × Fin n)).filter fun z => balanced z.1 ∧ Cap (clip (edges q z.1) z.2) 1
  obtain ⟨⟨τ,b⟩,w,mn⟩ := exists_min_image W (fun z => (bill p g z.1 z.2).card)
    ⟨(σ,f),mem_filter.mpr ⟨mem_univ _,bal,cap⟩⟩
  exact ⟨_,⟨τ,b,(mem_filter.mp w).2.1,(mem_filter.mp w).2.2,rfl⟩,
    fun π a bp cp => mn (π,a) (mem_filter.mpr ⟨mem_univ _,bp,cp⟩)⟩

end CutSwitch
open CutSwitch

theorem balanced_nested_cut_packing {n m : ℕ} (p : Tests n m) (g h : Fin n)
    (ne : g ≠ h) (incl : ∀ C, p h C → p g C) :
    ∃ (σ : Menu n m) (B : Fin n → Finset (Fin m)), balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ S : Finset (Fin n), S.Nonempty → (g ∉ S ∨ h ∉ S) →
        (∀ i ∈ S, active p B i) → S.card < (nb (edges p σ) S).card := by
  classical
  change Goal p g h
  by_contra bad
  have sat : ∃ σ : Menu n m, balanced σ ∧ Cap (edges p σ) 0 := by
    by_contra fail
    have sc (σ : Menu n m) (b : balanced σ) : ∃ T, (n : ℤ) - n < gap (edges p σ) T := by
      by_contra! no
      exact fail ⟨σ,b,fun S => by simpa using no S⟩
    obtain ⟨σ,B,b,near,st,_⟩ := balanced_cut_packing (Nat.zero_lt_of_lt g.isLt) p sc
    exact bad ⟨σ,B,b,near,fun S nz _ ms => st S nz ms⟩
  obtain ⟨σ,b,full⟩ := sat
  obtain ⟨f,cap,_⟩ := switch (f := g) g full
  obtain ⟨c,oc⟩ := opt_exists p g b (restore cap)
  obtain ⟨d,od⟩ := opt_exists p g b cap
  rcases balanced_nested_cut_gap p g h ne incl c d oc od with ok|⟨e,_⟩
  · exact bad ok
  subst d
  exact resolve_tie bad ne incl oc od
