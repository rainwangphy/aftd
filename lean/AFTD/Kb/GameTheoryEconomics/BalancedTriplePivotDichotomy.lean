import AFTD.Prelude

/-!
# balanced_triple_pivot_dichotomy

Topic: fair_division   Node: 4cd892047989

Provenance: helper lemma. IN-3290, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. See the campaign note pivot.md for the common two-level spare test associated to balanced_triple_core_single_bad. Experiments 90329 and 90691. The matched triple argument covers arbitrary high or low labels on the ordinary triples after leaving isolated items free.

For all natural n,s, label each three-element subset of 3n+s items high or low by an arbitrary predicate H. Either there are n pairwise disjoint high triples, or there is a set Z of s items whose complement can be partitioned into triples with the following property. For each triple e in that partition at most one z in Z fails to lie in a low triple consisting of z and two members of e.
-/

open Finset
set_option maxHeartbeats 1500000
namespace Pivot3290
variable {α : Type} [DecidableEq α]
abbrev Family (α : Type) := Finset (Finset α)
def tiles (P : Finset α → Prop) (V : Finset α) : Prop :=
  ∃ B : Family α, (∀ e ∈ B, e.card = 3 ∧ P e) ∧
    (∀ e ∈ B, ∀ f ∈ B, e ≠ f → Disjoint e f) ∧ B.biUnion id = V
def low (H : Finset α → Prop) (e : Finset α) (z : α) :=
  ∃ Y ⊆ insert z e, Y.card = 3 ∧ z ∈ Y ∧ ¬ H Y
def good (H : Finset α → Prop) (Z e : Finset α) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, ¬ low H e x → ¬ low H e y → x = y
noncomputable def strong (H : Finset α → Prop) (U e : Finset α) := by
  classical
  exact U.filter fun z => ¬ low H e z
def apart (M : Family α) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
def optimal (H : Finset α → Prop) (U : Finset α) (M : Family α) : Prop :=
  (∀ e ∈ M, e.card = 3 ∧ H e ∧ Disjoint e U) ∧ apart M ∧
  ∀ N : Family α, (∀ e ∈ N, e.card = 3 ∧ H e) → apart N → N.card ≤ M.card
def mixedOK (H : Finset α → Prop) (U e f : Finset α) :=
  ∀ z ∈ U, ∃ d ∈ strong H U e, ∃ w ∈ strong H U f, d ≠ z ∧ w ≠ z ∧ d ≠ w
variable {H : Finset α → Prop} {U e f : Finset α} {M : Family α}
end Pivot3290
namespace Pivot3290
open Finset
variable {α : Type} [DecidableEq α]
variable {U e f : Finset α} {M : Family α}

lemma tiles_of {P : Finset α → Prop} (ap : apart M)
    (ok : ∀ a ∈ M, a.card = 3 ∧ P a) : tiles P (M.biUnion id) :=
  ⟨M, ok, ap, rfl⟩

lemma tiles_single {P : Finset α → Prop} (ce : e.card = 3) (pe : P e) : tiles P e := by
  refine ⟨{e}, ?_, ?_, by simp⟩
  · intro a ha
    have h := mem_singleton.mp ha
    subst a
    exact ⟨ce, pe⟩
  · intro a ha b hb ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim

lemma tiles_join {P : Finset α → Prop} (pe : tiles P e) (pf : tiles P f)
    (dis : Disjoint e f) : tiles P (e ∪ f) := by
  obtain ⟨A, ha, da, rfl⟩ := pe
  obtain ⟨B, hb, db, rfl⟩ := pf
  have cross : ∀ a ∈ A, ∀ b ∈ B, Disjoint a b := by
    intro a ma b mb
    apply Finset.disjoint_left.mpr
    intro z za zb
    exact Finset.disjoint_left.mp dis
      (mem_biUnion.mpr ⟨a, ma, za⟩) (mem_biUnion.mpr ⟨b, mb, zb⟩)
  refine ⟨A ∪ B, ?_, ?_, by rw [union_biUnion]⟩
  · intro a ma
    exact (mem_union.mp ma).elim (ha a) (hb a)
  · intro a ma b mb ne
    rcases mem_union.mp ma with ma | ma
    · rcases mem_union.mp mb with mb | mb
      · exact da a ma b mb ne
      · exact cross a ma b mb
    · rcases mem_union.mp mb with mb | mb
      · exact (cross b mb a ma).symm
      · exact db a ma b mb ne

lemma tiles_two {P : Finset α → Prop} (ce : e.card = 3) (cf : f.card = 3)
    (pe : P e) (pf : P f) (dis : Disjoint e f) : tiles P (e ∪ f) :=
  tiles_join (tiles_single ce pe) (tiles_single cf pf) dis

lemma tiles_mono {P Q : Finset α → Prop} (h : tiles P e) (le : ∀ a, P a → Q a) :
    tiles Q e := by
  obtain ⟨A, ha, da, un⟩ := h
  exact ⟨A, fun a ma => ⟨(ha a ma).1, le a (ha a ma).2⟩, da, un⟩

lemma tiles_triples {P : Finset α → Prop} (n : ℕ) (sz : U.card = 3*n)
    (ok : ∀ a ⊆ U, a.card = 3 → P a) : tiles P U := by
  induction n generalizing U with
  | zero =>
    have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, ca⟩ := Finset.exists_subset_card_eq (show 3 ≤ U.card by omega)
    have tail : tiles P (U \ a) := by
      apply ih
      · rw [card_sdiff_of_subset ha]
        omega
      · intro b hb cb
        exact ok b (hb.trans Finset.sdiff_subset) cb
    have full := tiles_join (tiles_single ca (ok a ha ca)) tail Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset ha] at full
    exact full

end Pivot3290
namespace Pivot3290
variable {α : Type} [DecidableEq α]
variable {H : Finset α → Prop} {U e f : Finset α} {M : Family α}

private def packFree (H : Finset α → Prop) (M : Family α) (U : Finset α) : Prop :=
  (∀ t ∈ M, t.card = 3 ∧ H t) ∧ apart M ∧ ∀ t ∈ M, Disjoint t U

private lemma packStart (hm : optimal H U M) : packFree H M U :=
  ⟨fun t ht => ⟨(hm.1 t ht).1, (hm.1 t ht).2.1⟩, hm.2.1,
    fun t ht => (hm.1 t ht).2.2⟩

private lemma packErase (p : packFree H M U) (he : e ∈ M) :
    packFree H (M.erase e) (e ∪ U) := by
  refine ⟨fun t ht => p.1 t (mem_erase.mp ht).2, ?_, ?_⟩
  · intro t ht s hs ne
    exact p.2.1 t (mem_erase.mp ht).2 s (mem_erase.mp hs).2 ne
  · intro t ht
    obtain ⟨ne, h⟩ := mem_erase.mp ht
    exact Finset.disjoint_union_right.mpr ⟨p.2.1 t h e he ne, p.2.2 t h⟩

private lemma packInsert (p : packFree H M U) {A V : Finset α}
    (sa : A ⊆ U) (ca : A.card = 3) (ha : H A)
    (sv : V ⊆ U) (av : Disjoint A V) :
    packFree H (insert A M) V ∧ (insert A M).card = M.card + 1 := by
  have sep : ∀ t ∈ M, Disjoint t A :=
    fun t ht => Finset.disjoint_of_subset_right sa (p.2.2 t ht)
  have fresh : A ∉ M := by
    intro h
    have h0 := (Finset.disjoint_self_iff_empty A).mp (sep A h)
    simp [h0] at ca
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_insert_of_notMem fresh⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact ⟨ca, ha⟩
    · exact p.1 t h
  · intro t ht s hs ne
    rcases mem_insert.mp ht with rfl | h
    · exact (sep s ((mem_insert.mp hs).resolve_left ne.symm)).symm
    · rcases mem_insert.mp hs with rfl | k
      · exact sep t h
      · exact p.2.1 t h s k ne
  · intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact av
    · exact Finset.disjoint_of_subset_right sv (p.2.2 t h)

lemma lowU (hm : optimal H U M) {T : Finset α} (sub : T ⊆ U) (ct : T.card = 3) :
    ¬ H T := by
  intro ht
  obtain ⟨p, hp⟩ := packInsert (packStart hm) sub ct ht (Finset.empty_subset U) (by simp)
  have bound := hm.2.2 _ p.1 p.2.1
  omega

lemma augOne (hm : optimal H U M) (he : e ∈ M) {A B : Finset α}
    (sa : A ⊆ e ∪ U) (sb : B ⊆ e ∪ U) (ca : A.card = 3) (cb : B.card = 3)
    (ab : Disjoint A B) (ha : H A) : ¬ H B := by
  intro hb
  have c0 := Finset.card_erase_add_one he
  obtain ⟨p, cp⟩ := packInsert (packErase (packStart hm) he) sa ca ha sb ab
  obtain ⟨q, cq⟩ := packInsert p (Finset.Subset.refl B) cb hb (Finset.empty_subset B) (by simp)
  have bound := hm.2.2 _ q.1 q.2.1
  omega

lemma augTwo (hm : optimal H U M) (he : e ∈ M) (hf : f ∈ M) (ne : e ≠ f)
    {A B C : Finset α} (sa : A ⊆ e ∪ f ∪ U) (sb : B ⊆ e ∪ f ∪ U)
    (sc : C ⊆ e ∪ f ∪ U) (ca : A.card = 3) (cb : B.card = 3) (cc : C.card = 3)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) (ha : H A) (hb : H B) :
    ¬ H C := by
  intro hc
  have he' : e ∈ M.erase f := mem_erase.mpr ⟨ne, he⟩
  have c0 := Finset.card_erase_add_one hf
  have c1 := Finset.card_erase_add_one he'
  have p0 : packFree H ((M.erase f).erase e) (e ∪ f ∪ U) := by
    rw [Finset.union_assoc]
    exact packErase (packErase (packStart hm) hf) he'
  obtain ⟨p, cp⟩ := packInsert p0 sa ca ha (Finset.union_subset sb sc)
    (Finset.disjoint_union_right.mpr ⟨ab, ac⟩)
  obtain ⟨q, cq⟩ := packInsert p Finset.subset_union_left cb hb Finset.subset_union_right bc
  obtain ⟨r, cr⟩ := packInsert q (Finset.Subset.refl C) cc hc (Finset.empty_subset C) (by simp)
  have bound := hm.2.2 _ r.1 r.2.1
  omega

end Pivot3290
open Finset

namespace Pivot3290

variable {α : Type} [DecidableEq α]
variable {H : Finset α → Prop} {U e f : Finset α} {M : Family α}

lemma pmCard {a d : α} (ce : e.card = 3) (ha : a ∈ e) (hd : d ∉ e) :
    (insert d (e.erase a)).card = 3 := by
  have h : d ∉ e.erase a := fun he => hd (mem_erase.mp he).2
  rw [card_insert_of_notMem h, card_erase_of_mem ha, ce]

lemma pmHigh (hm : optimal H U M) (he : e ∈ M) {a d : α}
    (ha : a ∈ e) (hd : d ∈ strong H U e) :
    d ∈ U ∧ (insert d (e.erase a)).card = 3 ∧ H (insert d (e.erase a)) := by
  classical
  unfold strong at hd
  obtain ⟨hu, hl⟩ := mem_filter.mp hd
  have de : d ∉ e := disjoint_right.mp (hm.1 e he).2.2 hu
  have ct := pmCard (hm.1 e he).1 ha de
  refine ⟨hu, ct, ?_⟩
  by_contra hn
  apply hl
  refine ⟨insert d (e.erase a), ?_, ct, mem_insert_self _ _, hn⟩
  intro p hp
  simp only [mem_insert, mem_erase] at hp ⊢
  grind only

lemma pmSwap {P : Finset α → Prop} {a b : α}
    (ce : e.card = 3) (cf : f.card = 3) (ef : Disjoint e f)
    (ha : a ∈ e) (hb : b ∈ f)
    (pe : P (insert b (e.erase a))) (pf : P (insert a (f.erase b))) :
    tiles P (e ∪ f) := by
  have af : a ∉ f := disjoint_left.mp ef ha
  have be : b ∉ e := disjoint_right.mp ef hb
  have dis : Disjoint (insert b (e.erase a)) (insert a (f.erase b)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have hpq : p ∈ e → p ∉ f := fun h => disjoint_left.mp ef h
    simp only [mem_insert, mem_erase] at hp hq
    grind only
  have eq : insert b (e.erase a) ∪ insert a (f.erase b) = e ∪ f := by
    ext p
    simp only [mem_union, mem_insert, mem_erase]
    grind only
  rw [← eq]
  exact tiles_two (pmCard ce ha be) (pmCard cf hb af) pe pf dis

lemma pmFromPair {Z C : Finset α} {a b : α} (ha : a ∈ C) (hb : b ∈ C)
    (h : ∀ z ∈ Z, ({a,b,z} : Finset α).card = 3 ∧ ¬ H {a,b,z}) :
    good H Z C := by
  intro z hz y _ hn _
  exfalso
  apply hn
  refine ⟨{a,b,z}, ?_, (h z hz).1, by simp, (h z hz).2⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp ⊢
  grind only

lemma pmCross (hm : optimal H U M) (he : e ∈ M) (hf : f ∈ M)
    (ne : e ≠ f) (ok : mixedOK H U e f) {a b : α} (ha : a ∈ e) (hb : b ∈ f) :
    ∀ z ∈ U, ({a,b,z} : Finset α).card = 3 ∧ ¬ H {a,b,z} := by
  intro z hz
  obtain ⟨d, hd, w, hw, dz, wz, dw⟩ := ok z hz
  obtain ⟨du, ca, hA⟩ := pmHigh hm he ha hd
  obtain ⟨wu, cb, hB⟩ := pmHigh hm hf hb hw
  have ef := hm.2.1 e he f hf ne
  have eu := (hm.1 e he).2.2
  have fu := (hm.1 f hf).2.2
  have af : a ∉ f := disjoint_left.mp ef ha
  have be : b ∉ e := disjoint_right.mp ef hb
  have de : d ∉ e := disjoint_right.mp eu du
  have df : d ∉ f := disjoint_right.mp fu du
  have we : w ∉ e := disjoint_right.mp eu wu
  have wf : w ∉ f := disjoint_right.mp fu wu
  have ze : z ∉ e := disjoint_right.mp eu hz
  have zf : z ∉ f := disjoint_right.mp fu hz
  have cc : ({a,b,z} : Finset α).card = 3 := by
    exact card_eq_three.mpr ⟨a,b,z, by grind only, by grind only, by grind only, rfl⟩
  refine ⟨cc, augTwo hm he hf ne ?_ ?_ ?_ ca cb cc ?_ ?_ ?_ hA hB⟩
  · intro p hp
    simp only [mem_insert, mem_erase, mem_union] at hp ⊢
    grind only
  · intro p hp
    simp only [mem_insert, mem_erase, mem_union] at hp ⊢
    grind only
  · intro p hp
    simp only [mem_insert, mem_singleton, mem_union] at hp ⊢
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    have hpq : p ∈ e → p ∉ f := fun h => disjoint_left.mp ef h
    simp only [mem_insert, mem_erase] at hp hq
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    simp only [mem_insert, mem_erase, mem_singleton] at hp hq
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    simp only [mem_insert, mem_erase, mem_singleton] at hp hq
    grind only

lemma mixPair (hm : optimal H U M) (he : e ∈ M) (hf : f ∈ M)
    (ne : e ≠ f) (ok : mixedOK H U e f) : tiles (good H U) (e ∪ f) := by
  have ce := (hm.1 e he).1
  have cf := (hm.1 f hf).1
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < e.card by omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < f.card by omega)
  obtain ⟨a', ha'⟩ := card_pos.mp (show 0 < (e.erase a).card by
    rw [card_erase_of_mem ha, ce]; decide)
  obtain ⟨b', hb'⟩ := card_pos.mp (show 0 < (f.erase b).card by
    rw [card_erase_of_mem hb, cf]; decide)
  refine pmSwap ce cf (hm.2.1 e he f hf ne) ha hb ?_ ?_
  · exact pmFromPair (mem_insert_of_mem ha') (mem_insert_self _ _)
      (pmCross hm he hf ne ok (mem_erase.mp ha').2 hb)
  · exact pmFromPair (mem_insert_self _ _) (mem_insert_of_mem hb')
      (pmCross hm he hf ne ok ha (mem_erase.mp hb').2)

lemma pmLone (hm : optimal H U M) (he : e ∈ M)
    (many : 3 ≤ (strong H U e).card) {b u z : α}
    (hb : b ∈ e) (hu : u ∈ U) (hz : z ∈ U) (uz : u ≠ z) :
    ({b,u,z} : Finset α).card = 3 ∧ ¬ H {b,u,z} := by
  have small : ({u,z} : Finset α).card < (strong H U e).card := by
    have h := card_insert_le u ({z} : Finset α)
    rw [card_singleton] at h
    omega
  obtain ⟨d, hd, dn⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert, mem_singleton] at dn
  obtain ⟨du, ca, hA⟩ := pmHigh hm he hb hd
  have eu := (hm.1 e he).2.2
  have ue : u ∉ e := disjoint_right.mp eu hu
  have ze : z ∉ e := disjoint_right.mp eu hz
  have de : d ∉ e := disjoint_right.mp eu du
  have cb : ({b,u,z} : Finset α).card = 3 :=
    card_eq_three.mpr ⟨b,u,z, by grind only, by grind only, uz, rfl⟩
  refine ⟨cb, augOne hm he ?_ ?_ ca cb ?_ hA⟩
  · intro p hp
    simp only [mem_insert, mem_erase, mem_union] at hp ⊢
    grind only
  · intro p hp
    simp only [mem_insert, mem_singleton, mem_union] at hp ⊢
    grind only
  · refine disjoint_left.mpr ?_
    intro p hp hq
    simp only [mem_insert, mem_erase, mem_singleton] at hp hq
    grind only

lemma mixOne (hm : optimal H U M) (he : e ∈ M) (many : 3 ≤ (strong H U e).card)
    {T : Finset α} (sub : T ⊆ U) (ct : T.card = 3) :
    tiles (good H (U \ T)) (e ∪ T) := by
  have ce := (hm.1 e he).1
  have et : Disjoint e T := by
    refine disjoint_left.mpr ?_
    intro p hp hT
    exact disjoint_left.mp (hm.1 e he).2.2 hp (sub hT)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < e.card by omega)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (e.erase a).card by
    rw [card_erase_of_mem ha, ce]; decide)
  refine pmSwap ce ct et ha hu ?_ ?_
  · refine pmFromPair (mem_insert_of_mem hb) (mem_insert_self _ _) ?_
    intro z hz
    obtain ⟨zu, zt⟩ := mem_sdiff.mp hz
    exact pmLone hm he many (mem_erase.mp hb).2 (sub hu) zu (by grind only)
  · intro z hz y _ hn _
    exfalso
    apply hn
    obtain ⟨zu, zt⟩ := mem_sdiff.mp hz
    have c : (insert z (T.erase u)).card = 3 := pmCard ct hu zt
    refine ⟨insert z (T.erase u), ?_, c, mem_insert_self _ _, lowU hm ?_ c⟩
    · intro p hp
      simp only [mem_insert, mem_erase] at hp ⊢
      grind only
    · intro p hp
      rcases mem_insert.mp hp with rfl | h
      · exact zu
      · exact sub (mem_erase.mp h).2

end Pivot3290
open Finset
set_option maxHeartbeats 1900000
namespace Pivot3290
variable {α : Type} [DecidableEq α]
variable {H : Finset α → Prop} {U e f Z T : Finset α} {M A : Family α}

lemma robust_others (two : 1 < (strong H U e).card) {x : α}
    (xs : x ∈ strong H U e) (zu : Z ⊆ U) (xz : x ∉ Z)
    (no : ¬ mixedOK H U e f) : good H Z f := by
  classical
  intro y hy w hw by' bw
  have ys : y ∈ strong H U f := mem_filter.mpr ⟨zu hy,by'⟩
  have ws : w ∈ strong H U f := mem_filter.mpr ⟨zu hw,bw⟩
  by_contra ne
  apply no
  intro z _
  by_cases h : x = z
  · subst z
    obtain ⟨d,ds,dx⟩ := exists_mem_ne two x
    by_cases dy : d = y
    · exact ⟨d,ds,w,ws,dx,fun eq => xz (eq ▸ hw),fun eq => ne (dy.symm.trans eq)⟩
    exact ⟨d,ds,y,ys,dx,fun eq => xz (eq ▸ hy),dy⟩
  by_cases yz : y = z
  · exact ⟨x,xs,w,ws,h,fun eq => ne (yz.trans eq.symm),fun eq => xz (eq.symm ▸ hw)⟩
  exact ⟨x,xs,y,ys,h,yz,fun eq => xz (eq.symm ▸ hy)⟩

lemma remaining (hm : optimal H U M) (sub : A ⊆ M) :
    Disjoint (A.biUnion id) U := by
  rw [disjoint_biUnion_left]
  exact fun i hi => (hm.1 i (sub hi)).2.2

lemma away (hm : optimal H U M) (he : e ∈ M) (sub : A ⊆ M) (ne : e ∉ A) :
    Disjoint e (A.biUnion id) := by
  rw [disjoint_biUnion_right]
  exact fun f hf => hm.2.1 e he f (sub hf) (fun eq => ne (eq.symm ▸ hf))

lemma cut (he : e ∈ A) :
    A.biUnion id = e ∪ (A.erase e).biUnion id := by
  calc A.biUnion id
    _ = (insert e (A.erase e)).biUnion id := by rw [insert_erase he]
    _ = _ := by rw [biUnion_insert]; rfl

lemma safe_rest (hm : optimal H U M) (sub : A ⊆ M) (tu : T ⊆ U) (zu : Z ⊆ U)
    {t : ℕ} (ct : T.card = 3*t) (ok : ∀ a ∈ A, good H Z a) :
    tiles (good H Z) (A.biUnion id ∪ T) := by
  refine tiles_join (tiles_of ?_ ?_) (tiles_triples t ct ?_) ((remaining hm sub).mono_right tu)
  · exact fun a ha b hb => hm.2.1 a (sub ha) b (sub hb)
  · exact fun a ha => ⟨(hm.1 a (sub ha)).1,ok a ha⟩
  intro a at' ca x hx _ _ bad
  exfalso
  apply bad
  by_cases inside : x ∈ a
  · exact ⟨a,subset_insert _ _,ca,inside,lowU hm (at'.trans tu) ca⟩
  obtain ⟨D,ds,cd⟩ := exists_subset_card_eq (show 2 ≤ a.card by omega)
  have sz : (insert x D).card = 3 := by
    rw [card_insert_of_notMem (fun h => inside (ds h)),cd]
  exact ⟨insert x D,insert_subset_insert x ds,sz,mem_insert_self _ _,
    lowU hm (insert_subset (zu hx) (ds.trans (at'.trans tu))) sz⟩


lemma terminal (hm : optimal H U M) (sub : A ⊆ M) (s t : ℕ)
    (len : U.card = 3*(t+1)+s)
    (no : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ mixedOK H U e f) :
    ∃ Z ⊆ U, Z.card = s ∧ tiles (good H Z) (A.biUnion id ∪ (U \ Z)) := by
  classical
  by_cases h : ∃ e ∈ A, 1 < (strong H U e).card
  · obtain ⟨e,he,two⟩ := h
    obtain ⟨x,xs⟩ := card_pos.mp (show 0 < (strong H U e).card by omega)
    have xu : x ∈ U := (mem_filter.mp xs).1
    obtain ⟨D,ds,cd⟩ := exists_subset_card_eq (show 2 ≤ (U.erase x).card by
      rw [card_erase_of_mem xu]; omega)
    let T := insert x D
    have xt : x ∈ T := mem_insert_self _ _
    have tu : T ⊆ U := insert_subset xu (ds.trans (erase_subset _ _))
    have ct : T.card = 3 := by
      unfold T
      rw [card_insert_of_notMem (fun h => notMem_erase x U (ds h)),cd]
    have rem : (U \ T).card = 3*t+s := by rw [card_sdiff_of_subset tu]; omega
    obtain ⟨Z,zs,cz⟩ := exists_subset_card_eq (show s ≤ (U \ T).card by omega)
    have zu := zs.trans sdiff_subset
    have xz : x ∉ Z := fun h => (mem_sdiff.mp (zs h)).2 xt
    refine ⟨Z,zu,cz,?_⟩
    have other (f) (hf : f ∈ A.erase e) : good H Z f := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hf
      exact robust_others two xs zu xz (no e he f mem (Ne.symm ne))
    by_cases many : 3 ≤ (strong H U e).card
    · have h1 : tiles (good H Z) (e ∪ T) :=
        tiles_mono (mixOne hm (sub he) many tu ct)
          (fun _ g a ha b hb => g a (zs ha) b (zs hb))
      have h2 : tiles (good H Z) ((A.erase e).biUnion id ∪ ((U \ T) \ Z)) :=
        safe_rest hm ((erase_subset _ _).trans sub) (sdiff_subset.trans sdiff_subset) zu
          (t:=t) (by rw [card_sdiff_of_subset zs]; omega) other
      have eq : U \ Z = T ∪ ((U \ T) \ Z) := by
        ext a
        simp only [mem_union,mem_sdiff]
        have au : a ∈ T → a ∈ U := fun ha => tu ha
        have az : a ∈ Z → a ∈ U ∧ a ∉ T := fun ha => mem_sdiff.mp (zs ha)
        tauto
      rw [cut he,eq,union_union_union_comm]
      refine tiles_join h1 h2 ?_
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨away hm (sub he) ((erase_subset _ _).trans sub) (notMem_erase _ _),
        (hm.1 e (sub he)).2.2.mono_right (sdiff_subset.trans sdiff_subset)⟩,
        ⟨(remaining hm ((erase_subset _ _).trans sub)).symm.mono_left tu,
          disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 ha)⟩⟩
    refine safe_rest hm sub sdiff_subset zu (t:=t+1)
      (by rw [card_sdiff_of_subset zu]; omega) ?_
    intro f hf
    by_cases eq : e = f
    · subst f
      intro a ha b hb ba bb
      have sa : a ∈ strong H U e := mem_filter.mpr ⟨zu ha,ba⟩
      have sb : b ∈ strong H U e := mem_filter.mpr ⟨zu hb,bb⟩
      have le : ((strong H U e).erase x).card ≤ 1 := by rw [card_erase_of_mem xs]; omega
      exact card_le_one_iff.mp le (mem_erase.mpr ⟨fun eq => xz (eq ▸ ha),sa⟩)
        (mem_erase.mpr ⟨fun eq => xz (eq ▸ hb),sb⟩)
    exact other f (mem_erase.mpr ⟨Ne.symm eq,hf⟩)
  obtain ⟨Z,zu,cz⟩ := exists_subset_card_eq (show s ≤ U.card by omega)
  refine ⟨Z,zu,cz,safe_rest hm sub sdiff_subset zu (t:=t+1)
      (by rw [card_sdiff_of_subset zu]; omega) ?_⟩
  intro e he a ha b hb ba bb
  have le : (strong H U e).card ≤ 1 := le_of_not_gt fun lt => h ⟨e,he,lt⟩
  exact card_le_one_iff.mp le (mem_filter.mpr ⟨zu ha,ba⟩) (mem_filter.mpr ⟨zu hb,bb⟩)


lemma sweep (hm : optimal H U M) (sub : A ⊆ M) (s t : ℕ)
    (len : U.card = 3*(t+1)+s) :
    ∃ Z ⊆ U, Z.card = s ∧ tiles (good H Z) (A.biUnion id ∪ (U \ Z)) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases find : ∃ e ∈ A, ∃ f ∈ A, e ≠ f ∧ mixedOK H U e f
    · obtain ⟨e,he,f,hf,ne,ok⟩ := find
      have hf' : f ∈ A.erase e := mem_erase.mpr ⟨Ne.symm ne,hf⟩
      let B := (A.erase e).erase f
      have small : B ⊂ A := (erase_ssubset hf').trans (erase_ssubset he)
      have subB := small.1.trans sub
      obtain ⟨Z,zu,cz,p⟩ := ih B small subB
      refine ⟨Z,zu,cz,?_⟩
      have eq : A.biUnion id = e ∪ f ∪ B.biUnion id := by
        rw [cut he,cut hf',← union_assoc]
      rw [eq,union_assoc]
      refine tiles_join (tiles_mono (mixPair hm (sub he) (sub hf) ne ok)
        (fun _ g a ha b hb => g a (zu ha) b (zu hb))) p ?_
      have off : e ∉ B := fun h => notMem_erase e A (mem_of_mem_erase h)
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨away hm (sub he) subB off, (hm.1 e (sub he)).2.2.mono_right sdiff_subset⟩,
        ⟨away hm (sub hf) subB (notMem_erase _ _), (hm.1 f (sub hf)).2.2.mono_right sdiff_subset⟩⟩
    exact terminal hm sub s t len (fun e he f hf ne ok => find ⟨e,he,f,hf,ne,ok⟩)

lemma size_tiles {P : Finset α → Prop} (h : ∀ a ∈ M, a.card = 3 ∧ P a)
    (ap : apart M) : (M.biUnion id).card = 3*M.card := by
  rw [card_biUnion (t := id) (fun a ha b hb ne => ap a ha b hb ne)]
  have eq : ∑ a ∈ M, (id a).card = ∑ _a ∈ M, 3 :=
    sum_congr rfl (fun a ha => (h a ha).1)
  rw [eq]
  simp [Nat.mul_comm]

end Pivot3290
open Pivot3290

theorem balanced_triple_pivot_dichotomy (n s : ℕ) (H : Finset (Fin (3*n+s)) → Prop) :
    (∃ M : Family (Fin (3*n+s)), M.card = n ∧ apart M ∧ ∀ e ∈ M, e.card = 3 ∧ H e) ∨
    (∃ Z : Finset (Fin (3*n+s)), Z.card = s ∧ tiles (good H Z) Zᶜ) := by
  classical
  let F := (univ : Finset (Family (Fin (3*n+s)))).filter fun B =>
     (∀ a ∈ B, a.card = 3 ∧ H a) ∧ apart B
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨M,mem,mx⟩ := exists_max_image F card non
  obtain ⟨high,sep⟩ := (mem_filter.mp mem).2
  by_cases h : n ≤ M.card
  · obtain ⟨A,sub,sz⟩ := exists_subset_card_eq h
    exact Or.inl ⟨A,sz,fun a ha b hb => sep a (sub ha) b (sub hb),fun a ha => high a (sub ha)⟩
  let U := (M.biUnion id)ᶜ
  have hm : optimal H U M := by
    refine ⟨?_,sep,fun N a b => mx N (mem_filter.mpr ⟨mem_univ _,a,b⟩)⟩
    intro e he
    exact ⟨(high e he).1,(high e he).2,disjoint_left.mpr (fun x hx xu =>
      mem_compl.mp xu (mem_biUnion.mpr ⟨e,he,hx⟩))⟩
  have len : U.card = 3*(n-M.card-1+1)+s := by
    unfold U
    rw [card_compl,Fintype.card_fin,size_tiles high sep]
    omega
  obtain ⟨Z,zu,sz,sol⟩ := sweep hm (Subset.refl _) s (n-M.card-1) len
  have eq : M.biUnion id ∪ (U \ Z) = Zᶜ := by
    ext a
    have az : a ∈ Z → a ∉ M.biUnion id := fun ha => mem_compl.mp (zu ha)
    simp only [mem_union,mem_sdiff,U,mem_compl]
    tauto
  rw [eq] at sol
  exact Or.inr ⟨Z,sz,sol⟩
