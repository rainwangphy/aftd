import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount

/-!
# fixed_core_all_nested_terminal_tests

Topic: graphs   Node: 313d377434c1

Provenance: helper lemma. Metric-tree hull and terminal flag reductions for the fixed-core reconstruction question, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

For any two terminal-covering placements on the same finite tree with equal full original record counts, the sum over every ordered inclusion of nonempty terminal subsets S inside T of any additive test on their sizes and on both pairs of hull cardinalities and attached masses is the same for both placements.
-/

open Finset SimpleGraph RecognizedSeed

namespace TerminalNestedLaw
private theorem prefix_card {q k : ℕ} (p : Equiv.Perm (Fin q)) (hk : k ≤ q) :
    (seen p k).card = k := by
  classical
  rw [seen,card_map]
  let e : Fin k ↪ Fin q := Fin.castLEEmb hk
  have h : univ.filter (fun i : Fin q => i.val < k) = univ.map e := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_map]
    exact ⟨fun hx => ⟨⟨x.val,hx⟩,Fin.ext rfl⟩,
      fun ⟨z,hz⟩ => hz ▸ z.isLt⟩
  rw [h,card_map,card_univ,Fintype.card_fin]

private theorem prefix_mono {q : ℕ} (p : Equiv.Perm (Fin q)) : Monotone (seen p) := by
  intro k l h
  apply Finset.map_subset_map.mpr
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩

private theorem prefix_comp {q : ℕ} (p e : Equiv.Perm (Fin q)) (k : ℕ) :
    seen (p.trans e) k = (seen p k).map e.toEmbedding := by
  simp only [seen,Finset.map_map]; rfl

private def post {I : Type*} (e : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun p := p.trans e
  invFun p := p.trans e.symm
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

private def part {q : ℕ} (S T : Finset (Fin q)) (x : Fin q) : ℕ :=
    if x ∈ S then 0 else if x ∈ T then 1 else 2

private theorem part_counts {q : ℕ} (S T : Finset (Fin q)) (hST : S⊆T) (n : ℕ) :
    (univ.filter fun x => part S T x=n).card =
      if n=0 then S.card else if n=1 then T.card-S.card else if n=2 then q-T.card else 0 := by
  classical
  have h0 : univ.filter (fun x => part S T x=0) = S := by ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S <;> by_cases b:x∈T <;> simp [part,a,b]
  have h1 : univ.filter (fun x => part S T x=1) = T \ S := by ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S <;> by_cases b:x∈T <;> simp [part,a,b]
  have h2 : univ.filter (fun x => part S T x=2) = univ \ T := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S
    · simp [part,a,hST a]
    · by_cases b:x∈T <;> simp [part,a,b]
  rcases n with _|n
  · simp [h0]
  rcases n with _|n
  · simp [h1,card_sdiff_of_subset hST]
  rcases n with _|n
  · simp [h2,card_sdiff_of_subset (subset_univ T)]
  · have hn : univ.filter (fun x => part S T x=n+3) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x _
      unfold part
      split <;> (try split) <;> omega
    simp [hn]

private theorem match_sets {q : ℕ} {A B C D : Finset (Fin q)} (ha : A⊆C) (hb : B⊆D)
    (hs : A.card=B.card) (ht : C.card=D.card) :
    ∃ e : Equiv.Perm (Fin q), A.map e.toEmbedding=B ∧ C.map e.toEmbedding=D := by
  classical
  obtain ⟨e,he⟩ := terminal_flag_histogram_relabel (part A C) (part B D) (fun n => by
    rw [part_counts A C ha,part_counts B D hb,hs,ht])
  have hfirst (x) : e x ∈ B ↔ x ∈ A := by
    have h := he x
    by_cases h1 : x∈A <;> by_cases h2 : e x ∈B <;> by_cases h3 : x∈C <;>
      by_cases h4 : e x∈D <;> simp_all [part]
  have hsecond (x) : e x ∈ D ↔ x ∈ C := by
    have h := he x
    by_cases h1 : x∈A <;> by_cases h2 : e x∈B <;> by_cases h3 : x∈C <;>
      by_cases h4 : e x∈D <;> simp_all [part,Finset.subset_iff]
  refine ⟨e,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (hfirst x).symm
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (hsecond x).symm


def pairs (q s l : ℕ) : Finset (Finset (Fin q) × Finset (Fin q)) :=
    univ.filter (fun w => w.1.card=s ∧ w.2.card=l ∧ w.1 ⊆ w.2)

noncomputable def pairOf {q : ℕ} (s l : ℕ) (p : Equiv.Perm (Fin q)) :=
    (seen p s,seen p l)

private theorem pair_mem {q s l : ℕ} (hs : s ≤ l) (hl : l ≤ q) (p : Equiv.Perm (Fin q)) :
    pairOf s l p ∈ pairs q s l := by
  exact mem_filter.mpr ⟨mem_univ _,prefix_card p (by omega),prefix_card p hl,prefix_mono p hs⟩

private theorem fibers {q s l : ℕ} {U V : Finset (Fin q) × Finset (Fin q)}
    (hu : U ∈ pairs q s l) (hv : V ∈ pairs q s l) :
    (univ.filter fun p : Equiv.Perm (Fin q) => pairOf s l p=U).card =
    (univ.filter fun p : Equiv.Perm (Fin q) => pairOf s l p=V).card := by
  obtain ⟨hs,hl,hi⟩ := (mem_filter.mp hu).2
  obtain ⟨hs',hl',hi'⟩ := (mem_filter.mp hv).2
  obtain ⟨e,he,hf⟩ := match_sets hi hi' (hs.trans hs'.symm) (hl.trans hl'.symm)
  apply terminal_filter_card_relabel _ _ _ _ (post e)
  intro p
  change (seen (p.trans e) s, seen (p.trans e) l)=V ↔ (seen p s, seen p l)=U
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only [prefix_comp,←he,←hf,map_inj]

private theorem unweight {q s l : ℕ} (hs : s ≤ l) (hl : l ≤ q)
    (P : (Finset (Fin q) × Finset (Fin q)) → Prop) [DecidablePred P] :
    (univ.filter fun p : Equiv.Perm (Fin q) => P (pairOf s l p)).card =
      ((pairs q s l).filter P).card *
        (univ.filter fun p : Equiv.Perm (Fin q) => pairOf s l p=pairOf s l (Equiv.refl (Fin q))).card := by
  classical
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Equiv.Perm (Fin q)))
    ((pairs q s l).filter P) (pairOf s l)
  simp only [mem_filter,pair_mem hs hl,true_and] at h
  rw [←h,sum_congr rfl (fun w hw => fibers (mem_filter.mp hw).1 (pair_mem hs hl (Equiv.refl _))),
    sum_const,nsmul_eq_mul]
  rfl

theorem test_hist {q : ℕ} (A B : Finset (Fin q) → ℕ × ℕ)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (hE : ∀ p j, 1 ≤ j → j ≤ q → B (seen (E p) j)=A (seen p j))
    {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) (hl : l ≤ q)
    (P : (ℕ × ℕ) → (ℕ × ℕ) → Prop) [DecidableRel P] :
    ((pairs q s l).filter (fun w => P (A w.1) (A w.2))).card =
      ((pairs q s l).filter (fun w => P (B w.1) (B w.2))).card := by
  classical
  have hw := terminal_filter_card_relabel
    (fun p => P (A (seen p s)) (A (seen p l))) (fun p => P (B (seen p s)) (B (seen p l)))
    (fun p => inferInstance) (fun p => inferInstance) E
    (fun p => by rw [hE p s hs (by omega),hE p l (by omega) hl])
  have ha := unweight hsl hl (fun w => P (A w.1) (A w.2))
  have hb := unweight hsl hl (fun w => P (B w.1) (B w.2))
  have hm := ha.symm.trans (hw.trans hb)
  apply Nat.eq_of_mul_eq_mul_right _ hm
  exact card_pos.mpr ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

def events {q : ℕ} (O : Finset (Fin q) → ℕ × ℕ)
    (w : Finset (Fin q) × Finset (Fin q)) := (O w.1,O w.2)

theorem test_sum {q : ℕ} {R : Type*} [AddCommMonoid R] (A B : Finset (Fin q) → ℕ × ℕ)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (hE : ∀ p j, 1 ≤ j → j ≤ q → B (seen (E p) j)=A (seen p j))
    {s l : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l) (hl : l ≤ q) (F : (ℕ × ℕ) × (ℕ × ℕ) → R) :
    (∑ w ∈ pairs q s l, F (events A w)) = ∑ w ∈ pairs q s l,F (events B w) := by
  classical
  let D := pairs q s l
  let W := D.image (events A) ∪ D.image (events B)
  have regroup (O : Finset (Fin q) → ℕ × ℕ) (ho : ∀ w∈D,events O w∈W) :
      (∑ w ∈ D,F (events O w))=∑ z ∈ W,((D.filter fun w => events O w=z).card) • F z := by
    have h := sum_fiberwise_eq_sum_filter' D W (events O) F
    rw [filter_eq_self.mpr ho] at h
    simpa only [sum_const] using h.symm
  rw [regroup A (fun w hw => mem_union_left _ (mem_image_of_mem _ hw)),
      regroup B (fun w hw => mem_union_right _ (mem_image_of_mem _ hw))]
  apply sum_congr rfl
  intro z _
  have h := test_hist A B E hE hs hsl hl (fun u v => (u,v)=z)
  exact congrArg (fun n : ℕ => n • F z) h

end TerminalNestedLaw


open Finset SimpleGraph RecognizedSeed TerminalNestedLaw

namespace CutObservable

def chains (q : ℕ) : Finset (Finset (Fin q) × Finset (Fin q)) :=
    univ.filter (fun w => w.1.Nonempty ∧ w.1 ⊆ w.2)

def ranks {q : ℕ} (w : Finset (Fin q) × Finset (Fin q)) := (w.1.card,w.2.card)

private theorem regroup {q : ℕ} {R : Type*} [AddCommMonoid R]
    (F : (Finset (Fin q) × Finset (Fin q)) → R) :
    (∑ w ∈ chains q,F w) =
      ∑ z ∈ (chains q).image ranks, ∑ w ∈ (chains q).filter (fun w => ranks w=z),F w :=
  (sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem ranks hw) F).symm

theorem all_tests {q : ℕ} {R : Type*} [AddCommMonoid R] (A B : Finset (Fin q) → ℕ × ℕ)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (hE : ∀ p j,1 ≤ j → j ≤ q → B (seen (E p) j)=A (seen p j))
    (F : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) → R) :
    (∑ w ∈ chains q,F (ranks w) (events A w)) = ∑ w ∈ chains q,F (ranks w) (events B w) := by
  classical
  rw [regroup,regroup (fun w => F (ranks w) (events B w))]
  apply sum_congr rfl
  rintro ⟨s,l⟩ hz
  obtain ⟨v,hv,hz⟩ := mem_image.mp hz
  have hv' := (mem_filter.mp hv).2
  have hs : 1 ≤ s := by have h := hv'.1.card_pos; have e := congrArg Prod.fst hz; change v.1.card=s at e; omega
  have hl : l ≤ q := by have h := card_le_univ v.2; have e := congrArg Prod.snd hz; change v.2.card=l at e; simpa [e] using h
  have hsl : s ≤ l := by
    have ss := congrArg Prod.fst hz
    have ll := congrArg Prod.snd hz
    change v.1.card=s at ss
    change v.2.card=l at ll
    simpa [ss,ll] using card_le_card hv'.2
  have he : (chains q).filter (fun w => ranks w=(s,l)) = pairs q s l := by
    ext w
    simp only [mem_filter,chains,pairs,mem_univ,true_and,Prod.ext_iff,ranks]
    constructor
    · rintro ⟨⟨_,h⟩,h1,h2⟩; exact ⟨h1,h2,h⟩
    · rintro ⟨h1,h2,h⟩; exact ⟨⟨card_pos.mp (by omega),h⟩,h1,h2⟩
  have cc (O : Finset (Fin q) → ℕ × ℕ) :
      (∑ w ∈ (chains q).filter (fun w => ranks w=(s,l)),F (ranks w) (events O w)) =
        ∑ w ∈ pairs q s l,F (s,l) (events O w) := by
    rw [←he]
    apply sum_congr rfl
    intro w hw
    rw [(mem_filter.mp hw).2]
  rw [cc,cc]
  exact test_sum _ _ E hE hs hsl hl (F (s,l))

end CutObservable

open Finset SimpleGraph RecognizedSeed TerminalNestedLaw CutObservable in
theorem fixed_core_all_nested_terminal_tests {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w)
    {R : Type*} [AddCommMonoid R] (F : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) → R) :
    (∑ w ∈ chains q,F (ranks w) (events (obs G t a) w)) =
      ∑ w ∈ chains q,F (ranks w) (events (obs G t b) w) := by
  obtain ⟨E,hE⟩ := flag_coupling G t a b (fixed_core_terminal_mass_flag_law hv G ht t henum a b ha hb hlaw)
  exact all_tests _ _ E hE F
