import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull

/-!
# subadditive_half_mms_grouped_trials

Topic: fair_division   Node: bd894b45451c

Provenance: original. Related work: OP-4106, arXiv:2612.31277 §4. Builds on subadditive_half_mms_three_occurrences and the classwise cut argument of arXiv:2502.05141. Experiments with the mms_trial_groups tool, including 74806.

Let n be positive and m a natural number. Give each of n agents a normalized monotone subadditive real valuation on the m goods and n candidate bundles indexed by j, each worth at least that agent's n-way maximin share. Let V be a finite type of trials and B a type. Each trial x chooses one candidate label A(x,i) per agent i. For each agent i there is a bijection L i from V to B times the n labels. Distinct trials with the same first coordinate under L i agree at i and differ at every other agent. For each good, either it belongs to at most min(n,3) of all the indexed candidates, or some trial selects every candidate containing it and every trial selecting at least two such candidates for distinct agents selects all of them. Then some complete allocation gives every agent at least half their n-way maximin share.
-/

namespace MmsAxis
open Finset
variable {n : ℕ} [NeZero n] {V B α : Type} [Fintype V] [Fintype α] [DecidableEq α]
    {A : V → Tuple n} {L : Fin n → V ≃ B × Fin n}
    {C : Idx n → Finset α} {U : Idx n → Finset α → Prop}

omit [NeZero n] in
lemma tight (L : Fin n → V ≃ B × Fin n) (loss : V → Fin n → Prop)
    (existsLoss : ∀ x, ∃ i, loss x i)
    (cover : ∀ i x y, (L i x).1 = (L i y).1 → loss x i → loss y i → x = y) :
    (∀ x, ∃! i, loss x i) ∧ ∀ i x, ∃ y, (L i x).1 = (L i y).1 ∧ loss y i := by
  classical
  choose g hg using existsLoss
  let F (p : V × Fin n) : V × Fin n :=
    ((L (g p.1)).symm ((L (g p.1) p.1).1,p.2),g p.1)
  have inj : Function.Injective F := by
    rintro ⟨x,k⟩ ⟨y,l⟩ e
    have eq : g x = g y := congrArg Prod.snd e
    have h : (L (g x)).symm ((L (g x) x).1,k) =
        (L (g y)).symm ((L (g y) y).1,l) := congrArg Prod.fst e
    rw [eq] at h
    have d := (L (g y)).symm.injective h
    exact Prod.ext (cover (g y) x y (Prod.mk.inj d).1 (eq ▸ hg x) (hg y))
      (Prod.mk.inj d).2
  have reach (i x) : ∃ y, (L i x).1 = (L i y).1 ∧ g y = i := by
    obtain ⟨⟨y,k⟩,he⟩ := Finite.surjective_of_injective inj (x,i)
    have eq : g y = i := congrArg Prod.snd he
    have b : (L (g y)).symm ((L (g y) y).1,k) = x := congrArg Prod.fst he
    rw [eq] at b
    exact ⟨y,by rw [← b]; simp,eq⟩
  constructor
  · refine fun x => ⟨g x,hg x,fun i l => ?_⟩
    obtain ⟨y,e,r⟩ := reach i x
    exact r.symm.trans (congrArg g (cover i x y e l (r ▸ hg y)).symm)
  intro i x
  obtain ⟨y,e,r⟩ := reach i x
  exact ⟨y,e,r ▸ hg y⟩

def line (A : V → Tuple n) (L : Fin n → V ≃ B × Fin n) :=
  ∀ i x y, x ≠ y → (L i x).1 = (L i y).1 → apart (A x) (A y) i

def together (A : V → Tuple n) (G : Finset (Idx n)) :=
  (∃ v, ∀ l ∈ G, mark (A v) l.1 = l) ∧
  ∀ x i j, i ≠ j → mark (A x) i ∈ G → mark (A x) j ∈ G →
    ∀ l ∈ G, mark (A x) l.1 = l

omit [Fintype V] [NeZero n] in
lemma parallel_offer (G : Finset (Idx n)) (h : G.card ≤ min n 3 ∨ together A G)
    (u : V) (r : Fin n) (own : ∀ j, mark (A u) j ∈ G → mark (A u) r ∈ G) :
    ∃ p : V → Fin n → Prop,
      (∀ x i j, p x i → p x j → i = j) ∧
      (∀ i, p u i → i = r) ∧
      ∀ x y i, apart (A x) (A y) i → mark (A x) i ∈ G → p x i ∨ p y i := by
  classical
  rcases h with h | h
  · obtain ⟨p,d,t,w⟩ := offer G (h.trans (min_le_right _ _)) (A u) r own
    exact ⟨fun v => p (A v),fun v => d (A v),t,fun x y => w (A x) (A y)⟩
  let p := fun v i => mark (A v) i ∈ G ∧ ∀ j, mark (A v) j ∈ G → i = j
  refine ⟨p,fun _ _ _ a b => a.2 _ b.1,fun _ a => a.2 _ (own _ a.1),?_⟩
  intro x y i a m
  by_cases w : p x i
  · exact Or.inl w
  have eq : mark (A x) i = mark (A y) i := Prod.ext rfl a.1
  refine Or.inr ⟨eq ▸ m,?_⟩
  intro j hj
  by_contra ne
  obtain ⟨k,hk,nk⟩ := not_forall.mp (show ¬ ∀ k, mark (A x) k ∈ G → i=k from
    fun yes => w ⟨m,yes⟩) |>.imp fun _ h' => Classical.not_imp.mp h'
  exact a.2 j (Ne.symm ne) (congrArg Prod.snd (h.2 x i k nk m hk _ hj))

lemma parallel (hL : line A L) (h : ∀ l, mms_self_dual (C l) (U l))
    (group : ∀ z, let G := univ.filter (fun l => z ∈ C l); G.card ≤ min n 3 ∨ together A G) :
    ∃ x : Tuple n, ∃ X : Fin n → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (mark x i) (X i) := by
  classical
  by_contra fail
  let G (z : α) := univ.filter (fun l => z ∈ C l)
  have mem (z : α) (l) : l ∈ G z ↔ z ∈ C l := by simp [G]
  let D (u : V) (i : Fin n) := C (mark (A u) i)
  have reach (u : V) (f : α → Fin n) (hf : Serves (D u) f) :
      ∃ M : V → Fin n → Finset α,
        (∀ x, Pairwise (fun i j => Disjoint (M x i) (M x j))) ∧ M u = get f ∧
        (∀ x, ∃! i, ¬ U (mark (A x) i) (M x i)) ∧
        ∀ i x, ∃ y, (L i x).1 = (L i y).1 ∧ ¬ U (mark (A y) i) (M y i) := by
    choose p d bias link using fun z => parallel_offer (G z) (group z) u (f z)
      (fun j w => (mem z _).mpr (hf z j ((mem z _).mp w)))
    let M := fun (x : V) (i : Fin n) =>
      if x = u then get f i else univ.filter (fun z => p z x i)
    have dis (x) : Pairwise (fun i j => Disjoint (M x i) (M x j)) := by
      intro i j ne
      apply disjoint_left.mpr
      intro z hi hj
      by_cases eq : x = u
      · simp only [M,eq,if_true,mem_get] at hi hj
        exact ne (hi.symm.trans hj)
      simp only [M,if_neg eq,mem_filter] at hi hj
      exact ne (d z x i j hi.2 hj.2)
    have sub (z x i) (hz : p z x i) : z ∈ M x i := by
      by_cases eq : x = u
      · subst x; simpa [M] using (bias z i hz).symm
      simp only [M,if_neg eq]
      exact mem_filter.mpr ⟨mem_univ _,hz⟩
    refine ⟨M,dis,by simp [M], tight L (fun x i => ¬ U (mark (A x) i) (M x i))
      (fun x => not_forall.mp (fun win => fail ⟨A x,M x,dis x,win⟩)) ?_⟩
    intro i x y e px py
    by_contra ne
    have a := hL i x y ne e
    have eq : mark (A y) i = mark (A x) i := Prod.ext rfl a.1.symm
    rw [eq] at py
    have win : U (mark (A x) i) (C (mark (A x) i) \ M x i) :=
      Classical.byContradiction fun q => px (((h _).2 _).mpr q)
    apply py
    apply (h _).1 _ _ _ win
    intro z hz
    obtain ⟨m,r⟩ := mem_sdiff.mp hz
    exact sub z y i ((link z x y i a ((mem z _).mpr m)).resolve_left (fun a => r (sub _ _ _ a)))
  have pair (u) : ∃ i j, i ≠ j ∧ U (mark (A u) i) = U (mark (A u) j) := by
    apply local_pair (fun i => h (mark (A u) i))
    intro f hf
    obtain ⟨M,_,eq,one,_⟩ := reach u f hf
    rw [← eq]
    exact one u
  have partner (u : V) (i : Fin n) :
      ∃ y j, apart (A u) (A y) i ∧ i ≠ j ∧ U (mark (A u) i) = U (mark (A y) j) := by
    have good (z : α) : ∃ j, (∀ a, z ∈ D u a → z ∈ D u j) ∧ (z ∈ D u i → j=i) := by
      by_cases p : z ∈ D u i
      · exact ⟨i,fun _ _ => p,fun _ => rfl⟩
      by_cases q : ∃ a, z ∈ D u a
      · obtain ⟨a,ha⟩ := q
        exact ⟨a,fun _ _ => ha,fun e => (p e).elim⟩
      exact ⟨i,fun a m => (q ⟨a,m⟩).elim,fun _ => rfl⟩
    choose f hf top using good
    obtain ⟨M,d,eq,one,hit⟩ := reach u f hf
    obtain ⟨y,e,lose⟩ := hit i u
    have ne : u ≠ y := by
      rintro rfl
      rw [eq] at lose
      exact lose ((h _).1 _ _ (fun z hz => mem_get.mpr (top z hz)) (mms_self_dual_full (h _)).2.1)
    have a := hL i u y ne e
    have same : mark (A u) i = mark (A y) i := Prod.ext rfl a.1
    obtain ⟨j,k,jk,p⟩ := pair y
    have which : i=j ∨ i=k := by
      by_contra! both
      have w (l) (hl : i ≠ l) : U (mark (A y) l) (M y l) :=
        Classical.byContradiction (fun no => hl ((one y).unique lose no))
      have v := w k both.2
      rw [← p] at v
      apply ((h _).2 _).mp (w j both.1)
      apply (h _).1 _ _ _ ((mms_self_dual_local (h _) _).mpr v)
      exact fun z hz => mem_sdiff.mpr
        ⟨(mem_inter.mp hz).1,fun m => disjoint_left.mp (d y jk) m (mem_inter.mp hz).2⟩
    rw [same]
    rcases which with rfl|rfl
    · exact ⟨y,k,a,jk,p⟩
    exact ⟨y,j,a,jk.symm,p.symm⟩
  let E (l : Idx n) := (C l).filter (fun z => (G z).card ≤ min n 3)
  have clean (l : Idx n) (S) (w : U l S) : U l (E l ∩ S) := by
    let F := univ.filter (fun T => T ⊆ S ∧ U l T)
    have non : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.refl _,w⟩⟩
    obtain ⟨R,b,m⟩ := F.exists_min_image Finset.card non
    obtain ⟨s,wR⟩ := (mem_filter.mp b).2
    have supp (l' : Idx n) (e : U l = U l') : R ⊆ C l' := by
      have ww : U l (C l' ∩ R) := by
        rw [e] at wR ⊢
        exact (mms_self_dual_local (h l') R).mpr wR
      have eq : C l' ∩ R = R := eq_of_subset_of_card_le inter_subset_right
        (m _ (mem_filter.mpr ⟨mem_univ _,inter_subset_right.trans s,ww⟩))
      exact fun z hz => (mem_inter.mp (eq.symm ▸ hz : z ∈ C l' ∩ R)).1
    apply (h _).1 _ _ _ wR
    intro z hz
    have zl := supp l rfl hz
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨zl,?_⟩,s hz⟩
    rcases group z with small|⟨⟨u,all⟩,_⟩
    · exact small
    have lu := all l ((mem _ _).mpr zl)
    obtain ⟨y,j,a,ne,same⟩ := partner u l.1
    rw [lu] at same
    have other := all _ ((mem z _).mpr (supp _ same hz))
    exact (a.2 j ne.symm (congrArg Prod.snd other)).elim
  have rules (l) : mms_self_dual (E l) (U l) := by
    refine ⟨(h l).1,fun S => ⟨fun w v => ((h l).2 S).mp w
      ((h l).1 _ _ (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) v),?_⟩⟩
    intro no
    apply ((h l).2 _).mpr
    intro bad
    apply no
    apply (h _).1 _ _ _ (clean l _ bad)
    exact fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).1,(mem_sdiff.mp (mem_inter.mp hz).2).2⟩
  apply fail
  apply three rules
  intro z
  by_cases e : (G z).card ≤ min n 3
  · exact le_trans (card_le_card (fun l hl => (mem _ _).mpr
      (mem_filter.mp (mem_filter.mp hl).2).1)) e
  have nil : (univ.filter fun l => z ∈ E l) = ∅ := by
    ext l
    simp only [E,mem_filter,e,and_false,notMem_empty]
  rw [nil,card_empty]
  exact Nat.zero_le _

end MmsAxis

theorem subadditive_half_mms_grouped_trials {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n × Fin n → Finset (Fin m))
    (hc : ∀ l, maximin_share (v l.1) n ≤ v l.1 (C l))
    {V B : Type} [Fintype V] (A : V → Fin n → Fin n) (L : Fin n → V ≃ B × Fin n)
    (lines : ∀ i x y, x ≠ y → (L i x).1 = (L i y).1 →
      A x i = A y i ∧ ∀ j, j ≠ i → A x j ≠ A y j)
    (groups : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ min n 3 ∨
      ((∃ u, ∀ i j, z ∈ C (i,j) → A u i = j) ∧
       ∀ x i j, i ≠ j → z ∈ C (i,A x i) → z ∈ C (j,A x j) →
         ∀ a b, z ∈ C (a,b) → A x a = b)) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  choose W h val using fun l => MmsAxis.pad C l (v l.1) (hv l.1)
  have gg (z : MmsAxis.Goods n (Fin m)) :
      (Finset.univ.filter (fun l => z ∈ MmsAxis.plus C l)).card ≤ min n 3 ∨
      MmsAxis.together A (Finset.univ.filter (fun l => z ∈ MmsAxis.plus C l)) := by
    cases z with
    | inr a =>
      left
      have eq : (Finset.univ.filter fun l => Sum.inr a ∈ MmsAxis.plus C l) = {a} := by
        ext; simp [MmsAxis.plus,eq_comm]
      rw [eq,Finset.card_singleton]
      exact le_min hn (by decide)
    | inl z =>
      have eq : (Finset.univ.filter fun l => Sum.inl z ∈ MmsAxis.plus C l) =
          Finset.univ.filter fun l => z ∈ C l := by ext; simp [MmsAxis.plus]
      rw [eq]
      rcases groups z with g|⟨⟨u,all⟩,full⟩
      · exact .inl g
      right
      refine ⟨⟨u,?_⟩,?_⟩
      · rintro ⟨i,j⟩ h
        exact Prod.ext rfl (all i j (Finset.mem_filter.mp h).2)
      rintro x i j ne a b ⟨k,l⟩ hl
      exact Prod.ext rfl (full x i j ne (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
        k l (Finset.mem_filter.mp hl).2)
  obtain ⟨x,X,d,w⟩ := MmsAxis.parallel (A:=A) (L:=L) lines h gg
  let σ (z : Fin m) := if h : ∃ i, Sum.inl z ∈ X i then h.choose else 0
  refine ⟨σ,fun i => ?_⟩
  have sub : MmsAxis.realPart (X i) ⊆ bundle_of σ i := by
    intro z hz
    have p := MmsAxis.mem_real.mp hz
    have ex : ∃ k, Sum.inl z ∈ X k := ⟨i,p⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold σ
    rw [dif_pos ex]
    by_contra ne
    exact Finset.disjoint_left.mp (d ne) ex.choose_spec p
  exact (mul_le_mul_of_nonneg_left (hc (MmsAxis.mark x i)) (by norm_num : (0 : ℝ) ≤ 1/2)).trans
    ((val _ _ (w i)).trans ((hv i).2.1.2 _ _ sub))
