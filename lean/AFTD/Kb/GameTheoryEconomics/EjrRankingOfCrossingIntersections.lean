import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrLargestBlock
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores

/-!
# ejr_ranking_of_crossing_intersections

Topic: social_choice   Node: 2e616dd0243b

Provenance: helper lemma. OP-22, arXiv:2007.01795 open question 2. Compare arXiv:2302.01989 Proposition 8 for two adjacent sizes and arXiv:2612.35194 page 2 for the open prefix question. This extends the three-size argument in ejr_ranking_window.

In an approval profile with n positive voters, let a ≤ t ≤ m. Suppose that whenever G is L-cohesive at t, H is r-cohesive at some k in [a,t], 1 ≤ r < L, |H| > |G|, and r n > |G| k with either r n ≥ |G| k + n or r n + n > |G| k + 3|G|, then the following holds. Every group F meeting H that is q-cohesive at t with r < q ≤ L and with |F| ≤ |G| when q = L has a voter in both G and H. There exists a single ranking whose prefixes have EJR at all sizes from a through t.
-/

open Finset

private theorem ejr_overrun_add {n k b v u s g z : ℕ}
    (hn : 0 < n) (sz : s ≤ n) (part : z + g = s) (cost : u*n ≤ v*n+b*n)
    (cap : b*n ≤ s*k)
    (block : b*n ≤ g*k ∨ (b*n < g*k+n ∧ b*n+n ≤ g*k+3*g))
    (rest : v*n ≤ z*k ∨ (v*n < z*k+n ∧ v*n+n < z*k+3*z)) :
    u*n ≤ s*k ∨ (u*n < s*k+n ∧ u*n+n < s*k+3*s) := by
  have sk : s*k = z*k + g*k := by rw [← part, Nat.add_mul]
  by_cases hz : z = 0
  · subst z
    simp only [Nat.zero_mul] at rest sk
    omega
  omega

private theorem ejr_blend_core {n m a t h L : ℕ} (A : Fin n → Finset (Fin m))
    (S G H : Finset (Fin n)) (d : ℕ → ℕ) (mono : Monotone d) (hL : h ≤ L)
    (gc : is_ejr_cohesive_group A t L G)
    (hc : h ≤ (Finset.univ.filter fun c => ∀ i ∈ H, c ∈ A i).card)
    (fit : ∀ k, a ≤ k → k ≤ t → d k ≤ L ∧ ∀ r, 1 ≤ r → ∀ F ⊆ S,
      is_ejr_cohesive_group A k r F → r ≤ d k)
    (triple : ∀ r, h < r → ∀ F ⊆ S, is_ejr_cohesive_group A t r F →
      ¬ Disjoint F H → ∃ i ∈ F, i ∈ G ∧ i ∈ H) :
    ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, a ≤ k → k ≤ t →
      (U k).card = d k ∧
      ∀ r, 1 ≤ r → ∀ F ⊆ S, is_ejr_cohesive_group A k r F →
        ¬ Disjoint F H → ∃ i ∈ F, r ≤ (A i ∩ U k).card := by
  classical
  let common (E : Finset (Fin n)) := univ.filter fun x => ∀ i ∈ E, x ∈ A i
  obtain ⟨B,bH,b⟩ := exists_subset_card_eq (show h ≤ (common H).card from hc)
  have room : L - h ≤ (common G \ B).card := by
    have e := card_le_card_sdiff_add_card (s:=common G) (t:=B)
    have := show L ≤ (common G).card from gc.2
    omega
  obtain ⟨D,dG,dc⟩ := exists_subset_card_eq room
  let P (E : Finset (Fin m)) (j : ℕ) := (E.toList.take j).toFinset
  have sub (E : Finset (Fin m)) (j : ℕ) : P E j ⊆ E := by
    intro x hx
    exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have nest (E : Finset (Fin m)) (i j : ℕ) (w : i ≤ j) : P E i ⊆ P E j := by
    intro x hx
    apply List.mem_toFinset.mpr
    apply List.mem_of_mem_take (i:=i)
    rw [List.take_take,min_eq_left w]
    exact List.mem_toFinset.mp hx
  have count (E : Finset (Fin m)) (j : ℕ) : (P E j).card = min j E.card := by
    have nod : (E.toList.take j).Nodup := (List.take_sublist _ _).nodup E.nodup_toList
    unfold P
    rw [List.toFinset_card_of_nodup nod,List.length_take,length_toList]
  let U := fun k => P B (d k) ∪ P D (d k - h)
  have um : Monotone U := by
    intro j k hj
    exact union_subset_union (nest B _ _ (mono hj)) (nest D _ _ (Nat.sub_le_sub_right (mono hj) h))
  refine ⟨U,um,fun k hk kt => ?_⟩
  obtain ⟨dk,dem⟩ := fit k hk kt
  have db : Disjoint B D := Disjoint.mono_right dG disjoint_sdiff
  have dis : Disjoint (P B (d k)) (P D (d k - h)) :=
    Disjoint.mono (sub B _) (sub D _) db
  have ct : (U k).card = d k := by
    unfold U
    rw [card_union_of_disjoint dis,count,count,b,dc]
    omega
  refine ⟨ct,?_⟩
  intro r hr F fs fc meet
  have rd := dem r hr F fs fc
  have commonH (i) (hi : i ∈ H) : P B (d k) ⊆ A i :=
    fun _ hx => (mem_filter.mp (bH (sub B _ hx))).2 i hi
  rcases le_or_gt r h with low|high
  · obtain ⟨i,fi,hi⟩ := not_disjoint_iff.mp meet
    have e : P B (d k) ⊆ A i ∩ U k := subset_inter (commonH i hi) subset_union_left
    refine ⟨i,fi,le_trans ?_ (card_le_card e)⟩
    rw [count,b]
    exact le_min rd low
  have ft : is_ejr_cohesive_group A t r F :=
    ⟨fc.1.trans (Nat.mul_le_mul_left _ kt),fc.2⟩
  obtain ⟨i,fi,gi,hi⟩ := triple r high F fs ft meet
  have all : U k ⊆ A i := by
    apply union_subset (commonH i hi)
    intro x hx
    exact (mem_filter.mp (mem_sdiff.mp (dG (sub D _ hx))).1).2 i gi
  refine ⟨i,fi,?_⟩
  rw [inter_eq_right.mpr all,ct]
  exact rd

set_option maxHeartbeats 2200000 in

theorem ejr_ranking_of_crossing_intersections {n m a t : ℕ}
    (A : Fin n → Finset (Fin m)) (hn : 0 < n) (atop : a ≤ t) (top : t ≤ m)
    (overlap : ∀ L G, is_ejr_cohesive_group A t L G →
      ∀ k, a ≤ k → k ≤ t → ∀ r, 1 ≤ r → r < L →
      ∀ H, is_ejr_cohesive_group A k r H → G.card < H.card →
      ¬ (r*n ≤ G.card*k ∨ (r*n < G.card*k+n ∧ r*n+n ≤ G.card*k+3*G.card)) →
      ∀ q, r < q → q ≤ L → ∀ F, is_ejr_cohesive_group A t q F →
        (q = L → F.card ≤ G.card) → ¬ Disjoint F H →
        ∃ i ∈ F, i ∈ G ∧ i ∈ H) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k : ℕ, a ≤ k → k ≤ t →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  classical
  have up {k j : ℕ} (le : k ≤ j) {r} {H} (h : is_ejr_cohesive_group A k r H) :
      is_ejr_cohesive_group A j r H :=
    ⟨h.1.trans (Nat.mul_le_mul_left _ le),h.2⟩
  have cores (S : Finset (Fin n)) :
      ∃ U : ℕ → Finset (Fin m), Monotone U ∧
        ∀ k, a ≤ k → k ≤ t →
          ((U k).card*n ≤ S.card*k ∨
            ((U k).card*n < S.card*k+n ∧ (U k).card*n+n < S.card*k+3*S.card)) ∧
          ∀ r, 1 ≤ r → ∀ F ⊆ S, is_ejr_cohesive_group A k r F →
            ∃ i ∈ F, r ≤ (A i ∩ U k).card := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases existsPos : ∃ l, 1 ≤ l ∧ ∃ G ⊆ S, is_ejr_cohesive_group A t l G
      case neg =>
        refine ⟨fun _ => ∅,fun _ _ _ => Subset.rfl,?_⟩
        intro k ak kt
        refine ⟨Or.inl (by simp),?_⟩
        intro r hr F fs fc
        exact (existsPos ⟨r,hr,F,fs,up kt fc⟩).elim
      obtain ⟨L,G,pos,gs,ne,gc,best⟩ := ejr_largest_block A S hn existsPos
      -- Track the actual maximal demand of the residual electorate.
      let P := fun k r => ∃ F ⊆ S, is_ejr_cohesive_group A k r F
      let d := fun k => Nat.findGreatest (P k) L
      have attained (k) : P k (d k) :=
        Nat.findGreatest_spec (P := P k) (Nat.zero_le L) ⟨∅,empty_subset _,by
          unfold is_ejr_cohesive_group; simp⟩
      have mon : Monotone d := by
        intro j k le
        obtain ⟨F,fs,fc⟩ := attained j
        exact Nat.le_findGreatest (P := P k) (show d j ≤ L from Nat.findGreatest_le _)
          ⟨F,fs,up le fc⟩
      have fit (k) (_ : a ≤ k) (kt : k ≤ t) : d k ≤ L ∧
          ∀ r, 1 ≤ r → ∀ F ⊆ S, is_ejr_cohesive_group A k r F → r ≤ d k := by
        refine ⟨Nat.findGreatest_le _,?_⟩
        intro r hr F fs fc
        exact Nat.le_findGreatest (P := P k) (best r hr F fs (up kt fc)).1 ⟨F,fs,fc⟩
      let ok := fun g k => d k*n ≤ g*k ∨ (d k*n < g*k+n ∧ d k*n+n ≤ g*k+3*g)
      let B := S.powerset.filter fun H => ∃ k, a ≤ k ∧ k ≤ t ∧
        ¬ ok G.card k ∧ is_ejr_cohesive_group A k (d k) H
      -- Switch to the largest group witnessing an excessive cost, if one exists.
      have choose : ∃ H ⊆ S, H.Nonempty ∧ (∀ k, a ≤ k → k ≤ t → ok H.card k) ∧
          ∃ h, h ≤ L ∧ h ≤ (univ.filter fun c => ∀ i ∈ H, c ∈ A i).card ∧
          ∀ r, h < r → ∀ F ⊆ S, is_ejr_cohesive_group A t r F →
            ¬ Disjoint F H → ∃ i ∈ F, i ∈ G ∧ i ∈ H := by
        by_cases has : B.Nonempty
        case neg =>
          refine ⟨G,gs,ne,?_,L,le_rfl,gc.2,?_⟩
          · intro k ak kt
            by_contra bad
            obtain ⟨F,fs,fc⟩ := attained k
            exact has ⟨F,mem_filter.mpr ⟨mem_powerset.mpr fs,k,ak,kt,bad,fc⟩⟩
          · intro r hr F fs fc _
            exact (not_lt_of_ge (best r (pos.trans hr.le) F fs fc).1 hr).elim
        obtain ⟨H,hB,largest⟩ := B.exists_max_image Finset.card has
        obtain ⟨hp,k,ak,kt,bad,hc⟩ := mem_filter.mp hB
        have hs := mem_powerset.mp hp
        have abovePrice : G.card*k < d k*n := lt_of_not_ge (fun h => bad (Or.inl h))
        have hp' : 1 ≤ d k := Nat.pos_of_ne_zero (fun e => by simp [e] at abovePrice)
        have gh : G.card < H.card :=
          Nat.lt_of_mul_lt_mul_right (abovePrice.trans_le hc.1)
        obtain ⟨le,tie⟩ := best _ hp' H hs (up kt hc)
        have lt : d k < L := lt_of_le_of_ne le (fun eq => (not_le_of_gt gh) (tie eq))
        refine ⟨H,hs,card_pos.mp (Nat.zero_le _ |>.trans_lt gh),?_,d k,le,hc.2,?_⟩
        · intro j aj jt
          by_cases good : ok G.card j
          · have mul := Nat.mul_le_mul_right j gh.le
            unfold ok at good ⊢
            omega
          obtain ⟨F,fs,fc⟩ := attained j
          have fh := largest F (mem_filter.mpr ⟨mem_powerset.mpr fs,j,aj,jt,good,fc⟩)
          exact Or.inl (fc.1.trans (Nat.mul_le_mul_right _ fh))
        · intro q rq F fs fc meet
          obtain ⟨ql,tie'⟩ := best q (hp'.trans rq.le) F fs fc
          exact overlap L G gc k ak kt (d k) hp' lt H hc gh bad q rq ql F fc tie' meet
      obtain ⟨H,hs,hne,price,h,hl,common,triple⟩ := choose
      obtain ⟨U,mu,block⟩ := ejr_blend_core A S G H d mon hl gc common fit triple
      obtain ⟨V,mv,rest⟩ := ih (S \ H) (sdiff_ssubset hs hne)
      refine ⟨fun k => V k ∪ U k, fun _ _ e => union_subset_union (mv e) (mu e),?_⟩
      intro k ak kt
      obtain ⟨size,rep⟩ := block k ak kt
      obtain ⟨other,sat⟩ := rest k ak kt
      constructor
      · obtain ⟨F,fs,fc⟩ := attained k
        have cost := Nat.mul_le_mul_right n (card_union_le (V k) (U k))
        rw [add_mul,size] at cost
        have sz := card_le_univ S
        rw [Fintype.card_fin] at sz
        exact ejr_overrun_add hn sz (card_sdiff_add_card_eq_card hs) cost
          (fc.1.trans (Nat.mul_le_mul_right _ (card_le_card fs))) (price k ak kt) other
      · intro r hr F fs fc
        by_cases dis : Disjoint F H
        · obtain ⟨i,hi,p⟩ := sat r hr F
            (fun i hi => mem_sdiff.mpr ⟨fs hi,disjoint_left.mp dis hi⟩) fc
          exact ⟨i,hi,p.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
        obtain ⟨i,hi,p⟩ := rep r hr F fs fc dis
        exact ⟨i,hi,p.trans (card_le_card (inter_subset_inter_left subset_union_right))⟩
  obtain ⟨U,mon,h⟩ := cores univ
  let V := fun k => if a ≤ k then U (min k t) else ∅
  have vm : Monotone V := by
    intro j k le
    unfold V
    by_cases a1 : a ≤ j
    · rw [if_pos a1,if_pos (a1.trans le)]
      exact mon (min_le_min_right t le)
    · rw [if_neg a1]
      exact empty_subset _
  have cost (k : ℕ) (_ : k ≤ m) : (V k).card ≤ k := by
    unfold V
    split
    · have budget := (h (min k t) (le_min (by assumption) atop) (min_le_right _ _)).1
      have x : (U (min k t)).card*n < (univ : Finset (Fin n)).card * min k t + n := by
        rcases budget with b|b
        · exact b.trans_lt (Nat.lt_add_of_pos_right hn)
        · exact b.1
      rw [card_univ,Fintype.card_fin,mul_comm n,← Nat.succ_mul] at x
      exact (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right x)).trans (min_le_left _ _)
    · simp
  have sat (k : ℕ) (_ : k ≤ m) (hk : a ≤ k ∧ k ≤ t) :
      ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G → ∃ i ∈ G, r ≤ (A i ∩ V k).card := by
    unfold V
    rw [if_pos hk.1,min_eq_left hk.2]
    exact fun l hl G => (h k hk.1 hk.2).2 l hl G (subset_univ _)
  obtain ⟨σ,ok⟩ := ejr_ranking_from_cores A (fun k => a ≤ k ∧ k ≤ t) V vm cost sat
  exact ⟨σ,fun k lo hi => ok k (hi.trans top) ⟨lo,hi⟩⟩
