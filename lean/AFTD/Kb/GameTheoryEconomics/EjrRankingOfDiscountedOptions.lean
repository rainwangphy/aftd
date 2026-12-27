import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores

/-!
# ejr_ranking_of_discounted_options

Topic: social_choice   Node: 685cf51fc031

Provenance: original. Related work: OP-22, IN-3040. Open question 2, arXiv:2007.01795. Compare single-size pricing and adjacent committees in arXiv:2302.01989 Propositions 7–8 and the status in arXiv:2612.35194 pp. 2–3. Combines ejr_ranking_of_staged_credits with the scaled third-seat argument of ejr_two_level_triple_core. Experiments 84156 and 84209, tool ejr_trace_cover.

Let A be approval sets of n voters on m candidates, with n positive. Let P be any predicate on natural numbers. Take increasing by inclusion candidate sets B(k), nonnegative voter credits p(k,i) nondecreasing in k and voter credits q(k,i) at least p(k,i), all rational. For every natural k let D(k) be a finite set of pairs (z,E) with z rational and E a candidate set contained in B(k+1). For every k, natural level r and voter set G let d(k,r,G) be rational in [0,1]. At fixed k whenever r<s require d(k,r,G) ≤ d(k,s,H) for all voter sets G,H. At each k≤m with P(k) require |B(k)| + sum_i q(k,i) + sum over (z,E) in D(k) of max(0,1-z) times |E| to be strictly less than k+1. At each such k, take every level r≥1 and r-cohesive group G for size k with all members approving fewer than r members of B(k). Write d=d(k,r,G), and for each i in G let j be r minus their approval count in B(k). Given credits x_i define the contribution of i as x_i/j for j=1 and min(x_i/j,(x_i-p(k,i))/(j-1)) for j≥2. The sum over G with x_i=q(k,i) must be at least d. The sum with x_i=p(k+1,i) must be at least 1 if d>0 and at least 0 otherwise. When d<1 require some (z,E) in D(k) with z≤d for which a member of G approves at least r candidates in B(k) union E. Then some permutation of the candidates gives an EJR committee at every prefix size k≤m satisfying P(k).
-/

namespace EJRPackage
open Finset
variable {n m : ℕ}

private def wallet (A : Fin n → Finset (Fin m)) (W T : Finset (Fin m))
    (p : Fin n → ℚ) : ℚ :=
  ∑ i, if (A i ∩ (W \ T)).Nonempty then p i else 0

private def hits (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G → ∃ i ∈ G, r ≤ (A i ∩ W).card


private def deficit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m))
    (r : ℕ) (G : Finset (Fin n)) := ∀ i ∈ G, (A i ∩ W).card < r
private def valid (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m))
    (q : Fin n → ℚ) (d : ℕ → Finset (Fin n) → ℚ) :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G → deficit A W r G →
    d r G ≤ ∑ i ∈ G, q i / ((r - (A i ∩ W).card : ℕ) : ℚ)
private def joinCost (D : Finset (ℚ × Finset (Fin m))) (L : ℚ) :=
  ∑ e ∈ D, max 0 (L - e.1) * e.2.card
private def offer (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m))
    (D : Finset (ℚ × Finset (Fin m))) (d : ℕ → Finset (Fin n) → ℚ) :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G → deficit A W r G →
    d r G < 1 → ∃ e ∈ D, e.1 ≤ d r G ∧ ¬ deficit A (W ∪ e.2) r G
private def full (d : ℕ → Finset (Fin n) → ℚ) (r : ℕ) (G : Finset (Fin n)) : ℚ :=
  if 0 < d r G then 1 else 0
private lemma back (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)} {r G}
    (h : U ⊆ V) (hV : deficit A V r G) : deficit A U r G :=
  fun i hi => lt_of_le_of_lt (card_le_card (inter_subset_inter_left h)) (hV i hi)
private lemma offerUp (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)} {k D d}
    (h : U ⊆ V) (good : offer A k U D d) : offer A k V D d := by
  intro r hr G co low lt
  obtain ⟨e,ed,h1,h2⟩ := good r hr G co (back A h low) lt
  exact ⟨e,ed,h1,fun u => h2 (back A (union_subset_union h Subset.rfl) u)⟩
private lemma scale (D : Finset (ℚ × Finset (Fin m))) {L t : ℚ} (le : t ≤ L) :
    joinCost D t + (L-t)*((D.filter (fun e => e.1 ≤ t)).biUnion Prod.snd).card ≤ joinCost D L := by
  classical
  let U := D.filter (fun e => e.1 ≤ t)
  have cards : ((U.biUnion Prod.snd).card : ℚ) ≤ ∑ e ∈ U, (e.2.card : ℚ) := by
    exact_mod_cast card_biUnion_le
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cards (sub_nonneg.mpr le)))
  unfold joinCost
  dsimp only [U]
  rw [sum_filter, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h : e.1 ≤ t
  · rw [if_pos h,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (h.trans le))]
    exact le_of_eq (by ring)
  rw [if_neg h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  simp
  positivity

private lemma pay (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m)) (q : Fin n → ℚ)
    (d : ℕ → Finset (Fin n) → ℚ) (q0 : ∀ i, 0 ≤ q i) (fund : valid A k W q d)
    (l : ℕ) (one : 1 ≤ l) (G : Finset (Fin n)) (co : is_ejr_cohesive_group A k l G)
    (low : deficit A W l G) (c : Fin m) (miss : c ∉ W) (all : ∀ i ∈ G, c ∈ A i)
    (best : ∀ r, 1 ≤ r → ∀ H, is_ejr_cohesive_group A k r H → deficit A W r H → r ≤ l) :
    ∃ q' : Fin n → ℚ, (∀ i, 0 ≤ q' i) ∧ valid A k (insert c W) q' d ∧
      (∑ i, q' i) + d l G ≤ ∑ i, q i ∧
      (d l G = 1 → ∀ V, insert c W ⊆ V → ∀ T : Finset (Fin m),
        (((insert c W) \ T).card : ℚ) + wallet A V T q' ≤ ((W \ T).card : ℚ) + wallet A V T q) := by
  classical
  let price (i : Fin n) := if i ∈ G then q i / ((l - (A i ∩ W).card : ℕ) : ℚ) else 0
  let next (i : Fin n) := q i - price i
  have cover (i : Fin n) : 0 ≤ next i := by
    unfold next price
    split
    · rename_i hi
      have a := low i hi
      apply sub_nonneg.mpr
      exact div_le_self (q0 _) (by exact_mod_cast (show 1 ≤ l - (A i ∩ W).card by omega))
    · simpa using q0 i
  have moved : valid A k (insert c W) next d := by
    intro r hr H hco hlow
    have old (j) (hj : j ∈ H) : (A j ∩ W).card < r :=
      lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (hlow j hj)
    have rl : r ≤ l := best r hr H hco old
    apply (fund r hr H hco old).trans
    apply sum_le_sum
    intro i hi
    let x := (A i ∩ W).card
    let y := (A i ∩ insert c W).card
    have xy : x ≤ y := card_le_card (inter_subset_inter_left (subset_insert c W))
    have yr : y < r := hlow i hi
    have h₁ : (0 : ℚ) < ((r-x : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-x by omega)
    have h₂ : (0 : ℚ) < ((r-y : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-y by omega)
    change q i / ((r-x : ℕ) : ℚ) ≤ next i / ((r-y : ℕ) : ℚ)
    by_cases g : i ∈ G
    · have step : y = x+1 := by
        unfold y x
        rw [inter_insert_of_mem (all i g),card_insert_of_notMem (fun e => miss (mem_inter.mp e).2)]
      have eq : ((r-x : ℕ) : ℚ) = ((r-y : ℕ) : ℚ)+1 :=
        by exact_mod_cast (show r-x = r-y+1 by omega)
      have d : ((r-x : ℕ) : ℚ) ≤ ((l-x : ℕ) : ℚ) := by
        exact_mod_cast (show r-x ≤ l-x by omega)
      have v : (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ) ≤ q i := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (h₁.trans_le d)).mpr (mul_le_mul_of_nonneg_left d (q0 _))
      rw [div_le_div_iff₀ h₁ h₂]
      unfold next price
      rw [if_pos g,sub_mul]
      change q i * ((r-y : ℕ) : ℚ) ≤ q i * ((r-x : ℕ) : ℚ) -
        (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ)
      rw [eq] at v ⊢
      linarith only [v]
    · unfold next price
      rw [if_neg g,sub_zero]
      exact div_le_div_of_nonneg_left (q0 i) h₂
        (by exact_mod_cast (show r-y ≤ r-x by omega))
  have payment : d l G ≤ ∑ i, price i := by
    unfold price
    rw [← sum_filter]
    simpa using fund l one G co low
  refine ⟨next,cover,moved,?_,?_⟩
  · have eq : (∑ i, next i) = (∑ i, q i) - ∑ i, price i := sum_sub_distrib q price
    linarith only [eq,payment]
  intro d1 V sub T
  have debit : wallet A V T q = wallet A V T next + wallet A V T price := by
    unfold wallet
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    unfold next
    split_ifs <;> ring
  rw [debit]
  by_cases ct : c ∈ T
  · rw [insert_sdiff_of_mem W ct]
    have pos : 0 ≤ wallet A V T price := by
      unfold wallet
      apply sum_nonneg
      intro i _
      split
      · unfold price
        split
        · exact div_nonneg (q0 i) (by positivity)
        · exact le_rfl
      · exact le_rfl
    linarith only [pos]
  · have full : wallet A V T price = ∑ i, price i := by
      unfold wallet
      refine sum_congr rfl ?_
      intro i _
      by_cases ig : i ∈ G
      · have yes : (A i ∩ (V \ T)).Nonempty :=
          ⟨c,mem_inter.mpr ⟨all i ig,mem_sdiff.mpr
            ⟨sub (mem_insert_self ..),ct⟩⟩⟩
        exact if_pos yes
      · simp [price,ig]
    have out : c ∉ W \ T := fun hc => miss (mem_sdiff.mp hc).1
    rw [insert_sdiff_of_notMem W ct,card_insert_of_notMem out,
      Nat.cast_add,Nat.cast_one]
    rw [full]
    linarith only [payment,d1]

private lemma balance (D : Finset (ℚ × Finset (Fin m))) (p : ℚ) (_p0 : 0 ≤ p) {L t : ℚ}
    (t0 : 0 ≤ t) (le : t ≤ L) (one : L ≤ 1)
    (no : ¬(t < 1 ∧ L*((D.filter (fun e => e.1 ≤ t)).biUnion Prod.snd).card ≤ p + joinCost D L))
    {k : ℚ} (cost : t*k ≤ p + joinCost D t) : L*k ≤ p + joinCost D L := by
  rcases le.eq_or_lt with eq|lt
  · rwa [eq] at cost
  have expensive := lt_of_not_ge (fun h => no ⟨lt.trans_le one,h⟩)
  have scaleD := scale D le
  let h : ℚ := ((D.filter (fun e => e.1 ≤ t)).biUnion Prod.snd).card
  have prod : t*k < t*h := by
    dsimp only [h]
    nlinarith only [expensive,scaleD,cost]
  have lim : k ≤ h := by
    by_contra! gt
    exact prod.not_ge (mul_le_mul_of_nonneg_left gt.le t0)
  have move := mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr le)
  dsimp only [h] at move
  nlinarith only [scaleD,cost,move]

private lemma jcPos (D : Finset (ℚ × Finset (Fin m))) (L : ℚ) : 0 ≤ joinCost D L :=
  sum_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))

private lemma down {P : Finset (Fin m) → Prop}
    (H : ∀ W, (∀ T, W ⊂ T → P T) → P W) (W) : P W :=
  Finset.strongDownwardInduction (n := m) (p := P)
    (fun V ih _ => H V (fun T sub => ih (by simpa using card_le_univ T) sub))
    W (by simpa using card_le_univ W)

set_option maxHeartbeats 2400000 in
private theorem round (A : Fin n → Finset (Fin m)) (k : ℕ) (hn : 0 < n)
    (D : Finset (ℚ × Finset (Fin m))) (d : ℕ → Finset (Fin n) → ℚ)
    (ord : ∀ r s, r < s → ∀ G H, d r G ≤ d s H)
    (pos : ∀ r G, 0 ≤ d r G)
    (L : ℚ) (le : L ≤ 1)
    (W : Finset (Fin m)) (q p : Fin n → ℚ) (q0 : ∀ i, 0 ≤ q i) (p0 : ∀ i, 0 ≤ p i)
    (fund : valid A k W q d) (carry : valid A k W p (full d)) (opts : offer A k W D d)
    (lim : ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G → deficit A W r G → d r G ≤ L) :
    ∃ V, W ⊆ V ∧ hits A k V ∧ L*((V.card : ℚ)-W.card) ≤ (∑ i, q i) + joinCost D L ∧
      ∀ T : Finset (Fin m), (∀ e ∈ D, e.2 ⊆ T) →
        ((V \ T).card : ℚ) ≤ ((W \ T).card : ℚ) + wallet A V T p := by
  classical
  induction W using down generalizing L q p with
  | H W ih =>
    let Active := fun (l : ℕ) (G : Finset (Fin n)) =>
      1 ≤ l ∧ is_ejr_cohesive_group A k l G ∧ deficit A W l G
    let levels := (range (m+1)).filter fun l => ∃ G, Active l G
    have inL (l) (G) (a : Active l G) : l ∈ levels := by
      have bound := a.2.1.2.trans (card_le_univ _)
      rw [Fintype.card_fin] at bound
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),G,a⟩
    have cash : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => q0 i
    have walletPos (V T) : 0 ≤ wallet A V T p := by
      apply sum_nonneg
      intro i _
      split
      · exact p0 i
      · exact le_rfl
    by_cases live : levels.Nonempty
    case neg =>
      refine ⟨W,Subset.rfl,?_,?_,fun T _ => le_add_of_nonneg_right (walletPos W T)⟩
      · intro r hr G co
        by_contra! low
        exact live ⟨r,inL r G ⟨hr,co,low⟩⟩
      · rw [sub_self,mul_zero]
        exact add_nonneg cash (jcPos _ _)
    let l := levels.max' live
    obtain ⟨H,hH⟩ : ∃ H, Active l H := (mem_filter.mp (max'_mem levels live)).2
    let top := univ.filter (Active l)
    obtain ⟨G,gg,best⟩ := top.exists_max_image (d l)
      ⟨H,mem_filter.mpr ⟨mem_univ _,hH⟩⟩
    obtain ⟨one,co,low⟩ := (mem_filter.mp gg).2
    have high (s) (hs : 1 ≤ s) (F) (fc : is_ejr_cohesive_group A k s F) (fl : deficit A W s F) :
        s ≤ l := le_max' levels s (inL s F ⟨hs,fc,fl⟩)
    let t := d l G
    have lt : t ≤ L := lim l one G co low
    have hi (s) (hs : 1 ≤ s) (F) (fc : is_ejr_cohesive_group A k s F) (fl : deficit A W s F) :
        d s F ≤ t := by
      rcases (high s hs F fc fl).eq_or_lt with h|h
      · subst s
        exact best F (mem_filter.mpr ⟨mem_univ _,hs,fc,fl⟩)
      exact ord _ _ h _ _
    let R := D.filter (fun e => e.1 ≤ t)
    let Y := R.biUnion Prod.snd
    have l0 := (pos l G).trans lt
    by_cases easy : t < 1 ∧ L*Y.card ≤ (∑ i, q i) + joinCost D L
    · refine ⟨W ∪ Y,subset_union_left,?_,?_,?_⟩
      · intro r hr F fc
        by_contra! bad
        have old := back A (show W ⊆ W ∪ Y from subset_union_left) (show deficit A (W ∪ Y) r F from bad)
        have ht := hi r hr F fc old
        obtain ⟨e,ed,fee,ok⟩ := opts r hr F fc old (ht.trans_lt easy.1)
        have er : e ∈ R := mem_filter.mpr ⟨ed,fee.trans ht⟩
        exact ok (back A (union_subset_union Subset.rfl
          (show e.2 ⊆ Y from fun _ h => mem_biUnion.mpr ⟨e,er,h⟩)) bad)
      · have cnt : ((W ∪ Y).card : ℚ) ≤ W.card + (Y.card : ℚ) := by
          exact_mod_cast card_union_le W Y
        exact (mul_le_mul_of_nonneg_left (by linarith only [cnt] : ((W ∪ Y).card : ℚ)-W.card ≤ Y.card) l0).trans easy.2
      intro T incl
      apply le_trans _ (le_add_of_nonneg_right (walletPos _ _))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro c hc
      obtain ⟨cl,out⟩ := mem_sdiff.mp hc
      refine mem_sdiff.mpr ⟨(mem_union.mp cl).resolve_right ?_,out⟩
      intro cy
      obtain ⟨e,er,h⟩ := mem_biUnion.mp cy
      exact out (incl e (mem_filter.mp er).1 h)
    have tp : 0 < t := by
      by_contra! h
      have hz := le_antisymm h (pos l G)
      have bound : L*(Y.card : ℚ) ≤ (∑ i, q i) + joinCost D L := by
        have scaleD := scale D lt
        change joinCost D t + (L-t)*(Y.card : ℚ) ≤ joinCost D L at scaleD
        rw [hz,sub_zero] at scaleD
        linarith only [cash,scaleD,jcPos D 0]
      exact easy ⟨by rw [hz]; norm_num,bound⟩

    have hg : G.Nonempty := card_pos.mp (by
      have := lt_of_lt_of_le (Nat.mul_pos one hn) co.1
      by_contra! bad
      simp [show G.card = 0 by omega] at this)
    have pick : ∃ c, c ∉ W ∧ ∀ i ∈ G, c ∈ A i := by
      by_contra! no
      obtain ⟨i,hi⟩ := hg
      apply (low i hi).not_ge
      refine co.2.trans (card_le_card ?_)
      intro c hc
      have a := (mem_filter.mp hc).2
      refine mem_inter.mpr ⟨a i hi,?_⟩
      by_contra miss
      obtain ⟨j,hj,notin⟩ := no c miss
      exact notin (a j hj)
    obtain ⟨c,miss,all⟩ := pick
    obtain ⟨q',qpos,qfund,qp,_⟩ := pay A k W q d q0 fund l one G co low c miss all high
    obtain ⟨p',ppos,pfund,_,cost⟩ := pay A k W p (full d) p0 carry l one G co low c miss all high
    have limit (s) (hs : 1 ≤ s) (F) (fc : is_ejr_cohesive_group A k s F)
        (fl : deficit A (insert c W) s F) : d s F ≤ t :=
      hi _ hs _ fc (back A (subset_insert _ _) fl)
    obtain ⟨V,sub,sat,price,rem⟩ := ih (insert c W) (ssubset_insert miss) (L := t) (q := q') (p := p') (lt.trans le)
      qpos ppos qfund pfund (offerUp A (subset_insert _ _) opts) limit
    refine ⟨V,(subset_insert _ _).trans sub,sat,?_,?_⟩
    · apply balance D _ cash (pos _ _) lt le easy
      rw [card_insert_of_notMem miss,Nat.cast_add,Nat.cast_one] at price
      change (∑ i, q' i) + t ≤ ∑ i, q i at qp
      linarith only [price,qp]
    intro T inc
    have hc := cost (if_pos tp) V sub T
    linarith only [rem T inc,hc]

private def rate (q p : ℚ) (d : ℕ) : ℚ :=
  if 2 ≤ d then min (q / d) ((q - p) / ((d - 1 : ℕ) : ℚ)) else q / d

private def safe (A : Fin n → Finset (Fin m)) (k : ℕ) (B : Finset (Fin m))
    (p q : Fin n → ℚ) (d : ℕ → Finset (Fin n) → ℚ) : Prop :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
    (∀ i ∈ G, (A i ∩ B).card < r) →
    d r G ≤ ∑ i ∈ G, rate (q i) (p i) (r - (A i ∩ B).card)

private def paid (A : Fin n → Finset (Fin m)) (B W : Finset (Fin m))
    (p : Fin n → ℚ) : Prop :=
  ∀ T, B ⊆ T → ((W \ T).card : ℚ) ≤ wallet A W T p


private def rest (A : Fin n → Finset (Fin m)) (B W : Finset (Fin m)) (p q : Fin n → ℚ)
    (i : Fin n) := q i - if (A i ∩ (W \ B)).Nonempty then p i else 0

private theorem prepare (A : Fin n → Finset (Fin m)) (k : ℕ)
    (B W : Finset (Fin m)) (p q : Fin n → ℚ)
    (p0 : ∀ i, 0 ≤ p i) (pq : ∀ i, p i ≤ q i)
    (d : ℕ → Finset (Fin n) → ℚ) (fund : safe A k B p q d) :
    (∀ i, 0 ≤ rest A B W p q i) ∧ valid A k (W ∪ B) (rest A B W p q) d := by
  classical
  let X := W ∪ B
  let z : Fin n → ℚ := fun i =>
    q i - (if (A i ∩ (W \ B)).Nonempty then p i else 0)
  have hWX : W ⊆ X := fun _ hw => mem_union.mpr (Or.inl hw)
  have hBX : B ⊆ X := fun _ hb => mem_union.mpr (Or.inr hb)
  have q0 (i : Fin n) : 0 ≤ q i := (p0 i).trans (pq i)
  have z0 (i : Fin n) : 0 ≤ z i := by
    dsimp only [z]
    apply sub_nonneg.mpr
    split_ifs
    · exact pq i
    · exact q0 i
  have zq (i : Fin n) : z i ≤ q i := by
    dsimp only [z]
    apply sub_le_self
    split_ifs
    · exact p0 i
    · exact le_rfl
  have cover : valid A k X z d := by
    intro r hr G hc unmet
    have sub (i : Fin n) : A i ∩ B ⊆ A i ∩ X := inter_subset_inter_left hBX
    have below (i : Fin n) (hi : i ∈ G) : (A i ∩ B).card < r :=
      lt_of_le_of_lt (card_le_card (sub i)) (unmet i hi)
    refine (fund r hr G hc below).trans (sum_le_sum ?_)
    intro i hi
    have hu := unmet i hi
    have hd : (0 : ℚ) < ((r - (A i ∩ X).card : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_pos_of_lt hu
    by_cases h : (A i ∩ (W \ B)).Nonempty
    · have more : (A i ∩ B).card < (A i ∩ X).card := by
        obtain ⟨c,hc⟩ := h
        obtain ⟨ha,hw⟩ := mem_inter.mp hc
        obtain ⟨hw,hb⟩ := mem_sdiff.mp hw
        have hx : c ∈ A i ∩ X := mem_inter.mpr ⟨ha,hWX hw⟩
        exact card_lt_card ⟨sub i,fun rev => hb (mem_inter.mp (rev hx)).2⟩
      have two : 2 ≤ r - (A i ∩ B).card := by omega
      dsimp only [z]
      rw [rate,if_pos two,if_pos h]
      refine (min_le_right _ _).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (pq i)) hd ?_)
      exact_mod_cast (show r - (A i ∩ X).card ≤ r - (A i ∩ B).card - 1 by omega)
    · have basic : rate (q i) (p i) (r - (A i ∩ B).card) ≤
          q i / ((r - (A i ∩ B).card : ℕ) : ℚ) := by
        unfold rate
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      dsimp only [z]
      rw [if_neg h,sub_zero]
      refine basic.trans (div_le_div_of_nonneg_left (q0 i) hd ?_)
      exact_mod_cast Nat.sub_le_sub_left (card_le_card (sub i)) r
  exact ⟨z0,cover⟩

private theorem step (A : Fin n → Finset (Fin m)) (k : ℕ)
    (hn : 0 < n) (B C W : Finset (Fin m)) (p q u : Fin n → ℚ)
    (p0 : ∀ i, 0 ≤ p i) (pq : ∀ i, p i ≤ q i) (pu : ∀ i, p i ≤ u i)
    (old : paid A B W p) (bc : B ⊆ C)
    (D : Finset (ℚ × Finset (Fin m))) (d : ℕ → Finset (Fin n) → ℚ)
    (ord : ∀ r s, r < s → ∀ G H, d r G ≤ d s H)
    (pos : ∀ r G, 0 ≤ d r G) (bd : ∀ r G, d r G ≤ 1)
    (incl : ∀ e ∈ D, e.2 ⊆ C)
    (fund : safe A k B p q d) (carry : safe A k B p u (full d)) (opts : offer A k B D d) :
    ∃ V, W ⊆ V ∧ hits A k V ∧ paid A C V u ∧
      (V.card : ℚ) ≤ B.card + (∑ i, q i) + joinCost D 1 := by
  classical
  let X := W ∪ B
  have hWX : W ⊆ X := subset_union_left
  have hBX : B ⊆ X := subset_union_right
  obtain ⟨cash,buy⟩ := prepare A k B W p q p0 pq d fund
  obtain ⟨res,keep⟩ := prepare A k B W p u p0 pu (full d) carry
  obtain ⟨V,hXV,ok,cnt,cost⟩ := round A k hn D d ord pos 1 le_rfl X _ _ cash res
    buy keep (offerUp A hBX opts) (fun _ _ _ _ _ => bd _ _)
  have hWV : W ⊆ V := hWX.trans hXV
  refine ⟨V,hWV,ok,?_,?_⟩
  swap
  ·
    have size : (X.card : ℚ) = ((W \ B).card : ℚ) + B.card := by
      have eq : X = (W \ B) ∪ B := by ext; simp [X]
      rw [eq,card_union_of_disjoint sdiff_disjoint,Nat.cast_add]
    have net : (∑ i, rest A B W p q i) + wallet A W B p = ∑ i, q i := by
      unfold wallet
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp [rest]
    rw [one_mul] at cnt
    linarith only [size,net,cnt,old B Subset.rfl]
  intro T hCT
  have hBT := bc.trans hCT
  have zq (i : Fin n) : rest A B W p u i ≤ u i := by
    unfold rest
    apply sub_le_self
    split
    · exact p0 _
    · exact le_rfl
  have eq : X \ T = W \ T := by
    ext c
    simp only [X,mem_sdiff,mem_union]
    constructor
    · rintro ⟨hc,ht⟩
      exact ⟨hc.resolve_right (fun hb => ht (hBT hb)),ht⟩
    · rintro ⟨hw,ht⟩
      exact ⟨Or.inl hw,ht⟩
  have bound := cost T (fun e he => (incl e he).trans hCT)
  rw [eq] at bound
  calc
    ((V \ T).card : ℚ) ≤ ((W \ T).card : ℚ) + wallet A V T (rest A B W p u) := bound
    _ ≤ wallet A W T p + wallet A V T (rest A B W p u) := add_le_add (old T hBT) le_rfl
    _ ≤ wallet A V T u := by
      unfold wallet
      rw [← sum_add_distrib]
      refine sum_le_sum ?_
      intro i _
      by_cases hw : (A i ∩ (W \ T)).Nonempty
      · obtain ⟨c,hc⟩ := hw
        obtain ⟨ha,hs⟩ := mem_inter.mp hc
        obtain ⟨hwc,ht⟩ := mem_sdiff.mp hs
        have hw : (A i ∩ (W \ T)).Nonempty := ⟨c,hc⟩
        have hb : (A i ∩ (W \ B)).Nonempty :=
          ⟨c,mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨hwc,fun h => ht (hBT h)⟩⟩⟩
        have hv : (A i ∩ (V \ T)).Nonempty :=
          ⟨c,mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨hWV hwc,ht⟩⟩⟩
        dsimp only [rest]
        simp only [if_pos hw,if_pos hv,if_pos hb]
        exact le_of_eq (by ring)
      · rw [if_neg hw,zero_add]
        split_ifs
        · exact zq i
        · exact le_rfl

private theorem chain (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (P : ℕ → Prop) (B : ℕ → Finset (Fin m)) (mon : Monotone B)
    (p q : ℕ → Fin n → ℚ) (pos : ∀ k i, 0 ≤ p k i)
    (inc : ∀ k i, p k i ≤ p (k+1) i) (liq : ∀ k i, p k i ≤ q k i)
    (D : ℕ → Finset (ℚ × Finset (Fin m))) (d : ℕ → ℕ → Finset (Fin n) → ℚ)
    (ord : ∀ k r s, r < s → ∀ G H, d k r G ≤ d k s H)
    (dp : ∀ k r G, 0 ≤ d k r G) (bd : ∀ k r G, d k r G ≤ 1)
    (incl : ∀ k, ∀ e ∈ D k, e.2 ⊆ B (k+1))
    (budget : ∀ k, k ≤ m → P k →
      ((B k).card : ℚ) + (∑ i, q k i) + joinCost (D k) 1 < (k : ℚ) + 1)
    (fund : ∀ k, k ≤ m → P k → safe A k (B k) (p k) (q k) (d k))
    (carry : ∀ k, k ≤ m → P k → safe A k (B k) (p k) (p (k+1)) (full (d k)))
    (opts : ∀ k, k ≤ m → P k → offer A k (B k) (D k) (d k)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m → P k →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  classical
  have advance (k : ℕ) (W : Finset (Fin m)) (size : W.card ≤ k) (old : paid A (B k) W (p k)) :
      ∃ V, W ⊆ V ∧ paid A (B (k+1)) V (p (k+1)) ∧
        (k ≤ m → V.card ≤ k ∧ (P k → hits A k V)) := by
    by_cases req : k ≤ m ∧ P k
    · obtain ⟨V,sub,sat,ok,sizeQ⟩ :=
        step A k hn (B k) (B (k+1)) W (p k) (q k) (p (k+1)) (pos k) (liq k)
          (inc k) old (mon (Nat.le_succ k)) (D k) (d k) (ord k) (dp k) (bd k) (incl k)
          (fund k req.1 req.2) (carry k req.1 req.2) (opts k req.1 req.2)
      have lt : (V.card : ℚ) < (k : ℚ)+1 := sizeQ.trans_lt (budget k req.1 req.2)
      have ltN : V.card < k+1 := by exact_mod_cast lt
      exact ⟨V,sub,ok,fun _ => ⟨Nat.le_of_lt_succ ltN,fun _ => sat⟩⟩
    refine ⟨W,Subset.rfl,?_,fun km => ⟨size,fun pk => (req ⟨km,pk⟩).elim⟩⟩
    intro T bt
    apply (old T ((mon (Nat.le_succ k)).trans bt)).trans
    unfold wallet
    apply sum_le_sum
    intro i _
    split
    · exact inc k i
    · exact le_rfl
  have build (t : ℕ) : ∃ U : ℕ → Finset (Fin m), Monotone U ∧
      paid A (B (t+1)) (U t) (p (t+1)) ∧
      ∀ k, k ≤ t → k ≤ m → (U k).card ≤ k ∧ (P k → hits A k (U k)) := by
    induction t with
    | zero =>
      have old : paid A (B 0) ∅ (p 0) := by
        intro T _
        simp [wallet]
      obtain ⟨V,_,ok,sat⟩ := advance 0 ∅ (by simp) old
      refine ⟨fun _ => V,fun _ _ _ => Subset.rfl,ok,?_⟩
      intro k hk
      have eq : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact sat
    | succ t ih =>
      obtain ⟨U,up,ok,sat⟩ := ih
      have size : (U t).card ≤ t+1 := by
        rcases le_total t m with h|h
        · exact (sat t le_rfl h).1.trans (Nat.le_succ _)
        have c : (U t).card ≤ m := by simpa using card_le_univ (U t)
        omega
      obtain ⟨V,sub,newPaid,rep⟩ := advance (t+1) (U t) size ok
      let D : ℕ → Finset (Fin m) := fun k => if k ≤ t then U k else V
      have after : D (t+1) = V := if_neg (Nat.not_succ_le_self t)
      refine ⟨D,?_,by rw [after]; exact newPaid,?_⟩
      · intro i j ij
        by_cases hj : j ≤ t
        · have hi := ij.trans hj
          simpa only [D,if_pos hi,if_pos hj] using up ij
        · by_cases hi : i ≤ t
          · simpa only [D,if_pos hi,if_neg hj] using (up hi).trans sub
          · simpa only [D,if_neg hi,if_neg hj] using (show V ⊆ V from Subset.rfl)
      · intro k hk
        by_cases ht : k ≤ t
        · simpa only [D,if_pos ht] using sat k ht
        · have eq : k = t+1 := by omega
          subst k
          rw [after]
          exact rep
  obtain ⟨U,up,_,sat⟩ := build m
  exact ejr_ranking_from_cores A P U up (fun k km => (sat k km km).1)
    (fun k km => (sat k km km).2)

end EJRPackage

open Finset in

theorem ejr_ranking_of_discounted_options {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (P : ℕ → Prop) (B : ℕ → Finset (Fin m)) (mon : Monotone B)
    (p q : ℕ → Fin n → ℚ) (pos : ∀ k i, 0 ≤ p k i)
    (inc : ∀ k i, p k i ≤ p (k+1) i) (liq : ∀ k i, p k i ≤ q k i)
    (D : ℕ → Finset (ℚ × Finset (Fin m))) (d : ℕ → ℕ → Finset (Fin n) → ℚ)
    (ord : ∀ k r s, r < s → ∀ G H, d k r G ≤ d k s H)
    (dp : ∀ k r G, 0 ≤ d k r G) (bd : ∀ k r G, d k r G ≤ 1)
    (incl : ∀ k, ∀ e ∈ D k, e.2 ⊆ B (k+1))
    (budget : ∀ k, k ≤ m → P k →
      ((B k).card : ℚ) + (∑ i, q k i) + (∑ e ∈ D k, max 0 (1-e.1) * e.2.card) < (k : ℚ) + 1)
    (fund : ∀ k, k ≤ m → P k → ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
      (∀ i ∈ G, (A i ∩ B k).card < r) →
      d k r G ≤ ∑ i ∈ G,
        let j := r - (A i ∩ B k).card
        if 2 ≤ j then min (q k i / j) ((q k i - p k i) / ((j-1 : ℕ) : ℚ))
        else q k i / j)
    (carry : ∀ k, k ≤ m → P k → ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
      (∀ i ∈ G, (A i ∩ B k).card < r) →
      (if 0 < d k r G then 1 else 0) ≤ ∑ i ∈ G,
        let j := r - (A i ∩ B k).card
        if 2 ≤ j then min (p (k+1) i / j) ((p (k+1) i - p k i) / ((j-1 : ℕ) : ℚ))
        else p (k+1) i / j)
    (opts : ∀ k, k ≤ m → P k → ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
      (∀ i ∈ G, (A i ∩ B k).card < r) → d k r G < 1 →
      ∃ e ∈ D k, e.1 ≤ d k r G ∧ ¬∀ i ∈ G, (A i ∩ (B k ∪ e.2)).card < r) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m → P k →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  exact EJRPackage.chain A hn P B mon p q pos inc liq D d ord dp bd incl budget fund carry opts
