import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_recovery_transfer

Topic: combinatorics   Node: ad6c75b4acb0

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

For product weights on n positive or negative labels with site probabilities between one quarter and three quarters, consider a finite set of signings and a set of failing time pairs (s,b) per signing. At each s an observed state selects a pool of at most H labels. For each failing pair suppose one can force a subset of the pool positive and offset by any equal number of deletions from a sufficiently large reserve of positives. Assume all such edits stay in the given signing set. In each edited signing there are at most J roots with fixed increasing paths and end times, and at most J comparison vertices at each time including the observed state at s. For each resulting edit some root reaches s but either stops before b or reaches b and uses a label in the next L steps omitted by a comparison vertex missing at most P labels from its state at b. Here L ≤ b−s ≤ R and b ranges over W. Then the total weighted number of failures is at most 289^H times J² times (R² + |W| J P L) times the total mass.
-/

open Finset in
theorem balanced_chain_swap_ratio {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1 - p i
    (∀ Z, 0 ≤ m Z) ∧ ∀ (Z : Finset (Fin n)) (i y : Fin n), i ∉ Z → y ∈ Z →
      m Z ≤ 9 * m (insert i (Z.erase y)) := by
  classical
  intro m
  let q := fun (Z : Finset (Fin n)) (i : Fin n) => if i ∈ Z then p i else 1 - p i
  have bound (Z) (i) : 1/4 ≤ q Z i ∧ q Z i ≤ 3/4 := by
    unfold q
    split <;> constructor <;> linarith [hp i]
  have nn (Z) (i) : 0 ≤ q Z i := le_trans (by norm_num) (bound Z i).1
  have one (A B : Finset (Fin n)) (i : Fin n)
      (h : ∀ j, j ≠ i → (j ∈ A ↔ j ∈ B)) : m A ≤ 3 * m B := by
    change (∏ j, q A j) ≤ 3 * ∏ j, q B j
    have eq : ∏ j ∈ univ.erase i, q A j = ∏ j ∈ univ.erase i, q B j := by
      apply prod_congr rfl
      intro j hj
      simp only [q,h j (mem_erase.mp hj).1]
    rw [← mul_prod_erase _ (q A) (mem_univ i),← mul_prod_erase _ (q B) (mem_univ i),eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(bound A i).2,(bound B i).1])
      (prod_nonneg fun j _ => nn B j)
  refine ⟨fun Z => prod_nonneg fun i _ => nn Z i,?_⟩
  intro Z i y _ _
  have a := one Z (Z.erase y) y (fun j hj => by simp [hj])
  have b := one (Z.erase y) (insert i (Z.erase y)) i (fun j hj => by simp [hj])
  linarith

open Finset in
theorem balanced_chain_swap_fan {n : ℕ} (hn : 0 < n) (m : Finset (Fin n) → ℝ)
    (nn : ∀ Z, 0 ≤ m Z) (step : ∀ (Z : Finset (Fin n)) (i y : Fin n), i ∉ Z → y ∈ Z →
      m Z ≤ 9 * m (insert i (Z.erase y)))
    (i : Fin n) (A B : Finset (Finset (Fin n)))
    (flow : ∀ Z ∈ A, i ∉ Z ∧
      n ≤ 32 * (Z.filter fun y => insert i (Z.erase y) ∈ B).card) :
    ∑ Z ∈ A, m Z ≤ 288 * ∑ Z ∈ B, m Z := by
  classical
  let D := fun Z : Finset (Fin n) => Z.filter fun y => insert i (Z.erase y) ∈ B
  let U := fun y => A.filter fun Z => y ∈ D Z
  have cost (y) : ∑ Z ∈ U y, m Z ≤ 9 * ∑ Z ∈ B, m Z := by
    let f := fun Z : Finset (Fin n) => insert i (Z.erase y)
    have mem (Z) (hz : Z ∈ U y) : Z ∈ A ∧ y ∈ Z ∧ f Z ∈ B :=
      ⟨(mem_filter.mp hz).1,mem_filter.mp (mem_filter.mp hz).2⟩
    have undo (Z) (hz : Z ∈ U y) : insert y ((f Z).erase i) = Z := by
      obtain ⟨a,b,_⟩ := mem Z hz
      have h : i ∉ Z.erase y := fun z => (flow Z a).1 (mem_of_mem_erase z)
      rw [show f Z = insert i (Z.erase y) from rfl,erase_insert h,insert_erase b]
    have inj : Set.InjOn f (↑(U y)) := by
      intro X hx Y hy eq
      exact (undo X hx).symm.trans ((congrArg (fun S : Finset (Fin n) =>
        insert y (S.erase i)) eq).trans (undo Y hy))
    calc
      _ ≤ ∑ Z ∈ U y, 9 * m (f Z) := sum_le_sum fun Z hz =>
        step Z i y (flow Z (mem Z hz).1).1 (mem Z hz).2.1
      _ = 9 * ∑ Z ∈ (U y).image f, m Z := by rw [sum_image inj,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (image_subset_iff.mpr fun Z hz => (mem Z hz).2.2) (fun Z _ _ => nn Z)) (by norm_num)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  calc
    _ = ∑ Z ∈ A, (n:ℝ) * m Z := mul_sum _ _ _
    _ ≤ ∑ Z ∈ A, 32 * ((D Z).card * m Z) := by
      refine sum_le_sum fun Z hZ => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (nn Z)
      exact_mod_cast (flow Z hZ).2
    _ = 32 * ∑ y, ∑ Z ∈ U y, m Z := by
      rw [← mul_sum]
      congr 1
      simp only [U,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro Z _
      rw [← sum_filter]
      simp
    _ ≤ 32 * ∑ _y : Fin n, 9 * ∑ Z ∈ B, m Z :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => cost y) (by norm_num)
    _ = _ := by simp; ring


open Finset in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_many_edits {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (W : Finset (Fin n)) (A B : Finset (Finset (Fin n)))
    (flow : ∀ Z ∈ A, ∃ F ⊆ W, Disjoint F Z ∧ ∃ C ⊆ Z,
      n + 32*F.card ≤ 32*C.card ∧ ∀ D ⊆ C, D.card = F.card → (Z \ D) ∪ F ∈ B) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1 - p i
    ∑ Z ∈ A, m Z ≤ 289 ^ W.card * ∑ Z ∈ B, m Z := by
  classical
  intro m
  obtain ⟨nn,step⟩ := balanced_chain_swap_ratio p hp
  let P := fun (U Z : Finset (Fin n)) => ∃ F ⊆ U, Disjoint F Z ∧ ∃ C ⊆ Z,
      n + 32*F.card ≤ 32*C.card ∧ ∀ D ⊆ C, D.card = F.card → (Z \ D) ∪ F ∈ B
  change ∀ Z ∈ A, P W Z at flow
  induction W using Finset.induction_on generalizing A with
  | empty =>
    have sub : A ⊆ B := by
      intro Z hz
      obtain ⟨F,hF,_,C,_,_,h⟩ := flow Z hz
      have e : F = ∅ := subset_empty.mp hF
      subst F
      simpa using h ∅ (empty_subset _) rfl
    simpa using (sum_le_sum_of_subset_of_nonneg (f := m) sub (fun Z _ _ => nn Z))
  | @insert i U hi ih =>
    let V := univ.filter (P U)
    have hv := ih V (fun Z hz => (mem_filter.mp hz).2)
    let E := A.filter fun Z => Z ∉ V
    have hs : ∀ Z ∈ E, i ∉ Z ∧ n ≤ 32 * (Z.filter fun y => insert i (Z.erase y) ∈ V).card := by
      intro Z hz
      obtain ⟨za,nv⟩ := mem_filter.mp hz
      obtain ⟨F,hF,d,C,hC,sz,allD⟩ := flow Z za
      have fi : i ∈ F := by
        by_contra no
        have sf : F ⊆ U := fun x hx => (mem_insert.mp (hF hx)).resolve_left
          (fun he => no (he ▸ hx))
        exact nv (mem_filter.mpr ⟨mem_univ _,F,sf,d,C,hC,sz,allD⟩)
      have iz : i ∉ Z := disjoint_left.mp d fi
      refine ⟨iz,le_trans (show n ≤ 32*C.card by omega) (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
      intro y hy
      refine mem_filter.mpr ⟨hC hy,mem_filter.mpr ⟨mem_univ _,F.erase i,?_,?_,C.erase y,?_,?_,?_⟩⟩
      · intro x hx
        exact (mem_insert.mp (hF (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
      · apply disjoint_left.mpr
        intro x hx hz
        exact disjoint_left.mp d (mem_of_mem_erase hx) (mem_of_mem_erase
          ((mem_insert.mp hz).resolve_left (mem_erase.mp hx).1))
      · exact (erase_subset_erase y hC).trans (subset_insert _ _)
      · have ef := card_erase_add_one fi
        have ec := card_erase_add_one hy
        omega
      intro D sub eq
      have yd : y ∉ D := fun e => notMem_erase y C (sub e)
      have id' : i ∉ D := fun e => iz (hC (mem_of_mem_erase (sub e)))
      have he := allD (insert y D) (insert_subset hy (sub.trans (erase_subset _ _)))
        (by rw [card_insert_of_notMem yd,eq,card_erase_add_one fi])
      convert he using 1
      ext x
      by_cases xi : x = i
      · subst x; simp [fi,id']
      simp [xi,and_assoc,and_left_comm]
    have he := balanced_chain_swap_fan hn m nn step i E V hs
    have su : A ⊆ V ∪ E := by
      intro Z hz
      by_cases h : Z ∈ V
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    have ha : ∑ Z ∈ A, m Z ≤ ∑ Z ∈ V, m Z + ∑ Z ∈ E, m Z := by
      refine (sum_le_sum_of_subset_of_nonneg su (fun Z _ _ => nn Z)).trans ?_
      exact (sum_union (show Disjoint V E from disjoint_left.mpr fun Z h e =>
        (mem_filter.mp e).2 h)).le
    rw [card_insert_of_notMem hi,pow_succ]
    linarith

open Finset in
set_option maxHeartbeats 1300000 in
theorem balanced_chain_failed_mass {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (p : Fin n → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (H M : ℕ) (Ω : Finset (Finset (Fin n)))
    (A B : Finset (Fin n) → Finset ι)
    (pool : ι → Finset (Fin n)) (size : ∀ i, (pool i).card ≤ H)
    (cap : ∀ Z ∈ Ω, (B Z).card ≤ M)
    (flow : ∀ Z ∈ Ω, ∀ i ∈ A Z, ∃ F ⊆ pool i, Disjoint F Z ∧ ∃ C ⊆ Z,
      n + 32*F.card ≤ 32*C.card ∧ ∀ D ⊆ C, D.card = F.card →
        (Z \ D) ∪ F ∈ Ω ∧ i ∈ B ((Z \ D) ∪ F)) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1 - p i
    ∑ Z ∈ Ω, m Z * (A Z).card ≤
      289 ^ H * ((∑ Z ∈ Ω, m Z) * (M:ℝ)) := by
  classical
  intro m
  obtain ⟨nn,_⟩ := balanced_chain_swap_ratio p hp
  let I := (Ω.biUnion A) ∪ (Ω.biUnion B)
  let T := fun (V : Finset (Fin n) → Finset ι) i => Ω.filter fun Z => i ∈ V Z
  have transpose (V : Finset (Fin n) → Finset ι) (sub : Ω.biUnion V ⊆ I) :
      (∑ Z ∈ Ω, m Z * (V Z).card) = ∑ i ∈ I, ∑ Z ∈ T V i, m Z := by
    simp only [T,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro Z hz
    have eq : (I.filter fun i => i ∈ V Z) = V Z := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
        ⟨sub (mem_biUnion.mpr ⟨Z,hz,h⟩),h⟩⟩
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]
  have one (i) : ∑ Z ∈ T A i, m Z ≤ 289 ^ H * ∑ Z ∈ T B i, m Z := by
    refine le_trans (balanced_chain_many_edits hn p hp (pool i) (T A i) (T B i) ?_) ?_
    · intro Z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨F,u,d,C,c,l,f⟩ := flow Z a i b
      exact ⟨F,u,d,C,c,l,fun D hd eq => mem_filter.mpr (f D hd eq)⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (size i))
        (sum_nonneg (fun Z _ => nn Z))
  calc
    _ = ∑ i ∈ I, ∑ Z ∈ T A i, m Z := transpose A subset_union_left
    _ ≤ ∑ i ∈ I, 289 ^ H * ∑ Z ∈ T B i, m Z := sum_le_sum fun i _ => one i
    _ = 289 ^ H * ∑ Z ∈ Ω, m Z * (B Z).card := by
      rw [← mul_sum,← transpose B subset_union_right]
    _ ≤ _ := by
      rw [sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun Z hz =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap Z hz)) (nn Z)) (by positivity)

open Finset in
theorem balanced_chain_endpoint_omissions {α : Type*} [DecidableEq α]
    (Y : ℤ → Finset α) (inc : Monotone Y) (T : Finset α) (b : ℤ) (L : ℕ)
    (S : Finset ℤ) (bad : ∀ s ∈ S, s+(L:ℤ) ≤ b ∧ ¬ Y (s+L) \ Y s ⊆ T) :
    S.card ≤ (Y b \ T).card * L := by
  classical
  let B := fun x => S.filter fun s => x ∈ Y (s+L) \ Y s
  have size (x) : (B x).card ≤ L := by
    rcases (B x).eq_empty_or_nonempty with e|ne
    · simp [e]
    let z := (B x).min' ne
    have hz : x ∈ Y (z+L) := (mem_sdiff.mp (mem_filter.mp (min'_mem _ ne)).2).1
    have sub : B x ⊆ Ico z (z+(L:ℤ)) := by
      intro s hs
      refine mem_Ico.mpr ⟨min'_le _ _ hs,lt_of_not_ge ?_⟩
      intro h
      exact (mem_sdiff.mp (mem_filter.mp hs).2).2 (inc h hz)
    simpa [Int.card_Ico] using card_le_card sub
  have sub : S ⊆ (Y b \ T).biUnion B := by
    intro s hs
    obtain ⟨x,hx,xt⟩ := not_subset.mp (bad s hs).2
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr
      ⟨inc (bad s hs).1 (mem_sdiff.mp hx).1,xt⟩,mem_filter.mpr ⟨hs,hx⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using (sum_le_sum (s := Y b \ T) fun x _ => size x)

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_recovery_loss {α ι : Type*} [DecidableEq α]
    (L R J P : ℕ) (I : Finset ι) (cap : I.card ≤ J)
    (e : ι → ℤ) (Y : ι → ℤ → Finset α) (inc : ∀ i ∈ I, Monotone (Y i))
    (W : Finset ℤ) (V : ℤ → Finset (Finset α)) (width : ∀ b ∈ W, (V b).card ≤ J)
    (A : Finset (ℤ × ℤ))
    (bad : ∀ s b : ℤ, (s,b) ∈ A → b ∈ W ∧ s+(L:ℤ) ≤ b ∧ b ≤ s+R ∧
      ∃ i ∈ I, s ≤ e i ∧ (e i < b ∨ (b ≤ e i ∧ ∃ T ∈ V b,
        (Y i b \ T).card ≤ P ∧ ¬ Y i (s+L) \ Y i s ⊆ T))) :
    A.card ≤ J * (R*R + W.card * (J*(P*L))) := by
  classical
  let O := fun i b (T : Finset α) => if (Y i b \ T).card ≤ P then
    ((A.image Prod.fst).filter fun s => s+(L:ℤ) ≤ b ∧ ¬ Y i (s+L) \ Y i s ⊆ T)
    else ∅
  have ob (i) (hi : i ∈ I) (b T) : (O i b T).card ≤ P*L := by
    dsimp [O]
    split
    next h =>
      exact (balanced_chain_endpoint_omissions (Y i) (inc i hi) T b L _
        (fun s hs => (mem_filter.mp hs).2)).trans (Nat.mul_le_mul_right _ h)
    next => simp
  let Q := fun i b => ((V b).biUnion (O i b)) ×ˢ ({b} : Finset ℤ)
  have qb (i) (hi : i ∈ I) (b) (hb : b ∈ W) : (Q i b).card ≤ J * (P*L) := by
    simp only [Q,card_product,card_singleton,mul_one]
    refine card_biUnion_le.trans ((sum_le_sum (fun T _ => ob i hi b T)).trans ?_)
    simpa using Nat.mul_le_mul_right (P*L) (width b hb)
  let F := fun i => Ioc (e i - R) (e i) ×ˢ Ioc (e i) (e i + R) ∪ W.biUnion (Q i)
  have size (i) (hi : i ∈ I) : (F i).card ≤ R*R + W.card * (J*(P*L)) := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · simp [card_product,Int.card_Ioc]
    exact card_biUnion_le.trans (by simpa using sum_le_sum (s := W) (qb i hi))
  have sub : A ⊆ I.biUnion F := by
    rintro ⟨s,b⟩ h
    obtain ⟨wb,sb,br,i,hi,se,last⟩ := bad s b h
    refine mem_biUnion.mpr ⟨i,hi,mem_union.mpr ?_⟩
    rcases last with stop|⟨_,T,hT,c,fail⟩
    · exact .inl (mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,se⟩,mem_Ioc.mpr ⟨stop,by omega⟩⟩)
    refine .inr (mem_biUnion.mpr ⟨b,wb,mem_product.mpr ⟨mem_biUnion.mpr
      ⟨T,hT,?_⟩,mem_singleton_self b⟩⟩)
    simp only [O,if_pos c]
    exact mem_filter.mpr ⟨mem_image_of_mem Prod.fst h,sb,fail⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum size).trans ?_))
  simpa using Nat.mul_le_mul_right (R*R + W.card * (J*(P*L))) cap

open Finset in
theorem balanced_chain_marked_starts (S M : Finset ℤ) (q : ℕ)
    (bad : ∀ s ∈ S, ∃ b > s, (b-s).toNat ≤ q * (Ioc s b ∩ M).card) :
    S.card ≤ q * M.card := by
  classical
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    let s := S.min' ne
    have hs : s ∈ S := min'_mem _ ne
    obtain ⟨b,sb,c⟩ := bad s hs
    let T := S \ Ico s b
    let N := M \ Ioc s b
    have ss : T ⊂ S := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h hs)).2 (mem_Ico.mpr ⟨le_rfl,sb⟩)
    have tail : T.card ≤ q*N.card := by
      apply ih T ss
      intro t ht
      obtain ⟨u,tu,z⟩ := bad t (mem_sdiff.mp ht).1
      have st : s ≤ t := min'_le _ _ (mem_sdiff.mp ht).1
      have bt : b ≤ t := le_of_not_gt fun l => (mem_sdiff.mp ht).2 (mem_Ico.mpr ⟨st,l⟩)
      refine ⟨u,tu,z.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
      intro x hx
      obtain ⟨u1,u2⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨u1,mem_sdiff.mpr ⟨u2,fun h =>
        (not_lt.mpr ((mem_Ioc.mp h).2.trans bt)) (mem_Ioc.mp u1).1⟩⟩
    have head : (Ico s b).card ≤ q * (Ioc s b ∩ M).card := by rwa [Int.card_Ico]
    have cp := card_le_card_sdiff_add_card (s := S) (t := Ico s b)
    have part : N.card + (Ioc s b ∩ M).card = M.card := by
      rw [inter_comm]
      exact card_sdiff_add_card_inter _ _
    rw [← part,mul_add]
    exact cp.trans (Nat.add_le_add tail head)

open Finset in
set_option maxHeartbeats 2600000 in
theorem balanced_chain_recovery_transfer {n : ℕ} (hn : 0 < n)
    (p : Fin n → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (H L R J P : ℕ) (Ω : Finset (Finset (Fin n)))
    (W : Finset ℤ) (A : Finset (Fin n) → Finset (ℤ × ℤ))
    (X : Finset (Fin n) → ℤ → Finset (Fin n))
    (pool : Finset (Fin n) → Finset (Fin n)) (size : ∀ S, (pool S).card ≤ H)
    (I : Finset (Fin n) → Finset (Finset (Fin n)))
    (V : Finset (Fin n) → ℤ → Finset (Finset (Fin n)))
    (e : Finset (Fin n) → Finset (Fin n) → ℤ)
    (Y : Finset (Fin n) → Finset (Fin n) → ℤ → Finset (Fin n))
    (cap : ∀ Z ∈ Ω, (I Z).card ≤ J)
    (width : ∀ Z ∈ Ω, ∀ t, (V Z t).card ≤ J)
    (inc : ∀ Z ∈ Ω, ∀ i ∈ I Z, Monotone (Y Z i))
    (flow : ∀ Z ∈ Ω, ∀ s b : ℤ, (s,b) ∈ A Z → b ∈ W ∧ s+(L:ℤ) ≤ b ∧ b ≤ s+R ∧
       ∃ F ⊆ pool (X Z s), Disjoint F Z ∧ ∃ C ⊆ Z, n + 32*F.card ≤ 32*C.card ∧
         ∀ D ⊆ C, D.card = F.card →
           let T := (Z \ D) ∪ F
           T ∈ Ω ∧ X Z s ∈ V T s ∧
           ∃ i ∈ I T, s ≤ e T i ∧ (e T i < b ∨ (b ≤ e T i ∧ ∃ U ∈ V T b,
             (Y T i b \ U).card ≤ P ∧ ¬ Y T i (s+L) \ Y T i s ⊆ U))) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1 - p i
    ∑ Z ∈ Ω, m Z * (A Z).card ≤
      289 ^ H * ((∑ Z ∈ Ω, m Z) * (J * (R*R + W.card * (J*(P*L))) * J : ℕ)) := by
  classical
  intro m
  let Face := Finset (Fin n)
  let T := Ω.biUnion A
  let bad := fun (Z : Face) (a : ℤ × ℤ) => a.2 ∈ W ∧ a.1+(L:ℤ) ≤ a.2 ∧ a.2 ≤ a.1+R ∧
      ∃ i ∈ I Z, a.1 ≤ e Z i ∧ (e Z i < a.2 ∨ (a.2 ≤ e Z i ∧ ∃ U ∈ V Z a.2,
        (Y Z i a.2 \ U).card ≤ P ∧ ¬ Y Z i (a.1+L) \ Y Z i a.1 ⊆ U))
  let B := fun (Z : Face) => T.filter (bad Z)
  let lift := fun (Z : Face) (a : ℤ × ℤ) => (a,X Z a.1)
  let E := fun (Z : Face) => (A Z).image (lift Z)
  let G := fun (Z : Face) => (B Z).biUnion fun a => (V Z a.1).image fun u => (a,u)
  have c (Z) (hz : Z ∈ Ω) :
      (G Z).card ≤ J * (R*R + W.card * (J*(P*L))) * J := by
    have b := balanced_chain_recovery_loss L R J P (I Z) (cap Z hz) (e Z) (Y Z)
      (inc Z hz) W (V Z) (fun t _ => width Z hz t) (B Z)
      (fun s t h => (mem_filter.mp h).2)
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => J)
      fun a _ => card_image_le.trans (width Z hz a.1)).trans ?_)
    simpa using Nat.mul_le_mul_right J b
  have f : ∀ Z ∈ Ω, ∀ i ∈ E Z, ∃ F ⊆ pool i.2, Disjoint F Z ∧ ∃ C ⊆ Z,
      n + 32*F.card ≤ 32*C.card ∧ ∀ D ⊆ C, D.card = F.card →
        (Z \ D) ∪ F ∈ Ω ∧ i ∈ G ((Z \ D) ∪ F) := by
    intro Z hz i h
    obtain ⟨⟨s,b⟩,hs,rfl⟩ := mem_image.mp h
    obtain ⟨w,l,r,F,sf,d,C,sc,sz,ok⟩ := flow Z hz s b hs
    refine ⟨F,sf,d,C,sc,sz,?_⟩
    intro D hd eq
    obtain ⟨om,v,u⟩ := ok D hd eq
    have t : (s,b) ∈ T := mem_biUnion.mpr ⟨Z,hz,hs⟩
    exact ⟨om,mem_biUnion.mpr ⟨(s,b),mem_filter.mpr ⟨t,w,l,r,u⟩,
      mem_image.mpr ⟨X Z s,v,rfl⟩⟩⟩
  have eq (Z : Finset (Fin n)) : (E Z).card = (A Z).card :=
    card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
  simp_rw [← eq]
  exact balanced_chain_failed_mass hn p hp H _ Ω E G (fun i => pool i.2) (fun i => size i.2) c f
