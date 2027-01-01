import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_block_spread

Topic: combinatorics   Node: b511a6862f36

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Transfer from full orders to assignments of rank blocks for the proposed selection step, Section 3 of the OP-4544 local argument.

Suppose rows fixing one order on A have extension parameter w and fill at least a fraction 2^(−L) of the cylinder, where w,L are positive. Partition the possible ranks among Q⊆A into consecutive blocks of length L, with |A minus Q|≤L. For N variable labels X outside A, take b≥2L with bw≥12NL, 2^L≥8(|Q|+1), 6Ls≤w and 12bs≤N. After discarding at most an eighth of the rows, each block has at most b of the labels. Even after any further trimming that leaves at least half the original mass, the fraction with prescribed blocks for m labels of X is at most 1/s^m for positive s, with the bound written multiplicatively.
-/

namespace UCells
open Finset UBound USlice
open scoped Classical

noncomputable def block {n : ℕ} (Q : Pool n) (L : ℕ) (a : Word n) (x : Fin n) :=
  rk a Q x / L

lemma few_labels {n L w : ℕ} (A Q T : Pool n) (G : Fam n) (f : Fin n → ℕ)
    (qa : Q ⊆ A) (aq : A.card ≤ Q.card + L) (lp : 0 < L)
    (dis : Disjoint A T) (few : T.card ≤ L)
    (fix : Uniform G A) (sp : Spread G A w) :
    w^T.card * (G.filter fun c => ∀ x ∈ T, block Q L c x = f x).card ≤
      (3*L)^T.card * G.card := by
  let P := G.filter fun c => ∀ x ∈ T, block Q L c x = f x
  change w^T.card * P.card ≤ _
  by_cases pn : P.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp pn]
  let opt (x : Fin n) := Ico (f x * L) (f x * L + 3*L)
  have sz (x : Fin n) (_ : x ∈ T) : (opt x).card ≤ 3*L := by simp [opt]
  have entry (a) (ha : a ∈ P) (x) (hx : x ∈ T) : rk a (A ∪ T) x ∈ opt x := by
    have eq : rk a Q x / L = f x := (mem_filter.mp ha).2 x hx
    have lo : f x * L ≤ rk a Q x := (Nat.le_div_iff_mul_le lp).mp eq.ge
    have hi : rk a Q x < (f x+1)*L := (Nat.div_lt_iff_lt_mul lp).mp (by omega)
    rw [add_mul,one_mul] at hi
    have delta := UPacket.rank_delta a (show Q ⊆ A ∪ T from qa.trans subset_union_left) x
    have tot := card_union_le A T
    exact mem_Ico.mpr (by omega)
  obtain ⟨H,hp,_,count,eq⟩ := pinVals P pn T (fun a => rk a (A ∪ T)) opt (3*L) entry sz
  have hg := hp.trans (show P ⊆ G from filter_subset _ _)
  have uni : Uniform H (A ∪ T) := by
    intro u hu v hv
    apply fillRank u v _ T
    · apply (fix u (hg hu) v (hg hv)).mono
      exact fun x hx => (mem_union.mp (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2
    exact fun x hx => eq u hu v hv x (mem_inter.mp hx).2
  calc
    _ ≤ w^T.card * ((3*L)^T.card * H.card) := Nat.mul_le_mul_left _ count
    _ = (3*L)^T.card * (w^T.card * H.card) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (sp H hg T dis uni)
end UCells

namespace UCells

lemma desc_bound {N m : ℕ} (le : m ≤ N) : N^m ≤ 3^m * N.descFactorial m := by
  have compare (i : ℕ) : N^i * m.descFactorial i ≤ m^i * N.descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : N*(m-i) ≤ m*(N-i) := by
        rw [Nat.mul_sub, Nat.mul_sub, mul_comm N m]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i le) _
      rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
      calc
        _ = (N^i * m.descFactorial i) * (N*(m-i)) := by ring
        _ ≤ (m^i * N.descFactorial i) * (m*(N-i)) := Nat.mul_le_mul ih step
        _ = _ := by ring
  have power : m^m ≤ 3^m * m.factorial := by
    have e : Real.exp (m : ℝ) ≤ (3:ℝ)^m := by
      rw [← Real.exp_one_pow m]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have ratio := (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m).trans e
    have h := (div_le_iff₀ (show (0:ℝ) < m.factorial by positivity)).mp ratio
    exact_mod_cast h
  have bound := compare m
  rw [Nat.descFactorial_self] at bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos m)
  calc
    _ ≤ m^m * N.descFactorial m := bound
    _ ≤ (3^m * m.factorial) * N.descFactorial m := Nat.mul_le_mul_right _ power
    _ = _ := by ring

lemma cells_price {L N b w : ℕ} (lp : 0 < L) (wp : 0 < w) (bl : 2*L ≤ b)
    (room : 12*N*L ≤ b*w) :
    2^L * N.choose L * (3*L)^L ≤ b.choose L * w^L := by
  have step : 2*N*(3*L) ≤ (b+1-L)*w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    have last : b+1-L = b-(L-1) := by omega
    calc
      _ = 12*N*L := by ring
      _ ≤ b*w := room
      _ ≤ 2*(b+1-L)*w := (Nat.mul_lt_mul_of_pos_right (by rw [last]; omega) wp).le
      _ = _ := mul_assoc _ _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos L)
  calc
    _ = 2^L * N.descFactorial L * (3*L)^L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ 2^L * N^L * (3*L)^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    _ = (2*N*(3*L))^L := by rw [mul_pow (2*N) (3*L), mul_pow 2 N]
    _ ≤ ((b+1-L)*w)^L := Nat.pow_le_pow_left step _
    _ = (b+1-L)^L * w^L := mul_pow _ _ _
    _ ≤ b.descFactorial L * w^L := Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial b L)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

end UCells

namespace UCells
open UBound Finset
open scoped Classical

lemma overflow {n L b w : ℕ} (Q X : Pool n) (G : Fam n) (i : ℕ) (wp : 0 < w)
    (bl : L ≤ b) (price : 2^L * X.card.choose L * (3*L)^L ≤ b.choose L * w^L)
    (hit : ∀ T ⊆ X, T.card = L →
      w^L * (G.filter fun c => ∀ x ∈ T, block Q L c x = i).card ≤ (3*L)^L * G.card) :
    2^L * (G.filter fun c => b < (X.filter fun x => block Q L c x = i).card).card ≤ G.card := by
  classical
  let Y (c : Word n) := X.filter fun x => block Q L c x = i
  let H := G.filter fun c => b < (Y c).card
  let P := X.powersetCard L
  let p (c : Word n) (T : Pool n) := ∀ x ∈ T, block Q L c x = i
  have lower (c : Word n) (hc : c ∈ H) : b.choose L ≤ (P.filter (p c)).card := by
    have big : b < (Y c).card := (mem_filter.mp hc).2
    have sub : (Y c).powersetCard L ⊆ P.filter (p c) := by
      intro T ht
      obtain ⟨ty, tc⟩ := mem_powersetCard.mp ht
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ty.trans (filter_subset _ _), tc⟩,
        fun x hx => (mem_filter.mp (ty hx)).2⟩
    have bound := card_le_card sub
    rw [card_powersetCard] at bound
    exact (Nat.choose_le_choose L big.le).trans bound
  have upper (T : Pool n) (ht : T ∈ P) :
      w^L * (H.filter fun c => p c T).card ≤ (3*L)^L * G.card := by
    obtain ⟨tx, tc⟩ := mem_powersetCard.mp ht
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (hit T tx tc)
    intro c hc
    obtain ⟨ch, good⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨(mem_filter.mp ch).1, good⟩
  have inc : (∑ c ∈ H, (P.filter (p c)).card) =
      ∑ T ∈ P, (H.filter fun c => p c T).card := by
    simp only [card_filter]
    exact sum_comm
  have bound : w^L * (H.card * b.choose L) ≤ X.card.choose L * ((3*L)^L * G.card) := by
    calc
      _ = w^L * ∑ _c ∈ H, b.choose L := by simp
      _ ≤ w^L * ∑ c ∈ H, (P.filter (p c)).card := Nat.mul_le_mul_left _ (sum_le_sum lower)
      _ = ∑ T ∈ P, w^L * (H.filter fun c => p c T).card := by rw [inc, mul_sum]
      _ ≤ ∑ _T ∈ P, (3*L)^L * G.card := sum_le_sum upper
      _ = _ := by simp [P, card_powersetCard]
  change 2^L * H.card ≤ G.card
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.choose_pos bl) (pow_pos wp L))
  calc
    _ = 2^L * (w^L * (H.card * b.choose L)) := by ring
    _ ≤ 2^L * (X.card.choose L * ((3*L)^L * G.card)) := Nat.mul_le_mul_left _ bound
    _ = 2^L * X.card.choose L * (3*L)^L * G.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ price

end UCells

namespace UCells
open UBound Finset
open scoped Classical

-- Extend the inverse of each partial relabeling to all labels, fixing the complement of X.
private lemma undo_labels {n : ℕ} (T X : Pool n) (tx : T ⊆ X) :
    ∃ p : (↥T ↪ ↥X) → Word n, (∀ e, ∀ x ∈ X, p e x ∈ X) ∧
      (∀ e, ∀ x ∉ X, p e x = x) ∧ ∀ e, ∀ x : ↥T, p e (e x).val = x.val := by
  let inc (x : ↥T) : ↥X := ⟨x.val,tx x.property⟩
  have inj : Function.Injective inc := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : ↥X => z.val) h)
  have extend (e : ↥T ↪ ↥X) : ∃ q : Equiv.Perm ↥X, ∀ x : ↥T, q (e x) = inc x :=
    Equiv.Perm.exists_extending_pair e inc e.injective inj
  choose q hq using extend
  refine ⟨fun e => Equiv.Perm.ofSubtype (q e),?_,?_,?_⟩
  · intro e x hx
    have eq : Equiv.Perm.ofSubtype (q e) x = (q e ⟨x,hx⟩).val :=
      Equiv.Perm.ofSubtype_apply_coe (q e) ⟨x,hx⟩
    rw [eq]
    exact (q e ⟨x,hx⟩).property
  · exact fun e _ hx => Equiv.Perm.ofSubtype_apply_of_not_mem (q e) hx
  · intro e x
    exact (Equiv.Perm.ofSubtype_apply_coe (q e) (e x)).trans
      (congrArg Subtype.val (hq e x))

private lemma label_rank_inj {n : ℕ} {S : Pool n} {a : Word n} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (he : rk a S x = rk a S y) : x = y := by
  rcases lt_trichotomy (pos a x) (pos a y) with h|h|h
  · exact (((rk_lt (a := a) hx hy).mpr h).ne he).elim
  · exact pos_inj a h
  exact (((rk_lt (a := a) hy hx).mpr h).ne he.symm).elim

lemma many_labels {n L b : ℕ} (a : Word n) (A Q X T : Pool n) (G : Fam n)
    (f : Fin n → ℕ) (qa : Q ⊆ A) (dis : Disjoint A X) (tx : T ⊆ X)
    (fix : ∀ c ∈ G, Same a c A)
    (cap : ∀ c ∈ G, ∀ i : ℕ, (X.filter fun x => block Q L c x = i).card ≤ b)
    (pins : ∀ c ∈ G, ∀ x ∈ T, block Q L c x = f x) :
    X.card.descFactorial T.card * G.card ≤ b^T.card * n.descFactorial (n-A.card) := by
  classical
  obtain ⟨p,px,off,undo⟩ := undo_labels T X tx
  let out (e : ↥T ↪ ↥X) (c : ↥G) : Word n := (c.val.symm * p e).symm
  have stable (e : ↥T ↪ ↥X) (c : ↥G) (y : Fin n) (hy : y ∈ A) :
      pos (out e c) y = pos c.val y := by
    change pos c.val (p e y) = pos c.val y
    rw [off e y (disjoint_left.mp dis hy)]
  let C := cylinder a (univ \ A)
  have into (e : ↥T ↪ ↥X) (c : ↥G) : out e c ∈ C := by
    apply mem_cylinder.mpr
    rw [show (univ \ (univ \ A) : Pool n) = A by ext x; simp]
    intro x hx y hy
    rw [stable e c x hx,stable e c y hy]
    exact (fix c.val c.property x hx y hy).symm
  have transport (e : ↥T ↪ ↥X) (c : ↥G) (x : Fin n) :
      block Q L (out e c) x = block Q L c.val (p e x) := by
    have eq : rk (out e c) Q x = rk c.val Q (p e x) := by
      unfold rk
      apply congrArg Finset.card
      refine filter_congr fun y hy => ?_
      rw [stable e c y (qa hy)]
      exact Iff.rfl
    unfold block
    rw [eq]
  let cell (w : Word n) (i : ℕ) := X.filter fun x => block Q L w x = i
  have size (e : ↥T ↪ ↥X) (c : ↥G) (i : ℕ) : (cell (out e c) i).card ≤ b := by
    apply le_trans _ (cap c.val c.property i)
    refine card_le_card_of_injOn (p e) ?_ (p e).injective.injOn
    intro x hx
    obtain ⟨xx,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨px e x xx,(transport e c x).symm.trans eq⟩
  have place (e : ↥T ↪ ↥X) (c : ↥G) (x : ↥T) :
      (e x).val ∈ cell (out e c) (f x.val) := by
    refine mem_filter.mpr ⟨(e x).property,?_⟩
    rw [transport,undo]
    exact pins c.val c.property x.val x.property
  let index (e : ↥T ↪ ↥X) (c : ↥G) (x : ↥T) :=
    rk (out e c) (cell (out e c) (f x.val)) (e x).val
  have short (e : ↥T ↪ ↥X) (c : ↥G) (x : ↥T) : index e c x < b := by
    apply lt_of_lt_of_le _ (size e c (f x.val))
    unfold index rk
    exact card_lt_card ⟨filter_subset _ _,fun back =>
      (lt_irrefl _) (mem_filter.mp (back (place e c x))).2⟩
  let pack : (↥T ↪ ↥X) × ↥G → (↥T → Fin b) × ↥C :=
    fun u => ⟨fun x => ⟨index u.1 u.2 x,short u.1 u.2 x⟩,⟨out u.1 u.2,into u.1 u.2⟩⟩
  have inj : Function.Injective pack := by
    rintro ⟨e,c⟩ ⟨g,d⟩ same
    have key : out e c = out g d :=
      congrArg (fun z : (↥T → Fin b) × ↥C => z.2.val) same
    have eg : e = g := by
      apply Function.Embedding.ext
      intro x
      have slot : index e c x = index g d x :=
        congrArg (fun z : (↥T → Fin b) × ↥C => (z.1 x).val) same
      have here := place e c x
      unfold index at slot
      rw [key] at slot here
      exact Subtype.ext (label_rank_inj here (place g d x) slot)
    subst g
    have samePos : c.val.symm * p e = d.val.symm * p e := congrArg Equiv.symm key
    have cd : c = d := Subtype.ext (congrArg Equiv.symm (mul_right_cancel samePos))
    subst d
    rfl
  simpa only [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe,C,card_cylinder,card_sdiff_of_subset (subset_univ A),
    card_univ] using Fintype.card_le_of_injective pack inj

end UCells

namespace UCells
open Finset UBound USlice
open scoped Classical
lemma trim {n L b w : ℕ} (A Q X : Pool n) (G : Fam n)
    (qa : Q ⊆ A) (aq : A.card ≤ Q.card + L) (dis : Disjoint A X)
    (lp : 0 < L) (wp : 0 < w) (bl : 2*L ≤ b) (room : 12*X.card*L ≤ b*w)
    (log : 8*(Q.card+1) ≤ 2^L) (fix : Uniform G A) (sp : Spread G A w) :
    ∃ H ⊆ G, 7*G.card ≤ 8*H.card ∧
      ∀ c ∈ H, ∀ i : ℕ, (X.filter fun x => block Q L c x = i).card ≤ b := by
  let E (i : ℕ) := G.filter fun c => b < (X.filter fun x => block Q L c x = i).card
  let S := range (Q.card+1)
  let D := S.biUnion E
  have each (i : ℕ) (_ : i ∈ S) : 2^L * (E i).card ≤ G.card := by
    apply overflow Q X G i wp (by omega) (cells_price lp wp bl room)
    intro T tx tc
    have h := few_labels A Q T G (fun _ => i) qa aq lp (dis.mono_right tx) tc.le fix sp
    rwa [tc] at h
  have bd : 8*D.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos Q.card)
    calc
      _ = 8*(Q.card+1)*D.card := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ 2^L * ∑ i ∈ S, (E i).card := Nat.mul_le_mul log card_biUnion_le
      _ = ∑ i ∈ S, 2^L * (E i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ S, G.card := sum_le_sum each
      _ = _ := by simp [S]
  have rem := card_sdiff_add_card_inter G D
  have le := card_le_card (show G ∩ D ⊆ D from inter_subset_right)
  refine ⟨G \ D,sdiff_subset,by omega,?_⟩
  intro c hc i
  by_contra! hi
  have ne := card_pos.mp (Nat.zero_lt_of_lt hi)
  obtain ⟨x,hx⟩ := ne
  have eq := (mem_filter.mp hx).2
  have il : i ≤ Q.card := by
    rw [← eq]
    exact (Nat.div_le_self _ _).trans (UPacket.rk_bound _ _ _)
  exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr
    ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hi⟩⟩)
end UCells

open UCells UBound USlice Finset
open scoped Classical

theorem ulam_block_spread {n L w b s : ℕ} (A Q X : Pool n) (G : Fam n)
    (qa : Q ⊆ A) (aq : A.card ≤ Q.card + L) (dis : Disjoint A X)
    (lp : 0 < L) (wp : 0 < w) (bl : 2*L ≤ b) (room : 12*X.card*L ≤ b*w)
    (log : 8*(Q.card+1) ≤ 2^L) (sm : 6*L*s ≤ w) (lg : 12*b*s ≤ X.card)
    (fix : Uniform G A) (sp : Spread G A w)
    (den : n.descFactorial (n-A.card) ≤ 2^L * G.card) :
    ∃ H ⊆ G, 7*G.card ≤ 8*H.card ∧
      (∀ c ∈ H, ∀ i : ℕ, (X.filter fun x => block Q L c x = i).card ≤ b) ∧
      ∀ K ⊆ H, G.card ≤ 2*K.card → ∀ T ⊆ X, ∀ f : Fin n → ℕ,
        s^T.card * (K.filter fun c => ∀ x ∈ T, block Q L c x = f x).card ≤ K.card := by
  classical
  obtain ⟨H,hg,gc,cap⟩ := UCells.trim A Q X G qa aq dis lp wp bl room log fix sp
  refine ⟨H,hg,gc,cap,?_⟩
  intro K kh big T tx f
  let P := K.filter fun c => ∀ x ∈ T, block Q L c x = f x
  have ph := (show P ⊆ K from filter_subset _ _).trans kh
  have pg := ph.trans hg
  change s^T.card * P.card ≤ K.card
  by_cases empty : T.card = 0
  · rw [empty,pow_zero,one_mul]
    exact card_le_card (filter_subset _ _)
  have core : (2*s)^T.card * P.card ≤ G.card := by
    by_cases few : T.card ≤ L
    · have sub : P ⊆ G.filter fun c => ∀ x ∈ T, block Q L c x = f x :=
        filter_subset_filter _ (kh.trans hg)
      have h := few_labels A Q T G f qa aq lp (dis.mono_right tx) few fix sp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (3*L)^T.card by positivity)
      rw [← mul_assoc, ← mul_pow]
      have ok : 3*L*(2*s) ≤ w := by rw [show 3*L*(2*s) = 6*L*s by ring]; exact sm
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left ok _) (card_le_card sub)).trans h
    by_cases pn : P.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp pn]
    obtain ⟨a,ha⟩ := id pn
    have h := many_labels (L := L) a A Q X T P f qa dis tx
      (fun c hc => fix a (pg ha) c (pg hc)) (fun c hc => cap c (ph hc))
      (fun c hc => (mem_filter.mp hc).2)
    have le := card_le_card tx
    have xp : 0 < X.card := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card^T.card by positivity)
    calc
      _ = (2*s)^T.card * (X.card^T.card * P.card) := mul_left_comm _ _ _
      _ ≤ (2*s)^T.card * ((3^T.card * X.card.descFactorial T.card) * P.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (desc_bound le))
      _ = (2*s)^T.card * (3^T.card * (X.card.descFactorial T.card * P.card)) :=
        by rw [mul_assoc (3^T.card)]
      _ ≤ (2*s)^T.card * (3^T.card * (b^T.card * (2^T.card * G.card))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _
          (den.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))))))
      _ = (12*b*s)^T.card * G.card := by
        rw [show 12*b*s=2*s*(3*(b*2)) by ring]
        simp only [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lg _)
  rw [mul_pow,mul_assoc] at core
  have two : 2 ≤ 2^T.card := (show 2 ≤ (2:ℕ)^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ two).trans (core.trans big))
    (by decide : 0 < 2)
