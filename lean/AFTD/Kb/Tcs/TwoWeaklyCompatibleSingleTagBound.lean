import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleThreeGeneratorBound
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# two_weakly_compatible_single_tag_bound

Topic: combinatorics   Node: 21ea552ab8b9

Provenance: original. Related work: OP-3554. AFTD OP-2807 uses a fan for a quadratic estimate. This proof bounds the rows carrying a single tag by combining the weak hierarchy generating-pair property with the new three-generator forest argument and sampling. See arXiv:2612.01710 section 2 and Appendix A for the obstruction and traces. Experiments 101611, 101616, 101618 on generators.

Let n be a natural number and let S be a 2-weakly compatible family of subsets of Fin n. A subset is represented if it or its complement belongs to S. Suppose A and P are disjoint subsets of Fin n, P has three elements, and for each p in P the set A with p added is represented. This is OP2807.Bridge.Fan S A P. Let h be a natural number and assume A has at least 3h+2 elements. Write X for the complement of A ∪ P and k for its cardinality. For every natural number j satisfying k ≤ 2^j, the sum over p in P of the number of subsets B of X with at least two elements for which there exists a represented side W with W ∩ P = {p}, with at most h elements of A and W ∩ X = B is at most 2 times the binomial coefficient k choose 2 plus (73 + 144j) times k.
-/

set_option maxHeartbeats 2400000
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

open scoped Classical

noncomputable def family (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n) :=
  univ.filter fun B => Word S X P p B ∧ 2 ≤ B.card

noncomputable def gens (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n)
    (B : Finset (Fin n)) := univ.filter fun e => Generates S X P p B e

lemma family_iff : B ∈ family S X P p ↔ Word S X P p B ∧ 2 ≤ B.card := by simp [family]
lemma gens_iff : e ∈ gens S X P p B ↔ Generates S X P p B e := by simp [gens]

structure Data (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) : Prop where
  ok : split_sides_two_weakly_compatible S
  size : P.card = 3
  dis : Disjoint X P
  supported : ∀ p ∈ P, ∀ B ∈ family S X P p, (gens S X P p B).Nonempty

noncomputable def mass (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n)
    (e : Finset (Fin n)) : ℚ :=
  ∑ B ∈ family S X P p, if e ∈ gens S X P p B then (1 : ℚ) / (gens S X P p B).card else 0

lemma unique (b : B ∈ family S X P p) (c : C ∈ family S X P p)
    (be : e ∈ gens S X P p B) (ce : e ∈ gens S X P p C) : B = C := by
  have bv := gens_iff.mp be
  have cv := gens_iff.mp ce
  exact Subset.antisymm (bv.2.2 C (family_iff.mp c).1 cv.2.1)
    (cv.2.2 B (family_iff.mp b).1 bv.2.1)

lemma pay (b : B ∈ family S X P p) (be : e ∈ gens S X P p B) :
    mass S X P p e = 1 / ((gens S X P p B).card : ℚ) := by
  unfold mass
  rw [sum_eq_single_of_mem B b,if_pos be]
  intro C c ne
  exact if_neg (fun ce => ne (unique c b ce be))

lemma Data.total (a : Data S X P) :
    (↑(∑ p ∈ P, (family S X P p).card) : ℚ) =
      ∑ e ∈ X.powersetCard 2, ∑ p ∈ P, mass S X P p e := by
  rw [sum_comm,Nat.cast_sum]
  refine sum_congr rfl ?_
  intro t ht
  unfold mass
  rw [sum_comm]
  symm
  apply Eq.trans _ (show (∑ _B ∈ family S X P t, (1 : ℚ)) = _ by simp)
  refine sum_congr rfl ?_
  intro B b
  let G := gens S X P t B
  have le : G ⊆ X.powersetCard 2 := by
    intro e he
    have g := gens_iff.mp he
    exact mem_powersetCard.mpr ⟨g.2.1.trans (family_iff.mp b).1.1,g.1⟩
  have hpos : 0 < G.card := card_pos.mpr (a.supported t ht B b)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr le,sum_const,nsmul_eq_mul]
  change (G.card : ℚ) * (1 / G.card) = 1
  have h : (G.card : ℚ) ≠ 0 := by positivity
  field_simp

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

open scoped Classical

def Active (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n)
    (e : Finset (Fin n)) := ∃ B ∈ family S X P p, e ∈ gens S X P p B

noncomputable def owner (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) (p : Fin n)
    (e : Finset (Fin n)) :=
  if h : Active S X P p e then h.choose else ∅

noncomputable def load (S : Finset (Finset (Fin n))) (X P e : Finset (Fin n)) :=
  P.sup fun p => (gens S X P p (owner S X P p e)).card

noncomputable def triples (S : Finset (Finset (Fin n))) (X P : Finset (Fin n)) :=
  (X.powersetCard 2).filter (fun e => ∀ p ∈ P, Active S X P p e)

lemma Active.get (a : Active S X P p e) : owner S X P p e ∈ family S X P p ∧
    e ∈ gens S X P p (owner S X P p e) := by
  rw [owner,dif_pos a]
  exact a.choose_spec

lemma mass_le (p : Fin n) (e : Finset (Fin n)) : mass S X P p e ≤ 1 := by
  by_cases a : Active S X P p e
  · rw [pay a.get.1 a.get.2]
    have z : 1 ≤ (gens S X P p (owner S X P p e)).card := card_pos.mpr ⟨e,a.get.2⟩
    exact div_le_one_of_le₀ (by exact_mod_cast z) (by positivity)
  have k : mass S X P p e = 0 := by
    refine sum_eq_zero ?_
    intro B b
    exact if_neg (fun be => a ⟨B,b,be⟩)
  simp [k]

lemma Data.largest (a : Data S X P) (he : e ∈ triples S X P) :
    ∃ p ∈ P, mass S X P p e = 1 / (load S X P e : ℚ) ∧ 0 < load S X P e := by
  obtain ⟨p,hp,high⟩ := exists_max_image P (fun t => (gens S X P t (owner S X P t e)).card)
    (card_pos.mp (show 0 < P.card by rw [a.size]; decide))
  have eq : load S X P e = (gens S X P p (owner S X P p e)).card :=
    le_antisymm (Finset.sup_le high) (le_sup (f := fun t => (gens S X P t (owner S X P t e)).card) hp)
  have u := (mem_filter.mp he).2 p hp
  rw [eq]
  exact ⟨p,hp,pay u.get.1 u.get.2,card_pos.mpr ⟨e,u.get.2⟩⟩

lemma Data.bound (a : Data S X P) (he : e ∈ X.powersetCard 2) :
    ∑ p ∈ P, mass S X P p e ≤ 2 +
      if e ∈ triples S X P then (1 : ℚ) / load S X P e else 0 := by
  have cut (p : Fin n) (hp : p ∈ P) :
      ∑ t ∈ P, mass S X P t e ≤ 2 + mass S X P p e := by
    rw [← sum_erase_add _ _ hp]
    apply add_le_add_left
    calc
      _ ≤ ∑ _t ∈ P.erase p, (1 : ℚ) := sum_le_sum fun t _ => mass_le t e
      _ = 2 := by simp [card_erase_of_mem hp,a.size]
  split
  next good =>
    obtain ⟨p,hp,w,_⟩ := a.largest good
    rw [← w]
    exact cut p hp
  next bad =>
    have notall : ¬∀ p ∈ P, Active S X P p e := fun t => bad (mem_filter.mpr ⟨he,t⟩)
    push Not at notall
    obtain ⟨p,hp,h⟩ := notall
    have z : mass S X P p e = 0 := sum_eq_zero fun B b => if_neg (fun be => h ⟨B,b,be⟩)
    rw [← z]
    exact cut p hp

end SplitForest
namespace SplitForest
open Finset
open scoped Classical

private def colorClass {n k : ℕ} (X : Finset (Fin n)) (c : Fin n → Fin k) (s : Fin k) :=
  X.filter (fun x => c x = s)

private def captured {n k : ℕ} (X e D : Finset (Fin n)) (c : Fin n → Fin k) : Prop :=
  ∃ s, e ⊆ colorClass X c s ∧ Disjoint D (colorClass X c s)

/-- Recolor both endpoints with a color absent from D. The two old colors
together with the new coloring recover both the input and the chosen color. -/
private lemma capture_lower {n q : ℕ} {X e D : Finset (Fin n)}
    (hq : 0 < q) (sz : e.card = 2) (sub : e ⊆ X) (few : D.card ≤ q) (dis : Disjoint e D) :
    (univ : Finset (Fin n → Fin (2*q))).card ≤
      ((univ : Finset (Fin n → Fin (2*q))).filter (captured X e D)).card * (4*q) := by
  let C := (univ : Finset (Fin n → Fin (2*q)))
  let K := (univ : Finset (Fin (2*q)))
  let A := (C ×ˢ K).filter fun z => z.2 ∉ D.image z.1
  let G := C.filter (captured X e D)
  have many : C.card * q ≤ A.card := by
    calc
      C.card * q = ∑ _ ∈ C, q := by simp
      _ ≤ A.card := by
        unfold A
        rw [Finset.card_filter,sum_product]
        refine sum_le_sum ?_
        intro c _
        change q ≤ ∑ s ∈ K, if s ∉ D.image c then (1 : ℕ) else 0
        rw [← Finset.card_filter,filter_notMem_eq_sdiff]
        have count := card_sdiff_add_card_inter K (D.image c)
        have cap : (D.image c).card ≤ q := card_image_le.trans few
        have le : (K ∩ D.image c).card ≤ (D.image c).card := card_le_card inter_subset_right
        have size : K.card = 2*q := by simp [K]
        omega
  obtain ⟨x,y,_,pair⟩ := card_eq_two.mp sz
  have xe : x ∈ e := by rw [pair]; simp
  let paint (z : (Fin n → Fin (2*q)) × Fin (2*q)) (v : Fin n) :=
    if v ∈ e then z.2 else z.1 v
  let code (z : (Fin n → Fin (2*q)) × Fin (2*q)) := (paint z,z.1 x,z.1 y)
  have inject : A.card ≤ (G ×ˢ (K ×ˢ K)).card := by
    apply card_le_card_of_injOn code
    · intro z hz
      have off : z.2 ∉ D.image z.1 := (mem_filter.mp hz).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,z.2,?_,?_⟩,
        mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
      · intro v hv
        exact mem_filter.mpr ⟨sub hv,show paint z v = z.2 by simp [paint,hv]⟩
      refine disjoint_left.mpr ?_
      intro v vd vc
      have ve := disjoint_left.mp dis.symm vd
      have eq : paint z v = z.2 := (mem_filter.mp vc).2
      exact off (mem_image.mpr ⟨v,vd,by simpa [paint,ve] using eq⟩)
    intro z _ w _ same
    have colors : paint z = paint w := congrArg Prod.fst same
    have old : (z.1 x,z.1 y) = (w.1 x,w.1 y) := congrArg Prod.snd same
    apply Prod.ext
    · funext v
      by_cases ve : v ∈ e
      · rw [pair,mem_insert,mem_singleton] at ve
        rcases ve with rfl|rfl
        · exact (Prod.mk.inj old).1
        exact (Prod.mk.inj old).2
      simpa [paint,ve] using congrFun colors v
    simpa [paint,xe] using congrFun colors x
  change C.card ≤ G.card * (4*q)
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    C.card * q ≤ (G ×ˢ (K ×ˢ K)).card := many.trans inject
    _ = G.card * (4*q) * q := by
      rw [card_product,card_product,show K.card = 2*q by simp [K]]
      ring

/-- Within a coloring the hypothesis applies separately to each color class. -/
private lemma capture_upper {n k : ℕ} {X : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (B : Finset (Fin n) → Finset (Fin n))
    (bound : ∀ Y ⊆ X, (E.filter fun e => e ⊆ Y ∧ Disjoint (B e) Y).card ≤ 3 * Y.card)
    (c : Fin n → Fin k) :
    (E.filter fun e => captured X e (B e) c).card ≤ 3 * X.card := by
  let F (s : Fin k) := E.filter fun e =>
    e ⊆ colorClass X c s ∧ Disjoint (B e) (colorClass X c s)
  have cover : (E.filter fun e => captured X e (B e) c) ⊆ univ.biUnion F := by
    intro e he
    obtain ⟨ee,s,sub,dis⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨ee,sub,dis⟩⟩
  have size : X.card = ∑ s : Fin k, (colorClass X c s).card :=
    card_eq_sum_card_fiberwise (s := X) (t := univ) (f := c) (fun _ _ => mem_univ _)
  calc
    _ ≤ ∑ s : Fin k, (F s).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ s : Fin k, 3 * (colorClass X c s).card :=
      sum_le_sum fun s _ => bound (colorClass X c s) (filter_subset _ _)
    _ = 3 * X.card := by rw [← Finset.mul_sum,← size]

lemma sample {n : ℕ} {X : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (B : Finset (Fin n) → Finset (Fin n)) (q : ℕ) (hq : 0 < q)
    (pairs : ∀ e ∈ E, e.card = 2 ∧ e ⊆ X)
    (sparse : ∀ e ∈ E, (B e).card ≤ q)
    (bound : ∀ Y ⊆ X, (E.filter fun e => e ⊆ Y ∧ Disjoint (B e) Y).card ≤ 3 * Y.card)
    (dis : ∀ e ∈ E, Disjoint e (B e)) : E.card ≤ 12 * q * X.card := by
  let C := (univ : Finset (Fin n → Fin (2*q)))
  let R (e : Finset (Fin n)) (c : Fin n → Fin (2*q)) := captured X e (B e) c
  have flip : (∑ e ∈ E, (C.filter (R e)).card) =
      ∑ c ∈ C, (E.filter fun e => R e c).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have pos : C.Nonempty := ⟨fun _ => ⟨0,by omega⟩,mem_univ _⟩
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr pos)
  calc
    E.card * C.card = ∑ _ ∈ E, C.card := by simp
    _ ≤ ∑ e ∈ E, (C.filter (R e)).card * (4*q) :=
      sum_le_sum fun e he => capture_lower hq (pairs e he).1 (pairs e he).2 (sparse e he) (dis e he)
    _ = (∑ c ∈ C, (E.filter fun e => R e c).card) * (4*q) := by rw [← Finset.sum_mul,flip]
    _ ≤ (∑ _ ∈ C, 3 * X.card) * (4*q) :=
      Nat.mul_le_mul_right _ (sum_le_sum fun c _ => capture_upper B bound c)
    _ = 12 * q * X.card * C.card := by
      rw [sum_const,smul_eq_mul]
      ring

end SplitForest
namespace SplitForest
open Finset

lemma dyadic {α : Type} (M : Finset α) (d : α → ℕ) (k : ℕ)
    (pos : ∀ x ∈ M, 0 < d x)
    (h : ∀ q : ℕ, 0 < q → (M.filter fun x => d x ≤ q).card ≤ 72 * q * k)
    (size : M.card ≤ k^2) (j : ℕ) (hj : k ≤ 2^j) :
    (∑ x ∈ M, (1 : ℚ) / d x) ≤ ((73+144*j : ℕ) : ℚ) * k := by
  have block (N : Finset α) (q c : ℕ) (hq : 0 < q)
      (lo : ∀ x ∈ N, q ≤ d x) (b : N.card ≤ c * q) :
      (∑ x ∈ N, (1 : ℚ) / d x) ≤ (c : ℚ) := by
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    calc
      (∑ x ∈ N, (1 : ℚ) / d x) ≤ ∑ _ ∈ N, (1 : ℚ) / q := by
        apply sum_le_sum
        intro x hx
        exact one_div_le_one_div_of_le hq' (by exact_mod_cast lo x hx)
      _ = (N.card : ℚ) / q := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ (c : ℚ) := (div_le_iff₀ hq').mpr (by exact_mod_cast b)
  have bands (i : ℕ) (N : Finset α) (sub : N ⊆ M)
      (hi : ∀ x ∈ N, d x ≤ 2^i) :
      (∑ x ∈ N, (1 : ℚ) / d x) ≤ (((72+144*i)*k : ℕ) : ℚ) := by
    induction i generalizing N with
    | zero =>
      apply block N 1 _ zero_lt_one (fun x hx => pos x (sub hx))
      have hb : N ⊆ M.filter (fun x => d x ≤ 1) := by
        intro x hx
        exact mem_filter.mpr ⟨sub hx, by simpa using hi x hx⟩
      simpa using (card_le_card hb).trans (h 1 zero_lt_one)
    | succ i ih =>
      rw [← sum_filter_add_sum_filter_not N (fun x => d x ≤ 2^i)
        (fun x => (1 : ℚ) / d x)]
      have b₁ := ih (N.filter fun x => d x ≤ 2^i)
        (fun _ hx => sub (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
      have b₂ : (∑ x ∈ N.filter (fun x => ¬ d x ≤ 2^i), (1 : ℚ) / d x) ≤
          ((144*k : ℕ) : ℚ) := by
        apply block _ (2^i) _ (by positivity)
        · intro x hx
          exact (lt_of_not_ge (mem_filter.mp hx).2).le
        · have hb : N ⊆ M.filter (fun x => d x ≤ 2^(i+1)) :=
            fun x hx => mem_filter.mpr ⟨sub hx, hi x hx⟩
          calc
            _ ≤ N.card := card_filter_le _ _
            _ ≤ 72 * 2^(i+1) * k := (card_le_card hb).trans (h _ (by positivity))
            _ = 144 * k * 2^i := by rw [pow_succ]; ring
      refine (add_le_add b₁ b₂).trans (le_of_eq ?_)
      push_cast
      ring
  rw [← sum_filter_add_sum_filter_not M (fun x => d x ≤ 2^j)
    (fun x => (1 : ℚ) / d x)]
  have head := bands j (M.filter fun x => d x ≤ 2^j)
    (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  have tail : (∑ x ∈ M.filter (fun x => ¬ d x ≤ 2^j), (1 : ℚ) / d x) ≤ (k : ℚ) := by
    apply block _ (2^j) _ (by positivity)
    · intro x hx
      exact (lt_of_not_ge (mem_filter.mp hx).2).le
    · exact (card_filter_le _ _).trans (size.trans (by
        rw [sq]
        exact Nat.mul_le_mul_left k hj))
  refine (add_le_add head tail).trans (le_of_eq ?_)
  push_cast
  ring

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

open scoped Classical

noncomputable def outside (S : Finset (Finset (Fin n))) (X P e : Finset (Fin n)) :=
  (P.biUnion fun p => (gens S X P p (owner S X P p e)).biUnion id) \ e

lemma Data.small (a : Data S X P) {d : ℕ} (cap : load S X P e ≤ d) :
    (outside S X P e).card ≤ 6*d := by
  unfold outside
  apply le_trans (card_le_card sdiff_subset)
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _p ∈ P, 2*d := by
      apply sum_le_sum
      intro p hp
      let G := gens S X P p (owner S X P p e)
      have le : G.card ≤ d := le_trans
        (le_sup (f := fun t => (gens S X P t (owner S X P t e)).card) hp) cap
      refine le_trans card_biUnion_le ?_
      calc
        _ ≤ ∑ _f ∈ G, 2 := sum_le_sum (fun f hf => (gens_iff.mp hf).1.le)
        _ ≤ 2*d := by simp; omega
    _ = 6*d := by simp [a.size]; omega

lemma Word.keep {Y : Finset (Fin n)} (b : Word S X P p B) (sub : Y ⊆ X) :
    Word S Y P p (B ∩ Y) := by
  obtain ⟨_,W,w,e,t⟩ := b
  exact ⟨inter_subset_right,W,w,by rw [← e,inter_assoc,inter_eq_right.mpr sub],t⟩

lemma Word.restore {Y : Finset (Fin n)} (b : Word S Y P p B) (sub : Y ⊆ X) :
    ∃ C, Word S X P p C ∧ C ∩ Y = B := by
  obtain ⟨_,W,w,e,t⟩ := b
  exact ⟨W ∩ X,⟨inter_subset_right,W,w,rfl,t⟩,by rw [inter_assoc,inter_eq_right.mpr sub,e]⟩

lemma solo {Y : Finset (Fin n)} (he : e ∈ triples S X P)
    (sub : Y ⊆ X) (ey : e ⊆ Y) (clean : Disjoint (outside S X P e) Y)
    (hp : p ∈ P) : Forced S Y P p e := by
  let B := owner S X P p e
  have a := (mem_filter.mp he).2 p hp
  have b : Word S X P p B := (family_iff.mp a.get.1).1
  have v : Generates S X P p B e := gens_iff.mp a.get.2
  have g : Generates S Y P p (B ∩ Y) e := by
    refine ⟨v.1,subset_inter v.2.1 ey,?_⟩
    intro C c ec
    obtain ⟨D,d,rfl⟩ := c.restore sub
    exact inter_subset_inter_right (v.2.2 _ d (ec.trans inter_subset_left))
  refine ⟨_,b.keep sub,g,?_⟩
  intro f h
  have fgen : f ∈ gens S X P p B := by
    apply gens_iff.mpr
    refine ⟨h.1,h.2.1.trans inter_subset_left,?_⟩
    intro C c fc
    have fy : f ⊆ Y := h.2.1.trans inter_subset_right
    have l := h.2.2 _ (c.keep sub) (subset_inter fc fy)
    exact v.2.2 _ c (g.2.1.trans (l.trans inter_subset_left))
  have fe : f ⊆ e := by
    intro z hz
    by_contra bad
    have incl : z ∈ outside S X P e := mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨f,fgen,hz⟩⟩,bad⟩
    exact disjoint_left.mp clean incl (mem_inter.mp (h.2.1 hz)).2
  exact eq_of_subset_of_card_le fe (by rw [v.1,h.1])

lemma Data.light (a : Data S X P) (d : ℕ) (hd : 0 < d) :
    ((triples S X P).filter fun e => load S X P e ≤ d).card ≤ 72*d*X.card := by
  let M := (triples S X P).filter fun e => load S X P e ≤ d
  have pair : ∀ e ∈ M, e.card = 2 ∧ e ⊆ X := by
    intro e he
    exact (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).symm
  rw [show 72*d=12*(6*d) by omega]
  refine sample (outside S X P) (6*d) (by omega) pair
    (fun _ he => a.small (mem_filter.mp he).2) ?_ (fun e _ => ?_)
  · intro Y sub
    let R := M.filter fun e => e ⊆ Y ∧ Disjoint (outside S X P e) Y
    change R.card ≤ _
    rcases R.eq_empty_or_nonempty with h|h
    · simp [h]
    have k := two_weakly_compatible_three_generator_bound a.ok a.size
      (a.dis.mono_left sub) (E := R) (fun p hp e he => by
        obtain ⟨v,ey,z⟩ := mem_filter.mp he
        exact solo (mem_filter.mp v).1 sub ey z hp) h
    omega
  · exact disjoint_left.mpr (fun _ u v => (mem_sdiff.mp v).2 u)

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
variable {n : ℕ} {S E : Finset (Finset (Fin n))} {X P e f g B C : Finset (Fin n)}
  {H : Fin n → Finset (Fin n) → Finset (Fin n)} {p q r t x y z u v : Fin n}

open scoped Classical

lemma Data.upper (a : Data S X P) (j : ℕ) (hj : X.card ≤ 2^j) :
    ∑ p ∈ P, (family S X P p).card ≤ 2 * X.card.choose 2 + (73+144*j) * X.card := by
  have sub : triples S X P ⊆ X.powersetCard 2 := filter_subset _ _
  have size : (triples S X P).card ≤ X.card^2 := by
    have le := card_le_card sub
    rw [card_powersetCard] at le
    exact le.trans (Nat.choose_le_pow _ _)
  have low : ∀ e ∈ triples S X P, 0 < load S X P e := by
    intro e he
    obtain ⟨_,_,_,h⟩ := a.largest he
    exact h
  have est := dyadic (triples S X P) (load S X P) X.card low a.light size j hj
  have upper : (↑(∑ p ∈ P, (family S X P p).card) : ℚ) ≤
      2 * (X.card.choose 2 : ℚ) + ((73+144*j : ℕ) : ℚ) * X.card := by
    rw [a.total]
    refine le_trans (sum_le_sum fun e he => a.bound he) ?_
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,
      card_powersetCard,nsmul_eq_mul,mul_comm _ (2 : ℚ)]
    exact add_le_add le_rfl est
  exact_mod_cast upper

end SplitForest
namespace SplitForest
open Finset

/-- In a weak hierarchy each word of size at least two has a generating pair. -/
lemma supported {n : ℕ} {S : Finset (Finset (Fin n))} {X P : Finset (Fin n)} {p : Fin n}
    (wh : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ B ∈ family S X P p, ∀ C ∈ family S X P p,
      ∀ D ∈ family S X P p, x ∈ B → y ∈ B → z ∉ B → y ∈ C → z ∈ C → x ∉ C →
        z ∈ D → x ∈ D → y ∉ D → False)
    (Y) (b : Y ∈ family S X P p) : (gens S X P p Y).Nonempty := by
  classical
  obtain ⟨word,large⟩ := family_iff.mp b
  let F := Y.powerset.filter fun e =>
    2 ≤ e.card ∧ ∀ C, Word S X P p C → e ⊆ C → Y ⊆ C
  have top : Y ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),large,fun _ _ h => h⟩
  obtain ⟨e,he,least⟩ := exists_min_image F Finset.card ⟨Y,top⟩
  obtain ⟨hy,lo,forces⟩ := mem_filter.mp he
  have sub : e ⊆ Y := mem_powerset.mp hy
  have inside : e ⊆ X := sub.trans word.1
  refine ⟨e,gens_iff.mpr ⟨?_,sub,forces⟩⟩
  by_contra ne
  have big : 3 ≤ e.card := by omega
  -- Deleting a single label must admit a word that omits that label.
  have drop (t) (ht : t ∈ e) :
      ∃ B ∈ family S X P p, e.erase t ⊆ B ∧ t ∉ B := by
    by_contra missing
    have two : 2 ≤ (e.erase t).card := by rw [card_erase_of_mem ht]; omega
    have smaller : e.erase t ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t e).trans sub),two,?_⟩
      intro C hc keep
      have tc : t ∈ C := by
        by_contra out
        exact missing ⟨C,family_iff.mpr ⟨hc,two.trans (card_le_card keep)⟩,keep,out⟩
      apply forces C hc
      rw [← insert_erase ht]
      exact insert_subset_iff.mpr ⟨tc,keep⟩
    have bad := least _ smaller
    rw [card_erase_of_mem ht] at bad
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
  obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < (e.erase x).card by
    rw [card_erase_of_mem hx]
    omega)
  obtain ⟨z,hz'⟩ := card_pos.mp (show 0 < ((e.erase x).erase y).card by
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega)
  obtain ⟨yx,ye⟩ := mem_erase.mp hy'
  obtain ⟨zy,zx'⟩ := mem_erase.mp hz'
  obtain ⟨zx,ze⟩ := mem_erase.mp zx'
  obtain ⟨B,hB,kB,outB⟩ := drop z ze
  obtain ⟨C,hC,kC,outC⟩ := drop x hx
  obtain ⟨D,hD,kD,outD⟩ := drop y ye
  exact wh x (inside hx) y (inside ye) z (inside ze) B hB C hC D hD
    (kB (mem_erase.mpr ⟨zx.symm,hx⟩)) (kB (mem_erase.mpr ⟨zy.symm,ye⟩)) outB
    (kC (mem_erase.mpr ⟨yx,ye⟩)) (kC (mem_erase.mpr ⟨zx,ze⟩)) outC
    (kD (mem_erase.mpr ⟨zy,ze⟩)) (kD (mem_erase.mpr ⟨yx.symm,hx⟩)) outD

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P B W : Finset (Fin n)} {p : Fin n}

noncomputable def sparse (h : ℕ) (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) :=
  univ.filter fun W => Side S W ∧ (W ∩ A).card ≤ h ∧ (W ∩ P).card = 1

lemma mem_sparse {h : ℕ} : W ∈ sparse h S A P ↔ Side S W ∧ (W ∩ A).card ≤ h ∧ (W ∩ P).card = 1 := by
  simp only [sparse,mem_filter,mem_univ,true_and]

lemma sparse_ok {h : ℕ} (ok : split_sides_two_weakly_compatible S) :
    split_sides_two_weakly_compatible (sparse h S A P) := by
  rintro ⟨x,y,D,xy,xd,yd,sz,w⟩
  refine ok ⟨x,y,D,xy,xd,yd,sz,?_⟩
  intro a ha
  obtain ⟨V,hv,eq,test⟩ := w a ha
  rcases (mem_sparse.mp hv).1 with v|v
  · exact ⟨V,v,eq,test⟩
  refine ⟨Vᶜ,v,by simpa only [mem_compl,not_iff_not] using eq,?_⟩
  intro b hb
  simpa only [mem_compl,not_iff_not] using test b hb

lemma sparse_view {h : ℕ} (_hp : p ∈ P) (fan : Fan S A P)
    (w : Word (sparse h S A P) (A ∪ P)ᶜ P p B) :
    ∃ U, Side S U ∧ (U ∩ A).card ≤ h ∧ p ∈ U ∧
       ∀ x ∈ (A ∪ P)ᶜ, x ∈ U ↔ x ∈ B := by
  obtain ⟨_,U,u,ux,up⟩ := w
  have su : U ∈ sparse h S A P := by
    rcases u with v|v
    · exact v
    have one := (mem_sparse.mp v).2.2
    have size := card_sdiff_add_card_inter P U
    rw [sdiff_eq_inter_compl,inter_comm P Uᶜ,inter_comm P U,up,card_singleton,fan.1] at size
    omega
  obtain ⟨side,cap,_⟩ := mem_sparse.mp su
  refine ⟨U,side,cap,?_,?_⟩
  · exact (mem_inter.mp (show p ∈ U ∩ P by rw [up]; simp)).1
  intro x hx
  rw [← ux,mem_inter,and_iff_left hx]

lemma pair_away {h : ℕ} {U V R : Finset (Fin n)}
    (large : 3*h+2 ≤ A.card)
    (s : (U ∩ A).card ≤ h) (t : (V ∩ A).card ≤ h) (v : (R ∩ A).card ≤ h) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∉ U ∧ a ∉ V ∧ a ∉ R ∧ b ∉ U ∧ b ∉ V ∧ b ∉ R := by
  let L := U ∩ A ∪ V ∩ A ∪ R ∩ A
  have bound : L.card ≤ 3*h := by
    have z := card_union_le (U ∩ A) (V ∩ A)
    have q := card_union_le (U ∩ A ∪ V ∩ A) (R ∩ A)
    unfold L
    omega
  have le : (A ∩ L).card ≤ L.card := card_le_card inter_subset_right
  have eq := card_sdiff_add_card_inter A L
  obtain ⟨a,az,b,bz,ne⟩ := one_lt_card.mp (show 1 < (A \ L).card by omega)
  simp only [mem_sdiff,L,mem_union,mem_inter] at az bz
  exact ⟨a,az.1,b,bz.1,ne,fun u => az.2 (.inl (.inl ⟨u,az.1⟩)),
    fun u => az.2 (.inl (.inr ⟨u,az.1⟩)),fun u => az.2 (.inr ⟨u,az.1⟩),
    fun u => bz.2 (.inl (.inl ⟨u,bz.1⟩)),fun u => bz.2 (.inl (.inr ⟨u,bz.1⟩)),
    fun u => bz.2 (.inr ⟨u,bz.1⟩)⟩

end SplitForest
namespace SplitForest
open Finset OP2807.Bridge

lemma sparse_data {n h : ℕ} {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}
    (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S) (ha : 3*h+2 ≤ A.card) :
    Data (sparse h S A P) (A ∪ P)ᶜ P := by
  refine ⟨sparse_ok ok,fan.1,disjoint_left.mpr ?_,?_⟩
  · exact fun _ hx hp => mem_compl.mp hx (mem_union_right A hp)
  intro p hp Y hY
  refine supported ?_ Y hY
  intro x hx y hy z hz B hB C hC D hD xb yb zb yc zc xc zd xd yd
  obtain ⟨U,u,s,up,eu⟩ := sparse_view hp fan (family_iff.mp hB).1
  obtain ⟨V,v,t,vp,ev⟩ := sparse_view hp fan (family_iff.mp hC).1
  obtain ⟨W,w,r,wp,ew⟩ := sparse_view hp fan (family_iff.mp hD).1
  obtain ⟨a,aa,b,ba,ab,au,av,aw,bu,bv,bw⟩ := pair_away ha s t r
  have miss {i : Fin n} (hi : i ∈ (A ∪ P)ᶜ) : i ∉ insert p A := by
    intro h
    rcases mem_insert.mp h with e|d
    · exact mem_compl.mp hi (mem_union_right _ (e.symm ▸ hp))
    exact mem_compl.mp hi (mem_union_left _ d)
  have out {i : Fin n} {T : Finset (Fin n)} (h : i ∈ T) : i ∉ Tᶜ :=
    fun k => mem_compl.mp k h
  exact four (p := a) (q := b) (a := z) (b := x) (c := y) (d := p)
    ok ab u.flip v.flip w.flip (fan.2.2 p hp)
    (mem_compl.mpr au) (mem_compl.mpr av) (mem_compl.mpr aw) (mem_insert_of_mem aa)
    (mem_compl.mpr bu) (mem_compl.mpr bv) (mem_compl.mpr bw) (mem_insert_of_mem ba)
    (mem_compl.mpr (mt (eu z hz).mp zb)) (out ((ev z hz).mpr zc)) (out ((ew z hz).mpr zd)) (miss hz)
    (out ((eu x hx).mpr xb)) (mem_compl.mpr (mt (ev x hx).mp xc)) (out ((ew x hx).mpr xd)) (miss hx)
    (out ((eu y hy).mpr yb)) (out ((ev y hy).mpr yc)) (mem_compl.mpr (mt (ew y hy).mp yd)) (miss hy)
    (out up) (out vp) (out wp) (mem_insert_self _ _)

end SplitForest

theorem two_weakly_compatible_single_tag_bound {n h : ℕ}
    {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 3*h+2 ≤ A.card) (j : ℕ) (hj : (A ∪ P)ᶜ.card ≤ 2^j) :
    ∑ p ∈ P, ((A ∪ P)ᶜ.powerset.filter fun B =>
      2 ≤ B.card ∧ ∃ W : Finset (Fin n), (W ∈ S ∨ Wᶜ ∈ S) ∧
        W ∩ P = {p} ∧ (W ∩ A).card ≤ h ∧ W ∩ (A ∪ P)ᶜ = B).card ≤
      2 * (A ∪ P)ᶜ.card.choose 2 + (73+144*j) * (A ∪ P)ᶜ.card := by
  open Finset SplitForest in
    refine le_trans ?_ ((sparse_data fan ok ha).upper j hj)
    refine sum_le_sum ?_
    intro p hp
    apply card_le_card
    intro B b
    obtain ⟨sub,lo,W,w,v,l,r⟩ := mem_filter.mp b
    exact family_iff.mpr ⟨⟨mem_powerset.mp sub,W,Or.inl
      (mem_sparse.mpr ⟨w,l,by rw [v,card_singleton]⟩),r,v⟩,lo⟩
