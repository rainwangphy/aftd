import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_colored_trace_count

Topic: combinatorics   Node: 545d2901f3b4

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

Fix p+1 colors on a set S of anchors among n labels. Let F be a family of permutations agreeing on the order within each color of S. For each full coloring agreeing with the fixed one on S, count distinct tuples of orders within its color classes induced by F. Summed over all these colorings, the count is at most (n+p)!/(|S|+p)!.
-/

open Finset UBound UGapMark
namespace UPlayTrace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
abbrev Paint (n p : ℕ) := Fin n → Fin (p+1)
variable {n p : ℕ}
def part (c : Paint n p) (S : Pool n) (i : Fin (p+1)) := S.filter (fun y => c y = i)
def slots (c : Paint n p) (S : Pool n) : Finset (Fin (p+1) × ℕ) :=
  univ.biUnion fun i => (range ((part c S i).card+1)).image fun j => (i,j)
lemma mem_slots {c : Paint n p} {S : Pool n} {v : Fin (p+1) × ℕ} :
    v ∈ slots c S ↔ v.2 ≤ (part c S v.1).card := by
  rcases v with ⟨i,j⟩
  simp [slots]
lemma slot_count (c : Paint n p) (S : Pool n) :
    (slots c S).card = S.card + 1 + p := by
  have total : ∑ i : Fin (p+1), (part c S i).card = S.card := by
    simpa [part] using (sum_card_fiberwise_eq_card_filter S univ c)
  rw [slots,card_biUnion]
  · simp_rw [card_image_of_injective _ (Prod.mk_right_injective _), card_range]
    rw [sum_add_distrib,total]
    simp
    omega
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro v hv h'
  obtain ⟨r,_,rfl⟩ := mem_image.mp hv
  obtain ⟨s,_,e⟩ := mem_image.mp h'
  exact h (congrArg Prod.fst e.symm)
abbrev View (n p : ℕ) := Paint n p × Finset (Fin n × Fin n)
def code (c : Paint n p) (f : Word n) : View n p :=
  (c,univ.filter fun v => c v.1 = c v.2 ∧ pos f v.1 < pos f v.2)
def shadow (c : Paint n p) (S : Pool n) (F : Fam n) : Finset (View n p) :=
  ((univ.filter fun d : Paint n p => ∀ y ∈ S, d y = c y) ×ˢ F).image
    (fun v => code v.1 v.2)
lemma mem_shadow {c : Paint n p} {S : Pool n} {F : Fam n} {e : View n p} :
    e ∈ shadow c S F ↔ ∃ d : Paint n p, (∀ y ∈ S, d y = c y) ∧ ∃ f ∈ F, code d f = e := by
  constructor
  · intro h
    obtain ⟨⟨d,f⟩,q,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_product.mp q
    exact ⟨d,(mem_filter.mp a).2,f,b,rfl⟩
  rintro ⟨d,dd,f,hf,rfl⟩
  exact mem_image.mpr ⟨(d,f),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,dd⟩,hf⟩,rfl⟩
lemma mono {c : Paint n p} {S : Pool n} {F G : Fam n} (h : F ⊆ G) :
    shadow c S F ⊆ shadow c S G := by
  intro e he
  obtain ⟨d,dd,f,hf,rfl⟩ := mem_shadow.mp he
  exact mem_shadow.mpr ⟨d,dd,f,h hf,rfl⟩
def address (S : Pool n) (x : Fin n) (e : View n p) : Fin (p+1) × ℕ :=
  (e.1 x,(S.filter fun y => (y,x) ∈ e.2).card)
lemma address_code {S : Pool n} {c d : Paint n p} (dd : ∀ y ∈ S, d y = c y)
    (x : Fin n) (f : Word n) :
    address S x (code d f) = (d x,rk f (part c S (d x)) x) := by
  refine Prod.ext rfl ?_
  change (S.filter fun y => (y,x) ∈ (code d f).2).card = rk f (part c S (d x)) x
  unfold rk part
  rw [filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro y hy
  simp [code,dd y hy]
def child (c : Paint n p) (S : Pool n) (x : Fin n) (F : Fam n) (v : Fin (p+1) × ℕ) :=
  F.filter fun f => rk f (part c S v.1) x = v.2
lemma mass (c : Paint n p) (S : Pool n) {x : Fin n} (hx : x ∉ S) (F : Fam n) :
    (shadow c S F).card = ∑ v ∈ slots c S,
    (shadow (Function.update c x v.1) (insert x S) (child c S x F v)).card := by
  have maps (e) (he : e ∈ shadow c S F) : address S x e ∈ slots c S := by
    obtain ⟨d,dd,f,hf,rfl⟩ := mem_shadow.mp he
    rw [address_code dd, mem_slots]
    exact UPacket.rk_bound _ _ _
  have H := sum_card_fiberwise_eq_card_filter (shadow c S F) (slots c S) (address S x)
  rw [filter_true_of_mem maps] at H
  rw [← H]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  apply congrArg Finset.card
  ext e
  constructor
  · intro h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    obtain ⟨d,dd,f,hf,rfl⟩ := mem_shadow.mp hm
    rw [address_code dd] at ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    refine mem_shadow.mpr ⟨d,?_,f,mem_filter.mpr ⟨hf,rfl⟩,rfl⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    have yx : y ≠ x := fun h => hx (h ▸ hy)
    simp [yx,dd y hy]
  intro h
  obtain ⟨d,dd,f,hf,rfl⟩ := mem_shadow.mp h
  have old (y) (hy : y ∈ S) : d y = c y := by
    have yx : y ≠ x := fun h => hx (h ▸ hy)
    simpa [yx] using dd y (mem_insert_of_mem hy)
  have dx : d x = i := by simpa using dd x (mem_insert_self _ _)
  obtain ⟨ff,rr⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨mem_shadow.mpr ⟨d,old,f,ff,rfl⟩,?_⟩
  rw [address_code old,dx]
  exact congrArg (Prod.mk i) rr
end
end UPlayTrace

open Finset UBound UGapMark
namespace UPlayTrace
open scoped Classical
set_option maxHeartbeats 1300000
variable {n p : ℕ}
def Agree (c : Paint n p) (S : Pool n) (f g : Word n) :=
  ∀ i, Same f g (part c S i)

lemma eq_code (c : Paint n p) (f g : Word n) :
    code c f = code c g ↔ Agree c univ f g := by
  constructor
  · intro h i x hx y hy
    have xc : c x = i := (mem_filter.mp hx).2
    have yc : c y = i := (mem_filter.mp hy).2
    have h' : (x,y) ∈ (code c f).2 ↔ (x,y) ∈ (code c g).2 := by rw [h]
    simpa [code,xc,yc] using h'
  intro h
  refine Prod.ext rfl ?_
  ext ⟨x,y⟩
  by_cases e : c x = c y
  · simpa [code,e] using h (c y) x (by simp [part,e]) y (by simp [part])
  simp [code,e]

lemma step_agree {c : Paint n p} {S : Pool n} {x : Fin n} (hx : x ∉ S)
    {F : Fam n} (af : ∀ f ∈ F, ∀ g ∈ F, Agree c S f g)
    (v : Fin (p+1) × ℕ) :
    ∀ f ∈ child c S x F v, ∀ g ∈ child c S x F v,
      Agree (Function.update c x v.1) (insert x S) f g := by
  intro f hf g hg i
  obtain ⟨ff,rf⟩ := mem_filter.mp hf
  obtain ⟨gg,rg⟩ := mem_filter.mp hg
  have e : part (Function.update c x v.1) (insert x S) i =
      if v.1 = i then insert x (part c S i) else part c S i := by
    ext z
    by_cases zx : z = x
    · subst z
      by_cases ii : v.1 = i <;> simp [part,ii,hx]
    by_cases ii : v.1 = i <;> simp [part,ii,zx]
  rw [e]
  split_ifs with h
  · subst i
    refine fillRank f g _ {x} ((af f ff g gg v.1).mono ?_) ?_
    · intro z hz
      obtain ⟨hs,ho⟩ := mem_sdiff.mp hz
      exact (mem_insert.mp hs).resolve_left (fun z' => ho (mem_singleton.mpr z'))
    intro z hz
    have eq := mem_singleton.mp (mem_inter.mp hz).2
    subst z
    simpa [rk,filter_insert] using rf.trans rg.symm
  exact af f ff g gg i

lemma upper (k : ℕ) (S : Pool n) (sz : S.card + k = n)
    (c : Paint n p) (F : Fam n) (af : ∀ f ∈ F, ∀ g ∈ F, Agree c S f g) :
    (shadow c S F).card ≤ (n+p).descFactorial k := by
  induction k generalizing S c F with
  | zero =>
    have hs : S = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
    subst S
    rw [Nat.descFactorial_zero, card_le_one]
    intro u hu v hv
    obtain ⟨d,dd,f,hf,rfl⟩ := mem_shadow.mp hu
    obtain ⟨e,ee,g,hg,rfl⟩ := mem_shadow.mp hv
    have dc : d = c := funext fun i => dd i (mem_univ _)
    have ec : e = c := funext fun i => ee i (mem_univ _)
    rw [dc,ec]
    exact (eq_code ..).mpr (af f hf g hg)
  | succ k ih =>
    obtain ⟨x,hx⟩ := UGapMark.next (S:=S) (by omega)
    have eq : (insert x S).card + k = n := by rw [card_insert_of_notMem hx]; omega
    rw [mass c S hx F]
    apply (sum_le_sum (fun v _ => ih _ eq _ _ (step_agree hx af v))).trans
    rw [sum_const,smul_eq_mul,slot_count,Nat.descFactorial_succ,
      show n+p-k=S.card+1+p by omega]
end UPlayTrace
open UPlayTrace

theorem ulam_colored_trace_count {n p : ℕ} (c : Paint n p) (S : Pool n) (F : Fam n)
    (af : ∀ f ∈ F, ∀ g ∈ F, Agree c S f g) :
    (shadow c S F).card ≤ (n+p).descFactorial (n-S.card) := by
  have le := card_le_univ S
  rw [Fintype.card_fin] at le
  exact upper _ S (by omega) c F af
