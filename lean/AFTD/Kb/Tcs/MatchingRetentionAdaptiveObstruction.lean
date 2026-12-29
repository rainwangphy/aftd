import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction

/-!
# matching_retention_adaptive_obstruction

Topic: combinatorics   Node: 9e68920bdd76

Provenance: original. Related work: IN-3305, OP-4566. Obstruction to a proposed proof of arXiv:1801.05471 Conjecture 3 by adaptive binary feedback. Motivated by the noiseless feedback model in doi:10.4230/LIPIcs.ITCS.2025.60. Compare experiments 90876 and 90879 and the smaller rank-two construction of 90900.

For every natural number p > 0 there exists a finite family H of finite subsets of Retain.Online.Site p, the product of Fin (32p²), two copies of Bool × Fin p, and Fin (6p+1), with all of the following properties. Every edge is nonempty. The whole ground admits a packing of p disjoint edges in H and admits no packing of p+1. There is a color function from finite subsets of the ground to Fin p such that disjoint members of H have different colors. Finally for every injective map v from Fin (3p) to the ground and every map e from Fin (3p) to Fin 3 there are distinct labels l,m in Fin 3 and finite subsets X,Y of the ground such that each complement contains p disjoint edges in H, v(i) belongs to X whenever e(i)=l, v(i) belongs to Y whenever e(i)=m, and every site outside the image of v belongs to X ∪ Y.
-/

namespace Retain.Online
open Finset
open scoped Classical
abbrev Tint (p : ℕ) := Bool × Fin p
abbrev Site (p : ℕ) := Fin (32*p*p) × Tint p × Tint p × Fin (6*p+1)
abbrev Key (p : ℕ) := Fin p → Site p
abbrev Code (p : ℕ) := Key p ↪ (Fin (32*p*p) → Bool)
variable {p : ℕ}

def tint (c : Code p) (k : Key p) (x : Site p) : Tint p :=
  if c k x.1 then x.2.1 else x.2.2.1

noncomputable def cell (c : Code p) (k : Key p) (E : Finset (Site p)) (t : Tint p) : Finset (Site p) :=
  univ.filter fun x => x ∉ E ∧ tint c k x = t

noncomputable def part (c : Code p) (k : Key p) (E : Finset (Site p)) (s : Bool) (r : Fin p) :
    Finset (Site p) :=
  insert (k r) (cell c k E (s,r))

noncomputable def system (c : Code p) : Finset (Finset (Site p)) :=
  univ.filter fun a => ∃ (k : Key p) (E : Finset (Site p)) (s : Bool) (r : Fin p),
    E.card ≤ 3*p ∧ a = part c k E s r

lemma common (c : Code p) {k l : Key p} (h : k ≠ l)
    {E F : Finset (Site p)} (he : E.card ≤ 3*p) (hf : F.card ≤ 3*p)
    (u v : Tint p) : ∃ x, x ∈ cell c k E u ∧ x ∈ cell c l F v := by
  have hn : ∃ j, c k j ≠ c l j := by
    by_contra! H
    exact h (c.injective (funext H))
  obtain ⟨j,hj⟩ := hn
  let f : Fin (6*p+1) → Site p := fun m =>
    (j, (if c k j then u else v), (if c k j then v else u), m)
  have finj : Function.Injective f := by
    intro x y e
    exact congrArg (fun z : Site p => z.2.2.2) e
  have ex : ∃ m, f m ∉ E ∪ F := by
    by_contra! bad
    have sub : univ.image f ⊆ E ∪ F := by
      intro x hx
      obtain ⟨m,_,rfl⟩ := mem_image.mp hx
      exact bad m
    have hc := (card_le_card sub).trans (card_union_le E F)
    rw [card_image_of_injective _ finj, card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨m,hm⟩ := ex
  have hm' : f m ∉ E ∧ f m ∉ F := by simpa using hm
  refine ⟨f m,mem_filter.mpr ⟨mem_univ _,hm'.1,?_⟩,mem_filter.mpr ⟨mem_univ _,hm'.2,?_⟩⟩
  · cases a : c k j <;> simp [tint,f,a]
  · cases a : c k j <;> cases b : c l j <;> simp [a,b] at hj <;> simp [tint,f,a,b]

lemma shared_key (c : Code p) {k l : Key p} {E F : Finset (Site p)}
    {s t : Bool} {r u : Fin p} (he : E.card ≤ 3*p) (hf : F.card ≤ 3*p)
    (hd : Disjoint (part c k E s r) (part c l F t u)) : r ≠ u := by
  have hkl : k = l := by
    by_contra hn
    obtain ⟨x,hx,hy⟩ := common c hn he hf (s,r) (t,u)
    exact disjoint_left.mp hd (mem_insert_of_mem hx) (mem_insert_of_mem hy)
  subst l
  rintro rfl
  exact disjoint_left.mp hd (mem_insert_self _ _) (mem_insert_self _ _)

lemma colors (c : Code p) (hp : 0 < p) :
    ∃ color : Finset (Site p) → Fin p, ∀ a ∈ system c, ∀ b ∈ system c,
        Disjoint a b → color a ≠ color b := by
  have rep (a : ↥(system c)) : ∃ (k : Key p) (E : Finset (Site p)) (s : Bool) (r : Fin p),
      E.card ≤ 3*p ∧ a.val = part c k E s r := (mem_filter.mp a.property).2
  choose k E s r hsize heq using rep
  let color : Finset (Site p) → Fin p := fun a =>
    if h : a ∈ system c then r ⟨a,h⟩ else ⟨0,hp⟩
  refine ⟨color,?_⟩
  intro a ha b hb d
  have ea : a = part c (k ⟨a,ha⟩) (E ⟨a,ha⟩) (s ⟨a,ha⟩) (r ⟨a,ha⟩) := heq ⟨a,ha⟩
  have eb : b = part c (k ⟨b,hb⟩) (E ⟨b,hb⟩) (s ⟨b,hb⟩) (r ⟨b,hb⟩) := heq ⟨b,hb⟩
  rw [ea, eb] at d
  simp only [color, dif_pos ha, dif_pos hb]
  exact shared_key c (hsize ⟨a,ha⟩) (hsize ⟨b,hb⟩) d

lemma rank_bound (c : Code p) (hp : 0 < p) : ¬ Pack (system c) univ (p+1) := by
  intro h
  obtain ⟨M,hc,hm,hd⟩ := pack_iff.mp h
  obtain ⟨color, valid⟩ := colors c hp
  have hr : Function.Injective (fun a : ↥M => color a.val) := by
    intro a b hab
    by_contra hne
    have d := hd a.val a.property b.val b.property (fun h => hne (Subtype.ext h))
    exact valid a.val (hm _ a.property).1 b.val (hm _ b.property).1 d hab
  have he := Fintype.card_le_of_injective (fun a : ↥M => color a.val) hr
  rw [Fintype.card_coe, Fintype.card_fin] at he
  omega

noncomputable def target (c : Code p) (k : Key p) (E : Finset (Site p)) (s : Bool) : Finset (Site p) :=
  univ.filter fun x => (∀ r, x ≠ k r) ∧ (x ∈ E ∨ (tint c k x).1 ≠ s)

lemma yes (c : Code p) (k : Key p) {E : Finset (Site p)} (he : E.card ≤ 3*p)
    (hk : Function.Injective k) (h₁ : ∀ r, k r ∈ E) (s : Bool) :
    Pack (system c) (univ \ target c k E s) p := by
  let f := part c k E s
  have sep : Pairwise fun i j => Disjoint (f i) (f j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    simp only [f, part, cell, mem_insert, mem_filter, mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨heq,hx⟩
    · exact hy.elim (hk.ne hij) fun h => h.1 (h₁ i)
    · rcases hy with rfl | ⟨_,hy⟩
      · exact heq (h₁ j)
      · exact hij (congrArg Prod.snd (hx.symm.trans hy))
  have inj : Function.Injective f := by
    intro i j h
    by_contra hne
    have hi : k i ∈ f i := mem_insert_self _ _
    have hj : k i ∈ f j := h ▸ hi
    exact disjoint_left.mp (sep hne) hi hj
  refine pack_iff.mpr ⟨univ.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro a ha
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    refine ⟨mem_filter.mpr ⟨mem_univ _,k,E,s,r,he,rfl⟩, ?_⟩
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun ht => ?_⟩
    obtain ⟨hn,hor⟩ := (mem_filter.mp ht).2
    rcases mem_insert.mp hx with h|h
    · exact hn r h
    · obtain ⟨he',hh⟩ := (mem_filter.mp h).2
      exact hor.elim he' (fun hs => hs (congrArg Prod.fst hh))
  · intro a ha b hb hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact sep (fun hij => hne (congrArg f hij))


lemma many {p : ℕ} (e : Fin (3*p) → Fin 3) :
    ∃ a : Fin 3, ∃ z : Fin p ↪ Fin (3*p), ∀ i, e (z i) = a := by
  have hc : Fintype.card (Fin 3) * p ≤ Fintype.card (Fin (3*p)) := by simp
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card e hc
  have hs : Fintype.card (Fin p) ≤ (Finset.univ.filter fun k => e k = a).card := by
    simpa only [Fintype.card_fin] using ha
  obtain ⟨z, hz⟩ := Function.Embedding.exists_of_card_le_finset hs
  refine ⟨a, z, fun i => ?_⟩
  have hi : z i ∈ Finset.univ.filter (fun k => e k = a) := hz ⟨i, rfl⟩
  exact (Finset.mem_filter.mp hi).2

lemma room (p : ℕ) (hp : 0 < p) :
    ((32*p*p) * ((2*p) * ((2*p) * (6*p+1)))) ^ p ≤ 2^(32*p*p) := by
  have hbase : (32*p*p) * ((2*p) * ((2*p) * (6*p+1))) ≤ 2^(10+5*p) := by
    calc
      _ ≤ (32*p*p) * ((2*p) * ((2*p) * (7*p))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (show 6*p+1 ≤ 7*p by omega)))
      _ = (32*4*7) * p^5 := by ring
      _ ≤ 2^10 * (2^p)^5 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (show p < 2 ^ p from Nat.lt_two_pow_self).le 5)
      _ = 2^(10+5*p) := by rw [← pow_mul, Nat.mul_comm p 5, pow_add]
  calc
    _ ≤ (2^(10+5*p))^p := Nat.pow_le_pow_left hbase p
    _ = 2^((10+5*p)*p) := (pow_mul _ _ _).symm
    _ ≤ 2^(32*p*p) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right p (by omega))


lemma spare_two (c : Code p) (v : Fin (3*p) → Site p) (hv : Function.Injective v)
    (e : Fin (3*p) → Fin 3) :
    ∃ l m : Fin 3, l ≠ m ∧ ∃ X Y : Finset (Site p),
      Pack (system c) (univ \ X) p ∧ Pack (system c) (univ \ Y) p ∧
      (∀ i, e i = l → v i ∈ X) ∧ (∀ i, e i = m → v i ∈ Y) ∧
      (∀ x, (∀ i, x ≠ v i) → x ∈ X ∪ Y) := by
  obtain ⟨a,z,ha⟩ := many e
  have spare : ∀ b : Fin 3, ∃ l m : Fin 3, l ≠ m ∧ b ≠ l ∧ b ≠ m := by decide
  obtain ⟨l,m,hlm,hl,hm⟩ := spare a
  let k : Key p := fun r => v (z r)
  let E := univ.image v
  have hc : E.card ≤ 3*p := (card_image_le (s := univ) (f := v)).trans (by simp)
  have hi : Function.Injective k := hv.comp z.injective
  have hk (r : Fin p) : k r ∈ E := mem_image.mpr ⟨z r,mem_univ _,rfl⟩
  have good := yes c k hc hi hk
  have hit (b : Fin 3) (hb : a ≠ b) (s : Bool) (i : Fin (3*p)) (h : e i = b) :
      v i ∈ target c k E s := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩
    intro r he
    have hir : i = z r := hv he
    exact hb ((ha r).symm.trans ((congrArg e hir.symm).trans h))
  refine ⟨l,m,hlm,_,_,good true,good false,hit l hl true,hit m hm false,?_⟩
  intro x hx
  have out (r : Fin p) : x ≠ k r := hx (z r)
  by_cases h : (tint c k x).1 = true
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,out,Or.inr (by simp [h])⟩))
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,out,Or.inr h⟩))

end Retain.Online

open Finset Retain Retain.Online in
theorem matching_retention_adaptive_obstruction (p : ℕ) (hp : 0 < p) :
    ∃ H : Finset (Finset (Site p)), (∀ a ∈ H, a.Nonempty) ∧
      Pack H univ p ∧ ¬ Pack H univ (p+1) ∧
      (∃ color : Finset (Site p) → Fin p, ∀ a ∈ H, ∀ b ∈ H,
        Disjoint a b → color a ≠ color b) ∧
      ∀ v : Fin (3*p) → Site p, Function.Injective v → ∀ e : Fin (3*p) → Fin 3,
        ∃ l m : Fin 3, l ≠ m ∧ ∃ X Y : Finset (Site p),
          Pack H (univ \ X) p ∧ Pack H (univ \ Y) p ∧
          (∀ i, e i = l → v i ∈ X) ∧ (∀ i, e i = m → v i ∈ Y) ∧
          (∀ x, (∀ i, x ≠ v i) → x ∈ X ∪ Y) := by
  classical
  have hsize : Fintype.card (Key p) ≤ Fintype.card (Fin (32*p*p) → Bool) := by
    simpa only [Key, Site, Tint, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin] using room p hp
  obtain ⟨c⟩ : Nonempty (Code p) := Function.Embedding.nonempty_of_card_le hsize
  refine ⟨system c,?_,?_,rank_bound c hp,colors c hp,spare_two c⟩
  · intro a ha
    obtain ⟨k,E,s,r,_,rfl⟩ := (mem_filter.mp ha).2
    exact insert_nonempty _ _
  · have hj : 0 < 32*p*p := by positivity
    let k : Key p := fun i => (⟨0,hj⟩,(true,i),(false,i),⟨0,by omega⟩)
    have hi : Function.Injective k := by
      intro i j e
      exact congrArg (fun x : Site p => x.2.1.2) e
    have hs : (univ.image k).card ≤ 3*p :=
      (card_image_le (s := univ) (f := k)).trans (by rw [card_univ,Fintype.card_fin]; omega)
    exact grow (yes c k hs hi (fun r => mem_image.mpr ⟨r,mem_univ _,rfl⟩) true) sdiff_subset
