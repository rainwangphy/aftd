import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_triple_contraction_obstruction

Topic: combinatorics   Node: 9a3cfd733d98

Provenance: helper lemma. OP-4566, experiments 86726–86729. Counterexample to extending the two-point contraction directly to a minimal three-element edge.

There is a family H of nonempty edges on ten points with matching number at most four and at least 38 subsets supporting four disjoint edges. It has a minimal triple E such that every family on the seven outside points and one retained point of E, with nonempty edges and matching number there at most three, retaining every old edge outside E, has strictly fewer than half as many subsets supporting three disjoint edges.
-/

namespace Retain.Hub
open Finset
set_option maxRecDepth 4096

lemma weight {V : Type} [DecidableEq V] {H : Finset (Finset V)}
    {D X : Finset V} {k : ℕ} (h : Pack H X k)
    (hw : ∀ e ∈ H, e ⊆ X → 2 ≤ (e ∩ D).card) : 2*k ≤ (X ∩ D).card := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ha, hs, hr⟩ := pick h
    have h₁ := ih hr (fun e he h' => hw e he (h'.trans sdiff_subset))
    have h₂ := hw a ha hs
    have hd : Disjoint ((X \ a) ∩ D) (a ∩ D) := by
      refine disjoint_left.mpr ?_
      intro i hx hi
      exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hi).1
    have hu : ((X \ a) ∩ D) ∪ (a ∩ D) ⊆ X ∩ D :=
      union_subset (inter_subset_inter sdiff_subset (Subset.refl D))
        (inter_subset_inter hs (Subset.refl D))
    have h₃ := card_le_card hu
    rw [card_union_of_disjoint hd] at h₃
    omega

private def petal : Finset (Fin 10) := {1,4,7}
private def rest : Finset (Fin 10) := {0,2,3,5,6,8,9}
private def graph : Finset (Finset (Fin 10)) :=
  {{0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{0,7},{0,8},{0,9},
    {1,2},{2,3},{1,3},{4,5},{5,6},{4,6},{7,8},{8,9},{7,9}}

private def family := insert petal graph

private def label (a : Finset (Fin 10)) : Fin 4 :=
  if 0 ∈ a then 0 else if 1 ∈ a ∨ 2 ∈ a then 1 else if 4 ∈ a ∨ 5 ∈ a then 2 else 3

private lemma no_five : ¬Pack family univ 5 := by
  intro h
  obtain ⟨M,hc,hm,hd⟩ := pack_iff.mp h
  by_cases hp : petal ∈ M
  · have hr : Pack family rest 4 := by
      refine pack_iff.mpr ⟨M.erase petal, by have := card_erase_add_one hp; omega, ?_, ?_⟩
      · intro a ha
        obtain ⟨ha',ha⟩ := mem_erase.mp ha
        refine ⟨(hm a ha).1, ?_⟩
        rw [show rest = univ \ petal by decide]
        exact subset_sdiff.mpr ⟨subset_univ _,hd a ha petal hp ha'⟩
      · exact fun a ha b hb => hd a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    have hmin : ∀ a ∈ family, 2 ≤ a.card := by decide +kernel
    have hw := weight (D := univ) hr (fun a ha _ => by simpa using hmin a ha)
    rw [inter_univ, show rest.card = 7 by decide] at hw
    omega
  have hgs : M ⊆ graph := fun a ha =>
    (mem_insert.mp (hm a ha).1).resolve_left (fun he => hp (he ▸ ha))
  have ht : ∀ a ∈ graph, ∀ b ∈ graph, label a = label b → ¬Disjoint a b :=
    by decide +kernel
  have hinj : Set.InjOn label (M : Set (Finset (Fin 10))) := by
    intro a ha b hb hab
    by_contra hn
    exact ht a (hgs ha) b (hgs hb) hab (hd a ha b hb hn)
  have hl : M.card ≤ (univ : Finset (Fin 4)).card :=
    card_le_card_of_injOn label (fun _ _ => mem_univ _) hinj
  rw [card_univ,Fintype.card_fin] at hl
  omega

private lemma via {H : Finset (Finset (Fin 10))} {X : Finset (Fin 10)} {k : ℕ}
    (S : Finset (Finset (Fin 10))) (h : k ≤ S.card ∧
      (∀ a ∈ S, a ∈ H ∧ a ⊆ X) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) : Pack H X k :=
  pack_iff.mpr ⟨S,h⟩



abbrev Pt := Fin 10
def data : List ℕ := [146,3,5,9,17,33,65,129,257,513,6,12,10,48,96,80,384,768,640]
def decode (x : ℕ) : Finset Pt := univ.filter fun i => x.testBit i.val
def small (x : ℕ) := x < 2^10
lemma mem_d {v : Pt} {x : ℕ} : v ∈ decode x ↔ x.testBit v.val = true := by simp [decode]

lemma hi {x i : ℕ} (h : small x) (hi : 10 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

lemma decode_inj {x y : ℕ} (hx : small x) (hy : small y) (he : decode x = decode y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 10
  · change x.testBit (⟨i,h⟩ : Pt).val = y.testBit (⟨i,h⟩ : Pt).val
    exact Bool.eq_iff_iff.mpr (by rw [← mem_d,← mem_d,he])
  · rw [hi hx (by omega),hi hy (by omega)]

lemma sub_d {a : ℕ} (ha : small a) (x : ℕ) :
    a &&& x = a ↔ decode a ⊆ decode x := by
  constructor
  · intro he i hi'
    have h := congrArg (fun t : ℕ => t.testBit i.val) he
    simp [mem_d.mp hi'] at h
    exact mem_d.mpr h
  · intro hs
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : a.testBit i with
    | false => rfl
    | true =>
      have hl : i < 10 := by
        by_contra! hn
        rw [hi ha hn] at h
        contradiction
      have hx : (⟨i,hl⟩ : Pt) ∈ decode a := mem_d.mpr h
      exact mem_d.mp (hs hx)

lemma rem_d {a x : ℕ} (h : decode a ⊆ decode x) :
    decode (x ^^^ a) = decode x \ decode a := by
  ext i
  by_cases ha : i ∈ decode a
  · simp [mem_d,Nat.testBit_xor,mem_d.mp ha,mem_d.mp (h ha)]
  · have hh : a.testBit i.val = false := by simpa [mem_d] using ha
    simp [mem_d,Nat.testBit_xor,hh]

lemma all_small (a : ℕ) (ha : a ∈ data) : small a := by
  exact (show ∀ a ∈ data, a < 1024 by decide +kernel) a ha

private lemma member : ∀ a ∈ data, decode a ∈ family ∧ (decode a).Nonempty := by
  decide +kernel

private def checks (x : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => decide (a ∈ data) && (a &&& x == a) && checks (x ^^^ a) l

private lemma realize (x : ℕ) (l : List ℕ) (h : checks x l = true) :
    Pack family (decode x) l.length := by
  induction l generalizing x with
  | nil => exact pack_zero
  | cons a l ih =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨ha,hs⟩,hr⟩ := h
    have ht := (sub_d (all_small a ha) x).mp hs
    have hp := ih _ hr
    rw [rem_d ht] at hp
    exact extend (member a ha).1 (member a ha).2 ht hp

private def witnesses : List (ℕ × List ℕ) :=
  [(1023,[3,12,48,768]),
   (1022,[12,96,768,146]),
   (1021,[17,12,96,768]),
   (1019,[9,96,768,146]),
   (1015,[5,96,768,146]),
   (1007,[3,12,96,768]),
   (991,[3,12,80,768]),
   (959,[3,12,48,768]),
   (895,[3,12,48,768]),
   (767,[3,12,48,640]),
   (511,[3,12,48,384]),
   (1005,[129,12,96,768]),
   (989,[129,12,80,768]),
   (957,[129,12,48,768]),
   (1003,[129,10,96,768]),
   (987,[129,10,80,768]),
   (955,[129,10,48,768]),
   (999,[129,6,96,768]),
   (983,[129,6,80,768]),
   (951,[129,6,48,768]),
   (765,[17,12,96,640]),
   (509,[17,12,96,384]),
   (893,[17,12,96,768]),
   (763,[17,10,96,640]),
   (507,[17,10,96,384]),
   (891,[17,10,96,768]),
   (759,[17,6,96,640]),
   (503,[17,6,96,384]),
   (887,[17,6,96,768]),
   (751,[3,12,96,640]),
   (495,[3,12,96,384]),
   (879,[3,12,96,768]),
   (735,[3,12,80,640]),
   (479,[3,12,80,384]),
   (863,[3,12,80,768]),
   (703,[3,12,48,640]),
   (447,[3,12,48,384]),
   (831,[3,12,48,768])]

private lemma witness_ok : ∀ p ∈ witnesses, p.1 < 1024 ∧ p.2.length = 4 ∧
    checks p.1 p.2 = true := by decide +kernel

private lemma top : 38 ≤ total family univ 4 := by
  let S := (witnesses.map Prod.fst).toFinset
  have hs : S.image decode ⊆
      univ.powerset.filter (fun X => Pack family X 4) := by
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨_,hl,ht⟩ := witness_ok p hp
    have hr := realize p.1 p.2 ht
    rw [hl] at hr
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hr⟩
  have hcard := card_le_card hs
  have hc : S.card = 38 := by unfold S; decide +kernel
  have hsm : ∀ x ∈ S, small x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (witness_ok p hp).1
  rw [card_image_of_injOn,hc] at hcard
  · exact hcard
  · intro a ha b hb
    exact decode_inj (hsm _ ha) (hsm _ hb)

private lemma petal_removal (x : Fin 10) (hx : x ∈ rest) :
    Pack family (rest.erase x) 3 := by
  simp only [rest,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact via {{2,3},{5,6},{8,9}} (by decide +kernel)
  · exact via {{0,3},{5,6},{8,9}} (by decide +kernel)
  · exact via {{0,2},{5,6},{8,9}} (by decide +kernel)
  · exact via {{0,6},{2,3},{8,9}} (by decide +kernel)
  · exact via {{0,5},{2,3},{8,9}} (by decide +kernel)
  · exact via {{0,9},{2,3},{5,6}} (by decide +kernel)
  · exact via {{0,8},{2,3},{5,6}} (by decide +kernel)

private lemma upper {K : Finset (Finset (Fin 10))} {v : Fin 10} (hv : v ∉ rest)
    (hne : ∀ a ∈ K, a.Nonempty) (h0 : ¬Pack K (insert v rest) 4)
    (hk : ∀ a ∈ family, a ⊆ rest → a ∈ K) :
    total K (insert v rest) 3 ≤ 16 := by
  have hw : ∀ a ∈ K, a ⊆ insert v rest → 2 ≤ (a ∩ rest).card := by
    intro a ha hs
    by_contra! hsmall
    have hx : ∃ x ∈ rest, a ∩ rest ⊆ {x} := by
      by_cases hz : (a ∩ rest).Nonempty
      · obtain ⟨x,hx⟩ := hz
        exact ⟨x,(mem_inter.mp hx).2,fun y hy => mem_singleton.mpr
          ((card_le_one.mp (Nat.le_of_lt_succ hsmall)) y hy x hx)⟩
      exact ⟨0,by decide,fun y hy => (hz ⟨y,hy⟩).elim⟩
    obtain ⟨x,hx,ht⟩ := hx
    have hpack : Pack K (rest.erase x) 3 :=
      change_edges (petal_removal x hx) fun a ha ha' => hk a ha (ha'.trans (erase_subset _ _))
    apply h0
    apply extend ha (hne _ ha) hs
    apply grow hpack
    intro i hi
    obtain ⟨hix,hi⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨mem_insert_of_mem hi,
      fun hi' => hix (mem_singleton.mp (ht (mem_inter.mpr ⟨hi',hi⟩)))⟩
  have hcard : cnt rest (fun X => 6 ≤ X.card) = 8 := by
    unfold cnt
    decide +kernel
  have h1 : total K rest 3 ≤ cnt rest (fun X => 6 ≤ X.card) := by
    apply cnt_le
    intro X hx h
    have hh := weight (D := rest) h
      (fun a ha hs => hw a ha ((hs.trans hx).trans (subset_insert _ _)))
    exact hh.trans (card_le_card inter_subset_left)
  have h2 : cnt rest (fun X => Pack K (insert v X) 3) ≤ cnt rest (fun X => 6 ≤ X.card) := by
    apply cnt_le
    intro X hx h
    have hh := weight (D := rest) h
      (fun a ha hs => hw a ha (hs.trans (insert_subset_insert _ hx)))
    apply hh.trans
    apply card_le_card
    intro i hi
    obtain ⟨hi, hir⟩ := mem_inter.mp hi
    exact (mem_insert.mp hi).resolve_left fun he => hv (he ▸ hir)
  unfold total at h1 ⊢
  rw [cnt_insert hv]
  omega

end Retain.Hub

open Finset Retain Retain.Hub in
theorem matching_retention_triple_contraction_obstruction :
    ∃ (H : Finset (Finset (Fin 10))) (E W : Finset (Fin 10)),
      (∀ a ∈ H, a.Nonempty) ∧ E ∈ H ∧ E.card = 3 ∧ W = univ \ E ∧
      (∀ a ∈ H, a ⊆ E → a = E) ∧ (¬ Pack H univ 5) ∧ 38 ≤ total H univ 4 ∧
      ∀ v ∈ E, ∀ K : Finset (Finset (Fin 10)), (∀ a ∈ K, a.Nonempty) →
        (¬ Pack K (insert v W) 4) → (∀ a ∈ H, a ⊆ W → a ∈ K) →
        2 * total K (insert v W) 3 < total H univ 4 := by
  refine ⟨family, petal, rest, by decide +kernel, by decide, by decide, by decide,
    by decide +kernel, no_five, Retain.Hub.top, ?_⟩
  intro v hv K hne hk hs
  have hd : Disjoint petal rest := by decide
  have h1 := upper (disjoint_left.mp hd hv) hne hk hs
  have h2 := Retain.Hub.top
  omega
