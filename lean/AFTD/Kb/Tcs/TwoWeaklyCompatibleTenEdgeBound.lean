import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss

/-!
# two_weakly_compatible_ten_edge_bound

Topic: combinatorics   Node: fb80b1285180

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. The grid test in experiments 79897 and 79899 led to a parity proof bypassing the outstanding searches in experiments 67668 and 79893. No projection maxima from computations are assumed.

Let S be a complement-closed 2-weakly compatible family of 208 subsets of ten labels containing all subsets of size at most two. Some label has fewer than 50 sets of S omitting it for which inserting it gives another member.
-/

namespace SplitBudget
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {Q : Finset α} {P : Finset β} {g : α → Finset β} {Y Z : β}

def down (Q : Finset α) (g : α → Finset β) (Y : β) :=
  Q.filter (fun X => Y ∈ g X)

def partners (Q : Finset α) (P : Finset β) (g : α → Finset β) (Y : β) :=
  P.filter (fun Z => Z ≠ Y ∧ ∃ X ∈ down Q g Y, (g X).card = 2 ∧ Z ∈ g X)

lemma reverse (hy : Y ∈ P) (h : Z ∈ partners Q P g Y) : Y ∈ partners Q P g Z := by
  obtain ⟨_,ne,X,hX,two,hz⟩ := mem_filter.mp h
  obtain ⟨hq,m⟩ := mem_filter.mp hX
  exact mem_filter.mpr ⟨hy,ne.symm,X,mem_filter.mpr ⟨hq,hz⟩,two,m⟩

/-- A unique partner at every vertex partitions the vertices into pairs. -/
lemma parity (h : ∀ Y ∈ P, (partners Q P g Y).card = 1) :
    ∃ m : ℕ, P.card = m + m := by
  suffices aux : ∀ k : ℕ, ∀ T : Finset β, T.card ≤ k →
      (∀ Y ∈ T, (partners Q T g Y).card = 1) → ∃ m : ℕ, T.card = m + m from
    aux P.card P le_rfl h
  intro k
  induction k with
  | zero =>
    intro T n _
    exact ⟨0,by omega⟩
  | succ k ih =>
    intro T n deg
    by_cases pos : 0 < T.card
    · obtain ⟨x,hx⟩ := card_pos.mp pos
      obtain ⟨y,xy⟩ := card_pos.mp
        (show 0 < (partners Q T g x).card by rw [deg x hx]; decide)
      obtain ⟨hy,yne,_⟩ := mem_filter.mp xy
      have yx := reverse hx xy
      let R := (T.erase x).erase y
      have size : R.card + 2 = T.card := by
        have a := card_erase_add_one hx
        have b := card_erase_add_one (mem_erase.mpr ⟨yne,hy⟩ : y ∈ T.erase x)
        unfold R
        omega
      have sub : R ⊆ T := fun _ hz => (mem_erase.mp (mem_erase.mp hz).2).2
      have d (z : β) (hz : z ∈ R) : (partners Q R g z).card = 1 := by
        have zt := sub hz
        obtain ⟨zy,w⟩ := mem_erase.mp hz
        have zx := (mem_erase.mp w).1
        have eq : partners Q R g z = partners Q T g z := by
          ext u
          constructor
          · intro hu
            obtain ⟨ur,p⟩ := mem_filter.mp hu
            exact mem_filter.mpr ⟨sub ur,p⟩
          · intro hu
            have uz := reverse zt hu
            have uy : u ≠ y := by
              intro e
              have yz : z ∈ partners Q T g y := e ▸ uz
              exact zx (card_le_one.mp (deg y hy).le z yz x yx)
            have ux : u ≠ x := by
              intro e
              have xz : z ∈ partners Q T g x := e ▸ uz
              exact zy (card_le_one.mp (deg x hx).le z xz y xy)
            obtain ⟨ut,p⟩ := mem_filter.mp hu
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨uy,mem_erase.mpr ⟨ux,ut⟩⟩,p⟩
        rw [eq,deg z zt]
      obtain ⟨m,hm⟩ := ih R (by omega) d
      exact ⟨m+1,by omega⟩
    · exact ⟨0,by omega⟩

lemma total (sub : ∀ X ∈ Q, g X ⊆ P) :
    (∑ Y ∈ P, (down Q g Y).card) = ∑ X ∈ Q, (g X).card := by
  calc
    _ = ∑ Y ∈ P, ∑ X ∈ Q, if Y ∈ g X then (1 : ℕ) else 0 := by
      refine sum_congr rfl ?_
      intro Y _
      rw [← sum_filter]
      simp [down]
    _ = ∑ X ∈ Q, ∑ Y ∈ P, if Y ∈ g X then (1 : ℕ) else 0 := sum_comm
    _ = ∑ X ∈ Q, (g X).card := by
      refine sum_congr rfl ?_
      intro X hx
      have eq : P.filter (fun Y => Y ∈ g X) = g X := by
        ext Y
        exact mem_filter.trans ⟨And.right,fun m => ⟨sub X hx m,m⟩⟩
      rw [← sum_filter,eq]
      simp

lemma triple_cap (sub : ∀ X ∈ Q, g X ⊆ P) :
    (∑ X ∈ Q, (6 + if (g X).card = 3 then (g X).card else 0)) = 6 * Q.card +
      ∑ Y ∈ P, ((down Q g Y).filter (fun X => (g X).card = 3)).card := by
  let U := Q.filter (fun X => (g X).card = 3)
  have su : ∀ X ∈ U, g X ⊆ P := fun X h => sub X (mem_filter.mp h).1
  have eq (Y : β) : (down Q g Y).filter (fun X => (g X).card = 3) = down U g Y := by
    ext X
    simp only [down,U,mem_filter]
    tauto
  simp_rw [eq]
  rw [total su,sum_add_distrib,← sum_filter]
  simp [U,mul_comm]

lemma triple_links (sub : ∀ X ∈ Q, g X ⊆ P) (upper : ∀ X ∈ Q, (g X).card ≤ 3) :
    3 * (∑ X ∈ Q, (g X).card) ≤ 6 * Q.card +
      ∑ Y ∈ P, ((down Q g Y).filter (fun X => (g X).card = 3)).card := by
  rw [← triple_cap sub,mul_sum]
  refine sum_le_sum ?_
  intro X hx
  have l := upper X hx
  split <;> omega

lemma link_floor (sub : ∀ X ∈ Q, g X ⊆ P) (upper : ∀ X ∈ Q, (g X).card ≤ 3)
    (full : 3 * (∑ X ∈ Q, (g X).card) = 6 * Q.card +
      ∑ Y ∈ P, ((down Q g Y).filter (fun X => (g X).card = 3)).card)
    (X : α) (hx : X ∈ Q) : 2 ≤ (g X).card := by
  by_contra! small
  rw [← triple_cap sub,mul_sum] at full
  apply not_lt_of_ge full.ge
  refine sum_lt_sum ?_ ⟨X,hx,?_⟩
  · intro Z hz
    have l := upper Z hz
    split <;> omega
  · split <;> omega

lemma partner_exists (sub : ∀ X ∈ Q, g X ⊆ P) (upper : ∀ X ∈ Q, (g X).card ≤ 3)
    (lower : ∀ X ∈ Q, 2 ≤ (g X).card)
    (six : (down Q g Y).card = 6)
    (four : ((down Q g Y).filter (fun X => (g X).card = 3)).card = 4) :
    1 ≤ (partners Q P g Y).card := by
  obtain ⟨X,hX,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ((down Q g Y).filter (fun X => (g X).card = 3)).card < (down Q g Y).card
      by rw [four,six]; decide)
  have hx := (mem_filter.mp hX).1
  have ne : (g X).card ≠ 3 := fun e => no (mem_filter.mpr ⟨hX,e⟩)
  have two : (g X).card = 2 := by
    have l := lower X hx
    have u := upper X hx
    omega
  obtain ⟨Z,hz,zy⟩ := exists_mem_ne (show 1 < (g X).card by omega) Y
  exact card_pos.mpr ⟨Z,mem_filter.mpr ⟨sub X hx hz,zy,X,hX,two,hz⟩⟩

lemma cap {f : β → ℕ} {k : ℕ} (h : ∀ Y ∈ P, f Y ≤ k) :
    (∑ Y ∈ P, f Y) ≤ P.card * k := by
  calc
    _ ≤ ∑ _ ∈ P, k := sum_le_sum h
    _ = _ := by simp

lemma tight {f : β → ℕ} {k : ℕ} (h : ∀ Y ∈ P, f Y ≤ k)
    (e : (∑ Y ∈ P, f Y) = P.card * k) (Y : β) (hy : Y ∈ P) : f Y = k := by
  have sub : ∀ Z ∈ P.erase Y, f Z ≤ k := fun Z hz => h Z (mem_erase.mp hz).2
  have b := cap sub
  have a := add_sum_erase P f hy
  have c : P.card * k = (P.erase Y).card * k + k := by
    rw [← card_erase_add_one hy,Nat.add_mul,one_mul]
  have d := h Y hy
  omega

lemma numerical {t q p e a b : ℕ} (size : t + q + p = 48) (e₁ : e ≤ 3 * t)
    (e₂ : e ≤ 2 * q) (d₁ : a ≤ p * 6) (d₂ : b ≤ p * 4)
    (d₃ : 3 * a ≤ 6 * q + b) (bad : 150 ≤ 3 * t + e + a) :
    p = 9 ∧ a = p * 6 ∧ b = p * 4 ∧ 3 * a = 6 * q + b := by
  have h₀ : p ≤ 9 := by
    by_contra! h
    have h₁ : 23 ≤ q := by omega
    omega
  omega

/-- The incidence bounds force simultaneous saturation on nine vertices.
Their unique partners would give a pairing of an odd set. -/
theorem bound {t e34 : ℕ} (sub : ∀ X ∈ Q, g X ⊆ P) (upper : ∀ X ∈ Q, (g X).card ≤ 3)
    (six : ∀ Y ∈ P, (down Q g Y).card ≤ 6)
    (four : ∀ Y ∈ P, ((down Q g Y).filter (fun X => (g X).card = 3)).card ≤ 4)
    (one : ∀ Y ∈ P, (down Q g Y).card = 6 →
      ((down Q g Y).filter (fun X => (g X).card = 3)).card = 4 →
      (partners Q P g Y).card ≤ 1)
    (size : t + Q.card + P.card = 48) (e₁ : e34 ≤ 3 * t) (e₂ : e34 ≤ 2 * Q.card) :
    3 * t + e34 + (∑ X ∈ Q, (g X).card) < 150 := by
  by_contra! bad
  have a := cap (f := fun Y => (down Q g Y).card) six
  have b := cap (f := fun Y => ((down Q g Y).filter (fun X => (g X).card = 3)).card) four
  rw [total sub] at a
  obtain ⟨odd,eq₁,eq₂,full⟩ := numerical size e₁ e₂ a b (triple_links sub upper) bad
  have lower := link_floor sub upper full
  rw [← total sub] at eq₁
  have regular : ∀ Y ∈ P, (partners Q P g Y).card = 1 := by
    intro Y hy
    have u := tight (f := fun Z => (down Q g Z).card) six eq₁ Y hy
    have v := tight (f := fun Z => ((down Q g Z).filter (fun X => (g X).card = 3)).card)
      four eq₂ Y hy
    exact le_antisymm (one Y hy u v) (partner_exists sub upper lower u v)
  obtain ⟨m,hm⟩ := parity regular
  omega

end SplitBudget

namespace SplitNeighbor
open Finset OP2807.Bridge

variable {S : Finset (Finset (Fin 10))} {U : Finset (Fin 10)}
  {i j k l u v w z : Fin 10}

def row (S : Finset (Finset (Fin 10))) (U : Finset (Fin 10)) (i : Fin 10) :=
  (Uᶜ).filter fun k => insert k (U.erase i) ∈ S ∨ (insert k (U.erase i))ᶜ ∈ S

lemma mem_row : k ∈ row S U i ↔ k ∉ U ∧ Side S (insert k (U.erase i)) := by
  simp only [row,mem_filter,mem_compl,Side]

lemma symm_row (hi : i ∈ U) (hk : k ∈ row S U i) : i ∈ row S Uᶜ k := by
  obtain ⟨nk,s⟩ := mem_row.mp hk
  have e : insert i ((Uᶜ).erase k) = (insert k (U.erase i))ᶜ := by
    ext a
    simp only [mem_insert,mem_erase,mem_compl]
    grind
  refine mem_row.mpr ⟨fun h => mem_compl.mp h hi,?_⟩
  rw [e]
  exact s.flip

set_option maxHeartbeats 800000 in
/-- A missing swap between two vertices of degree at least two would give four
private labels, two on each side of the cut. -/
lemma cross (hs : split_sides_two_weakly_compatible S)
    (hi : i ∈ U) (hk : k ∈ Uᶜ)
    (di : 2 ≤ (row S U i).card) (dk : 2 ≤ (row S Uᶜ k).card) :
    k ∈ row S U i := by
  by_contra h
  have h' : i ∉ row S Uᶜ k := by
    intro g
    exact h (by simpa only [compl_compl] using symm_row hk g)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp di
  obtain ⟨r,hr,s,ht,rs⟩ := one_lt_card.mp dk
  have ak := ne_of_mem_of_not_mem ha h
  have bk := ne_of_mem_of_not_mem hb h
  have ri := ne_of_mem_of_not_mem hr h'
  have si := ne_of_mem_of_not_mem ht h'
  obtain ⟨na,sa⟩ := mem_row.mp ha
  obtain ⟨nb,sb⟩ := mem_row.mp hb
  obtain ⟨nr,sr⟩ := mem_row.mp hr
  obtain ⟨ns,ss⟩ := mem_row.mp ht
  simp only [mem_compl,not_not] at hk nr ns
  apply four (a := a) (b := b) (c := r) (d := s) hs
    (ne_of_mem_of_not_mem hi hk) sb.flip sa.flip ss.flip sr.flip
  all_goals simp only [mem_compl,mem_insert,mem_erase] <;> grind

lemma rectangle (hs : split_sides_two_weakly_compatible S)
    (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ Uᶜ) (hl : l ∈ Uᶜ)
    (di : 2 ≤ (row S U i).card) (dj : 2 ≤ (row S U j).card)
    (dk : 2 ≤ (row S Uᶜ k).card) (dl : 2 ≤ (row S Uᶜ l).card) :
    k ∈ row S U i ∧ l ∈ row S U i ∧ k ∈ row S U j ∧ l ∈ row S U j :=
  ⟨cross hs hi hk di dk,cross hs hi hl di dl,
    cross hs hj hk dj dk,cross hs hj hl dj dl⟩

lemma full_row {A : Finset (Fin 10)} (h : A.card ≤ 2) (hi : i ∈ A) (hj : j ∈ A)
    (ij : i ≠ j) (ui : u ≠ i) (uj : u ≠ j) : u ∉ A := by
  intro hu
  have sub : ({u,i,j} : Finset (Fin 10)) ⊆ A := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hu,hi,hj⟩
  have le := (card_le_card sub).trans h
  simp [ui,uj,ij] at le

set_option maxHeartbeats 800000 in
/-- Four distinct columns cannot have all their witnesses in three rows. -/
lemma three_rows (hs : split_sides_two_weakly_compatible S) (sz : U.card = 5)
    (hk : k ∈ row S U i) (hl : l ∈ row S U i)
    (hv : v ∈ row S U u) (hz : z ∈ row S U w)
    (kl : k ≠ l) (vk : v ≠ k) (vl : v ≠ l)
    (zk : z ≠ k) (zl : z ≠ l) (vz : v ≠ z) : False := by
  have n : 1 < (U \ {i,u,w}).card := by
    have e := card_sdiff_add_card_inter U ({i,u,w} : Finset (Fin 10))
    have h : (U ∩ {i,u,w}).card ≤ 3 :=
      (card_le_card inter_subset_right).trans card_le_three
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp n
  simp only [mem_sdiff,mem_insert,mem_singleton] at hp hq
  obtain ⟨nk,sk⟩ := mem_row.mp hk
  obtain ⟨nl,sl⟩ := mem_row.mp hl
  obtain ⟨nv,sv⟩ := mem_row.mp hv
  obtain ⟨nz,sw⟩ := mem_row.mp hz
  apply four (a := k) (b := l) (c := v) (d := z) hs pq sk sl sv sw
  all_goals simp only [mem_insert,mem_erase] <;> grind

lemma unique (hs : split_sides_two_weakly_compatible S)
    (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ Uᶜ) (hl : l ∈ Uᶜ)
    (di : 2 ≤ (row S U i).card) (dj : 2 ≤ (row S U j).card)
    (dk : 2 ≤ (row S Uᶜ k).card) (dl : 2 ≤ (row S Uᶜ l).card)
    (sz : U.card = 5) (ij : i ≠ j) (kl : k ≠ l)
    (du : ∀ a ∈ U, (row S U a).card ≤ 2) (dv : ∀ b ∈ Uᶜ, (row S Uᶜ b).card ≤ 2)
    (hu : u ∈ U) (ui : u ≠ i) (uj : u ≠ j)
    (hv : v ∈ row S U u) (vk : v ≠ k) (vl : v ≠ l)
    (hw : w ∈ U) (wi : w ≠ i) (wj : w ≠ j)
    (hz : z ∈ row S U w) (zk : z ≠ k) (zl : z ≠ l) :
    u = w ∧ v = z := by
  obtain ⟨ik,il,jk,_⟩ := rectangle hs hi hj hk hl di dj dk dl
  have vv : v ∈ Uᶜ := mem_compl.mpr (mem_row.mp hv).1
  have lo : (row S U u).card ≤ 1 := by
    by_contra! h
    exact full_row (dv k hk) (symm_row hi ik) (symm_row hj jk) ij ui uj
      (symm_row hu (cross hs hu hk h dk))
  have ro : (row S Uᶜ v).card ≤ 1 := by
    by_contra! h
    exact full_row (du i hi) ik il kl vk vl (cross hs hi vv di h)
  by_cases uw : u = w
  · subst w
    exact ⟨rfl,card_le_one.mp lo _ hv _ hz⟩
  have vz : v ≠ z := by
    rintro rfl
    exact uw (card_le_one.mp ro u (symm_row hu hv) w (symm_row hw hz))
  exact (three_rows hs sz ik il hv hz kl vk vl zk zl vz).elim

end SplitNeighbor

namespace SplitTotal
open Finset SplitPuncture

variable {S : Finset (Finset (Fin 10))} {U V : Finset (Fin 10)} {k l : ℕ}

def rank (S : Finset (Finset (Fin 10))) (k : ℕ) :=
  S.filter fun U => U.card = k

def upper (S : Finset (Finset (Fin 10))) (U : Finset (Fin 10)) :=
  S.filter fun V => U ⊆ V ∧ V.card = U.card + 1

def e (S : Finset (Finset (Fin 10))) (k : ℕ) :=
  ∑ U ∈ rank S k, (upper S U).card

lemma mem_rank : U ∈ rank S k ↔ U ∈ S ∧ U.card = k := mem_filter

lemma mem_upper : V ∈ upper S U ↔ V ∈ S ∧ U ⊆ V ∧ V.card = U.card + 1 := mem_filter

lemma insertions (S : Finset (Finset (Fin 10))) (U : Finset (Fin 10)) :
    (univ.filter (fun x : Fin 10 => x ∉ U ∧ insert x U ∈ S)).card = (upper S U).card := by
  apply card_bij (fun x _ => insert x U)
  · intro x hx
    obtain ⟨nx,m⟩ := (mem_filter.mp hx).2
    exact mem_upper.mpr ⟨m,subset_insert _ _,card_insert_of_notMem nx⟩
  · intro x hx y _ eq
    have m : x ∈ insert y U := eq ▸ mem_insert_self x U
    exact (mem_insert.mp m).resolve_right (mem_filter.mp hx).2.1
  · intro V hV
    obtain ⟨m,sub,sz⟩ := mem_upper.mp hV
    obtain ⟨x,nx,eq⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,sz.symm⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,nx,eq.symm ▸ m⟩,eq⟩

lemma interchange {α β : Type} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ A, (B.filter fun b => R a b).card) =
    ∑ b ∈ B, (A.filter fun a => R a b).card := by
  simp only [card_eq_sum_ones,sum_filter]
  exact sum_comm

lemma upper_as_rank (S : Finset (Finset (Fin 10))) (h : U.card = k) :
    upper S U = (rank S (k+1)).filter fun V => U ⊆ V := by
  ext V
  simp only [mem_upper,mem_filter,mem_rank,h]
  exact ⟨fun m => ⟨⟨m.1,m.2.2⟩,m.2.1⟩,fun m => ⟨m.1.1,m.2,m.1.2⟩⟩

/-- Count the same edges at their upper ends. -/
lemma reverse (S : Finset (Finset (Fin 10))) (k : ℕ) :
    e S k = ∑ V ∈ rank S (k+1), ((rank S k).filter (fun U => U ⊆ V)).card := by
  unfold e
  rw [← interchange (rank S k) (rank S (k+1)) (fun U V => U ⊆ V)]
  apply sum_congr rfl
  intro U hu
  rw [upper_as_rank S (mem_rank.mp hu).2]

lemma lower_bound (S : Finset (Finset (Fin 10))) (k : ℕ) :
    e S k ≤ (k+1) * (rank S (k+1)).card := by
  rw [reverse,mul_comm]
  calc
    _ ≤ ∑ _V ∈ rank S (k+1), (k+1) := by
      apply sum_le_sum
      intro V hv
      have card := (mem_rank.mp hv).2
      have sub : ((rank S k).filter fun U => U ⊆ V) ⊆ V.powersetCard k := by
        intro U hu
        obtain ⟨m,g⟩ := mem_filter.mp hu
        exact mem_powersetCard.mpr ⟨g,(mem_rank.mp m).2⟩
      have p := card_le_card sub
      rw [card_powersetCard,card,Nat.choose_succ_self_right] at p
      exact p
    _ = _ := by simp

lemma size_le (U : Finset (Fin 10)) : U.card ≤ 10 := by
  simpa only [Fintype.card_fin] using (card_le_univ U)

lemma all_sizes (S : Finset (Finset (Fin 10))) :
    S.filter (fun U => U.card ∈ range 11) = S := by
  apply filter_true_of_mem
  intro U _
  exact mem_range.mpr (Nat.lt_succ_of_le (size_le U))

lemma eleven (f : ℕ → ℕ) :
    ∑ k ∈ range 11, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [sum_range_succ _ 10,sum_range_succ _ 9,sum_range_succ _ 8,sum_range_succ _ 7,
    sum_range_succ _ 6,sum_range_succ _ 5,sum_range_succ _ 4,sum_range_succ _ 3,
    sum_range_succ _ 2,sum_range_succ _ 1,sum_range_succ _ 0]
  simp

lemma count_edges (S : Finset (Finset (Fin 10))) :
    ∑ x : Fin 10, (face S x).card = ∑ k ∈ range 11, e S k := by
  calc
    _ = ∑ U ∈ S, (univ.filter (fun x : Fin 10 => x ∉ U ∧ insert x U ∈ S)).card :=
      interchange univ S (fun x U => x ∉ U ∧ insert x U ∈ S)
    _ = ∑ U ∈ S, (upper S U).card := sum_congr rfl (fun U _ => insertions S U)
    _ = _ := by
      have p := sum_fiberwise_eq_sum_filter S (range 11) Finset.card (fun U => (upper S U).card)
      rw [all_sizes S] at p
      exact p.symm

lemma compl_rank (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 10) (m : U ∈ rank S k) :
    Uᶜ ∈ rank S l := by
  obtain ⟨u,c⟩ := mem_rank.mp m
  have t := card_compl_add_card U
  rw [Fintype.card_fin] at t
  exact mem_rank.mpr ⟨(hc _).mp u,by omega⟩

lemma pair_rank (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 10) :
    (rank S k).card = (rank S l).card := by
  exact card_bij' (fun U _ => Uᶜ) (fun U _ => Uᶜ)
    (fun _ m => compl_rank hc h m) (fun _ m => compl_rank hc (by omega) m)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)

/-- Complementation takes lower neighbors to upper neighbors. -/
lemma pair_edges (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (h : k+l = 9) :
    e S k = e S l := by
  rw [reverse]
  unfold e
  refine sum_nbij' (fun U => Uᶜ) (fun U => Uᶜ)
    (fun _ m => compl_rank hc (by omega) m) (fun _ m => compl_rank hc (by omega) m)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro V hv
  have c := (mem_rank.mp (compl_rank (l := l) hc (by omega) hv)).2
  rw [upper_as_rank S c]
  refine card_bij' (fun U _ => Uᶜ) (fun U _ => Uᶜ) ?_ ?_ (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
  · intro U hu
    obtain ⟨u,s⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨compl_rank hc (by omega) u,Finset.compl_subset_compl.mpr s⟩
  · intro U hu
    obtain ⟨u,s⟩ := mem_filter.mp hu
    have v : Uᶜ ⊆ (Vᶜ)ᶜ := Finset.compl_subset_compl.mpr s
    rw [compl_compl] at v
    exact mem_filter.mpr ⟨compl_rank hc (by omega) u,v⟩

lemma top_zero (S : Finset (Finset (Fin 10))) : e S 10 = 0 := by
  have a : rank S 11 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U m
    have := (mem_rank.mp m).2
    have := size_le U
    omega
  rw [reverse,a,sum_empty]

lemma rank_le (S : Finset (Finset (Fin 10))) (k : ℕ) : (rank S k).card ≤ Nat.choose 10 k := by
  have h : rank S k ⊆ (univ : Finset (Fin 10)).powersetCard k := by
    intro U hu
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_rank.mp hu).2⟩
  simpa only [card_powersetCard,card_univ,Fintype.card_fin] using card_le_card h

theorem necessary (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) (loss : ∀ x, 50 ≤ (face S x).card) :
    150 ≤ 3*(rank S 3).card + e S 3 + e S 4 := by
  have z : 500 ≤ ∑ x : Fin 10, (face S x).card := by
    calc
      500 = ∑ _x : Fin 10, (50 : ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun x _ => loss x)
  rw [count_edges,eleven,top_zero,pair_edges (k := 9) (l := 0) hc rfl,
    pair_edges (k := 8) (l := 1) hc rfl,pair_edges (k := 7) (l := 2) hc rfl,
    pair_edges (k := 6) (l := 3) hc rfl,pair_edges (k := 5) (l := 4) hc rfl] at z
  have a := lower_bound S 0
  have b := lower_bound S 1
  have c := lower_bound S 2
  norm_num at a b c
  have d := rank_le S 1
  have f := rank_le S 2
  rw [show Nat.choose 10 1 = 10 by decide] at d
  rw [show Nat.choose 10 2 = 45 by decide] at f
  omega

lemma middle_half (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S) :
    (rank S 5).card = 2*((rank S 5).filter (fun A => (0 : Fin 10) ∉ A)).card := by
  have b : ((rank S 5).filter (fun A => (0 : Fin 10) ∈ A)).card =
      ((rank S 5).filter (fun A => (0 : Fin 10) ∉ A)).card := by
    refine card_bij' (fun U _ => Uᶜ) (fun U _ => Uᶜ) ?_ ?_ (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
    · intro U hu
      obtain ⟨m,h⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨compl_rank hc rfl m,fun h' => mem_compl.mp h' h⟩
    · intro U hu
      obtain ⟨m,h⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨compl_rank hc rfl m,mem_compl.mpr h⟩
  have a := card_filter_add_card_filter_not (s := rank S 5) (fun A => (0 : Fin 10) ∈ A)
  omega

lemma small_full (hp : ∀ U : Finset (Fin 10), U.card ≤ 2 → U ∈ S) (h : k ≤ 2) :
    (rank S k).card = Nat.choose 10 k := by
  have eq : rank S k = (univ : Finset (Fin 10)).powersetCard k := by
    ext U
    rw [mem_rank,mem_powersetCard]
    exact ⟨fun g => ⟨subset_univ _,g.2⟩,fun g => ⟨hp U (g.2.le.trans h),g.2⟩⟩
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

theorem partition (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S)
    (hp : ∀ U : Finset (Fin 10), U.card ≤ 2 → U ∈ S) (sz : S.card = 208) :
    (rank S 3).card + (rank S 4).card +
      ((rank S 5).filter (fun A => (0 : Fin 10) ∉ A)).card = 48 := by
  have h : ∑ k ∈ range 11, (rank S k).card = S.card := by
    have q := sum_card_fiberwise_eq_card_filter S (range 11) Finset.card
    rw [all_sizes S] at q
    exact q
  rw [eleven,pair_rank (k := 10) (l := 0) hc rfl,pair_rank (k := 9) (l := 1) hc rfl,
    pair_rank (k := 8) (l := 2) hc rfl,pair_rank (k := 7) (l := 3) hc rfl,
    pair_rank (k := 6) (l := 4) hc rfl,small_full (k := 0) hp (by decide),
    small_full (k := 1) hp (by decide),small_full (k := 2) hp (by decide),
    show Nat.choose 10 0 = 1 by decide,show Nat.choose 10 1 = 10 by decide,
    show Nat.choose 10 2 = 45 by decide,middle_half hc] at h
  omega

end SplitTotal

namespace SplitGrid
open Finset SplitTotal SplitNeighbor SplitBudget OP2807.Bridge
abbrev Set10 := Finset (Fin 10)
abbrev Fam := Finset Set10
variable {S : Fam} {U V X Y Z : Set10} {a b i j k l : Fin 10}

structure Good (S : Fam) : Prop where
  sym : ∀ B, B ∈ S ↔ Bᶜ ∈ S
  ok : split_sides_two_weakly_compatible S

lemma Good.ofSide (g : Good S) (h : Side S U) : U ∈ S :=
  h.elim id (g.sym U).mpr

def extn (S : Fam) (X : Set10) := (Xᶜ).filter (fun i => insert i X ∈ S)
def child (S : Fam) (X : Set10) := X.filter (fun i => X.erase i ∈ S)
lemma mem_extn : i ∈ extn S X ↔ i ∉ X ∧ insert i X ∈ S := by simp [extn]
lemma mem_child : i ∈ child S X ↔ i ∈ X ∧ X.erase i ∈ S := mem_filter
set_option maxHeartbeats 900000

lemma limit (g : Good S) (h : 2 ≤ X.card) : (extn S X).card ≤ 3 := by
  by_contra! many
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp many
  obtain ⟨na,sa⟩ := mem_extn.mp ha
  obtain ⟨nb,sb⟩ := mem_extn.mp hb
  obtain ⟨nc,sc⟩ := mem_extn.mp hc
  obtain ⟨nd,sd⟩ := mem_extn.mp hd
  apply four (a := a) (b := b) (c := c) (d := d) g.ok pq
    (show Side S (insert a X) from Or.inl sa) (show Side S (insert b X) from Or.inl sb)
    (show Side S (insert c X) from Or.inl sc) (show Side S (insert d X) from Or.inl sd)
  all_goals simp [hp,hq,na,nb,nc,nd,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

lemma child_limit (g : Good S) (h : U.card = 5) : (child S U).card ≤ 3 := by
  have s : child S U ⊆ extn S Uᶜ := by
    intro i m
    obtain ⟨hi,he⟩ := mem_child.mp m
    have e : insert i Uᶜ = (U.erase i)ᶜ := Finset.compl_erase.symm
    exact mem_extn.mpr ⟨by simp [hi],by rw [e]; exact (g.sym _).mp he⟩
  exact (card_le_card s).trans (limit g (by simp [card_compl,h]))

lemma one_more (h : X ⊆ V) (d : V.card = X.card+1) :
    ∃ i ∈ V, i ∉ X ∧ V = insert i X ∧ X = V.erase i := by
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card (show X.card < V.card by omega)
  have e := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,h⟩ : insert i X ⊆ V)
    (by rw [card_insert_of_notMem ni,d])
  exact ⟨i,hi,ni,e.symm,by rw [← e,erase_insert ni]⟩

lemma mem_up : V ∈ upper S X ↔ V ∈ S ∧ X ⊆ V ∧ V.card = X.card+1 := mem_filter

lemma up_count (S : Fam) (X : Set10) : (upper S X).card = (extn S X).card := by
  have z : upper S X = (extn S X).image (fun i => insert i X) := by
    ext V
    constructor
    · intro m
      obtain ⟨u,h,d⟩ := mem_up.mp m
      obtain ⟨i,_,n,rfl,_⟩ := one_more h d
      exact mem_image.mpr ⟨i,mem_extn.mpr ⟨n,u⟩,rfl⟩
    · intro m
      obtain ⟨i,t,rfl⟩ := mem_image.mp m
      obtain ⟨n,u⟩ := mem_extn.mp t
      exact mem_up.mpr ⟨u,subset_insert _ _,card_insert_of_notMem n⟩
  rw [z]
  apply card_image_of_injOn
  intro i hi j hj e
  change insert i X = insert j X at e
  have m : i ∈ insert j X := e ▸ mem_insert_self i X
  exact (mem_insert.mp m).resolve_right (mem_extn.mp hi).1

def orient (U : Set10) := if (0 : Fin 10) ∈ U then Uᶜ else U
def halves (S : Fam) := (rank S 5).filter fun B => (0 : Fin 10) ∉ B
def nbr (S : Fam) (X : Set10) := (upper S X).image orient

lemma flip (U : Set10) : orient Uᶜ = orient U := by
  by_cases h : 0 ∈ U <;> simp [orient,h]

lemma ori_eq (e : orient V = orient U) : V = U ∨ V = Uᶜ := by
  unfold orient at e
  split at e <;> split at e
  · exact Or.inl (compl_injective e)
  · exact Or.inr (by rw [← e,compl_compl])
  · exact Or.inr e
  · exact Or.inl e

lemma ori5 (g : Good S) (hu : U ∈ S) (h : U.card = 5) : orient U ∈ halves S := by
  by_cases z : 0 ∈ U
  · simp [orient,halves,rank,h,z,(g.sym U).mp hu,card_compl]
  · simp [orient,halves,rank,h,z,hu]

lemma nb_sub (g : Good S) (h : X.card = 4) : nbr S X ⊆ halves S := by
  intro V m
  obtain ⟨U,u,rfl⟩ := mem_image.mp m
  obtain ⟨hu,_,c⟩ := mem_up.mp u
  exact ori5 g hu (by omega)

lemma nb_count (S : Fam) (h : X.card = 4) : (nbr S X).card = (upper S X).card := by
  apply card_image_of_injOn
  intro U u V v e
  rcases ori_eq e with e|e
  · exact e
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < X.card by omega)
  have f := (mem_up.mp u).2.1 m
  rw [e] at f
  exact (mem_compl.mp f ((mem_up.mp v).2.1 m)).elim

lemma nb_limit (g : Good S) (h : X.card = 4) : (nbr S X).card ≤ 3 := by
  rw [nb_count _ h,up_count]
  exact limit g (by omega)

lemma size_erased (n : U.card = 5) (h : i ∈ U) : (U.erase i).card = 4 := by
  rw [card_erase_of_mem h,n]

lemma row_eq (g : Good S) (s : U ∈ S) (h : i ∈ U) :
    extn S (U.erase i) = insert i (row S U i) := by
  ext k
  by_cases e : k = i
  · subst k
    simp [mem_extn,insert_erase h,s]
  rw [mem_extn,mem_insert,mem_row,mem_erase]
  exact ⟨fun m => Or.inr ⟨fun q => m.1 ⟨e,q⟩,Or.inl m.2⟩,
    fun m => ⟨fun q => (m.resolve_left e).1 q.2,g.ofSide (m.resolve_left e).2⟩⟩

lemma row_count (g : Good S) (s : U ∈ S) (n : U.card = 5) (h : i ∈ U) :
    (nbr S (U.erase i)).card = (row S U i).card + 1 := by
  rw [nb_count _ (size_erased n h),up_count,row_eq g s h,
    card_insert_of_notMem (show i ∉ row S U i from fun m => (mem_row.mp m).1 h)]

lemma row_lim (g : Good S) (s : U ∈ S) (n : U.card = 5) :
    ∀ i ∈ U, (row S U i).card ≤ 2 := by
  intro i hi
  have e := row_count g s n hi
  have m := nb_limit g (size_erased n hi)
  omega

end SplitGrid

namespace SplitGrid
open Finset SplitTotal SplitNeighbor SplitBudget OP2807.Bridge
variable {S : Fam} {U V X Y Z : Set10} {a b i j k l : Fin 10}

def square (S : Fam) (U : Set10) := (child S U).filter fun i => (row S U i).card = 2

lemma mem_sq : i ∈ square S U ↔ i ∈ child S U ∧ (row S U i).card = 2 := mem_filter

lemma sq_sub : square S U ⊆ child S U := filter_subset _ _
lemma sq_in (m : i ∈ square S U) : i ∈ U := (mem_child.mp (sq_sub m)).1
lemma sq_deg (m : i ∈ square S U) : 2 ≤ (row S U i).card := (mem_sq.mp m).2.ge

lemma five_comp (n : U.card = 5) : (Uᶜ).card = 5 := by simp [card_compl,n]

lemma upper_square (g : Good S) (m : k ∈ square S Uᶜ) :
    (square S U).card ≤ 2 := by
  have u : square S U ⊆ row S Uᶜ k := by
    intro i hi
    exact symm_row (sq_in hi) (cross g.ok (sq_in hi) (sq_in m) (sq_deg hi) (sq_deg m))
  exact (card_le_card u).trans (mem_sq.mp m).2.le

lemma sq_balance (g : Good S) (n : U.card = 5) :
    (square S U).card + (square S Uᶜ).card ≤ 4 ∧
    (4 ≤ (square S U).card + (square S Uᶜ).card →
      (square S U).card = 2 ∧ (square S Uᶜ).card = 2) := by
  have x := (card_le_card (sq_sub (S := S))).trans (child_limit g n)
  have y := (card_le_card (sq_sub (S := S))).trans (child_limit g (five_comp n))
  by_cases a : (square S U).Nonempty
  · by_cases b : (square S Uᶜ).Nonempty
    · obtain ⟨i,hi⟩ := a
      obtain ⟨j,hj⟩ := b
      have a' := upper_square g hj
      have b' := upper_square (U := Uᶜ) g (show i ∈ square S Uᶜᶜ by simpa using hi)
      omega
    rw [not_nonempty_iff_eq_empty.mp b,card_empty]; omega
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]; omega

lemma via (n : U.card = 5) (m : X ∈ down (rank S 4) (nbr S) (orient U)) :
    (∃ i ∈ child S U, X = U.erase i) ∨ (∃ i ∈ child S Uᶜ, X = (Uᶜ).erase i) := by
  obtain ⟨h,m⟩ := mem_filter.mp m
  obtain ⟨u,d⟩ := mem_rank.mp h
  obtain ⟨V,v,e⟩ := mem_image.mp m
  obtain ⟨_,f,j⟩ := mem_up.mp v
  obtain ⟨i,hi,_,_,z⟩ := one_more f j
  have c : i ∈ child S V := mem_child.mpr ⟨hi,by rwa [← z]⟩
  rcases ori_eq e with rfl|rfl'
  · exact Or.inl ⟨_,c,z⟩
  · rw [rfl'] at c z
    exact Or.inr ⟨_,c,z⟩

lemma full_via (g : Good S) (s : U ∈ S) (n : U.card = 5) (m : i ∈ child S U)
    (h : (nbr S (U.erase i)).card = 3) : i ∈ square S U := by
  rw [row_count g s n (mem_child.mp m).1] at h
  exact mem_sq.mpr ⟨m,by omega⟩

lemma down_cap (g : Good S) (s : U ∈ S) (n : U.card = 5) :
    (down (rank S 4) (nbr S) (orient U)).card ≤ 6 ∧
    ((down (rank S 4) (nbr S) (orient U)).filter (fun B => (nbr S B).card = 3)).card ≤
      (square S U).card + (square S Uᶜ).card := by
  let f (k : Fin 10) := U.erase k
  let v (k : Fin 10) := (Uᶜ).erase k
  have general (A B : Finset (Fin 10)) (D : Fam) (sub : D ⊆ A.image f ∪ B.image v) :
      D.card ≤ A.card + B.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  constructor
  · refine (general (child S U) (child S Uᶜ) _ ?_).trans
      (Nat.add_le_add (child_limit g n) (child_limit g (five_comp n)))
    intro X hx
    rcases via n hx with ⟨i,m,rfl⟩|⟨i,m,rfl⟩
    · exact mem_union.mpr (Or.inl (mem_image_of_mem _ m))
    · exact mem_union.mpr (Or.inr (mem_image_of_mem _ m))
  · apply general
    intro X hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rcases via n a with ⟨i,m,rfl⟩|⟨i,m,rfl⟩
    · exact mem_union.mpr (Or.inl (mem_image_of_mem _ (full_via g s n m b)))
    · exact mem_union.mpr (Or.inr (mem_image_of_mem _
        (full_via g ((g.sym _).mp s) (five_comp n) m b)))

end SplitGrid

namespace SplitGrid
open Finset SplitTotal SplitNeighbor SplitBudget OP2807.Bridge
variable {S : Fam} {U X Z : Set10} {i j k l u v : Fin 10}

lemma other (g : Good S) (s : U ∈ S) (n : U.card = 5) (m : i ∈ child S U)
    (d : (nbr S (U.erase i)).card = 2) (h : Z ∈ nbr S (U.erase i)) (z : Z ≠ orient U) :
    ∃ j ∈ row S U i, i ∉ square S U ∧ Z = orient (insert j (U.erase i)) := by
  have hi := (mem_child.mp m).1
  rw [row_count g s n hi] at d
  obtain ⟨V,w,e⟩ := mem_image.mp h
  obtain ⟨sv,sub,b⟩ := mem_up.mp w
  obtain ⟨j,_,nj,eq,_⟩ := one_more sub b
  have t : j ∈ extn S (U.erase i) := mem_extn.mpr ⟨nj,by rwa [← eq]⟩
  rw [row_eq g s hi,mem_insert] at t
  rcases t with t|t
  · rw [t,insert_erase hi] at eq
    exact (z (e.symm.trans (congrArg orient eq))).elim
  · refine ⟨j,t,fun u => ?_,e.symm.trans (congrArg orient eq)⟩
    have q := (mem_sq.mp u).2
    omega

lemma outside_high (g : Good S) (hi : i ∈ square S U) (hj : j ∈ square S U)
    (ij : i ≠ j) (hu : u ∈ U) (nu : u ∉ square S U) (hv : v ∈ row S U u) :
    v ∉ square S Uᶜ := by
  intro h
  have b := symm_row (sq_in hi) (cross g.ok (sq_in hi) (sq_in h) (sq_deg hi) (sq_deg h))
  have c := symm_row (sq_in hj) (cross g.ok (sq_in hj) (sq_in h) (sq_deg hj) (sq_deg h))
  exact full_row (mem_sq.mp h).2.le b c ij (ne_of_mem_of_not_mem hi nu).symm
    (ne_of_mem_of_not_mem hj nu).symm (symm_row hu hv)

lemma unturn (hi : i ∈ Uᶜ) (hj : j ∈ U) :
    orient (insert j ((Uᶜ).erase i)) = orient (insert i (U.erase j)) := by
  have iz := mem_compl.mp hi
  have e : insert j ((Uᶜ).erase i) = (insert i (U.erase j))ᶜ := by
    ext t
    simp only [mem_insert,mem_erase,mem_compl]
    grind
  rw [e,flip]

lemma represent (g : Good S) (s : U ∈ S) (n : U.card = 5)
    (hi : i ∈ square S U) (hj : j ∈ square S U) (ij : i ≠ j)
    (hk : k ∈ square S Uᶜ) (hl : l ∈ square S Uᶜ) (kl : k ≠ l)
    (hz : Z ∈ partners (rank S 4) (halves S) (nbr S) (orient U)) :
    ∃ u ∈ U, u ≠ i ∧ u ≠ j ∧
      ∃ v ∈ row S U u, v ≠ k ∧ v ≠ l ∧ Z = orient (insert v (U.erase u)) := by
  obtain ⟨_,ne,X,m,d,t⟩ := mem_filter.mp hz
  rcases via n m with ⟨a,b,rfl⟩|⟨a,b,rfl⟩
  · obtain ⟨v,hv,na,e⟩ := other g s n b d t ne
    have ha := (mem_child.mp b).1
    have nv := outside_high g hi hj ij ha na hv
    exact ⟨a,ha,(ne_of_mem_of_not_mem hi na).symm,(ne_of_mem_of_not_mem hj na).symm,
      v,hv,(ne_of_mem_of_not_mem hk nv).symm,(ne_of_mem_of_not_mem hl nv).symm,e⟩
  · obtain ⟨u,hu,na,e⟩ := other g ((g.sym _).mp s) (five_comp n) b d t
      (by rw [flip]; exact ne)
    have ha := (mem_child.mp b).1
    have nu := outside_high g hk hl kl ha na hu
    have hu' := symm_row ha hu
    rw [compl_compl] at nu hu'
    have m : u ∈ U := by simpa using (mem_row.mp hu).1
    exact ⟨u,m,(ne_of_mem_of_not_mem hi nu).symm,(ne_of_mem_of_not_mem hj nu).symm,
      a,hu',(ne_of_mem_of_not_mem hk na).symm,(ne_of_mem_of_not_mem hl na).symm,
      e.trans (unturn ha m)⟩

lemma grid_caps (g : Good S) (hy : U ∈ halves S) :
    (down (rank S 4) (nbr S) U).card ≤ 6 ∧
    ((down (rank S 4) (nbr S) U).filter (fun X => (nbr S X).card = 3)).card ≤ 4 ∧
    (((down (rank S 4) (nbr S) U).filter (fun X => (nbr S X).card = 3)).card = 4 →
      (partners (rank S 4) (halves S) (nbr S) U).card ≤ 1) := by
  obtain ⟨m,r⟩ := mem_filter.mp hy
  obtain ⟨s,n⟩ := mem_rank.mp m
  have e : orient U = U := if_neg r
  obtain ⟨u,v⟩ := down_cap g s n
  rw [e] at u v
  obtain ⟨w,f⟩ := sq_balance g n
  refine ⟨u,v.trans w,?_⟩
  intro full
  obtain ⟨a,b⟩ := f (full ▸ v)
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (square S U).card by omega)
  obtain ⟨k,hk,l,hl,kl⟩ := one_lt_card.mp (show 1 < (square S Uᶜ).card by omega)
  rw [← e] -- only the final argument is U
  apply card_le_one.mpr
  intro V hv W hw
  obtain ⟨x,hx,xi,xj,y,hy,yk,yl,rfl⟩ := represent g s n hi hj ij hk hl kl hv
  obtain ⟨z,hz,zi,zj,t,ht,tk,tl,rfl⟩ := represent g s n hi hj ij hk hl kl hw
  obtain ⟨rfl,rfl⟩ := SplitNeighbor.unique g.ok (sq_in hi) (sq_in hj) (sq_in hk) (sq_in hl)
    (sq_deg hi) (sq_deg hj) (sq_deg hk) (sq_deg hl) n ij kl
    (row_lim g s n) (row_lim g ((g.sym _).mp s) (five_comp n))
    hx xi xj hy yk yl hz zi zj ht tk tl
  rfl
end SplitGrid

namespace SplitGrid
open Finset SplitPuncture SplitTotal SplitNeighbor SplitBudget
variable {S : Fam} {U X Y : Set10} {p r i j : Fin 10}
set_option maxHeartbeats 1000000

def cut (S : Fam) (r : Fin 10) := S.filter fun U => r ∉ U

lemma cut_ok (g : Good S) (r : Fin 10) : split_sides_two_weakly_compatible (cut S r) := by
  rintro ⟨x,y,Q,u,v,w,e,t⟩
  apply g.ok
  refine ⟨x,y,Q,u,v,w,e,?_⟩
  intro i hi
  obtain ⟨A,m,a,b⟩ := t i hi
  exact ⟨A,(mem_filter.mp m).1,a,b⟩

lemma cut_side (g : Good S) (r : Fin 10) (m : U ∈ S) : OP2807.Bridge.Side (cut S r) U := by
  by_cases b : r ∈ U
  · exact Or.inr (mem_filter.mpr ⟨(g.sym U).mp m,by simp [b]⟩)
  exact Or.inl (mem_filter.mpr ⟨m,b⟩)

lemma half_cost (g : Good S) (pr : p ≠ r) (big : 50 ≤ (face S p).card) :
    25 ≤ (face (cut S r) p).card := by
  let D := face (cut S r) p
  let f := fun A : Set10 => (insert p A)ᶜ
  have sub : face S p ⊆ D ∪ D.image f := by
    intro B hb
    obtain ⟨b,n,i⟩ := mem_face.mp hb
    by_cases e : r ∈ B
    · have q : insert p (insert p B)ᶜ = Bᶜ := by
        ext k
        by_cases t : k = p <;> simp [t,n]
      have w : (insert p B)ᶜ ∈ D := by
        apply mem_face.mpr
        rw [q]
        exact ⟨mem_filter.mpr ⟨(g.sym _).mp i,by simp [e]⟩,by simp,
          mem_filter.mpr ⟨(g.sym _).mp b,by simp [e]⟩⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,w,by dsimp [f]; rw [q,compl_compl]⟩))
    exact mem_union.mpr (Or.inl (mem_face.mpr
      ⟨mem_filter.mpr ⟨b,e⟩,n,mem_filter.mpr ⟨i,by simp [e,pr.symm]⟩⟩))
  have x := big.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (s := D) (f := f)) D.card)))
  change 25 ≤ D.card
  omega

lemma child_four (g : Good S) (cost : ∀ x, 50 ≤ (face S x).card) (n : U.card = 4) :
    (child S U).card ≤ 2 := by
  by_contra! m
  obtain ⟨a,b,c,u,v,w,ab,ac,bc⟩ := two_lt_card_iff.mp m
  obtain ⟨ha,ua⟩ := mem_child.mp u
  obtain ⟨hb,ub⟩ := mem_child.mp v
  obtain ⟨hc,uc⟩ := mem_child.mp w
  have e : ({a,b,c} : Set10).card = 3 := by simp [ab,ac,bc]
  obtain ⟨p,hp,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Set10).card < U.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at nt
  have eq : ({p,a,b,c} : Set10) = U :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,ha,hb,hc])
      (by rw [n,card_insert_of_notMem (by simp [nt]),e])
  have qa : ({p,a,b} : Set10) = U.erase c := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qb : ({p,a,c} : Set10) = U.erase b := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qc : ({p,b,c} : Set10) = U.erase a := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have k := two_weakly_compatible_triangle_loss (cut S a) p a b c a (cut_ok g a)
    nt.1 (fun _ z => (mem_filter.mp z).2) (by simp [nt,ab,ac,bc])
    (cut_side g a (qa.symm ▸ uc)) (cut_side g a (qb.symm ▸ ub)) (cut_side g a (qc.symm ▸ ua))
  have t := half_cost g nt.1 (cost p)
  omega

lemma no_expensive (g : Good S) (hp : ∀ U : Set10, U.card ≤ 2 → U ∈ S) (sz : S.card = 208)
    (cost : ∀ x, 50 ≤ (face S x).card) : False := by
  have e₁ : e S 3 ≤ 3 * (rank S 3).card := by
    rw [mul_comm]
    apply SplitBudget.cap (f := fun U => (upper S U).card)
    intro U m
    rw [up_count]
    exact limit g (by rw [(mem_rank.mp m).2]; decide)
  have e₂ : e S 3 ≤ 2 * (rank S 4).card := by
    rw [SplitTotal.reverse,mul_comm]
    apply SplitBudget.cap (f := fun U => ((rank S 3).filter (fun A => A ⊆ U)).card)
    intro U m
    have n : U.card = 4 := (mem_rank.mp m).2
    have sub : (rank S 3).filter (fun A => A ⊆ U) ⊆ (child S U).image (fun i => U.erase i) := by
      intro A hA
      obtain ⟨k,z⟩ := mem_filter.mp hA
      obtain ⟨s,f⟩ := mem_rank.mp k
      obtain ⟨i,hi,_,_,rfl⟩ := one_more z (by omega)
      exact mem_image.mpr ⟨i,mem_child.mpr ⟨hi,s⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (child_four g cost n))
  have lim := SplitBudget.bound (Q := rank S 4) (P := halves S) (g := nbr S)
    (fun _ m => nb_sub g (mem_rank.mp m).2) (fun _ m => nb_limit g (mem_rank.mp m).2)
    (fun _ m => (grid_caps g m).1) (fun _ m => (grid_caps g m).2.1)
    (fun _ m _ z => (grid_caps g m).2.2 z) (SplitTotal.partition g.sym hp sz) e₁ e₂
  have he : (∑ X ∈ rank S 4, (nbr S X).card) = e S 4 :=
    sum_congr rfl (fun X m => nb_count S (mem_rank.mp m).2)
  rw [he] at lim
  exact lim.not_ge (SplitTotal.necessary g.sym cost)

end SplitGrid

theorem two_weakly_compatible_ten_edge_bound
    (S : Finset (Finset (Fin 10))) (sym : ∀ A, A ∈ S ↔ Aᶜ ∈ S)
    (ok : split_sides_two_weakly_compatible S)
    (hp : ∀ A : Finset (Fin 10), A.card ≤ 2 → A ∈ S) (sz : S.card = 208) :
    ¬ ∀ x, 50 ≤ (SplitPuncture.face S x).card := by
  exact SplitGrid.no_expensive ⟨sym,ok⟩ hp sz
