import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_disjoint_gap_conflict

Topic: combinatorics   Node: 6ca1bbb32c30

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Let S be a pool of marks, a and b words with S.card+1 ≤ ulam_lcs n a b, i,j,k natural numbers with j+2 ≤ i or i+2 ≤ j, with k+2 ≤ i or i+2 ≤ k, and with j ≠ k. For all x outside S assume rk a S x equals i or j, rk b S x equals i or k, and if rk a S x = i then rk b S x ≠ i. Also for every x and y outside S with equal ranks against S in a and equal ranks against S in b assume pos a x < pos a y implies pos b y < pos b x. These hypotheses imply False.
-/

open UBound UPacket Finset
namespace UGapSplit
variable {n : ℕ} {S L : Pool n} {a b : Word n}

noncomputable def cell (S : Pool n) (a b : Word n) (x : Fin n) : ℕ × ℕ :=
  (rk a S x, rk b S x)

-- At most one matched ordinary label can occupy any cell.
lemma distinct (co : Same a b L)
    (rev : ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y → rk b S x = rk b S y →
      pos a x < pos a y → pos b y < pos b x) :
    Set.InjOn (cell S a b) (↑(L \ S) : Set (Fin n)) := by
  intro x hx y hy eq
  obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
  obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
  unfold cell at eq
  obtain ⟨ra,rb⟩ := Prod.mk.inj eq
  rcases lt_trichotomy (pos a x) (pos a y) with lt|e|lt
  · exact (((co x xl y yl).mp lt).asymm (rev x xs y ys ra rb lt)).elim
  · exact pos_inj a e
  exact (((co y yl x xl).mp lt).asymm (rev y ys x xs ra.symm rb.symm lt)).elim

lemma cost (co : Same a b L) {u v : ℕ}
    (hit : (u,v) ∈ (L \ S).image (cell S a b)) :
    u + (L ∩ S).card ≤ v + S.card ∧ v + (L ∩ S).card ≤ u + S.card := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp hit
  have xl := (mem_sdiff.mp hx).1
  unfold cell at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨match_rank co xl,match_rank co.symm xl⟩

-- The occupied cells of a common subsequence form a chain.
lemma chain (co : Same a b L) {u v p q : ℕ}
    (hx : (u,v) ∈ (L \ S).image (cell S a b))
    (hy : (p,q) ∈ (L \ S).image (cell S a b)) (lt : u < p) : v ≤ q := by
  obtain ⟨x,xl,xe⟩ := mem_image.mp hx
  obtain ⟨y,yl,ye⟩ := mem_image.mp hy
  unfold cell at xe ye
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj xe
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ye
  exact rk_mono ((co x (mem_sdiff.mp xl).1 y (mem_sdiff.mp yl).1).mp (pos_of_rk lt)).le

end UGapSplit

set_option maxHeartbeats 600000

theorem ulam_disjoint_gap_conflict {n : ℕ} {S : Pool n} {a b : Word n} {i j k : ℕ}
    (long : S.card+1 ≤ ulam_lcs n a b)
    (ji : j+2 ≤ i ∨ i+2 ≤ j) (ki : k+2 ≤ i ∨ i+2 ≤ k) (diff : j ≠ k)
    (first : ∀ x ∉ S, rk a S x = i ∨ rk a S x = j)
    (second : ∀ x ∉ S, rk b S x = i ∨ rk b S x = k)
    (dis : ∀ x ∉ S, rk a S x = i → rk b S x ≠ i)
    (rev : ∀ x ∉ S, ∀ y ∉ S, rk a S x = rk a S y → rk b S x = rk b S y →
      pos a x < pos a y → pos b y < pos b x) : False := by
  classical
  obtain ⟨D,sub,dc,same⟩ := deletion a b univ
  let L := (univ : Pool n) \ D
  have co : Same a b L := same
  have big : S.card + 1 ≤ L.card := by
    have lim : ulam_lcs n a b ≤ n := by
      apply Finset.sup_le
      intro T _
      simpa using card_le_univ T
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin,dc,dist_univ]
    omega
  let E := (L \ S).image (UGapSplit.cell S a b)
  have count : E.card + (L ∩ S).card = L.card := by
    unfold E
    rw [card_image_of_injOn (UGapSplit.distinct co rev),card_sdiff_add_card_inter]
  have le := card_le_card (show L ∩ S ⊆ S from inter_subset_right)
  have cover : E ⊆ {(i,k),(j,i),(j,k)} := by
    refine image_subset_iff.mpr fun x hx => ?_
    have xs := (mem_sdiff.mp hx).2
    rcases first x xs with h|h
    · have h' := (second x xs).resolve_left (dis x xs h)
      simp [UGapSplit.cell,h,h']
    rcases second x xs with h'|h' <;> simp [UGapSplit.cell,h,h']
  -- With at most two ordinary letters the two cells touching i are too far.
  have three : 3 ≤ E.card := by
    by_contra! small
    have onlyCell : E ⊆ {(j,k)} := by
      intro p hp
      have h := cover hp
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · have hcost := UGapSplit.cost co hp
        omega
      · have hcost := UGapSplit.cost co hp
        omega
      exact mem_singleton_self _
    have lim : E.card ≤ 1 := (card_le_card onlyCell).trans_eq (card_singleton _)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < E.card by omega)
    have e : p = (j,k) := mem_singleton.mp (onlyCell hp)
    subst p
    have hcost := UGapSplit.cost co hp
    omega
  have cap : ({(i,k),(j,i),(j,k)} : Finset (ℕ × ℕ)).card ≤ 3 := by
    have f := card_insert_le (i,k) ({(j,i),(j,k)} : Finset (ℕ × ℕ))
    have g := card_insert_le (j,i) ({(j,k)} : Finset (ℕ × ℕ))
    rw [card_singleton] at g
    omega
  have allCells : E = {(i,k),(j,i),(j,k)} := eq_of_subset_of_card_le cover (cap.trans three)
  have bound := (card_le_card cover).trans cap
  have left : (i,k) ∈ E := by rw [allCells]; simp
  have right : (j,i) ∈ E := by rw [allCells]; simp
  have other : (j,k) ∈ E := by rw [allCells]; simp
  -- Comparability puts j and k on opposite sides of i. The third cell
  -- would then require more omitted marks than the two available.
  have hcost := UGapSplit.cost co other
  rcases ji with h|h
  · have := UGapSplit.chain co right left (by omega)
    omega
  have := UGapSplit.chain co left right (by omega)
  omega
