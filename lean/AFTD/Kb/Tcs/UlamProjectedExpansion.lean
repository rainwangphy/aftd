import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_projected_expansion

Topic: combinatorics   Node: 0fc5d28425cc

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let 3 ≤ t ≤ Q.card for a pool Q in Fin n. Let A,B be natural numbers, F a family satisfying UBound.Anti F (n−t), and P a family closed under the relative order on Q, meaning that b in P and UBound.Same c b Q imply c in P. Suppose for every X ⊆ F ∖ P there exists Y ⊆ P satisfying both conditions. For each b in Y some a in X has Q.card < UBound.dist a b Q + t. Also A times the number of distinct relative orders of Q in X is at most B times the number in Y. Then A times the cardinality of F ∖ P is at most B times the cardinality of P ∖ F. Count orders by taking the cardinality of the image under the function sending a to UPoint.read a Q.
-/

open UBound UPoint Finset
set_option maxHeartbeats 1050000

theorem ulam_projected_expansion {n t A B : ℕ} (ht : 3 ≤ t) (Q : Pool n)
    (tq : t ≤ Q.card) (F P : Fam n) (ha : Anti F (n-t))
    (closed : ∀ b ∈ P, ∀ c : Word n, Same c b Q → c ∈ P)
    (expand : ∀ X ⊆ F \ P, ∃ Y ⊆ P,
      (∀ b ∈ Y, ∃ a ∈ X, Q.card < UBound.dist a b Q + t) ∧
      A * (X.image (fun a => UPoint.read a Q)).card ≤
      B * (Y.image (fun a => UPoint.read a Q)).card) :
    A * (F \ P).card ≤ B * (P \ F).card := by
  classical
  let L := n.descFactorial (n-Q.card)
  let key (a : Word n) := UPoint.read a Q
  let slice (K : Fam n) (v : List (Fin n)) := K.filter fun c => key c = v
  have same (K : Fam n) (b c) (hc : c ∈ slice K (key b)) : Same c b Q :=
    same_read (mem_filter.mp hc).2
  have exactSize (b : Word n) : (slice univ (key b)).card = L := by
    have eq : slice univ (key b) = cylinder b (univ \ Q) := by
      ext c
      rw [mem_cylinder,Finset.sdiff_sdiff_eq_self (subset_univ Q)]
      exact ⟨same _ b c,fun co => mem_filter.mpr ⟨mem_univ _,read_same co⟩⟩
    rw [eq,card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have cap (K : Fam n) (b : Word n) : (slice K (key b)).card ≤ L :=
    (card_le_card (filter_subset_filter _ (subset_univ K))).trans_eq (exactSize b)
  let layer (K : Fam n) (i : ℕ) := K.filter (fun a => i < (slice K (key a)).card)
  have count (K : Fam n) : (∑ i ∈ range L, ((layer K i).image key).card) = K.card := by
    have eq (i : ℕ) : (layer K i).image key =
        (K.image key).filter fun v => i < (slice K v).card := by
      ext v
      simp only [layer,mem_image,mem_filter]
      constructor
      · rintro ⟨a,⟨ak,h⟩,rfl⟩
        exact ⟨⟨a,ak,rfl⟩,h⟩
      rintro ⟨⟨a,ak,rfl⟩,h⟩
      exact ⟨a,⟨ak,h⟩,rfl⟩
    simp only [eq,card_filter]
    rw [sum_comm]
    have maps : Set.MapsTo key ↑K ↑(K.image key) := fun a ha => mem_image_of_mem _ ha
    refine Eq.trans ?_ (card_eq_sum_card_fiberwise maps).symm
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    have cut : (range L).filter (fun i => i < (slice K (key a)).card) =
        range (slice K (key a)).card := by
      ext i
      simp only [mem_filter,mem_range]
      exact ⟨fun h => h.2,fun h => ⟨h.trans_le (cap K a),h⟩⟩
    rw [← card_filter,cut,card_range]
  have tn : t ≤ n := tq.trans (by simpa using card_le_univ Q)
  have pay (b : Word n) (bp : b ∈ P) (a : Word n) (af : a ∈ F \ P)
      (bad : Q.card < UBound.dist a b Q + t) :
      (slice (F \ P) (key a)).card ≤ (slice (P \ F) (key b)).card := by
    let G := slice (F \ P) (key a)
    let H := slice F (key b)
    have ne : G.Nonempty := ⟨a,mem_filter.mpr ⟨af,rfl⟩⟩
    have miss : slice (P \ F) (key b) = slice univ (key b) \ H := by
      ext c
      constructor
      · intro h
        obtain ⟨hm,k⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,k⟩,fun hc =>
          (mem_sdiff.mp hm).2 (mem_filter.mp hc).1⟩
      intro h
      obtain ⟨hu,nh⟩ := mem_sdiff.mp h
      have k := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨closed b bp c (same _ b c hu),
        fun hf => nh (mem_filter.mpr ⟨hf,k⟩)⟩,k⟩
    have sub : H ⊆ slice univ (key b) := filter_subset_filter _ (subset_univ _)
    rw [miss,card_sdiff_of_subset sub,exactSize]
    by_cases live : H.Nonempty
    · have l := ulam_cross_extension_deficit Q ht tq a b bad G H ne live
        (same _ a) (same _ b) (by
          intro c hc d hd
          have r := ha c (mem_sdiff.mp (mem_filter.mp hc).1).1 d (mem_filter.mp hd).1
          rwa [Nat.sub_sub_self tn] at r)
      have p : 0 < (t-1)^(n-Q.card) := Nat.pow_pos (by omega)
      change G.card ≤ L-H.card
      unfold L
      omega
    rw [not_nonempty_iff_eq_empty.mp live,card_empty,Nat.sub_zero]
    exact cap _ _
  rw [← count (F \ P),← count (P \ F),mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨Y,yp,adj,more⟩ := expand (layer (F \ P) i) (filter_subset _ _)
  apply more.trans
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro v hv
  obtain ⟨b,by',rfl⟩ := mem_image.mp hv
  obtain ⟨a,hx,bad⟩ := adj b by'
  obtain ⟨af,high⟩ := mem_filter.mp hx
  have huge := high.trans_le (pay b (yp by') a af bad)
  obtain ⟨c,hc⟩ := card_pos.mp ((Nat.zero_le _).trans_lt huge)
  obtain ⟨cf,eq⟩ := mem_filter.mp hc
  exact mem_image.mpr ⟨c,mem_filter.mpr ⟨cf,by rwa [eq]⟩,eq⟩
