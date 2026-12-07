import AFTD.Prelude
import AFTD.Kb.Tcs.OseSeparatedTwistedCubeCodeCardLe
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.Tcs.G

/-!
# ose_twisted_cube_one_strong_cover_entropy_bound

Topic: algorithms   Node: 89599b85eed9

Provenance: original. Related work: OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

Let n,T,k be natural numbers with 0<n. Let b map words Fin n → Bool to any metric space X and let U be a Fin k-indexed family of subsets of X. For every i, U i is one-strongly Euclidean in X, and for every word x there is some i with b x in U i. For all words x,y with T ≤ hammingDist x y, suppose dist(b x,b y)^2 equals their Hamming distance. For every x and coordinate i, suppose dist(b x,b (Function.update x i (!(x i)))) differs from one. Then 2^n ≤ k*(n+1)*sum(j in Finset.range(T+1), Nat.choose n j).
-/

namespace OSEProbe
private theorem ball_bound (n T : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter (fun y => hammingDist y x ≤ T)).card ≤
      ∑ j ∈ Finset.range (T+1), n.choose j := by
  classical
  let S := Finset.univ.filter (fun y => hammingDist y x ≤ T)
  let d (y : Fin n → Bool) := Finset.univ.filter (fun i => y i≠x i)
  let balls := (Finset.range (T+1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j)
  have inj : Function.Injective d := by
    intro y z h
    funext i
    have h' : i ∈ d y ↔ i ∈ d z := h ▸ Iff.rfl
    simp only [d,Finset.mem_filter,Finset.mem_univ,true_and] at h'
    cases e : x i <;> cases f : y i <;> cases g : z i <;> simp_all
  have hsub : S.image d ⊆ balls := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have hh := (Finset.mem_filter.mp hy).2
    exact Finset.mem_biUnion.mpr ⟨hammingDist y x,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  calc S.card = (S.image d).card := (Finset.card_image_of_injective _ inj).symm
       _ ≤ balls.card := Finset.card_le_card hsub
       _ ≤ _ := by
         dsimp [balls]
         simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using
           Finset.card_biUnion_le (s:=Finset.range (T+1)) (t:=fun j => (Finset.univ : Finset (Fin n)).powersetCard j)
end OSEProbe

theorem ose_twisted_cube_one_strong_cover_entropy_bound {n T k : ℕ} (hn : 0<n)
    {X : Type*} [MetricSpace X] (b : (Fin n → Bool) → X) (U : Fin k → Set X)
    (hU : ∀ i,IsOneStronglyEuclidean (U i)) (hcov : ∀ x,∃ i,b x ∈ U i)
    (hlong : ∀ x y, T≤hammingDist x y → dist (b x) (b y)^2=(hammingDist x y:ℝ))
    (hshort : ∀ x (i : Fin n), dist (b x) (b (Function.update x i (!(x i)))) ≠ 1) :
    2^n ≤ k*(n+1)*(∑ j ∈ Finset.range (T+1), n.choose j) := by
  classical
  let W := Fin n → Bool
  let S (i : Fin k) := Finset.univ.filter (fun x : W => b x ∈ U i)
  let V := ∑ j ∈ Finset.range (T+1), n.choose j
  have hp (i : Fin k) : (S i).card ≤ (n+1)*V := by
    let sep (C : Finset W) := ∀ x ∈ C,∀ y ∈ C,x≠y → T<hammingDist x y
    let family := (S i).powerset.filter sep
    obtain ⟨C,hC,hmax⟩ := family.exists_max_image Finset.card (by
      refine ⟨∅,Finset.mem_filter.mpr ⟨by simp,?_⟩⟩; simp [sep])
    have hSC := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hsep := (Finset.mem_filter.mp hC).2
    have hc := ose_separated_twisted_cube_code_card_le hn b (U i) (hU i) C
      (fun x hx => (Finset.mem_filter.mp (hSC hx)).2) hsep hlong hshort
    let ball (z : W) := Finset.univ.filter (fun x => hammingDist x z ≤ T)
    have hcover : S i ⊆ C.biUnion ball := by
      intro x hx
      by_contra h
      have hfar (z : W) (hz : z ∈ C) : T<hammingDist x z := by
        by_contra! he
        exact h (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)
      have hnew : x ∉ C := by intro e; simpa using hfar x e
      have hsup : insert x C ∈ family := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hSC),?_⟩
        intro p hp q hq hne
        rcases Finset.mem_insert.mp hp with rfl|hpC
        · rcases Finset.mem_insert.mp hq with rfl|hq
          · exact (hne rfl).elim
          · exact hfar _ hq
        · rcases Finset.mem_insert.mp hq with rfl|hq
          · rw [hammingDist_comm]; exact hfar _ hpC
          · exact hsep _ hpC _ hq hne
      have hle := hmax _ hsup
      rw [Finset.card_insert_of_notMem hnew] at hle; omega
    calc (S i).card ≤ (C.biUnion ball).card := Finset.card_le_card hcover
         _ ≤ ∑ z ∈ C,(ball z).card := Finset.card_biUnion_le
         _ ≤ ∑ _ ∈ C,V := Finset.sum_le_sum (fun z _ => OSEProbe.ball_bound n T z)
         _ = C.card*V := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ hc
  have htot : (Finset.univ : Finset W) ⊆ Finset.univ.biUnion S := by
    intro x _
    obtain ⟨i,hi⟩ := hcov x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc 2^n = (Finset.univ : Finset W).card := by simp [W]
       _ ≤ _ := Finset.card_le_card htot
       _ ≤ ∑ i,(S i).card := Finset.card_biUnion_le
       _ ≤ ∑ _ : Fin k,(n+1)*V := Finset.sum_le_sum (fun i _ => hp i)
       _ = _ := by simp [V,Nat.mul_assoc]
