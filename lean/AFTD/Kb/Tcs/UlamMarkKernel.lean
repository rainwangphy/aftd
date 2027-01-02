import AFTD.Prelude
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamOrderKernel
import AFTD.Kb.Tcs.UlamGeneratorProgram
import AFTD.Kb.Tcs.UlamSupportProjection
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_mark_kernel

Topic: combinatorics   Node: 26f96dce37a0

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/extremal-4048.md. Uses the ordered witness reduction of ulam_order_kernel and projection of layouts in ulam_project_layout_link.

Write L(F) for the maximum over sets S of t marks of the number of distinct layouts in F, where two permutations have the same layout if all labels outside S have identical positions. For each k there is B such that for every t≥3, the inequality (t+1)|F|≤t n!/t!+L(F) for all t-sharing families on t≤n≤t+B implies the same inequality for every t-sharing family F on n≥t satisfying the following condition. Each a∈F has a subset S of at most t+k labels such that F contains every permutation agreeing with a on the relative order of S. 
-/

set_option maxHeartbeats 1500000
open UBound Finset UChoice
namespace UChoice
variable {n m t : ℕ}

lemma project_cap (e : Fin m ↪ Fin n) (F : Fam n) :
    F.card ≤ n.descFactorial (n-m) * (F.image (UGapRestrict.proj e)).card := by
  classical
  let u := UGapRestrict.proj e
  have maps : Set.MapsTo u ↑F ↑(F.image u) := fun a ha => mem_image_of_mem _ ha
  calc
    _ = ∑ v ∈ F.image u, (F.filter fun a => u a = v).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _v ∈ F.image u, n.descFactorial (n-m) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨b,_,rfl⟩ := mem_image.mp hv
      let D := univ \ (univ.image e)
      have sub : (F.filter fun a => u a = u b) ⊆ cylinder b D := by
        intro a ha
        have co : Same a b (univ.image e) :=
          (UGapRestrict.same e univ a b).mp (by
            change Same (u a) (u b) univ
            rw [(mem_filter.mp ha).2]
            exact Same.refl _ _)
        exact mem_cylinder.mpr (by simpa [D] using co)
      have eq : D.card = n-m := by
        unfold D
        rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ e.injective,
          card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
      exact (card_le_card sub).trans (by rw [card_cylinder,eq])
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]

lemma project_pay (e : Fin m ↪ Fin n) (tm : t ≤ m)
    (F : Fam n) (J : Fam m) (hJ : F.image (UGapRestrict.proj e) = J)
    (test : (t+1)*J.card ≤ t*m.descFactorial (m-t) + occupied t J) :
    (t+1)*F.card ≤ t*n.descFactorial (n-t) + occupied t F := by
  classical
  have mn : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have tn := tm.trans mn
  let u := UGapRestrict.proj e
  obtain ⟨R,⟨rj,S,st,inj⟩,eq⟩ := realize tm J
  let G := F.filter (fun a => u a ∈ R)
  have gf : G ⊆ F := filter_subset _ _
  have sep : Witness t F G := by
    refine ⟨gf,S.image e,by rw [card_image_of_injective _ e.injective,st],?_⟩
    intro a ha b hb same
    have ab : u a = u b := inj _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
      (UGapRestrict.agree e S same)
    have co : Same a b (S.image e) := (UGapRestrict.same e S a b).mp (by
      change Same (u a) (u b) S
      rw [ab]
      exact Same.refl _ _)
    exact UGapSpin.Agree.fill same co
  have sub : (F \ G).image u ⊆ J \ R := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨af,ag⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨by rw [← hJ]; exact mem_image_of_mem _ af,
      fun v => ag (mem_filter.mpr ⟨af,v⟩)⟩
  let L := n.descFactorial (n-m)
  have f : F.card ≤ L * J.card := by rw [← hJ]; exact project_cap e F
  have g : (F \ G).card ≤ L * (J \ R).card :=
    (project_cap e _).trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have factors : n.descFactorial (n-t) = L*m.descFactorial (m-t) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos t)
    unfold L
    rw [UFold.factor tn,mul_left_comm,UFold.factor tm,mul_comm,UFold.factor mn]
  have reduced : t * J.card + (J \ R).card ≤ t*m.descFactorial (m-t) := by
    rw [card_sdiff_of_subset rj]
    have := card_le_card rj
    rw [Nat.succ_mul,← eq] at test
    omega
  have last := Nat.mul_le_mul_left L reduced
  rw [Nat.mul_add,mul_left_comm L t,mul_left_comm L t,← factors] at last
  have b := bound sep
  have q := (Nat.add_le_add (Nat.mul_le_mul_left t f) g).trans last
  have := card_le_card gf
  rw [card_sdiff_of_subset gf] at q
  rw [Nat.succ_mul]
  omega

end UChoice

theorem ulam_mark_kernel (k : ℕ) :
    ∃ B : ℕ, ∀ t : ℕ, 3 ≤ t →
      (∀ m, t ≤ m → m ≤ t+B → ∀ J : Fam m, Anti J (m-t) →
        (t+1)*J.card ≤ t*m.descFactorial (m-t) + occupied t J) →
      ∀ n, t ≤ n → ∀ F : Fam n, Anti F (n-t) →
        (∀ a ∈ F, ∃ S : Pool n, S.card ≤ t+k ∧
          ∀ b : Word n, Same b a S → b ∈ F) →
        (t+1)*F.card ≤ t*n.descFactorial (n-t) + occupied t F := by
  classical
  obtain ⟨B,thin⟩ := ulam_order_kernel k
  refine ⟨B,?_⟩
  intro t ht test n tn F anti gen
  rcases F.eq_empty_or_nonempty with empty | ⟨a,af⟩
  · simp [empty]
  choose! H size full using gen
  have hit (p) (pf : p ∈ F) : cylinder p (univ \ H p) ⊆ F := by
    intro b hb
    exact full p pf b (by simpa using mem_cylinder.mp hb)
  have meet (p) (pf : p ∈ F) (q) (qf : q ∈ F) : ∃ U ⊆ H p ∩ H q,
      t ≤ U.card ∧ Same p q U :=
    ulam_complete_order_meet (by omega) tn F anti _ _ _ _ (hit p pf) (hit q qf)
  obtain ⟨W,wc,allU⟩ := thin F H size meet
  have tw : t ≤ W.card := by
    obtain ⟨U,us,tu,_⟩ := allU a af a af
    exact tu.trans (card_le_card (us.trans inter_subset_right))
  let e : Fin W.card ↪ Fin n :=
    ⟨fun i => (W.orderIsoOfFin rfl i).val,
      fun _ _ h => (W.orderIsoOfFin rfl).injective (Subtype.ext h)⟩
  have inside (i) : e i ∈ W := (W.orderIsoOfFin rfl i).property
  have onto : univ.image e = W :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i)
      (by rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin])
  refine project_pay e tw F _ rfl (test W.card tw wc _ ?_)
  intro x hx y hy
  obtain ⟨p,pf,rfl⟩ := mem_image.mp hx
  obtain ⟨q,qf,rfl⟩ := mem_image.mp hy
  obtain ⟨U,us,tu,pq⟩ := allU _ pf _ qf
  have uw : U ⊆ W := us.trans inter_subset_right
  let T := univ.filter fun i => e i ∈ U
  have eq : T.image e = U := by
    refine Subset.antisymm (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show i ∈ univ.image e by rw [onto]; exact uw hi)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have tc : T.card = U.card := by rw [← eq,card_image_of_injective _ e.injective]
  rw [Nat.sub_sub_self tw]
  exact (tu.trans tc.ge).trans (UFold.long ((UGapRestrict.same e T p q).mpr (by rwa [eq])))
