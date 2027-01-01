import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_three_regular_reduction

Topic: combinatorics   Node: 5c65a8b5677b

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_anticode_conjecture, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_anticode_conjecture/bounded.md and regular.md. Finite regularity implication. Uses the projection of ulam_shared_supports. This does not assume any two-slice estimate as a fact.

Suppose for every positive C and every fixed number of anchors the two-slice implication USlim.Two holds with some cutoff K. Then for each k positive there is m at least three such that for every n at least m, every family of permutations on n labels with every pair sharing an ordered triple has a subfamily missing at most n!/k members in which every pair shares an ordered triple among the same m designated labels. USlim.Two tests slices of density at least 1/C, requiring a cross pair without an ordered triple when the anchor orders have none and both slices have small correlation with signed order tests on at most K additional labels. USlim.Flat uses an integer constant prediction at scale 200 C³, with total signed residual bounded by C times slice size.
-/

set_option maxHeartbeats 1600000
namespace USlim
open UBound Finset
noncomputable section
open scoped Classical

variable {n : ℕ}
def Holds (m k : ℕ) : Prop :=
  ∀ n : ℕ, m ≤ n → ∀ F : Fam n, Anti F (n-3) →
    ∃ (S : Pool n) (G : Fam n), S.card = m ∧ G ⊆ F ∧
      (∀ f ∈ G, ∀ g ∈ G, UBound.dist f g S + 3 ≤ S.card) ∧
      k*(F.card-G.card) ≤ n.factorial

def Close (F : Fam n) (k d : ℕ) : Prop :=
  ∃ (V : Pool n) (b : Word n) (G : Fam n), V.card = 3 ∧ G ⊆ F ∧
    (∀ g ∈ G, Same g b V) ∧ k*(F.card-G.card) ≤ d*n.factorial

def Check (m k : ℕ) : Prop :=
  ∀ A : Fam m, Anti A (m-3) →
    k*m.descFactorial (m-3) ≤ k*A.card + m.factorial → Close A k 1

def Rigid (k : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ F : Fam n, Anti F (n-3) →
    n.descFactorial (n-3) ≤ F.card → Close F k 2 →
    ∃ (Q : Pool n) (v : Word n), Q.card = n-3 ∧ F = cylinder v Q

def scale (C : ℕ) : ℤ := 200*C^3

def value (C : ℕ) (F : Fam n) (x : Word n) : ℤ :=
  if x ∈ F then scale C else 0

def sees (S : Pool n) (v : Word n → ℤ) : Prop :=
  ∀ a b, Same a b S → v a = v b

def Flat (C K : ℕ) (S : Pool n) (B F : Fam n) : Prop :=
  ∃ r : ℤ, ∀ T : Pool n, T.card ≤ K → ∀ w : Word n → ℤ, sees (S ∪ T) w →
    (∀ x, |w x| ≤ 1) →
    (∑ x ∈ B, (value C F x - r)*w x) ≤ (C:ℤ)*B.card

def slice (S : Pool n) (a : Word n) : Fam n := cylinder a (univ \ S)

def Two (C m K : ℕ) : Prop :=
  ∀ n : ℕ, K ≤ n → ∀ S : Pool n, S.card = m → ∀ a b : Word n,
    S.card < UBound.dist a b S + 3 →
    ∀ F G : Fam n, (slice S a).card ≤ C*(F ∩ slice S a).card →
    (slice S b).card ≤ C*(G ∩ slice S b).card →
    Flat C K S (slice S a) F → Flat C K S (slice S b) G →
    ∃ x ∈ F ∩ slice S a, ∃ y ∈ G ∩ slice S b, ulam_lcs n x y ≤ 2

def loss (C : ℕ) (F : Fam n) (q : Word n → ℤ) (x : Word n) : ℤ :=
  (value C F x - q x)^2

def Good (C K : ℕ) (S : Pool n) (F : Fam n) (x : Word n) : Prop :=
  (slice S x).card ≤ C*(F ∩ slice S x).card ∧ Flat C K S (slice S x) F

def omitMass (C K : ℕ) (S : Pool n) (F : Fam n) (x : Word n) : ℤ :=
  if x ∈ F ∧ ¬Good C K S F x then 1 else 0

lemma slice_mem {a x : Word n} {S : Pool n} :
    x ∈ slice S a ↔ Same x a S := by
  simp [slice, mem_cylinder]

private lemma upd_slice_eq {a x : Word n} {S : Pool n} (hx : x ∈ slice S a) :
    slice S x = slice S a := by
  ext y
  rw [slice_mem, slice_mem]
  exact ⟨fun h => h.trans (slice_mem.mp hx), fun h => h.trans (slice_mem.mp hx).symm⟩

lemma update_one (C K : ℕ) (F : Fam n) (S : Pool n) (q : Word n → ℤ)
    (hq : sees S q) (a : Word n) :
    ∃ (T : Pool n) (v : Word n → ℤ), T.card ≤ K ∧ sees (S ∪ T) v ∧
      (∑ x ∈ slice S a, (loss C F v x + (C:ℤ)*omitMass C K S F x)) ≤
        ∑ x ∈ slice S a, (loss C F q x + 1) := by
  by_cases ok : Flat C K S (slice S a) F
  · refine ⟨∅,q,by simp,by simpa using hq,?_⟩
    by_cases dense : (slice S a).card ≤ C*(F ∩ slice S a).card
    · refine sum_le_sum fun x hx => ?_
      have good : Good C K S F x := by
        unfold Good
        rw [upd_slice_eq hx]
        exact ⟨dense,ok⟩
      simp [omitMass, good]
    · have charge (x : Word n) (_hx : x ∈ slice S a) :
          (C:ℤ)*omitMass C K S F x ≤ if x ∈ F then (C:ℤ) else 0 := by
        by_cases hx : x ∈ F <;> by_cases hg : Good C K S F x <;>
          simp [omitMass, hx, hg]
      have inter : (slice S a).filter (fun x => x ∈ F) = F ∩ slice S a := by
        ext x
        simp [and_comm]
      rw [sum_add_distrib, sum_add_distrib]
      refine add_le_add le_rfl ((sum_le_sum charge).trans ?_)
      rw [← sum_filter, inter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [mul_comm]
      exact_mod_cast (lt_of_not_ge dense).le
  · unfold Flat at ok
    push Not at ok
    obtain ⟨T,tk,w,hw,wb,hit⟩ := ok (q a)
    let v := fun x => q x + w x
    refine ⟨T,v,tk,?_,?_⟩
    · intro x y xy
      unfold v
      rw [hq x y (xy.mono subset_union_left), hw x y xy]
    · have per (x : Word n) (hx : x ∈ slice S a) :
          loss C F v x + (C:ℤ)*omitMass C K S F x ≤
            (loss C F q x + 1) + (C:ℤ) - 2*((value C F x - q a)*w x) := by
        have fee : (C:ℤ)*omitMass C K S F x ≤ (C:ℤ) := by
          unfold omitMass
          split <;> simp
        have wh := abs_le.mp (wb x)
        have sq : w x ^ 2 ≤ 1 := by nlinarith only [wh.1,wh.2]
        unfold loss v
        rw [hq x a (slice_mem.mp hx)]
        linarith only [sq, fee]
      refine (sum_le_sum per).trans ?_
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      have nn : 0 ≤ (C:ℤ)*(slice S a).card := by positivity
      linarith only [hit, nn]


lemma update_all (C K : ℕ) (F : Fam n) (S : Pool n) (q : Word n → ℤ)
    (hq : sees S q) :
    ∃ (U : Pool n) (v : Word n → ℤ), U.card ≤ S.card + S.card.factorial*K ∧
      sees U v ∧ (∑ x, loss C F v x) + (C:ℤ)*(∑ x, omitMass C K S F x) ≤
        (∑ x, loss C F q x) + n.factorial := by
  obtain ⟨u, e, inside, rel, _, _, onto⟩ := ULocal.project S rfl
  have full : univ.image e = S := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
  have code (x y : Word n) : u x = u y ↔ Same x y S := by
    have h := rel x y univ
    rw [full] at h
    constructor
    · intro eq
      apply h.mp
      rw [eq]
      exact Same.refl _ _
    · intro sm
      exact UBound.fill (u x) (u y) ∅ (by simpa using h.mpr sm) (by simp)
  choose a ha using onto
  have fiber (b : Word S.card) :
      (univ : Fam n).filter (fun x => u x = b) = slice S (a b) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, slice_mem, ← code, ha]
  choose T w hT hw step using fun b : Word S.card => update_one C K F S q hq (a b)
  let U := S ∪ univ.biUnion T
  let v := fun x => w (u x) x
  refine ⟨U, v, ?_, ?_, ?_⟩
  · have cnt : (univ.biUnion T).card ≤ S.card.factorial * K := by
      calc
        _ ≤ ∑ b, (T b).card := card_biUnion_le
        _ ≤ ∑ _b : Word S.card, K := sum_le_sum fun b _ => hT b
        _ = _ := by
          simp only [sum_const, card_univ, Word, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul]
    exact (card_union_le S _).trans (Nat.add_le_add le_rfl cnt)
  · intro x y hxy
    have eq := (code x y).mpr (hxy.mono subset_union_left)
    change w (u x) x = w (u y) y
    rw [eq]
    apply hw (u y) x y
    apply hxy.mono
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union.mpr (Or.inl hi)
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨u y, mem_univ _, hi⟩))
  · let lhs := fun x => loss C F v x + (C:ℤ)*omitMass C K S F x
    let rhs := fun x => loss C F q x + 1
    have tot : (∑ x, lhs x) ≤ ∑ x, rhs x := by
      rw [← Finset.sum_fiberwise univ u lhs, ← Finset.sum_fiberwise univ u rhs]
      refine sum_le_sum fun b _ => ?_
      rw [fiber]
      refine le_trans ?_ (step b)
      refine le_of_eq (sum_congr rfl ?_)
      intro x hx
      have eq : u x = b := ((code x (a b)).mpr (slice_mem.mp hx)).trans (ha b)
      simp only [lhs, loss, v, eq]
    simp only [lhs, rhs, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Word, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at tot
    exact tot


lemma pad {S U : Pool n} (hu : S ⊆ U) (a b : Word n)
    (h : UBound.dist a b S + 3 ≤ S.card) :
    UBound.dist a b U + 3 ≤ U.card := by
  obtain ⟨D,_,d,hd⟩ := deletion a b S
  have ext : Same a b (U \ (D ∪ (U \ S))) := by
    apply hd.mono
    intro i hi
    obtain ⟨hi,no⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨?_,fun mem => no (mem_union_left _ mem)⟩
    by_contra hn
    exact no (mem_union_right _ (mem_sdiff.mpr ⟨hi,hn⟩))
  have t := (UBound.dist_le ext).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hu, d] at t
  have := card_le_card hu
  omega

lemma recurse {k : ℕ} (split : ∀ m, ∃ K, Two (2*k) m K) (r m : ℕ) :
    ∃ M : ℕ, 3 ≤ M ∧ m ≤ M ∧
      ∀ n : ℕ, M ≤ n → ∀ F : Fam n, Anti F (n-3) →
      ∀ S : Pool n, S.card ≤ m → ∀ q : Word n → ℤ, sees S q →
      (∑ x, loss (2*k) F q x) < (r:ℤ)*n.factorial →
        ∃ (W : Pool n) (G : Fam n), W.card = M ∧ G ⊆ F ∧
          (∀ a ∈ G, ∀ b ∈ G, UBound.dist a b W + 3 ≤ W.card) ∧
          k*(F.card-G.card) ≤ n.factorial := by
  induction r generalizing m with
  | zero =>
    refine ⟨max 3 m,le_max_left _ _,le_max_right _ _,?_⟩
    intro n _ F _ S _ q _ h
    have hn : 0 ≤ ∑ x, loss (2*k) F q x := sum_nonneg fun _ _ => sq_nonneg _
    simp only [Nat.cast_zero,zero_mul] at h
    exact (not_lt_of_ge hn h).elim
  | succ r ih =>
    choose K hK using split
    let L := (range (m+1)).sup K
    let m' := m + m.factorial * L + L
    obtain ⟨M,hm,hM,use⟩ := ih m'
    have mM : m ≤ M := by unfold m' at hM; omega
    refine ⟨M,hm,mM,?_⟩
    intro n mn F anti S sm q hq h
    let C := 2*k
    let j := K S.card
    have jl : j ≤ L := le_sup (f:=K) (mem_range.mpr (by omega))
    have jn : j ≤ n := by unfold m' at hM; omega
    let G := F.filter (Good C j S F)
    have gf : G ⊆ F := filter_subset _ _
    by_cases small : k*(F.card - G.card) ≤ n.factorial
    · obtain ⟨W,sw,_,wc⟩ := exists_subsuperset_card_eq (subset_univ S)
        (sm.trans mM) (by rw [card_univ,Fintype.card_fin]; exact mn)
      refine ⟨W,G,wc,gf,?_,small⟩
      intro a ha b hb
      apply pad sw
      by_contra! bad
      have ag : Good C j S F a := (mem_filter.mp ha).2
      have bg : Good C j S F b := (mem_filter.mp hb).2
      obtain ⟨x,hx,y,hy,short⟩ := hK S.card n jn S rfl a b bad F F
        ag.1 bg.1 ag.2 bg.2
      have long := anti x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      omega
    obtain ⟨U,v,uc,hv,energy⟩ := update_all C j F S q hq
    have um : U.card ≤ m' := uc.trans
      ((Nat.add_le_add sm (Nat.mul_le_mul (Nat.factorial_le sm) jl)).trans (Nat.le_add_right _ _))
    refine use n mn F anti U um v hv ?_
    have omiteq : (∑ x, omitMass C j S F x) = ((F.card - G.card : ℕ) : ℤ) := by
      rw [← card_sdiff_of_subset gf]
      have eq : F \ G = univ.filter (fun x => x ∈ F ∧ ¬Good C j S F x) := by
        ext x
        simp [G]
        tauto
      rw [eq,card_filter]
      simp [omitMass]
    rw [omiteq] at energy
    have large : (n.factorial : ℤ) < k*((F.card - G.card : ℕ) : ℤ) := by
      exact_mod_cast (Nat.lt_of_not_ge small)
    dsimp only [C] at energy
    simp only [Nat.cast_mul, Nat.cast_ofNat] at energy
    rw [Nat.cast_succ] at h
    linarith only [large, energy, h]
end
end USlim
open USlim UBound Finset
open scoped Classical

theorem ulam_three_regular_reduction (split : ∀ C : ℕ, 0 < C → ∀ m, ∃ K, Two C m K) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 3 ≤ m ∧ Holds m k := by
  intro k hk
  let c := 2*k
  let b := 200*c^3
  obtain ⟨M,hM,_,rule⟩ := recurse (k:=k) (split c (by unfold c; omega)) (b^2+1) 0
  refine ⟨M,hM,?_⟩
  intro n mn F anti
  refine rule n mn F anti ∅ (by simp) (fun _ => 0) (fun _ _ _ => rfl) ?_
  have pt (x : Word n) : loss c F (fun _ => 0) x ≤ (b:ℤ)^2 := by
    simp only [loss, value, sub_zero]
    have eq : scale c = (b:ℤ) := by unfold scale b; push_cast; rfl
    rw [eq]
    split
    · exact le_rfl
    · simp
  have bound := sum_le_sum (s:=univ) (fun x _ => pt x)
  simp only [sum_const,card_univ,Word,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at bound
  change (∑ x, loss c F (fun _ => 0) x) < _
  push_cast
  have fn : (0:ℤ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  linarith only [bound,fn]
