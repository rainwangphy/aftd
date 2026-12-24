import AFTD.Prelude

/-!
# condorcet_rank_avoidance_square

Topic: social_choice   Node: 9ab51cb96680

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/square.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. Conditional association in directed percolation is discussed in https://arxiv.org/abs/math/0408176 (Theorems 1.2 and 3.1).

Suppose B and L map finite subsets of the natural numbers to real numbers and both take value one on the empty set. On subsets of the first n indices B is positive and decreases weakly under inclusion. For every k below n and every S contained in Finset.range k assume RankSquare.Step B L k S. Then for every S contained in Finset.range n, 0.34 to the power of the cardinality of S is at most L S times the square of B S. Also for every such S of cardinality at most four, L S + 0.66 times (B S − L S) + 0.365 times (1 − B S) is at least 0.503.
-/

open Finset
namespace RankSquare

set_option maxHeartbeats 1500000 in
lemma price (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    0.34*x^2 ≤ ((0.635-0.295*x)*x^2+0.66*0.34^4)*(0.635+0.365*x)^2 := by
  apply sub_nonneg.mp
  rcases le_total x (1/2) with L|L
  · let y := 1/2-x
    have Y : 0 ≤ y := sub_nonneg.mpr L
    have eq : ((0.635-0.295*x)*x^2+0.66*0.34^4)*(0.635+0.365*x)^2-0.34*x^2 =
      44454636897/390625000000*y^5 + 61956462447/97656250000*y^4*x +
      46092572429/62500000000*y^3*x^2 + 383575981893/1562500000000*y^2*x^3 +
      55840773351/390625000000*y*x^4 + 234416344469/3125000000000*x^5 := by
        unfold y
        ring
    rw [eq]; positivity
  · let y := 1-x
    let z := x-1/2
    have Y : 0 ≤ y := sub_nonneg.mpr h1
    have Z : 0 ≤ z := sub_nonneg.mpr L
    have eq : ((0.635-0.295*x)*x^2+0.66*0.34^4)*(0.635+0.365*x)^2-0.34*x^2 =
      234416344469/3125000000000*y^5 + 948718628941/1562500000000*y^4*z +
      3284998124041/1562500000000*y^3*z^2 + 5165081117697/1562500000000*y^2*z^3 +
      4017490911/1953125000*y*z^4 + 2756193/9765625*z^5 := by
        unfold y z
        ring
    rw [eq]; positivity

lemma win (G H : ℝ) (hp : 0 < H) (mass : 0.34^4 ≤ G*H^2) :
    0.503 ≤ G+0.66*(H-G)+0.365*(1-H) := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  have a : 0 ≤ (H-0.312)^2*(0.295*H+0.04608) := by positivity
  linarith only [a,mass,hp]

lemma extend (A B C D E J : ℝ) (ha : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (le : C ≤ B)
    (eq : J = 0.635*B+0.365*C)
    (old : A ≤ D*B^2) (extra : A*0.34^4 ≤ E*C^2)
    (rem : ℝ) (avoid : rem*B ≤ D*C) :
    A*0.34 ≤ (0.635*D-0.295*rem+0.66*E)*J^2 := by
  let x := C / B
  have xp : 0 < x := div_pos hC hB
  have xu : x ≤ 1 := (div_le_one hB).mpr le
  have xb : x*B=C := div_mul_cancel₀ _ hB.ne'
  have j : J = (0.635+0.365*x)*B := by rw [eq]; rw [← xb]; ring
  have d : rem ≤ D*x := by
    apply le_of_mul_le_mul_right _ hB
    rw [mul_assoc,xb]
    exact avoid
  have cov : A*((0.635-0.295*x)*x^2+0.66*0.34^4) ≤
      (0.635*D-0.295*rem+0.66*E)*B^2*x^2 := by
    rw [← xb,mul_pow] at extra
    have v : 0 ≤ (0.635-0.295*x)*x^2 := mul_nonneg (by linarith only [xu]) (sq_nonneg x)
    linarith only [mul_le_mul_of_nonneg_right old v, extra,
      mul_le_mul_of_nonneg_right d (show 0 ≤ B^2*x^2 by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos xp 2)
  rw [j,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (price x xp.le xu) ha,
    mul_le_mul_of_nonneg_right cov (sq_nonneg (0.635+0.365*x))]

end RankSquare

open Finset
namespace RankSquare

def Step (B L : Finset ℕ → ℝ) (k : ℕ) (S : Finset ℕ) : Prop :=
  0.34 * (L S * B S^2) ≤ L (insert k S) * B (insert k S)^2 ∨
  ∃ C : Finset ℕ, C ⊆ range k ∧ C.card ≤ 4 ∧
    ∃ m : ℝ, m * B S ≤ L S * B (S ∪ C) ∧
      B (insert k S) = 0.635 * B S + 0.365 * B (S ∪ C) ∧
      L (insert k S) = 0.635 * L S - 0.295 * m + 0.66 * L (S ∪ C)

lemma size (S C : Finset ℕ) (h : C.card ≤ 4) :
    (0.34:ℝ)^S.card * 0.34^4 ≤ 0.34^(S ∪ C).card := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((card_union_le S C).trans (Nat.add_le_add_left h _))

lemma ind (n : ℕ) (B L : Finset ℕ → ℝ) (unit : B ∅ = 1 ∧ L ∅ = 1)
    (pos : ∀ S ⊆ range n, 0 < B S)
    (anti : ∀ U ⊆ range n, ∀ S ⊆ U, B U ≤ B S)
    (gate : ∀ k<n, ∀ S ⊆ range k, Step B L k S) :
    ∀ S ⊆ range n, 0.34^S.card ≤ L S * B S^2 := by
  induction n with
  | zero =>
    intro S hS
    have : S = ∅ := by simpa using hS
    rw [this,unit.1,unit.2]
    simp
  | succ n ih =>
    have h : range n ⊆ range (n+1) := range_mono (Nat.le_succ n)
    have A := ih (fun S sub => pos S (sub.trans h))
      (fun U sub => anti U (sub.trans h))
      (fun k hk => gate k (by omega))
    intro T hT
    rw [range_add_one] at hT
    by_cases hn : n ∈ T
    · let S := T.erase n
      have he : insert n S = T := insert_erase hn
      have hs : S ⊆ range n := by
        intro j hj
        exact (mem_insert.mp (hT (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      rw [← he,card_insert_of_notMem (show n ∉ S from notMem_erase _ _),pow_succ]
      rcases gate n (by omega) S hs with seed|⟨C,hc,sz,m,price,b,l⟩
      · rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left (A S hs) (by norm_num)).trans seed
      have u := union_subset hs hc
      rw [l]
      exact extend _ _ _ _ _ _ (by positivity) (pos S (hs.trans h)) (pos _ (u.trans h))
        (anti _ (u.trans h) S subset_union_left) b (A S hs)
        ((size S C sz).trans (A _ u)) m price
    · apply A
      intro j hj
      exact (mem_insert.mp (hT hj)).resolve_left (fun e => hn (e ▸ hj))

end RankSquare

theorem condorcet_rank_avoidance_square (n : ℕ) (B L : Finset ℕ → ℝ)
    (unit : B ∅ = 1 ∧ L ∅ = 1) (pos : ∀ S ⊆ range n, 0 < B S)
    (anti : ∀ U ⊆ range n, ∀ S ⊆ U, B U ≤ B S)
    (gate : ∀ k<n, ∀ S ⊆ range k, RankSquare.Step B L k S) :
    (∀ S ⊆ range n, 0.34^S.card ≤ L S * B S^2) ∧
    (∀ S ⊆ range n, S.card ≤ 4 →
      0.503 ≤ L S + 0.66*(B S-L S) + 0.365*(1-B S)) := by
  have H := RankSquare.ind n B L unit pos anti gate
  refine ⟨H,fun S hS h => RankSquare.win _ _ (pos S hS) ?_⟩
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (H S hS)
