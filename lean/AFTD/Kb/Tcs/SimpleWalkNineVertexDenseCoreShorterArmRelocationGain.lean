import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkArbitraryTwoPathIndexBlocks
import AFTD.Kb.Tcs.SimpleWalkPendantAllCoreLoadFormula
import AFTD.Kb.Tcs.SimpleWalkTwoPendantCoreSuperposition
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitNonnegative
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C

/-!
# simple_walk_nine_vertex_dense_core_shorter_arm_relocation_gain

Topic: graphs   Node: c36c43e6888f

Provenance: original. Related work: AFTD original question OP-3141, which predicts that for large n the maximizers of the hitting-time index among connected n-vertex graphs with n+24 edges are a 9-vertex 33-edge core with two pendant paths at one common core vertex. The question of the structure of maximizers is raised in arXiv:2611.34295, section 3; AFTD's simple_walk_rooted_splice_sharp_density_dichotomy compares two paths at one root with one joined path at that root, and does not move a path to another root.

There is a natural number N such that the following holds for every simple graph C on Fin 9 with decidable adjacency and exactly 33 edges (C.edgeFinset.card = 33), all vertices r and s of C with r ≠ s, and all natural numbers a and b with 1 ≤ a, a ≤ b and N ≤ a+b. Let B be tree_attach_pendant_path b C r, the graph C with a pendant path on b new vertices attached at r. Then the rational hitting-time index simple_walk_hitting_time_index of tree_attach_pendant_path a B (Sum.inr r), where a second pendant path on a new vertices is attached at the same core vertex r, is strictly smaller than the index of tree_attach_pendant_path a B (Sum.inr s), where that second path is attached at the other core vertex s instead. No connectivity hypothesis on C is assumed.
-/

namespace NineCoreRelocation
open Finset
open SplitArmBlocks (Depth Q Within baseBlock mixedBlock crossBlock)

theorem tri1 (x y : ℚ) : |x - y| ≤ |x| + |y| := by
  rcases abs_cases (x - y) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;>
    linarith [le_abs_self x, neg_abs_le x, le_abs_self y, neg_abs_le y]

theorem tri2 (x y : ℚ) : |y| - |x| ≤ |x - y| := by
  rcases abs_cases y with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;>
    linarith [le_abs_self (x-y), neg_abs_le (x-y), le_abs_self x, neg_abs_le x]

theorem tri3 (x y z : ℚ) : |x - z| - |y - z| ≤ |y - x| := by
  rcases abs_cases (x - z) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;>
    linarith [le_abs_self (y-z), neg_abs_le (y-z), le_abs_self (y-x), neg_abs_le (y-x)]

theorem base_le {p : ℕ} (M β : ℚ) (K DS DT : Fin p → Fin p → ℚ)
    (hDSK : ∀ u v, |DS u v| ≤ K u v) (hKβ : ∀ u v, K u v ≤ M*β/2) :
    baseBlock K DS - (p:ℚ)*p*(M*β)/4 ≤ baseBlock K DT := by
  have h : ∑ x : Fin p, ∑ y : Fin p, (K x y + |DS x y| - M*β/2) ≤
      ∑ x : Fin p, ∑ y : Fin p, (K x y + |DT x y|) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      linarith [abs_nonneg (DT x y), hDSK x y, hKβ x y]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold baseBlock
  linarith

theorem mixed_same_root {p : ℕ} (M β : ℚ) (K DS DT : Fin p → Fin p → ℚ) (r : Fin p) (a q : ℕ)
    (hdiff : ∀ v, |DT r v - DS r v| ≤ a*β) :
    mixedBlock M K DS r q - (q:ℚ)*p*(a*β) ≤ mixedBlock M K DT r q := by
  have h : ∑ i : Fin q, ∑ v : Fin p, (K r v + (M*Depth i.val + |DS r v - Q M q i.val|) - a*β) ≤
      ∑ i : Fin q, ∑ v : Fin p, (K r v + (M*Depth i.val + |DT r v - Q M q i.val|)) :=
    sum_le_sum fun i _ => sum_le_sum fun v _ => by
      linarith [tri3 (DS r v) (DT r v) (Q M q i.val), hdiff v]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold mixedBlock
  linarith

theorem mixed_move {p : ℕ} (M β : ℚ) (K DS DT : Fin p → Fin p → ℚ) (r s : Fin p) (q : ℕ)
    (hDSK : ∀ u v, |DS u v| ≤ K u v) (hDTK : ∀ u v, |DT u v| ≤ K u v)
    (hKβ : ∀ u v, K u v ≤ M*β/2) :
    mixedBlock M K DS r q - (q:ℚ)*p*(M*β) ≤ mixedBlock M K DT s q := by
  have h : ∑ i : Fin q, ∑ v : Fin p, (K r v + (M*Depth i.val + |DS r v - Q M q i.val|) - M*β) ≤
      ∑ i : Fin q, ∑ v : Fin p, (K s v + (M*Depth i.val + |DT s v - Q M q i.val|)) :=
    sum_le_sum fun i _ => sum_le_sum fun v _ => by
      linarith [tri1 (DS r v) (Q M q i.val), tri2 (DT s v) (Q M q i.val),
        hDSK r v, hDTK s v, hKβ r v]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold mixedBlock
  linarith

theorem cross_term (κ d x g : ℚ) (hg : g ≤ κ - d) (hs : 0 ≤ κ + d) :
    |x| + (if x ≤ 0 then g else 0) ≤ κ + |d + x| := by
  split_ifs with h
  · rw [abs_of_nonpos h]; linarith [neg_abs_le (d+x)]
  · rw [abs_of_pos (not_le.mp h)]; linarith [le_abs_self (d+x)]

theorem cross_ge {p : ℕ} (M g : ℚ) (K DS DT : Fin p → Fin p → ℚ) (r s : Fin p) (a b : ℕ)
    (hKr : K r r = 0) (hDSr : DS r r = 0) (hg : g ≤ K s r - DT s r) (hs : 0 ≤ K s r + DT s r) :
    crossBlock M K DS r r a b +
      ∑ i : Fin a, ∑ j : Fin b, (if Q M b j.val - Q M a i.val ≤ 0 then g else 0) ≤
    crossBlock M K DT s r a b := by
  unfold crossBlock
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [hKr, hDSr]
  have h := cross_term (K s r) (DT s r) (Q M b j.val - Q M a i.val) g hg hs
  have e : DT s r + Q M b j.val - Q M a i.val = DT s r + (Q M b j.val - Q M a i.val) := by ring
  have e' : (0:ℚ) + Q M b j.val - Q M a i.val = Q M b j.val - Q M a i.val := by ring
  rw [e, e']
  linarith

theorem gauss (a : ℕ) : ∑ i ∈ range a, ((i:ℚ)+1) = (a:ℚ)*(a+1)/2 := by
  induction a with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem claimA (M : ℚ) (a b i j : ℕ) (hM : M = 33 + a + b) (hji : j ≤ i) (hia : i < a)
    (hab : a ≤ b) : Q M b j - Q M a i ≤ 0 := by
  have e : Q M b j - Q M a i =
      -((((i:ℚ)-j)*(33 + ((b:ℚ)-a) + ((i:ℚ)+1) + ((j:ℚ)+1))) + 2*((j:ℚ)+1)*((b:ℚ)-a)) := by
    unfold Q Depth; push_cast; rw [hM]; ring
  have h1 : (0:ℚ) ≤ (i:ℚ)-j := by have : (j:ℚ) ≤ i := by exact_mod_cast hji
                                  linarith
  have h2 : (0:ℚ) ≤ (b:ℚ)-a := by have : (a:ℚ) ≤ b := by exact_mod_cast hab
                                  linarith
  have h3 : (0:ℚ) ≤ (i:ℚ) := by positivity
  have h4 : (0:ℚ) ≤ (j:ℚ) := by positivity
  have p1 := mul_nonneg h1 (show (0:ℚ) ≤ 33 + ((b:ℚ)-a) + ((i:ℚ)+1) + ((j:ℚ)+1) by linarith)
  have p2 := mul_nonneg (show (0:ℚ) ≤ 2*((j:ℚ)+1) by linarith) h2
  rw [e]; linarith

theorem claimB (M : ℚ) (a b e i j : ℕ) (hM : M = 33 + a + b) (hb : b = 4*a+44+e)
    (hij : i ≤ j) (hjk : j ≤ i + (a+11+e)) (hia : i < a) : Q M b j - Q M a i ≤ 0 := by
  have hbq : (b:ℚ) = 4*a+44+e := by exact_mod_cast hb
  have ee : Q M b j - Q M a i =
      -((((j:ℚ)-i)*((b:ℚ)-a-33-2*((i:ℚ)+1)-((j:ℚ)-i))) + 2*((b:ℚ)-a)*((i:ℚ)+1)) := by
    unfold Q Depth; push_cast; rw [hM]; ring
  have h1 : (0:ℚ) ≤ (j:ℚ)-i := by have : (i:ℚ) ≤ j := by exact_mod_cast hij
                                  linarith
  have h5 : (j:ℚ) ≤ i + (a+11+e) := by exact_mod_cast hjk
  have h6 : (i:ℚ) + 1 ≤ a := by exact_mod_cast hia
  have h3 : (0:ℚ) ≤ (i:ℚ) := by positivity
  have h7 : (0:ℚ) ≤ (a:ℚ) := by positivity
  have h8 : (0:ℚ) ≤ (e:ℚ) := by positivity
  have p1 := mul_nonneg h1 (show (0:ℚ) ≤ (b:ℚ)-a-33-2*((i:ℚ)+1)-((j:ℚ)-i) by rw [hbq]; linarith)
  have p2 := mul_nonneg (show (0:ℚ) ≤ 2*((b:ℚ)-a) by rw [hbq]; linarith)
    (show (0:ℚ) ≤ (i:ℚ)+1 by linarith)
  rw [ee]; linarith

theorem count_ge (M g : ℚ) (a b : ℕ) (hg : 0 ≤ g) (hab : a ≤ b) (hM : M = 33 + a + b) :
    g * a * (((b:ℚ) - 44)/8) ≤
      ∑ i : Fin a, ∑ j : Fin b, (if Q M b j.val - Q M a i.val ≤ 0 then g else 0) := by
  have hga : 0 ≤ g * a := mul_nonneg hg (by positivity)
  have hnn : ∀ (i j : ℕ), (0:ℚ) ≤ (if Q M b j - Q M a i ≤ 0 then g else 0) := by
    intro i j; split_ifs <;> [exact hg; exact le_rfl]
  by_cases hcase : 4*a+44 ≤ b
  · obtain ⟨e, he⟩ : ∃ e, b = 4*a+44+e := ⟨b-(4*a+44), by omega⟩
    have inner : ∀ i : Fin a, (((a+12+e : ℕ) : ℚ))*g ≤
        ∑ j : Fin b, (if Q M b j.val - Q M a i.val ≤ 0 then g else 0) := by
      intro i
      rw [Fin.sum_univ_eq_sum_range (fun j => if Q M b j - Q M a i.val ≤ 0 then g else 0) b]
      calc (((a+12+e : ℕ) : ℚ))*g = ∑ j ∈ Ico i.val (i.val+(a+12+e)), g := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 2; omega
        _ = ∑ j ∈ Ico i.val (i.val+(a+12+e)),
              (if Q M b j - Q M a i.val ≤ 0 then g else 0) := by
            apply sum_congr rfl
            intro j hj
            rw [mem_Ico] at hj
            rw [if_pos (claimB M a b e i.val j hM he hj.1 (by omega) i.isLt)]
        _ ≤ ∑ j ∈ range b, (if Q M b j - Q M a i.val ≤ 0 then g else 0) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro j hj
              rw [mem_Ico] at hj
              rw [mem_range]
              have := i.isLt
              omega
            · intro j _ _; exact hnn _ _
    calc g * a * (((b:ℚ) - 44)/8) ≤ g * a * ((a+12+e : ℕ) : ℚ) := by
          apply mul_le_mul_of_nonneg_left _ hga
          have hbq : (b:ℚ) = 4*a+44+e := by exact_mod_cast he
          rw [hbq]; push_cast
          have h7 : (0:ℚ) ≤ (a:ℚ) := by positivity
          have h8 : (0:ℚ) ≤ (e:ℚ) := by positivity
          linarith
      _ = ∑ i : Fin a, (((a+12+e : ℕ) : ℚ))*g := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => inner i
  · have inner : ∀ i : Fin a, ((i.val:ℚ)+1)*g ≤
        ∑ j : Fin b, (if Q M b j.val - Q M a i.val ≤ 0 then g else 0) := by
      intro i
      rw [Fin.sum_univ_eq_sum_range (fun j => if Q M b j - Q M a i.val ≤ 0 then g else 0) b]
      calc ((i.val:ℚ)+1)*g = ∑ j ∈ range (i.val+1), g := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
        _ = ∑ j ∈ range (i.val+1), (if Q M b j - Q M a i.val ≤ 0 then g else 0) := by
            apply sum_congr rfl
            intro j hj
            rw [mem_range] at hj
            rw [if_pos (claimA M a b i.val j hM (by omega) i.isLt hab)]
        _ ≤ ∑ j ∈ range b, (if Q M b j - Q M a i.val ≤ 0 then g else 0) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro j hj
              rw [mem_range] at hj ⊢
              have := i.isLt
              omega
            · intro j _ _; exact hnn _ _
    have hsum : ∑ i : Fin a, ((i.val:ℚ)+1)*g = (a:ℚ)*(a+1)/2*g := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℚ)+1)*g) a, ← sum_mul, gauss]
    calc g * a * (((b:ℚ) - 44)/8) ≤ g * a * (((a:ℚ)+1)/2) := by
          apply mul_le_mul_of_nonneg_left _ hga
          have hlt : (b:ℚ) < 4*a+44 := by exact_mod_cast (not_le.mp hcase)
          linarith
      _ = ∑ i : Fin a, ((i.val:ℚ)+1)*g := by rw [hsum]; ring
      _ ≤ _ := sum_le_sum fun i _ => inner i

/-- The abstract comparison of the block formulas. -/
theorem blocks_gain {p : ℕ} (M β γ : ℚ) (K DS DT : Fin p → Fin p → ℚ) (r s : Fin p) (a b : ℕ)
    (hab : a ≤ b) (hM : M = 33 + a + b) (hγ : 0 ≤ γ)
    (hKr : K r r = 0) (hDSr : DS r r = 0)
    (hDSK : ∀ u v, |DS u v| ≤ K u v) (hDTK : ∀ u v, |DT u v| ≤ K u v)
    (hKβ : ∀ u v, K u v ≤ M*β/2)
    (hdiff : ∀ v, |DT r v - DS r v| ≤ a*β)
    (hgain : γ*b ≤ K s r - DT s r) (hsr : 0 ≤ K s r + DT s r) :
    baseBlock K DS + mixedBlock M K DS r a + mixedBlock M K DS r b + crossBlock M K DS r r a b +
      (γ*b*a*(((b:ℚ)-44)/8) - ((p:ℚ)*p*(M*β)/4 + (b:ℚ)*p*(a*β) + (a:ℚ)*p*(M*β))) ≤
    baseBlock K DT + mixedBlock M K DT s a + mixedBlock M K DT r b + crossBlock M K DT s r a b := by
  have h1 := base_le M β K DS DT hDSK hKβ
  have h2 := mixed_same_root M β K DS DT r a b hdiff
  have h3 := mixed_move M β K DS DT r s a hDSK hDTK hKβ
  have h4 := cross_ge M (γ*b) K DS DT r s a b hKr hDSr hgain hsr
  have h5 := count_ge M (γ*b) a b (mul_nonneg hγ (by positivity)) hab hM
  linarith

theorem deg_pair (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (hC : C.edgeFinset.card = 33)
    (u v : Fin 9) (huv : u ≠ v) : 10 ≤ C.degree u + C.degree v := by
  have hsum := C.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x, C.degree x ≤ 8 := fun x => by
    have := C.degree_lt_card_verts x
    simp only [Fintype.card_fin] at this
    omega
  have hsplit : ∑ x, C.degree x =
      C.degree u + (C.degree v + ∑ x ∈ (univ.erase u).erase v, C.degree x) := by
    rw [add_sum_erase (univ.erase u) (fun x => C.degree x) (show v ∈ univ.erase u by simp [Ne.symm huv]),
      add_sum_erase univ (fun x => C.degree x) (mem_univ u)]
  have hrest : ∑ x ∈ (univ.erase u).erase v, C.degree x ≤ 7 * 8 := by
    calc ∑ x ∈ (univ.erase u).erase v, C.degree x ≤ ∑ x ∈ (univ.erase u).erase v, 8 :=
          sum_le_sum fun x _ => hdeg x
      _ = 7 * 8 := by
          rw [sum_const, card_erase_of_mem (show v ∈ univ.erase u by simp [Ne.symm huv]),
            card_erase_of_mem (mem_univ u)]
          simp
  omega

theorem conn33 (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (hC : C.edgeFinset.card = 33) :
    C.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  have h10 := deg_pair C hC u v huv
  have hint : (C.neighborFinset u ∩ C.neighborFinset v).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint (C.neighborFinset u) (C.neighborFinset v) :=
      disjoint_iff_inter_eq_empty.mpr hne
    have hcu := card_union_of_disjoint hdisj
    have hle : (C.neighborFinset u ∪ C.neighborFinset v).card ≤ 9 := by
      simpa using card_le_univ (C.neighborFinset u ∪ C.neighborFinset v)
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcu
    omega
  obtain ⟨w, hw⟩ := hint
  rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
  exact hw.1.reachable.trans hw.2.symm.reachable

theorem hit_pos (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (hC : C.edgeFinset.card = 33)
    (r s : Fin 9) (hrs : r ≠ s) : 0 < simple_walk_mean_hit C r s := by
  have hc := conn33 C hC
  have hrec := (simple_walk_mean_hit_dirichlet_rec C s hc).2 r hrs
  have hdeg : (2:ℚ) ≤ (C.degree r : ℚ) := by
    have h10 := deg_pair C hC r s hrs
    have h8 : C.degree s ≤ 8 := by
      have := C.degree_lt_card_verts s
      simp only [Fintype.card_fin] at this
      omega
    exact_mod_cast (show 2 ≤ C.degree r by omega)
  have hnn : 0 ≤ ∑ v ∈ C.neighborFinset r, simple_walk_mean_hit C v s :=
    sum_nonneg fun v _ => simple_walk_mean_hit_nonnegative C hc v s
  by_contra hneg
  rw [not_lt] at hneg
  have := mul_nonneg (show (0:ℚ) ≤ (C.degree r : ℚ) by linarith) (neg_nonneg.mpr hneg)
  linarith

theorem final_arith (β γ : ℚ) (n0 a b : ℕ) (M : ℚ) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hn0 : 8472*β/γ < n0) (ha : 1 ≤ a) (hab : a ≤ b) (hN : 2*(n0+45) ≤ a+b)
    (hM : M = 33 + a + b) :
    0 < γ*b*a*(((b:ℚ)-44)/8) - (((9:ℕ):ℚ)*(9:ℕ)*(M*β)/4 + (b:ℚ)*(9:ℕ)*(a*β) + (a:ℚ)*(9:ℕ)*(M*β)) := by
  have haq : (1:ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a:ℚ) ≤ b := by exact_mod_cast hab
  have hbq : (n0:ℚ) + 45 ≤ b := by exact_mod_cast (show n0 + 45 ≤ b by omega)
  have hn0' : (0:ℚ) ≤ n0 := by positivity
  have hb1 : (1:ℚ) ≤ b := by linarith
  have hab1 : (1:ℚ) ≤ a*b := by nlinarith
  have ha_le : (a:ℚ) ≤ a*b := by nlinarith
  have hb_le : (b:ℚ) ≤ a*b := by nlinarith
  have haa : (a:ℚ)*a ≤ a*b := by nlinarith
  have h1 : 81*M/4 + 9*((a:ℚ)*b) + 9*(a*M) ≤ 1059*((a:ℚ)*b) := by
    rw [hM]; nlinarith
  have h2 : 8472*β < γ*n0 := by
    rw [div_lt_iff₀ hγ] at hn0; linarith
  have h3 : 1059*β < γ*(((b:ℚ)-44)/8) := by nlinarith
  have h4 : 1059*β*((a:ℚ)*b) < γ*(((b:ℚ)-44)/8)*((a:ℚ)*b) :=
    mul_lt_mul_of_pos_right h3 (by linarith)
  have h5 : β*(81*M/4 + 9*((a:ℚ)*b) + 9*(a*M)) ≤ β*(1059*((a:ℚ)*b)) :=
    mul_le_mul_of_nonneg_left h1 hβ
  push_cast
  nlinarith

theorem perC (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (hC : C.edgeFinset.card = 33)
    (r s : Fin 9) (hrs : r ≠ s) :
    ∃ N : ℕ, ∀ a b : ℕ, 1 ≤ a → a ≤ b → N ≤ a + b →
      simple_walk_hitting_time_index
        (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r)) <
      simple_walk_hitting_time_index
        (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr s)) := by
  classical
  have hc : C.Connected := conn33 C hC
  let H : Fin 9 → Fin 9 → ℚ := fun u v => simple_walk_mean_hit C u v
  have hH0 : ∀ u v, 0 ≤ H u v := fun u v => simple_walk_mean_hit_nonnegative C hc u v
  have hHd : ∀ u, H u u = 0 := fun u => (simple_walk_mean_hit_dirichlet_rec C u hc).1
  let B : ℚ := ∑ u, ∑ v, H u v
  have hHB : ∀ u v, H u v ≤ B := fun u v =>
    (single_le_sum (f := fun v => H u v) (fun v _ => hH0 u v) (mem_univ v)).trans
      (single_le_sum (f := fun u => ∑ v, H u v)
        (fun u _ => sum_nonneg fun v _ => hH0 u v) (mem_univ u))
  have hB0 : 0 ≤ B := (hH0 r r).trans (hHB r r)
  let c : ℚ := H r s + H s r
  have hcpos : 0 < c := by
    have h1 : 0 < H r s := hit_pos C hC r s hrs
    have h2 := hH0 s r
    simp only [c]; linarith
  let β : ℚ := 2*B/33
  let γ : ℚ := c/33
  have hβ : 0 ≤ β := by simp only [β]; positivity
  have hγ : 0 < γ := by simp only [γ]; positivity
  obtain ⟨n0, hn0⟩ := exists_nat_gt (8472*β/γ)
  refine ⟨2*(n0+45), fun a b ha hab hN => ?_⟩
  have ha0 : 0 < a := by omega
  have hb : 0 < b := by omega
  have hm33 : 0 < C.edgeFinset.card := by rw [hC]; norm_num
  let M : ℚ := ((33+(a+b) : ℕ) : ℚ)
  have hM : M = 33 + a + b := by simp only [M]; push_cast; ring
  have hM0 : 0 ≤ M := by simp only [M]; positivity
  let LS : Fin 9 → Fin 9 → ℚ := fun u v =>
    H u v + (a:ℚ)/33*(H u v - H u r + H v r) + (b:ℚ)/33*(H u v - H u r + H v r)
  let LT : Fin 9 → Fin 9 → ℚ := fun u v =>
    H u v + (a:ℚ)/33*(H u v - H u s + H v s) + (b:ℚ)/33*(H u v - H u r + H v r)
  let K : Fin 9 → Fin 9 → ℚ := fun u v => (LS u v + LS v u)/2
  let DS : Fin 9 → Fin 9 → ℚ := fun u v => (LS u v - LS v u)/2
  let DT : Fin 9 → Fin 9 → ℚ := fun u v => (LT u v - LT v u)/2
  have hKT : ∀ u v, K u v = (LT u v + LT v u)/2 := by
    intro u v; simp only [K, LS, LT]; ring
  have hS : ∀ u v, simple_walk_mean_hit
      (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r))
      (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = LS u v := by
    intro u v
    have h := simple_walk_two_pendant_core_superposition a b C r r u v ha0 hb hc
    rw [simple_walk_pendant_all_core_load_formula C hc r u v a ha0 hm33,
      simple_walk_pendant_all_core_load_formula C hc r u v b hb hm33, hC] at h
    simp only [LS, H]
    push_cast at h ⊢
    linarith
  have hT : ∀ u v, simple_walk_mean_hit
      (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr s))
      (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = LT u v := by
    intro u v
    have h := simple_walk_two_pendant_core_superposition a b C s r u v ha0 hb hc
    rw [simple_walk_pendant_all_core_load_formula C hc s u v a ha0 hm33,
      simple_walk_pendant_all_core_load_formula C hc r u v b hb hm33, hC] at h
    simp only [LT, H]
    push_cast at h ⊢
    linarith
  have hBc := (tree_attach_pendant_path_geometry b C hc r).1
  have hSc := (tree_attach_pendant_path_geometry a _ hBc (Sum.inr r)).1
  have hTc := (tree_attach_pendant_path_geometry a _ hBc (Sum.inr s)).1
  have hLS0 : ∀ u v, 0 ≤ LS u v := fun u v => by
    rw [← hS]; exact simple_walk_mean_hit_nonnegative _ hSc _ _
  have hLT0 : ∀ u v, 0 ≤ LT u v := fun u v => by
    rw [← hT]; exact simple_walk_mean_hit_nonnegative _ hTc _ _
  have iS := simple_walk_arbitrary_two_path_index_blocks C hc a b r r ha0 hb K DS
    (by intro v w; simp only [K]; ring) (by intro v w; simp only [DS]; ring)
    (by intro v w; rw [hS]; simp only [K, DS]; ring)
  have iT := simple_walk_arbitrary_two_path_index_blocks C hc a b s r ha0 hb K DT
    (by intro v w; simp only [K]; ring) (by intro v w; simp only [DT]; ring)
    (by intro v w; rw [hT, hKT]; simp only [DT]; ring)
  simp only [hC] at iS iT
  have hKr : K r r = 0 := by simp only [K, LS, hHd]; ring
  have hDSr : DS r r = 0 := by simp only [DS]; ring
  have hDSK : ∀ u v, |DS u v| ≤ K u v := by
    intro u v
    have h1 := hLS0 u v
    have h2 := hLS0 v u
    rw [abs_le]; constructor <;> simp only [K, DS] <;> linarith
  have hDTK : ∀ u v, |DT u v| ≤ K u v := by
    intro u v
    have h1 := hLT0 u v
    have h2 := hLT0 v u
    rw [hKT u v, abs_le]; constructor <;> simp only [DT] <;> linarith
  have hKβ : ∀ u v, K u v ≤ M*β/2 := by
    intro u v
    have e : K u v = (H u v + H v u)*M/66 := by simp only [K, LS]; rw [hM]; ring
    have e2 : M*β/2 = (2*B)*M/66 := by simp only [β]; ring
    have h := mul_le_mul_of_nonneg_right
      (show H u v + H v u ≤ 2*B by linarith [hHB u v, hHB v u]) hM0
    rw [e, e2]; linarith
  have hdiff : ∀ v, |DT r v - DS r v| ≤ a*β := by
    intro v
    have e : DT r v - DS r v = (a:ℚ)/33*(H v s - H r s - H v r) := by
      simp only [DT, DS, LT, LS, hHd]; ring
    have hE : |H v s - H r s - H v r| ≤ 2*B := by
      rw [abs_le]; constructor <;>
        linarith [hH0 v s, hHB v s, hH0 r s, hHB r s, hH0 v r, hHB v r]
    have ha33 : (0:ℚ) ≤ (a:ℚ)/33 := by positivity
    rw [e, abs_mul, abs_of_nonneg ha33]
    have h := mul_le_mul_of_nonneg_left hE ha33
    have e3 : (a:ℚ)*β = (a:ℚ)/33*(2*B) := by simp only [β]; ring
    rw [e3]; exact h
  have hgain : γ*b ≤ K s r - DT s r := by
    have e : K s r - DT s r = H r s + (b:ℚ)/33*c := by
      rw [hKT]; simp only [DT, LT, hHd, c]; ring
    have e2 : γ*b = (b:ℚ)/33*c := by simp only [γ]; ring
    rw [e, e2]; linarith [hH0 r s]
  have hsr : 0 ≤ K s r + DT s r := by
    have e : K s r + DT s r = H s r + (a:ℚ)/33*c := by
      rw [hKT]; simp only [DT, LT, hHd, c]; ring
    have h := mul_nonneg (show (0:ℚ) ≤ (a:ℚ)/33 by positivity) hcpos.le
    rw [e]; linarith [hH0 s r]
  have hmain := blocks_gain M β γ K DS DT r s a b hab hM hγ.le hKr hDSr hDSK hDTK hKβ hdiff
    hgain hsr
  have hpos := final_arith β γ n0 a b M hβ hγ hn0 ha hab hN hM
  rw [iS, iT]
  linarith

end NineCoreRelocation

theorem simple_walk_nine_vertex_dense_core_shorter_arm_relocation_gain :
    ∃ N : ℕ, ∀ (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (r s : Fin 9) (a b : ℕ),
      C.edgeFinset.card = 33 → r ≠ s → 1 ≤ a → a ≤ b → N ≤ a + b →
      simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r)) <
        simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr s)) := by
  classical
  have : Finite (SimpleGraph (Fin 9)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin 9) => G.Adj) (fun _ _ h => SimpleGraph.ext h)
  have key : ∀ x : SimpleGraph (Fin 9) × Fin 9 × Fin 9, ∃ N : ℕ,
      x.1.edgeSet.ncard = 33 → x.2.1 ≠ x.2.2 → ∀ a b : ℕ, 1 ≤ a → a ≤ b → N ≤ a + b →
      simple_walk_hitting_time_index
        (tree_attach_pendant_path a (tree_attach_pendant_path b x.1 x.2.1) (Sum.inr x.2.1)) <
      simple_walk_hitting_time_index
        (tree_attach_pendant_path a (tree_attach_pendant_path b x.1 x.2.1) (Sum.inr x.2.2)) := by
    rintro ⟨C, r, s⟩
    by_cases h : C.edgeSet.ncard = 33 ∧ r ≠ s
    · have hC : C.edgeFinset.card = 33 := by
        rw [← h.1]; exact (Set.ncard_eq_toFinset_card' _).symm
      obtain ⟨N, hN⟩ := NineCoreRelocation.perC C hC r s h.2
      exact ⟨N, fun _ _ => hN⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using key
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  refine ⟨N, ?_⟩
  intro C _ r s a b hC hrs ha hab hNab
  have hC' : C.edgeSet.ncard = 33 := by
    rw [← hC]; exact Set.ncard_eq_toFinset_card' _
  exact hf (C, r, s) hC' hrs a b ha hab ((hN ⟨(C, r, s), rfl⟩).trans hNab)
