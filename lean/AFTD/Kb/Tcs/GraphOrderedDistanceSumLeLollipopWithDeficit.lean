import AFTD.Prelude
import AFTD.Kb.Tcs.GraphDistanceIntermediatePairCount

/-!
# graph_ordered_distance_sum_le_lollipop_with_deficit

Topic: graphs   Node: 045aef91a30b

Provenance: helper lemma. Finite distance sequences at fixed order and size, https://arxiv.org/html/2411.13439v1, section 4; independent connected-set extension proof for OP-2435.

For n=p+t vertices and at least binom(p,2)+t edges with p≥1, the ordered sum of distances is at most the corresponding sum on a p-clique with a t-vertex tail. If diameter is at most t−s+1, subtract (p−1)s(s+1). Count the distance tails at each radius and then sum.
-/

open Finset

private noncomputable def distanceFarCount {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℕ :=
  ∑ x : V, ∑ y : V, if d < G.dist x y then 1 else 0

private theorem distanceFarPositive {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    0 < distanceFarCount G d ↔ ∃ x y, d < G.dist x y := by
  classical
  have positive (x y : V) : 0 < (if d < G.dist x y then 1 else 0 : ℕ) ↔ d < G.dist x y := by
    by_cases he : d < G.dist x y <;> simp [he]
  have row (x : V) : 0 < (∑ y : V, if d < G.dist x y then 1 else 0 : ℕ) ↔ ∃ y, d < G.dist x y := by
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [mem_univ,true_and,exists_prop,positive]
  unfold distanceFarCount
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ,true_and,exists_prop,row]

private theorem distancePairPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (d : ℕ) (hd : 1 ≤ d) :
    Fintype.card V + 2*G.edgeFinset.card +
      (∑ x : V, ∑ y : V, if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0) +
      distanceFarCount G d = Fintype.card V * Fintype.card V := by
  classical
  have pair (x y : V) : (if x=y then 1 else 0 : ℕ)+(if G.Adj x y then 1 else 0)+
      (if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0)+(if d < G.dist x y then 1 else 0)=1 := by
    have h0 := hc.dist_eq_zero_iff (u := x) (v := y)
    have h1 := SimpleGraph.dist_eq_one_iff_adj (G := G) (u := x) (v := y)
    simp only [← h0,← h1]
    split_ifs <;> omega
  have h := congrArg (fun f : V → V → ℕ => ∑ x, ∑ y, f x y)
    (funext fun x => funext fun y => pair x y)
  simpa only [Finset.sum_add_distrib, ← SimpleGraph.degree_eq_sum_if_adj,Nat.cast_id,G.sum_degrees_eq_twice_card_edges,
    Finset.sum_ite_eq,mem_univ,if_true,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,
    distanceFarCount] using h

private theorem graph_distance_far_pair_envelope {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (d : ℕ) (hd : 1 ≤ d)
    (hfar : 0 < distanceFarCount G d) :
    let n : ℚ := Fintype.card V
    (distanceFarCount G d : ℚ) ≤ (n-d)*(n-d-1) + 2*(n-1-(G.edgeFinset.card : ℚ)) := by
  have hLayer := graph_distance_intermediate_pair_count G hc d hd ((distanceFarPositive G d).mp hfar)
  have hPart := distancePairPartition G hc d hd
  let mid := ∑ x : V, ∑ y : V, if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0
  let n := Fintype.card V
  change 2*(d-1)*n ≤ mid+(d-1)*(d+2) at hLayer
  change n+2*G.edgeFinset.card+mid+distanceFarCount G d=n*n at hPart
  have hL : 2*((d : ℚ)-1)*(n : ℚ) ≤ (mid : ℚ)+((d : ℚ)-1)*((d : ℚ)+2) := by
    have h : 2*((d-1 : ℕ) : ℚ)*(n : ℚ) ≤ (mid : ℚ)+((d-1 : ℕ) : ℚ)*((d : ℚ)+2) := by exact_mod_cast hLayer
    simpa only [Nat.cast_sub hd,Nat.cast_one] using h
  have hP : (n : ℚ)+2*(G.edgeFinset.card : ℚ)+(mid : ℚ)+(distanceFarCount G d : ℚ)=(n : ℚ)*n := by exact_mod_cast hPart
  change (distanceFarCount G d : ℚ) ≤ ((n : ℚ)-d)*(n-d-1) + 2*(n-1-(G.edgeFinset.card : ℚ))
  linarith only [hP,hL]

private theorem distanceEnvelopeSums (q : ℕ) :
    (∑ i ∈ range q, (i : ℚ)) = (q : ℚ)*((q : ℚ)-1)/2 ∧
    (∑ i ∈ range q, (i : ℚ)^2) = (q : ℚ)*((q : ℚ)-1)*(2*(q : ℚ)-1)/6 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2]; push_cast; constructor <;> ring

theorem graph_ordered_distance_sum_le_lollipop_with_deficit
    (n p t s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hp : 1 ≤ p) (hnt : n=p+t) (hm : p.choose 2 + t ≤ G.edgeFinset.card)
    (hs : s ≤ t) (hcap : s=0 ∨ ∀ x y : Fin n, G.dist x y ≤ t-s+1) :
    (∑ x : Fin n, ∑ y : Fin n, (G.dist x y : ℚ))+((p:ℚ)-1)*s*(s+1) ≤
      (p : ℚ)*(p-1)+2*(p-1)*t+p*t*(t+1)+(t : ℚ)*((t : ℚ)^2-1)/3 := by
  classical
  let m : ℚ := G.edgeFinset.card
  have hM : (p : ℚ)*((p : ℚ)-1)/2+t ≤ m := by
    dsimp only [m]; rw [← Nat.cast_choose_two]; exact_mod_cast hm
  have hnQ : (n : ℚ)=(p : ℚ)+t := by exact_mod_cast hnt
  have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have far (d : ℕ) (hd : 1 ≤ d) (hf : 0 < distanceFarCount G d) :
      (distanceFarCount G d : ℚ) ≤ ((n : ℚ)-d)*(n-d-1)+2*(n-1-m) := by
    simpa only [Fintype.card_fin] using graph_distance_far_pair_envelope G hc d hd hf
  have hDiam (x y : Fin n) : G.dist x y ≤ t+1 := by
    by_contra! h
    have hf := (distanceFarPositive G (t+1)).2 ⟨x,y,h⟩
    have hfQ : 0 < (distanceFarCount G (t+1) : ℚ) := by exact_mod_cast hf
    have bound := far (t+1) (by omega) hf
    rw [hnQ] at bound
    push_cast at bound
    linarith only [hM,hfQ,bound]
  have layer (k : ℕ) (hk : k < t) : (distanceFarCount G (t-k) : ℚ) ≤
      (k : ℚ)^2+(2*(p : ℚ)-1)*k+2*((p : ℚ)-1) := by
    by_cases hh : distanceFarCount G (t-k)=0
    · rw [hh,Nat.cast_zero]
      have : 0 ≤ (2*(p : ℚ)-1)*(k : ℚ) := mul_nonneg (by linarith only [hpQ]) (by positivity)
      nlinarith only [sq_nonneg (k : ℚ),this,hpQ]
    · have h := far (t-k) (by omega) (Nat.pos_of_ne_zero hh)
      rw [hnQ,Nat.cast_sub hk.le] at h
      linarith only [hM,h]
  have represent (x y : Fin n) : (G.dist x y : ℚ) =
      ∑ j ∈ range (t+1), (if j < G.dist x y then (1 : ℚ) else 0) := by
    rw [Finset.sum_boole]
    congr 1
    have he : ((range (t+1)).filter fun j => j < G.dist x y)=range (G.dist x y) := by
      ext j; simp only [mem_filter,mem_range]; have := hDiam x y; omega
    rw [he,card_range]
  have total : (∑ x : Fin n, ∑ y : Fin n, (G.dist x y : ℚ)) =
      ∑ j ∈ range (t+1), (distanceFarCount G j : ℚ) := by
    simp_rw [represent]
    calc
      _ = ∑ x : Fin n, ∑ j ∈ range (t+1), ∑ y : Fin n, (if j < G.dist x y then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        unfold distanceFarCount
        push_cast
        simp
  have he0 : (distanceFarCount G 0 : ℚ) = (n : ℚ)*((n : ℚ)-1) := by
    have hterm (x y : Fin n) : (if 0 < G.dist x y then (1 : ℚ) else 0) = if y=x then 0 else 1 := by
      by_cases he : x=y
      · subst y; simp
      · have hpos := (hc x y).pos_dist_of_ne he
        simp [Ne.symm he,hpos]
    unfold distanceFarCount
    push_cast
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,hterm]
    have row (x : Fin n) : (∑ y : Fin n, if y=x then (0 : ℚ) else 1) = (n : ℚ)-1 := by
      rw [← Finset.sum_erase_add (univ : Finset (Fin n)) (fun y => if y=x then (0 : ℚ) else 1) (mem_univ x)]
      simp only [ite_true,if_pos rfl,add_zero]
      have hnn : 1 ≤ n := Nat.zero_lt_of_lt x.isLt
      calc
        _ = ∑ _y ∈ (univ : Finset (Fin n)).erase x, (1 : ℚ) := sum_congr rfl (fun y hy => if_neg (mem_erase.mp hy).1)
        _ = _ := by simp only [sum_const,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_sub hnn,Nat.cast_one,mul_one]
    simp_rw [row]; simp <;> ring
  rw [total,Finset.sum_range_succ',he0]
  have hrev : (∑ i ∈ range t, (distanceFarCount G (i+1) : ℚ)) =
      ∑ k ∈ range t, (distanceFarCount G (t-k) : ℚ) := by
    rw [← Finset.sum_range_reflect (fun i => (distanceFarCount G (i+1) : ℚ)) t]
    apply sum_congr rfl
    intro k hk
    congr 2; have := mem_range.mp hk; omega
  rw [hrev]
  let bonus := fun k : ℕ => if k < s then 2*((p:ℚ)-1)*((k:ℚ)+1) else 0
  have improved (k : ℕ) (hk : k < t) : (distanceFarCount G (t-k):ℚ)+bonus k ≤
      (k:ℚ)^2+(2*(p:ℚ)-1)*k+2*((p:ℚ)-1) := by
    by_cases hks : k < s
    · have hcap' : ∀ x y : Fin n, G.dist x y ≤ t-s+1 := hcap.resolve_left (by omega)
      have hz : distanceFarCount G (t-k)=0 := by
        by_contra hn
        obtain ⟨x,y,hxy⟩ := (distanceFarPositive G _).mp (Nat.pos_of_ne_zero hn)
        have := hcap' x y
        omega
      rw [hz,Nat.cast_zero,zero_add]
      simp only [bonus,if_pos hks]
      nlinarith only [sq_nonneg (k:ℚ),show 0 ≤ (k:ℚ) by positivity]
    · simpa only [bonus,if_neg hks,add_zero] using layer k hk
  have hbonus : (∑ k∈range t,bonus k)=((p:ℚ)-1)*s*(s+1) := by
    dsimp only [bonus]
    rw [← Finset.sum_filter]
    have hf : ((range t).filter fun k => k < s)=range s := by
      ext k; simp only [mem_filter,mem_range]; omega
    rw [hf, ← Finset.mul_sum,Finset.sum_add_distrib,(distanceEnvelopeSums s).1]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]; ring
  have hsum := sum_le_sum (s := range t) (fun k hk => improved k (mem_range.mp hk))
  simp only [sum_add_distrib,hbonus, ← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul,(distanceEnvelopeSums t).1,
    (distanceEnvelopeSums t).2] at hsum
  rw [hnQ]
  linarith only [hsum]
