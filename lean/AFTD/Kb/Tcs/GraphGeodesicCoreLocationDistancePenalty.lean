import AFTD.Prelude

/-!
# graph_geodesic_core_location_distance_penalty

Topic: graphs   Node: 714d9d25703c

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

Collapsing the complement of a d-edge geodesic to index j loses 2|C|j(d−j) in ordered total distance relative to placing it at an endpoint. In the original graph the error is at most twice its order times the total distance moved.
-/

open Finset

private theorem locationPowerSums (d : ℕ) :
    (∑ i∈range d,(i:ℚ))=(d:ℚ)*(d-1)/2 ∧
    (∑ i∈range d,(i:ℚ)^2)=(d:ℚ)*(d-1)*(2*d-1)/6 := by
  induction d with
  | zero => norm_num
  | succ d ih => constructor <;> rw [sum_range_succ] <;> first
    | rw [ih.1]; push_cast; ring
    | rw [ih.2]; push_cast; ring

private theorem locationDistanceRow (d j : ℕ) (hj : j≤d) :
    (∑ i∈range (d+1),(Nat.dist i j:ℚ))=
      (d:ℚ)*(d+1)/2-(j:ℚ)*((d:ℚ)-j) := by
  induction d, hj using Nat.le_induction with
  | base =>
    have row : (∑ i∈range (j+1),(Nat.dist i j:ℚ))=∑ i∈range (j+1),((j:ℚ)-i) := by
      apply sum_congr rfl
      intro i hi
      have h : i≤j := by have := mem_range.mp hi; omega
      rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
    rw [row,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,(locationPowerSums (j+1)).1]
    push_cast; ring
  | succ d h ih =>
    rw [sum_range_succ,ih,Nat.dist_eq_sub_of_le_right (by omega),Nat.cast_sub (by omega)]
    push_cast; ring

theorem graph_geodesic_core_location_distance_penalty (n d : ℕ) (G : SimpleGraph (Fin n))
    (hc : G.Connected) (v : Fin (d+1) → Fin n) (j : Fin (d+1))
    (hgeo : ∀ i k, G.dist (v i) (v k)=Nat.dist i.val k.val) :
    let C := (univ.image v)ᶜ
    (∑ x : Fin n, ∑ y : Fin n,(G.dist x y:ℚ))+
      2*(C.card:ℚ)*j.val*((d:ℚ)-j.val) ≤
      (d:ℚ)*(d+1)*(d+2)/3+(C.card:ℚ)*d*(d+1)+
      2*(n:ℚ)*(∑ x∈C,(G.dist x (v j):ℚ)) := by
  classical
  let P := univ.image v
  let C := Pᶜ
  let D := fun x y : Fin n => (G.dist x y:ℚ)
  let mass := fun S T : Finset (Fin n) => ∑ x∈S, ∑ y∈T,D x y
  let M := ∑ x∈C,D x (v j)
  have inj : Function.Injective v := by
    intro i k he
    have h := hgeo i k
    rw [he,SimpleGraph.dist_self] at h
    exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
  have cardP : P.card=d+1 := by simp [P,card_image_of_injective _ inj]
  have cardN : (d:ℚ)+1+C.card=n := by
    have h := P.card_add_card_compl
    change P.card+C.card=Fintype.card (Fin n) at h
    rw [cardP,Fintype.card_fin] at h
    exact_mod_cast h
  have row (k : Fin (d+1)) : (∑ x∈P,D x (v k))=(d:ℚ)*(d+1)/2-(k.val:ℚ)*((d:ℚ)-k.val) := by
    dsimp only [P]
    rw [sum_image (by intro i _ l _ he; exact inj he)]
    simp only [D,hgeo]
    rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.dist i k.val:ℚ)) (d+1)]
    exact locationDistanceRow d k.val (by have := k.isLt; omega)
  have sym (x y : Fin n) : D x y=D y x := by dsimp only [D]; rw [SimpleGraph.dist_comm]
  have msym (S T : Finset (Fin n)) : mass S T=mass T S := by
    dsimp only [mass]
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => sym x y))
  have PP : mass P P=(d:ℚ)*(d+1)*(d+2)/3 := by
    change (∑ x∈P, ∑ y∈P,D x y)=_
    rw [sum_comm]
    change (∑ y∈univ.image v, ∑ x∈P,D x y)=_
    rw [sum_image (by intro i _ l _ he; exact inj he)]
    simp_rw [row]
    rw [Fin.sum_univ_eq_sum_range (fun k => (d:ℚ)*(d+1)/2-(k:ℚ)*((d:ℚ)-k)) (d+1)]
    simp only [mul_sub,← pow_two,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.sum_mul]
    rw [(locationPowerSums (d+1)).1,(locationPowerSums (d+1)).2]
    push_cast; ring
  have tri (x y : Fin n) : D x y ≤ D x (v j)+D y (v j) := by
    rw [sym y (v j)]
    dsimp only [D]
    exact_mod_cast (hc.dist_triangle (u := x) (v := v j) (w := y))
  have cap (S T : Finset (Fin n)) : mass S T ≤
      (T.card:ℚ)*(∑ x∈S,D x (v j))+(S.card:ℚ)*(∑ y∈T,D y (v j)) := by
    have h := sum_le_sum (s:=S) (fun x _ => sum_le_sum (s:=T) (fun y _ => tri x y))
    simpa only [mass,sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] using h
  have PC := cap P C
  have CC := cap C C
  rw [row,cardP,Nat.cast_add,Nat.cast_one] at PC
  change mass P C ≤ (C.card:ℚ)*_+((d:ℚ)+1)*M at PC
  change mass C C ≤ (C.card:ℚ)*M+(C.card:ℚ)*M at CC
  have split (S : Finset (Fin n)) : mass P S+mass C S=mass univ S :=
    P.sum_add_sum_compl (fun x => ∑ y∈S,D x y)
  have h1 := split univ
  have h2 := split P
  have h3 := split C
  rw [msym P univ,msym C univ] at h1
  rw [msym C P] at h2
  have heq := congrArg (fun z : ℚ => z*M) cardN
  change mass univ univ+_ ≤ _+_+2*(n:ℚ)*M
  linarith only [h1,h2,h3,PP,PC,CC,heq]
