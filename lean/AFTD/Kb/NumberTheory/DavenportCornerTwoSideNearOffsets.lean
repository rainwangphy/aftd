import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarCornerOppositeSideSequence
import AFTD.Kb.NumberTheory.ModularShortFirstBlockPartition
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# davenport_corner_two_side_near_offsets

Topic: elementary_number_theory   Node: 4b24f924b897

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

For m≥3, a corner and offsets on the interiors of its two opposite sides give a minimal zero sum of length at least the conjectured maximum only if its length equals that maximum and each side has a single offset, of product the least prime not dividing m.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem positive_multiset_prefix_marks (s : Multiset ℕ) (h : ∀ v ∈ s, 0 < v) :
    ∃ A : Finset ℕ, A.card=s.card ∧ (∀ p ∈ A, p < s.sum) ∧
      (∀ p ∈ A, ∃ u ≤ s, u.sum=p) ∧
      ∀ p ∈ A, ∀ q ∈ A, p ≤ q → ∃ u ≤ s, u.sum=q-p := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self ..)
    obtain ⟨A,hc,hr,hs,hd⟩ := ih (fun v hv => h v (Multiset.mem_cons_of_mem hv))
    let e : ℕ ↪ ℕ := ⟨fun p => a+p,fun _ _ he => Nat.add_left_cancel he⟩
    have he (p) : e p = a+p := rfl
    have fresh : 0 ∉ A.map e := by
      intro H
      obtain ⟨p,_,eq⟩ := Finset.mem_map.mp H
      rw [he] at eq
      omega
    have prev : s ≤ a ::ₘ s := Multiset.le_cons_self .. 
    have lift (p) (hp : p ∈ A) : ∃ u ≤ a ::ₘ s, u.sum=a+p := by
      obtain ⟨u,hu,e⟩ := hs p hp
      exact ⟨a ::ₘ u,Multiset.cons_le_cons _ hu,by simp [e]⟩
    refine ⟨insert 0 (A.map e),?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,Finset.card_map,hc,Multiset.card_cons]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · simp only [Multiset.sum_cons]; omega
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
        simpa [he] using hr u hu
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact ⟨0,zero_le _,by simp⟩
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
        exact lift u hu
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨0,zero_le _,by simp⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hq
      rcases Finset.mem_insert.mp hp with rfl|hp
      · simpa only [Nat.sub_zero,he] using lift v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
      have order : u ≤ v := Nat.le_of_add_le_add_left hpq
      obtain ⟨w,hw,ew⟩ := hd u hu v hv order
      exact ⟨w,hw.trans prev,by simpa only [he,Nat.add_sub_add_left] using ew⟩

private theorem positive_multiset_cyclic_marks (s : Multiset ℕ) (h : ∀ v ∈ s, 0 < v) :
    ∃ A : Finset ℕ, A.card=s.card ∧ (∀ p ∈ A, p < s.sum) ∧
      ∀ p ∈ A, ∀ q ∈ A, ∀ d < s.sum, (p+d)%s.sum=q → ∃ u ≤ s, u.sum=d := by
  classical
  obtain ⟨A,hc,hr,_,diff⟩ := positive_multiset_prefix_marks s h
  refine ⟨A,hc,hr,?_⟩
  intro p hp q hq d hd he
  have hp' := hr p hp
  by_cases wrap : p+d < s.sum
  · rw [Nat.mod_eq_of_lt wrap] at he
    obtain ⟨u,hu,e⟩ := diff p hp q hq (by omega)
    exact ⟨u,hu,by omega⟩
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
    obtain ⟨u,hu,e⟩ := diff q hq p hp (by omega)
    obtain ⟨v,hv⟩ := Multiset.le_iff_exists_add.mp hu
    refine ⟨v,hv ▸ Multiset.le_add_left _ _,?_⟩
    have hh := congrArg Multiset.sum hv
    rw [Multiset.sum_add] at hh
    omega

private theorem proportional_subsum_prefix_packing
    {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n) (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (S : ι → Multiset ℕ) (hS : ∀ i v, v ∈ S i → 0 < v) (htot : ∀ i,(S i).sum=n*a i)
    (hmin : ∀ d, 0 < d → d < n → (∀ i, ∃ t ≤ S i, t.sum=d*a i) → False) :
    n*(∏ i,(S i).card) ≤ ∏ i,n*a i := by
  classical
  choose A hc hr hd using fun i => positive_multiset_cyclic_marks (S i) (hS i)
  let shift (w d z : ℕ) := (z+d*w)%(n*w)
  let F (z : Fin n × (∀ i,A i)) (i : ι) : Fin (n*a i) :=
    ⟨shift (a i) z.1 (z.2 i),Nat.mod_lt _ (Nat.mul_pos hn (ha i))⟩
  have decode {w g h p q : ℕ} (hq : q < n*w) (gh : g ≤ h)
      (eq : shift w g q=shift w h p) : (p+(h-g)*w)%(n*w)=q := by
    have e : p+(h-g)*w+g*w=p+h*w := by rw [Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel gh]
    have eq' : p+(h-g)*w+g*w ≡ q+g*w [MOD n*w] := by rw [e]; exact eq.symm
    have H : p+(h-g)*w ≡ q [MOD n*w] := Nat.ModEq.add_right_cancel' _ eq'
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hq] using H
  have noLt (u v : Fin n) (p q : ∀ i,A i) (e : F (u,p)=F (v,q)) : ¬u.val < v.val := by
    intro uv
    let d := v.val-u.val
    have hd' : d < n := by dsimp [d]; omega
    apply hmin d (by dsimp [d]; omega) hd'
    intro i
    apply hd i (q i) (q i).property (p i) (p i).property (d*a i)
    · rw [htot]
      exact Nat.mul_lt_mul_of_pos_right hd' (ha i)
    · rw [htot]
      apply decode (by rw [←htot]; exact hr i (p i) (p i).property) uv.le
      exact congrArg Fin.val (congrFun e i)
  have inj : Function.Injective F := by
    rintro ⟨u,p⟩ ⟨v,q⟩ e
    have uv := noLt u v p q e
    have vu := noLt v u q p e.symm
    have ev : u=v := Fin.ext (by omega)
    subst v
    congr 1
    funext i
    apply Subtype.ext
    have eq : shift (a i) u (p i)=shift (a i) u (q i) := congrArg Fin.val (congrFun e i)
    have hh : (p i).val ≡ (q i).val [MOD n*a i] := Nat.ModEq.add_right_cancel' (u.val*a i) eq
    have hp := hr i (p i) (p i).property
    have hq := hr i (q i) (q i).property
    rw [htot] at hp hq
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] using hh
  have H := Fintype.card_le_of_injective F inj
  simpa only [Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,Fintype.card_coe,hc] using H

private theorem primitive_partition_identity_product_bound (P Q : Multiset ℕ) (H : ℕ) (hH : 0 < H)
    (hP : ∀ v ∈ P,0 < v) (hQ : ∀ v ∈ Q,0 < v) (hp : P.sum=H) (hq : Q.sum=H)
    (hmin : ∀ d,0 < d → d < H → ∀ p ≤ P,∀ q ≤ Q,p.sum=d → q.sum=d → False) :
    P.card*Q.card ≤ H := by
  let S : Fin 2 → Multiset ℕ := ![P,Q]
  have HH := proportional_subsum_prefix_packing H hH (fun _ : Fin 2 => 1) (by simp) S
    (by intro i; fin_cases i <;> first | exact hP | exact hQ)
    (by intro i; fin_cases i <;> simp [S,hp,hq]) (by
      intro d h0 hd h
      obtain ⟨p,ps,eq⟩ := h 0
      obtain ⟨q,qs,eq'⟩ := h 1
      exact hmin d h0 hd p ps q qs (by simpa using eq) (by simpa using eq'))
  rw [Fin.prod_univ_two,Fin.prod_univ_two] at HH
  change H*(P.card*Q.card) ≤ H*1*(H*1) at HH
  simp only [mul_one] at HH
  exact Nat.le_of_mul_le_mul_left HH hH

private theorem planar_corner_opposite_side_sequence_sums (m k : ℕ) (S T : Multiset ℕ) :
    (planar_corner_opposite_side_sequence m k S T).sum =
      ((k:ℤ)*m - (S.card:ℤ)*m + (T.card:ℤ)*m-T.sum,
       (k:ℤ)*m + (S.card:ℤ)*m-S.sum-(T.card:ℤ)*m) := by
  have sl (U : Multiset ℕ) : (U.map (fun s : ℕ => (-(m:ℤ),(m:ℤ)-s))).sum =
      (-(U.card:ℤ)*m, (U.card:ℤ)*m-U.sum) := by
    induction U using Multiset.induction_on with
    | empty => ext <;> simp
    | cons s U ih => rw [map_cons,sum_cons,ih,card_cons,sum_cons]; push_cast; ext <;> simp <;> ring
  have sr (U : Multiset ℕ) : (U.map (fun t : ℕ => ((m:ℤ)-t,-(m:ℤ)))).sum =
      ((U.card:ℤ)*m-U.sum,-(U.card:ℤ)*m) := by
    induction U using Multiset.induction_on with
    | empty => ext <;> simp
    | cons s U ih => rw [map_cons,sum_cons,ih,card_cons,sum_cons];push_cast;ext <;> simp <;> ring
  simp only [planar_corner_opposite_side_sequence,sum_add,sum_replicate,sl,sr]
  ext <;> simp [nsmul_eq_mul] <;> ring

private theorem planar_corner_opposite_side_sequence_sub (m : ℕ) {k K : ℕ} {S T U V : Multiset ℕ}
    (h : k ≤ K) (s : S ≤ U) (t : T ≤ V) :
    planar_corner_opposite_side_sequence m k S T ≤ planar_corner_opposite_side_sequence m K U V :=
  add_le_add (add_le_add ((replicate_le_replicate _).mpr h) (map_le_map s)) (map_le_map t)

private def boundaryBlockHeight (m : ℕ) (S : Multiset ℕ) : ℕ := 2*S.card-S.sum/m

private theorem boundary_nat_sum_mono {S T : Multiset ℕ} (le : S ≤ T) : S.sum ≤ T.sum := by
  obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp le
  rw [eq,sum_add];omega

private theorem boundary_block_accounting (m : ℕ) (hm : 0 < m) (P : Multiset (Multiset ℕ))
    (ok : ∀ S ∈ P, 0 < S.card ∧ m ∣ S.sum ∧ ∀ v ∈ S, 0 < v ∧ v < 2*m) :
    m ∣ P.join.sum ∧ (P.map (boundaryBlockHeight m)).sum + P.join.sum/m = 2*P.join.card ∧
      (∀ S ∈ P, 0 < boundaryBlockHeight m S) ∧ P.card ≤ P.join.sum/m := by
  classical
  induction P using Multiset.induction_on with
  | empty => simp [boundaryBlockHeight]
  | cons S P ih =>
    obtain ⟨c,d,values⟩ := ok S (mem_cons_self ..)
    obtain ⟨dj,ej,pos,card⟩ := ih (fun U h => ok U (mem_cons_of_mem h))
    have bound (U : Multiset ℕ) (v : ∀ z ∈ U,0 < z ∧ z < 2*m) :
        U.card ≤ U.sum ∧ U.sum ≤ U.card*(2*m-1) := by
      induction U using Multiset.induction_on with
      | empty => simp
      | cons z U ih =>
        obtain ⟨lo,up⟩ := ih (fun z h => v z (mem_cons_of_mem h))
        obtain ⟨hz,lt⟩ := v z (mem_cons_self ..)
        simp only [sum_cons,card_cons,Nat.add_mul,one_mul]
        omega
    obtain ⟨lo,up⟩ := bound S values
    have e := Nat.div_mul_cancel d
    have s0 : 0 < S.sum/m := by
      apply Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le c lo) d) hm
    have lt : S.sum/m < 2*S.card := by
      apply (Nat.lt_of_mul_lt_mul_right (a:=m))
      have h := congrArg (fun n => S.card*n) (Nat.sub_add_cancel (by omega : 1 ≤ 2*m))
      nlinarith only [e,up,h,c]
    have val : boundaryBlockHeight m S + S.sum/m = 2*S.card := Nat.sub_add_cancel lt.le
    have add : (S.sum+P.join.sum)/m = S.sum/m+P.join.sum/m := by
      obtain ⟨a,ha⟩ := d
      obtain ⟨b,hb⟩ := dj
      rw [ha,hb,← Nat.mul_add,Nat.mul_div_cancel_left _ hm,Nat.mul_div_cancel_left _ hm,Nat.mul_div_cancel_left _ hm]
    simp only [join_cons,sum_add,map_cons,sum_cons,card_add,card_cons,add]
    refine ⟨dvd_add d dj,by omega,?_,by omega⟩
    intro U hU
    rcases mem_cons.mp hU with rfl|hu
    · unfold boundaryBlockHeight; omega
    · exact pos U hu

private theorem corner_two_side_block_product_bound (m k : ℕ) (hm : 0 < m) (B C : Multiset (Multiset ℕ))
    (left : ∀ S ∈ B, 0 < S.card ∧ m ∣ S.sum ∧ ∀ v ∈ S, 0 < v ∧ v < 2*m)
    (right : ∀ S ∈ C, 0 < S.card ∧ m ∣ S.sum ∧ ∀ v ∈ S, 0 < v ∧ v < 2*m)
    (bleft : B ≠ 0) (bright : C ≠ 0)
    (minimal : multiset_is_minimal_zero_sum (planar_corner_opposite_side_sequence m k B.join C.join)) :
    B.card * C.card ≤ (B.map (boundaryBlockHeight m)).sum ∧
      (B.map (boundaryBlockHeight m)).sum = (C.map (boundaryBlockHeight m)).sum ∧
      (B.map (boundaryBlockHeight m)).sum * (k+B.join.card+C.join.card) +
          (B.join.sum/m)*(C.join.sum/m) = 4*B.join.card*C.join.card := by
  classical
  let ht (P : Multiset (Multiset ℕ)) := (P.map (boundaryBlockHeight m)).sum
  let mass (P : Multiset (Multiset ℕ)) := P.join.sum/m
  obtain ⟨dB,eB,posB,_⟩ := boundary_block_accounting m hm B left
  obtain ⟨dC,eC,posC,_⟩ := boundary_block_accounting m hm C right
  change ht B + mass B = 2*B.join.card at eB
  change ht C + mass C = 2*C.join.card at eC
  have coeff (P : Multiset (Multiset ℕ)) (d : m ∣ P.join.sum) :
      (P.join.sum:ℤ) = (mass P:ℤ)*m := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have whole := minimal.2.1
  rw [planar_corner_opposite_side_sequence_sums,Prod.ext_iff] at whole
  simp only [Prod.fst_zero,Prod.snd_zero] at whole
  have zx : (k:ℤ)-B.join.card+C.join.card = mass C := by
    apply mul_right_cancel₀ (by exact_mod_cast hm.ne' : (m:ℤ) ≠ 0)
    linear_combination whole.1 + coeff C dC
  have zy : (k:ℤ)+B.join.card-C.join.card = mass B := by
    apply mul_right_cancel₀ (by exact_mod_cast hm.ne' : (m:ℤ) ≠ 0)
    linear_combination whole.2 + coeff B dB
  have equal : ht B = ht C := by omega
  have double : 2*k = mass B+mass C := by omega
  have up : 0 < ht B := by
    obtain ⟨S,hS⟩ := exists_mem_of_ne_zero bleft
    have hh := singleton_le.mpr (mem_map_of_mem (boundaryBlockHeight m) hS)
    have hh' := boundary_nat_sum_mono hh
    simpa [ht] using lt_of_lt_of_le (posB S hS) (by simpa using hh')
  have subset (U P : Multiset (Multiset ℕ)) (le : U ≤ P) : U.join ≤ P.join := by
    obtain ⟨V,eq⟩ := Multiset.le_iff_exists_add.mp le
    rw [eq,join_add]
    exact le_add_right _ _
  have ml (U P : Multiset (Multiset ℕ)) (le : U ≤ P) : mass U ≤ mass P :=
    Nat.div_le_div_right (boundary_nat_sum_mono (subset U P le))
  have packing := primitive_partition_identity_product_bound (B.map (boundaryBlockHeight m))
    (C.map (boundaryBlockHeight m)) (ht B) up
    (by intro v hv;obtain ⟨S,hs,rfl⟩ := mem_map.mp hv;exact posB S hs)
    (by intro v hv;obtain ⟨S,hs,rfl⟩ := mem_map.mp hv;exact posC S hs)
    rfl equal.symm (by
      intro h h0 hlt X hX Y hY sumX sumY
      obtain ⟨U,hU,ex⟩ := submultiset_lifts_through_map _ _ X hX
      obtain ⟨V,hV,ey⟩ := submultiset_lifts_through_map _ _ Y hY
      have hu : ht U = h := congrArg Multiset.sum ex |>.trans sumX
      have hv : ht V = h := congrArg Multiset.sum ey |>.trans sumY
      obtain ⟨du,eu,_,_⟩ := boundary_block_accounting m hm U (fun S hs => left S (mem_of_le hU hs))
      obtain ⟨dv,ev,_,_⟩ := boundary_block_accounting m hm V (fun S hs => right S (mem_of_le hV hs))
      change ht U + mass U = 2*U.join.card at eu
      change ht V + mass V = 2*V.join.card at ev
      let z := (mass U+mass V)/2
      have z2 : 2*z = mass U+mass V := by dsimp [z];omega
      have zle : z ≤ k := by have := ml U B hU;have := ml V C hV;omega
      let W := planar_corner_opposite_side_sequence m z U.join V.join
      have sub : W ≤ planar_corner_opposite_side_sequence m k B.join C.join := planar_corner_opposite_side_sequence_sub _ zle (subset _ _ hU) (subset _ _ hV)
      have still : W ≠ 0 := by
        intro ez
        have eq := congrArg Multiset.card ez
        simp only [W,planar_corner_opposite_side_sequence,card_add,card_replicate,card_map,card_zero] at eq
        omega
      have Wz : W.sum = 0 := by
        change (planar_corner_opposite_side_sequence m z U.join V.join).sum = 0
        rw [planar_corner_opposite_side_sequence_sums,Prod.ext_iff]
        simp only [Prod.fst_zero,Prod.snd_zero]
        have i : (z:ℤ)-U.join.card+V.join.card = mass V := by omega
        have j : (z:ℤ)+U.join.card-V.join.card = mass U := by omega
        constructor
        · linear_combination (m:ℤ)*i - coeff V dv
        · linear_combination (m:ℤ)*j - coeff U du
      have same := congrArg Multiset.card (minimal.2.2 W sub still Wz)
      simp only [W,planar_corner_opposite_side_sequence,card_add,card_replicate,card_map] at same
      have su := card_le_card (subset _ _ hU)
      have sv := card_le_card (subset _ _ hV)
      have cu : U.join.card = B.join.card := by omega
      have ju := eq_of_le_of_card_le (subset _ _ hU) cu.ge
      have mu : mass U = mass B := congrArg (fun s : Multiset ℕ => s.sum/m) ju
      omega)
  refine ⟨by simpa only [card_map] using packing,equal,?_⟩
  change ht B*(k+B.join.card+C.join.card)+mass B*mass C = _
  have l : k+B.join.card+C.join.card = 2*B.join.card+mass C := by omega
  rw [l]
  nlinarith only [congrArg (fun v => v*mass C) eB,congrArg (fun v => v*(2*B.join.card)) (show ht B+mass C=2*C.join.card by omega)]

private theorem boundary_least_prime_le_coprime (m v : ℕ) (v2 : 2 ≤ v) (cop : m.Coprime v) :
    nat_least_prime_not_dvd m ≤ v := by
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have d : p ∣ v := Nat.minFac_dvd _
  have np : ¬p ∣ m := by
    intro dm
    have one := Nat.dvd_gcd dm d
    rw [show m.gcd v=1 from cop] at one
    exact hp.not_dvd_one one
  exact (Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬q ∣ m}) ⟨hp,np⟩).trans
    (Nat.le_of_dvd (by omega) d)

private theorem boundary_least_prime_small (m : ℕ) (hm : 3 ≤ m) :
    2*nat_least_prime_not_dvd m ≤ m ∨
      (m=3 ∧ nat_least_prime_not_dvd m ≤ 2) ∨
      (m=4 ∧ nat_least_prime_not_dvd m ≤ 3) ∨
      (m=6 ∧ nat_least_prime_not_dvd m ≤ 5) := by
  by_cases even : m%2=0
  · let k := m/2
    have eq : m = 2*k := by dsimp [k];omega
    by_cases low : k < 4
    · have cases : m=4 ∨ m=6 := by omega
      rcases cases with rfl|rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,boundary_least_prime_le_coprime 4 3 (by decide) (by decide)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,boundary_least_prime_le_coprime 6 5 (by decide) (by decide)⟩))
    · let d := if k%2=0 then 1 else 2
      let v := k-d
      have ed : v+d = k := by dsimp [v,d];split <;> omega
      have ov : Odd v := by
        rw [Nat.odd_iff];dsimp [v,d];split <;> omega
      have c2 : Nat.Coprime 2 v := Nat.coprime_two_left.mpr ov
      have cv : d.Coprime v := by dsimp [d];split <;> first | exact Nat.coprime_one_left _ | exact c2
      have ck : k.Coprime v := by rw [← ed,add_comm,Nat.coprime_add_self_left];exact cv
      have cc : m.Coprime v := eq ▸ Nat.Coprime.mul_left c2 ck
      have v2 : 2 ≤ v := by dsimp [v,d];split <;> omega
      exact Or.inl (by have := boundary_least_prime_le_coprime m v v2 cc;omega)
  · have c : m.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have le := boundary_least_prime_le_coprime m 2 (by decide) c
    by_cases m3 : m=3
    · exact Or.inr (Or.inl ⟨m3,le⟩)
    · exact Or.inl (by omega)

private theorem two_side_near_block_dimensions (m q A B R S u v H L : ℤ)
    (hm : 2 ≤ m) (hq : 1 ≤ q) (a0 : 0 < A) (b0 : 0 < B)
    (rp : 0 ≤ R) (sp : 0 ≤ S) (rmax : R ≤ m*A) (smax : S ≤ m*B)
    (u0 : A ≤ u) (v0 : B ≤ v) (heightL : H+u=2*R) (heightR : H+v=2*S)
    (lengthL : L=2*R+v) (lengthR : L=2*S+u)
    (pack : A*B ≤ H) (identity : H*L+u*v=4*R*S)
    (near : 4*m^2 ≤ L+q) :
    A < 2*m ∧ B < 2*m ∧ u ≤ q*A ∧ v ≤ q*B ∧
      2*m ≤ A+q ∧ 2*m ≤ B+q ∧
      4*m*(m*A-R) ≤ (q-1)*A ∧ 4*m*(m*B-S) ≤ (q-1)*B := by
  have boundA : A < 2*m := by
    apply (mul_lt_mul_iff_left₀ b0).mp
    nlinarith only [pack,heightR,smax,v0,b0]
  have boundB : B < 2*m := by
    apply (mul_lt_mul_iff_right₀ a0).mp
    nlinarith only [pack,heightL,rmax,u0,a0]
  have L0 : 0 ≤ L := by omega
  have inter : (4*m^2-q)*A*B+u*v ≤ 4*R*S := by
    have h1 := mul_le_mul_of_nonneg_right (show 4*m^2-q ≤ L by linarith) (mul_pos a0 b0).le
    have h2 := mul_le_mul_of_nonneg_left pack L0
    nlinarith only [h1,h2,identity]
  have uv : u*v ≤ q*A*B := by
    have rr := mul_le_mul rmax smax sp (mul_nonneg (by omega) a0.le)
    nlinarith only [rr,inter]
  have ub : u ≤ q*A := by
    apply (mul_le_mul_iff_left₀ b0).mp
    have uu := mul_le_mul_of_nonneg_left v0 (show 0 ≤ u by omega)
    nlinarith only [uu,uv]
  have vb : v ≤ q*B := by
    apply (mul_le_mul_iff_right₀ a0).mp
    have vv := mul_le_mul_of_nonneg_right u0 (show 0 ≤ v by omega)
    nlinarith only [vv,uv]
  have la : 2*m ≤ A+q := by
    by_contra! lt
    have zz := mul_le_mul_of_nonneg_left (show A+q ≤ 2*m-1 by omega) (show 0 ≤ 2*m by omega)
    have small := mul_le_mul_of_nonneg_left (show B ≤ 2*m-1 by omega) (show 0 ≤ q by omega)
    nlinarith only [zz,small,rmax,vb,lengthL,near,hm]
  have lb : 2*m ≤ B+q := by
    by_contra! lt
    have zz := mul_le_mul_of_nonneg_left (show B+q ≤ 2*m-1 by omega) (show 0 ≤ 2*m by omega)
    have small := mul_le_mul_of_nonneg_left (show A ≤ 2*m-1 by omega) (show 0 ≤ q by omega)
    nlinarith only [zz,small,smax,ub,lengthR,near,hm]
  have low := mul_le_mul u0 v0 b0.le (show 0 ≤ u by omega)
  refine ⟨boundA,boundB,ub,vb,la,lb,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ b0).mp
    have le := mul_le_mul_of_nonneg_left smax rp
    nlinarith only [inter,low,le]
  · apply (mul_le_mul_iff_left₀ a0).mp
    have le := mul_le_mul_of_nonneg_right rmax sp
    nlinarith only [inter,low,le]

private theorem boundary_one_residue_scarcity (m q A D w : ℤ)
    (hm : 3 ≤ m) (q0 : 1 ≤ q) (a0 : 0 < A) (d0 : 0 ≤ D)
    (cases : 2*q ≤ m ∨ (m=3 ∧ q ≤ 2) ∨ (m=4 ∧ q ≤ 3) ∨ (m=6 ∧ q ≤ 5))
    (num : 2*m ≤ A+q) (cap : A < 2*m) (deficit : 4*m*D ≤ (q-1)*A)
    (scarce : w < m) (cost : (m+1)*A ≤ q*A+m*D+w) : False := by
  have d : 2*D < q-1 ∨ (q=1 ∧ D=0) := by
    by_cases q1 : q=1
    · right;refine ⟨q1,?_⟩
      have z : 0 ≤ m*D := mul_nonneg (by omega) d0
      have e : m*D=0 := by nlinarith only [q1 ▸ deficit,z]
      rcases mul_eq_zero.mp e with z|z <;> omega
    · left
      have small := mul_lt_mul_of_pos_left cap (show 0 < q-1 by omega)
      apply (mul_lt_mul_iff_right₀ (show 0 < 2*m by omega)).mp
      nlinarith only [deficit,small]
  rcases cases with low|⟨rfl,lo⟩|⟨rfl,lo⟩|⟨rfl,lo⟩
  · have da : D+1 ≤ A := by omega
    have big : m ≤ A := by omega
    have zz := mul_le_mul_of_nonneg_right (show 2*q ≤ m from low) a0.le
    have zz' := mul_le_mul_of_nonneg_left (show 2*D+2 ≤ A by omega) (show 0 ≤ m by omega)
    nlinarith only [cost,zz,zz',scarce,a0]
  · have := mul_le_mul_of_nonneg_right lo a0.le
    nlinarith [cost,show D=0 by omega]
  · have := mul_le_mul_of_nonneg_right lo a0.le
    nlinarith [cost,show D=0 by omega]
  · have := mul_le_mul_of_nonneg_right lo a0.le
    nlinarith [cost,show D≤1 by omega]

private theorem boundary_multiset_card_sum_one (S : Multiset ℕ) (pos : ∀ v ∈ S, 0 < v)
    (eq : S.sum = S.card) : S = replicate S.card 1 := by
  have lower (U : Multiset ℕ) (p : ∀ v ∈ U,0 < v) : U.card ≤ U.sum := by
    simpa using (Multiset.card_nsmul_le_sum (a:=1) (s:=U) (fun x hx => p x hx))
  rw [eq_replicate_card]
  intro v hv
  obtain ⟨U,ue⟩ := exists_cons_of_mem hv
  have lo := lower U (fun z hz => pos z (ue ▸ mem_cons_of_mem hz))
  rw [ue,sum_cons,card_cons] at eq
  have := pos v hv
  omega

private theorem boundary_many_ones_impossible (m k : ℕ) (S T : Multiset ℕ)
    (hk : 0 < k) (s : m ≤ S.count 1) (t : m ≤ T.count 1)
    (long : 2*m+1 < k+S.card+T.card)
    (minimal : multiset_is_minimal_zero_sum (planar_corner_opposite_side_sequence m k S T)) : False := by
  let W := planar_corner_opposite_side_sequence m 1 (replicate m 1) (replicate m 1)
  have le : W ≤ planar_corner_opposite_side_sequence m k S T := planar_corner_opposite_side_sequence_sub _ hk
    (le_count_iff_replicate_le.mp s) (le_count_iff_replicate_le.mp t)
  have nz : W ≠ 0 := by
    intro z
    have eq := congrArg Multiset.card z
    simp [W,planar_corner_opposite_side_sequence] at eq
  have zs : W.sum = 0 := by
    change (planar_corner_opposite_side_sequence m 1 (replicate m 1) (replicate m 1)).sum = 0
    rw [planar_corner_opposite_side_sequence_sums]
    ext <;> simp [nsmul_eq_mul] <;> ring
  have e := congrArg Multiset.card (minimal.2.2 W le nz zs)
  simp [W,planar_corner_opposite_side_sequence] at e
  omega

private theorem boundary_lengths (m k : ℕ) (hm : 0 < m) (S T : Multiset ℕ)
    (z : (planar_corner_opposite_side_sequence m k S T).sum = 0) :
    m ∣ S.sum ∧ m ∣ T.sum ∧ k+S.card+T.card = 2*S.card+T.sum/m ∧
      k+S.card+T.card = 2*T.card+S.sum/m := by
  rw [planar_corner_opposite_side_sequence_sums,Prod.ext_iff] at z
  simp only [Prod.fst_zero,Prod.snd_zero] at z
  have ex : (T.sum:ℤ) = (m:ℤ)*((k:ℤ)-S.card+T.card) := by linear_combination -z.1
  have ey : (S.sum:ℤ) = (m:ℤ)*((k:ℤ)+S.card-T.card) := by linear_combination -z.2
  have ds : m ∣ S.sum := by exact_mod_cast (show (m:ℤ) ∣ S.sum from ⟨_,ey⟩)
  have dt : m ∣ T.sum := by exact_mod_cast (show (m:ℤ) ∣ T.sum from ⟨_,ex⟩)
  have mne : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have u : ((S.sum/m:ℕ):ℤ) = (k:ℤ)+S.card-T.card := by
    apply mul_left_cancel₀ mne
    rw [← ey]
    exact_mod_cast (Nat.mul_div_cancel' ds)
  have v : ((T.sum/m:ℕ):ℤ) = (k:ℤ)-S.card+T.card := by
    apply mul_left_cancel₀ mne
    rw [← ex]
    exact_mod_cast (Nat.mul_div_cancel' dt)
  exact ⟨ds,dt,by omega,by omega⟩

private theorem boundary_block_card_le (m : ℕ) (P : Multiset (Multiset ℕ))
    (le : ∀ S ∈ P, S.card ≤ m) : P.join.card ≤ m*P.card := by
  rw [card_join]
  have e := Multiset.sum_le_card_nsmul (P.map card) m (by
    intro v hv;obtain ⟨S,hs,rfl⟩ := mem_map.mp hv;exact le S hs)
  simpa [nsmul_eq_mul,mul_comm] using e

private def btotal {α : Type*} (S : Multiset α) (f : α → ℤ) : ℤ := (S.map f).sum

private theorem btotal_cons {α : Type*} (v : α) (S : Multiset α) (f : α → ℤ) :
    btotal (v ::ₘ S) f = f v + btotal S f := by simp only [btotal,map_cons,sum_cons]

private theorem btotal_linear {α : Type*} (S : Multiset α) (f g : α → ℤ) (c a b : ℤ) :
    btotal S (fun x => c+a*f x+b*g x) = c*S.card + a*btotal S f+b*btotal S g := by
  induction S using Multiset.induction_on with
  | empty => simp [btotal]
  | cons v S ih =>
    rw [btotal_cons,ih,btotal_cons,btotal_cons,card_cons,Nat.cast_add,Nat.cast_one]
    ring

private theorem btotal_zero_iff {α : Type*} (S : Multiset α) (f : α → ℤ)
    (pos : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ btotal S f ∧ (btotal S f ≤ 0 → ∀ x ∈ S,f x = 0) := by
  induction S using Multiset.induction_on with
  | empty => simp [btotal]
  | cons v S ih =>
    have first := pos v (mem_cons_self ..)
    obtain ⟨nonneg,zero⟩ := ih (fun x hx => pos x (mem_cons_of_mem hx))
    rw [btotal_cons]
    refine ⟨by omega,?_⟩
    intro less x hx
    rcases mem_cons.mp hx with rfl|hx
    · omega
    · exact zero (by omega) x hx

private theorem btotal_length_mass (m : ℕ) (hm : 0 < m) (P : Multiset (Multiset ℕ))
    (good : ∀ Z ∈ P, m ∣ Z.sum) :
    btotal P (fun Z => (Z.card:ℤ)) = (P.join.card:ℤ) ∧
    btotal P (fun Z => ((Z.sum/m:ℕ):ℤ)) = ((P.join.sum/m:ℕ):ℤ) ∧ m ∣ P.join.sum := by
  induction P using Multiset.induction_on with
  | empty => simp [btotal]
  | cons S P ih =>
    obtain ⟨ec,eu,dd⟩ := ih (fun z hz => good z (mem_cons_of_mem hz))
    have ds := good S (mem_cons_self ..)
    have add : (S.sum+P.join.sum)/m = S.sum/m+P.join.sum/m := by
      obtain ⟨a,ha⟩ := ds
      obtain ⟨b,hb⟩ := dd
      rw [ha,hb,← Nat.mul_add,Nat.mul_div_cancel_left _ hm,Nat.mul_div_cancel_left _ hm,Nat.mul_div_cancel_left _ hm]
    simp only [btotal_cons,join_cons,card_add,sum_add,ec,eu,add,Nat.cast_add]
    exact ⟨True.intro,True.intro,dvd_add ds dd⟩

private theorem boundary_all_pair_costs_equal (m q H L : ℕ) (B C : Multiset (Multiset ℕ))
    (hm : 0 < m) (dl : ∀ S ∈ B,m ∣ S.sum) (dr : ∀ S ∈ C,m ∣ S.sum)
    (pack : B.card*C.card ≤ H)
    (identity : H*L + (B.join.sum/m)*(C.join.sum/m) = 4*B.join.card*C.join.card)
    (near : 4*m^2 ≤ L+q)
    (pointwise : ∀ S ∈ B,∀ T ∈ C,(4*(m:ℤ)^2-q) +
      ((S.sum/m:ℕ):ℤ)*((T.sum/m:ℕ):ℤ) ≥ 4*(S.card:ℤ)*T.card) :
    (∀ S ∈ B,∀ T ∈ C,(4*(m:ℤ)^2-q) +
      ((S.sum/m:ℕ):ℤ)*((T.sum/m:ℕ):ℤ) = 4*(S.card:ℤ)*T.card) ∧
    (0 < B.card → 0 < C.card → L+q = 4*m^2) := by
  let price : ℤ := 4*(m:ℤ)^2-q
  let f (S T : Multiset ℕ) : ℤ := price+((S.sum/m:ℕ):ℤ)*((T.sum/m:ℕ):ℤ)+(-4*S.card)*T.card
  obtain ⟨b1,b2,_⟩ := btotal_length_mass m hm B dl
  obtain ⟨c1,c2,_⟩ := btotal_length_mass m hm C dr
  have row (S : Multiset ℕ) : btotal C (f S) = price*C.card +
      ((C.join.sum/m:ℕ):ℤ)*((S.sum/m:ℕ):ℤ) + (-4*(C.join.card:ℤ))*S.card := by
    change btotal C (fun T => price + ((S.sum/m:ℕ):ℤ)*((T.sum/m:ℕ):ℤ)+(-4*S.card)*T.card) = _
    rw [btotal_linear,c1,c2];ring
  have whole : btotal B (fun S => btotal C (f S)) = price*C.card*B.card +
      ((C.join.sum/m:ℕ):ℤ)*((B.join.sum/m:ℕ):ℤ) + (-4*(C.join.card:ℤ))*B.join.card := by
    simp only [row,btotal_linear,b1,b2]
  have nonpos : btotal B (fun S => btotal C (f S)) ≤ 0 := by
    rw [whole]
    have p : price ≤ L := by
      have h : 4*(m:ℤ)^2 ≤ (L:ℤ)+q := by exact_mod_cast near
      dsimp [price];linarith
    have p1 := mul_le_mul_of_nonneg_right p (show 0 ≤ (B.card:ℤ)*C.card by positivity)
    have pk : (B.card:ℤ)*C.card ≤ H := by exact_mod_cast pack
    have p2 := mul_le_mul_of_nonneg_left pk (show 0 ≤ (L:ℤ) by positivity)
    have e : (H:ℤ)*L + ((B.join.sum/m:ℕ):ℤ)*((C.join.sum/m:ℕ):ℤ) = 4*(B.join.card:ℤ)*C.join.card := by exact_mod_cast identity
    nlinarith only [p1,p2,e]
  have positive (S) (hs : S ∈ B) (T) (ht : T ∈ C) : 0 ≤ f S T := by
    have h := pointwise S hs T ht
    dsimp only [f,price]
    nlinarith only [h]
  obtain ⟨lower,zero⟩ := btotal_zero_iff B _ (fun S hs => (btotal_zero_iff C _ (positive S hs)).1)
  constructor
  · intro S hs T ht
    have e := (btotal_zero_iff C _ (positive S hs)).2 (zero nonpos S hs).le T ht
    dsimp only [f,price] at e
    nlinarith only [e]
  · intro b c
    have bc : 0 < (B.card:ℤ)*C.card := by exact_mod_cast Nat.mul_pos b c
    have le : (B.card:ℤ)*C.card ≤ H := by exact_mod_cast pack
    have e : (H:ℤ)*L + ((B.join.sum/m:ℕ):ℤ)*((C.join.sum/m:ℕ):ℤ) = 4*(B.join.card:ℤ)*C.join.card := by exact_mod_cast identity
    have mass := mul_le_mul_of_nonneg_left le (show 0 ≤ (L:ℤ) by positivity)
    rw [whole] at lower
    have bound : (L:ℤ) ≤ price := by
      apply (mul_le_mul_iff_left₀ bc).mp
      nlinarith only [lower,e,mass]
    dsimp [price] at bound
    have near' : 4*(m:ℤ)^2 ≤ (L:ℤ)+q := by exact_mod_cast near
    exact_mod_cast (show (L:ℤ)+q = 4*(m:ℤ)^2 by linarith)

private theorem boundary_block_cost (m g : ℕ) (hm : 0 < m) (gm : g < m) (S : Multiset ℕ)
    (len : S.card = m) (res : ∀ v ∈ S,v%m = g) :
    g ≤ S.sum/m ∧ (S.sum/m = g → m ∣ S.sum → ∀ v ∈ S,v = g) := by
  have lower (U : Multiset ℕ) (r : ∀ v ∈ U,v%m = g) : g*U.card ≤ U.sum := by
    have := Multiset.card_nsmul_le_sum (s:=U) (a:=g) (fun v hv => (r v hv) ▸ Nat.mod_le v m)
    simpa [nsmul_eq_mul,mul_comm] using this
  have hs := lower S res
  rw [len] at hs
  refine ⟨(Nat.le_div_iff_mul_le hm).mpr hs,?_⟩
  intro h dv v hv
  have zs := Nat.div_mul_cancel dv
  obtain ⟨U,eq⟩ := exists_cons_of_mem hv
  have lo := lower U (fun z hz => res z (eq ▸ mem_cons_of_mem hz))
  have lv := (res v hv) ▸ Nat.mod_le v m
  rw [h,eq,sum_cons] at zs
  rw [eq,card_cons] at len
  nlinarith only [zs,lo,lv,congrArg (g*·) len]

private theorem boundary_one_block_charge (m : ℕ) (hm : 2 ≤ m) (S : Multiset ℕ)
    (len : S.card ≤ m) (ne : 0 < S.card) (dv : m ∣ S.sum)
    (pos : ∀ v ∈ S,0 < v ∧ v < 2*m)
    (res : S.card = m → ∀ v ∈ S,v%m = 1) :
    (m+1:ℕ) ≤ S.sum/m + m*(m-S.card) + S.count 1 := by
  have u0 : 0 < S.sum/m := by
    have lower : S.card ≤ S.sum := by
      simpa using Multiset.card_nsmul_le_sum (a:=1) (s:=S) (fun v hv => (pos v hv).1)
    by_contra! zero
    have n : S.sum/m = 0 := Nat.eq_zero_of_not_pos (by omega)
    have eq := Nat.div_mul_cancel dv
    rw [n,zero_mul] at eq
    omega
  by_cases full : S.card = m
  · have estimate (U : Multiset ℕ)
        (range : ∀ v ∈ U,0 < v ∧ v < 2*m ∧ v%m = 1) :
        (m+1)*U.card ≤ U.sum + m*U.count 1 := by
      induction U using Multiset.induction_on with
      | empty => simp
      | cons v U ih =>
        obtain ⟨lo,hi,eq⟩ := range v (mem_cons_self ..)
        have prev := ih (fun z hz => range z (mem_cons_of_mem hz))
        simp only [card_cons,sum_cons,Nat.mul_add,Nat.mul_one]
        by_cases e : v = 1
        · subst v;rw [count_cons_self,Nat.mul_add,Nat.mul_one];omega
        · have one : m+1 ≤ v := by by_contra! small;rcases lt_or_eq_of_le (show v ≤ m by omega) with lt|rfl <;> simp_all [Nat.mod_eq_of_lt]
          rw [count_cons_of_ne (Ne.symm e)]
          omega
    have h := estimate S (fun v hv => ⟨(pos v hv).1,(pos v hv).2,res full v hv⟩)
    rw [full] at h ⊢
    simp only [Nat.sub_self,mul_zero,add_zero]
    have us := Nat.div_mul_cancel dv
    exact Nat.le_of_mul_le_mul_right (show (m+1)*m ≤ (S.sum/m+S.count 1)*m by nlinarith only [h,us]) (by omega)
  · have d : 1 ≤ m-S.card := by omega
    have large := Nat.mul_le_mul_left m d
    omega

private theorem boundary_one_side_charge (m : ℕ) (hm : 2 ≤ m) (P : Multiset (Multiset ℕ))
    (good : ∀ S ∈ P,0 < S.card ∧ S.card ≤ m ∧ m ∣ S.sum ∧
      (∀ v ∈ S,0 < v ∧ v < 2*m) ∧ (S.card = m → ∀ v ∈ S,v%m = 1)) :
    ((m:ℤ)+1)*P.card ≤ ((P.join.sum/m:ℕ):ℤ)+(m:ℤ)*((m:ℤ)*P.card-P.join.card)+P.join.count 1 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons S P ih =>
    obtain ⟨ne,len,dv,ps,re⟩ := good S (mem_cons_self ..)
    have old := ih (fun z hz => good z (mem_cons_of_mem hz))
    have block := boundary_one_block_charge m hm S len ne dv ps re
    obtain ⟨_,_,dp⟩ := btotal_length_mass m (by omega) P (fun z hz => (good z (mem_cons_of_mem hz)).2.2.1)
    have add : (S.sum+P.join.sum)/m = S.sum/m+P.join.sum/m := by
      obtain ⟨a,ha⟩ := dv
      obtain ⟨b,hb⟩ := dp
      rw [ha,hb,← Nat.mul_add,Nat.mul_div_cancel_left _ (by omega),Nat.mul_div_cancel_left _ (by omega),Nat.mul_div_cancel_left _ (by omega)]
    have bc : (m:ℤ)+1 ≤ ((S.sum/m:ℕ):ℤ)+(m:ℤ)*((m:ℤ)-S.card)+S.count 1 := by
      have h : ((m+1:ℕ):ℤ) ≤ ((S.sum/m + m*(m-S.card) + S.count 1:ℕ):ℤ) := by exact_mod_cast block
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub len,Nat.cast_one] using h
    simp only [join_cons,card_cons,card_add,sum_add,count_add,add,Nat.cast_add,Nat.cast_one]
    nlinarith only [bc,old]

theorem davenport_corner_two_side_near_offsets (m k : ℕ) (hm : 3 ≤ m)
    (S T : Multiset ℕ) (hk : 0 < k) (sl : S ≠ 0) (tl : T ≠ 0)
    (left : ∀ v ∈ S, 0 < v ∧ v < 2*m) (right : ∀ v ∈ T, 0 < v ∧ v < 2*m)
    (minimal : multiset_is_minimal_zero_sum (planar_corner_opposite_side_sequence m k S T))
    (near : 4*m^2 ≤ k+S.card+T.card+nat_least_prime_not_dvd m) :
    k+S.card+T.card+nat_least_prime_not_dvd m = 4*m^2 ∧
      ∃ g h : ℕ, g*h = nat_least_prime_not_dvd m ∧ S = replicate S.card g ∧ T = replicate T.card h := by
  classical
  let q := nat_least_prime_not_dvd m
  have qs := nat_least_prime_not_dvd_spec_and_bounds m (by omega)
  have qp : 2 ≤ q := qs.1.two_le
  have qbound : q ≤ 2*m := qs.2.2.1
  have cases := boundary_least_prime_small m hm
  obtain ⟨ds,dt,lL,lR⟩ := boundary_lengths m k (by omega) S T minimal.2.1
  obtain ⟨B,g,jB,gp,gm,cg,goodB⟩ := modular_short_first_block_partition m (by omega) S ds
  obtain ⟨C,h,jC,hp,hn,ch,goodC⟩ := modular_short_first_block_partition m (by omega) T dt
  subst S;subst T
  have b0 : B ≠ 0 := by rintro rfl;exact sl rfl
  have c0 : C ≠ 0 := by rintro rfl;exact tl rfl
  have facts (P : Multiset (Multiset ℕ)) (v : ℕ)
      (good : ∀ Z ∈ P,0 < Z.card ∧ Z.card ≤ m ∧ m ∣ Z.sum ∧ (Z.card = m → ∀ a ∈ Z,a%m = v))
      (side : ∀ a ∈ P.join,0 < a ∧ a < 2*m) :
      ∀ Z ∈ P,0 < Z.card ∧ m ∣ Z.sum ∧ ∀ a ∈ Z,0 < a ∧ a < 2*m :=
    fun Z hz => ⟨(good Z hz).1,(good Z hz).2.2.1,fun a ha => side a (mem_join.mpr ⟨Z,hz,ha⟩)⟩
  have fb := facts B g goodB left
  have fc := facts C h goodC right
  obtain ⟨pack,he,id⟩ := corner_two_side_block_product_bound m k (by omega) B C fb fc b0 c0 minimal
  obtain ⟨_,hB,_,ub⟩ := boundary_block_accounting m (by omega) B fb
  obtain ⟨_,hC,_,vc⟩ := boundary_block_accounting m (by omega) C fc
  rw [← he] at hC
  have r := boundary_block_card_le m B (fun z hz => (goodB z hz).2.1)
  have s := boundary_block_card_le m C (fun z hz => (goodC z hz).2.1)
  have hdim := two_side_near_block_dimensions (m:ℤ) q B.card C.card B.join.card C.join.card
    (B.join.sum/m:ℕ) (C.join.sum/m:ℕ) (B.map (boundaryBlockHeight m)).sum (k+B.join.card+C.join.card:ℕ)
    (by exact_mod_cast (show 2 ≤ m by omega)) (by exact_mod_cast (show 1 ≤ q by omega))
    (by exact_mod_cast card_pos.mpr b0) (by exact_mod_cast card_pos.mpr c0) (by positivity) (by positivity)
    (by exact_mod_cast r) (by exact_mod_cast s) (by exact_mod_cast ub) (by exact_mod_cast vc)
    (by exact_mod_cast hB) (by exact_mod_cast hC) (by exact_mod_cast lL) (by exact_mod_cast lR)
    (by exact_mod_cast pack) (by exact_mod_cast id) (by exact_mod_cast near)
  obtain ⟨aMax,bMax,um,vm,ba,ca,dr,dc⟩ := hdim
  have prod : q ≤ g*h := by
    by_cases gh : g*h = 1
    · obtain rfl := Nat.eq_one_of_mul_eq_one_left gh
      obtain rfl := Nat.eq_one_of_mul_eq_one_right gh
      have abundant (P : Multiset (Multiset ℕ))
          (side : ∀ a ∈ P.join,0 < a ∧ a < 2*m)
          (good : ∀ Z ∈ P,0 < Z.card ∧ Z.card ≤ m ∧ m ∣ Z.sum ∧ (Z.card = m → ∀ a ∈ Z,a%m = 1))
          (mx : (P.card:ℤ) < 2*m) (lo : 2*(m:ℤ) ≤ P.card+q)
          (mass : ((P.join.sum/m:ℕ):ℤ) ≤ (q:ℤ)*P.card)
          (d : 4*(m:ℤ)*((m:ℤ)*P.card-P.join.card) ≤ ((q:ℤ)-1)*P.card)
          (max : P.join.card ≤ m*P.card) (np : P ≠ 0) : m ≤ P.join.count 1 := by
        by_contra! scarce
        have charge := boundary_one_side_charge m (by omega) P (by
          intro Z hz
          obtain ⟨ne,sz,dv,rs⟩ := good Z hz
          exact ⟨ne,sz,dv,fun a ha => side a (mem_join.mpr ⟨Z,hz,ha⟩),rs⟩)
        have c : 2*(q:ℤ) ≤ m ∨ ((m:ℤ) = 3 ∧ (q:ℤ) ≤ 2) ∨
            ((m:ℤ) = 4 ∧ (q:ℤ) ≤ 3) ∨ ((m:ℤ) = 6 ∧ (q:ℤ) ≤ 5) := by
          change 2*q ≤ m ∨ (m = 3 ∧ q ≤ 2) ∨ (m = 4 ∧ q ≤ 3) ∨ (m = 6 ∧ q ≤ 5) at cases
          exact_mod_cast cases
        have cap : (P.join.card:ℤ) ≤ (m:ℤ)*P.card := by exact_mod_cast max
        exact boundary_one_residue_scarcity m q P.card ((m:ℤ)*P.card-P.join.card) (P.join.count 1)
          (by exact_mod_cast hm) (by exact_mod_cast (show 1 ≤ q by omega)) (by exact_mod_cast card_pos.mpr np)
          (by linarith) c lo mx d (by exact_mod_cast scarce) (by linarith)
      exact False.elim (boundary_many_ones_impossible m k B.join C.join hk
        (abundant B left goodB aMax ba um dr r b0) (abundant C right goodC bMax ca vm dc s c0)
        (by change 4*m^2 ≤ _+q at near;nlinarith [qbound,hm]) minimal)
    · exact boundary_least_prime_le_coprime m (g*h) (by have := Nat.mul_pos gp hp;omega) (cg.mul_right ch)
  let u (Z : Multiset ℕ) : ℤ := (Z.sum/m:ℕ)
  let z (Z : Multiset ℕ) : ℤ := Z.card
  let price : ℤ := 4*(m:ℤ)^2-q
  have short (U V : Multiset ℕ) (su : U.card ≤ m) (sv : V.card ≤ m) (lt : U.card < m) :
      4*z U*z V < price+u U*u V := by
    have hi : z U ≤ (m:ℤ)-1 := by dsimp [z];omega
    have vz : z V ≤ (m:ℤ) := by dsimp [z];exact_mod_cast sv
    have zero : 0 ≤ z V := by dsimp [z];positivity
    have h := mul_le_mul hi vz zero (show 0 ≤ (m:ℤ)-1 by omega)
    have pr : 0 ≤ u U*u V := by dsimp [u];positivity
    dsimp [price]
    have bound : (q:ℤ) ≤ 2*(m:ℤ) := by exact_mod_cast qbound
    nlinarith only [h,pr,bound,show (0:ℤ) < m by positivity]
  have locality (U) (hu : U ∈ B) (V) (hv : V ∈ C) :
      4*z U*z V ≤ price+u U*u V := by
    have su := (goodB U hu).2.1
    have sv := (goodC V hv).2.1
    rcases lt_or_eq_of_le su with lt|eu
    · exact (short U V su sv lt).le
    rcases lt_or_eq_of_le sv with lt|ev
    · have h := short V U sv su lt;nlinarith only [h]
    have gu := (boundary_block_cost m g (by omega) gm U eu ((goodB U hu).2.2.2 eu)).1
    have hv' := (boundary_block_cost m h (by omega) hn V ev ((goodC V hv).2.2.2 ev)).1
    have le : q ≤ (U.sum/m)*(V.sum/m) := prod.trans (Nat.mul_le_mul gu hv')
    have cast : (q:ℤ) ≤ u U*u V := by dsimp [u];exact_mod_cast le
    dsimp [z,price];rw [eu,ev];nlinarith only [cast]
  obtain ⟨eq,length⟩ := boundary_all_pair_costs_equal m q _ _ B C (by omega)
    (fun U hu => (fb U hu).2.1) (fun V hv => (fc V hv).2.1) pack id near locality
  have uniform (U) (hu : U ∈ B) (V) (hv : V ∈ C) :
      g*h = q ∧ (∀ x ∈ U,x = g) ∧ (∀ y ∈ V,y = h) := by
    have e : price+u U*u V = 4*z U*z V := eq U hu V hv
    have su := (goodB U hu).2.1
    have sv := (goodC V hv).2.1
    have eu : U.card = m := by
      by_contra ne
      have := short U V su sv (lt_of_le_of_ne su ne)
      omega
    have ev : V.card = m := by
      by_contra ne
      have := short V U sv su (lt_of_le_of_ne sv ne)
      nlinarith only [e,this]
    have uv : (U.sum/m)*(V.sum/m) = q := by
      have zz : u U*u V = q := by dsimp [price,z] at e;rw [eu,ev] at e;nlinarith only [e]
      dsimp only [u] at zz
      exact_mod_cast zz
    obtain ⟨uc,uconst⟩ := boundary_block_cost m g (by omega) gm U eu ((goodB U hu).2.2.2 eu)
    obtain ⟨vc,vconst⟩ := boundary_block_cost m h (by omega) hn V ev ((goodC V hv).2.2.2 ev)
    have gpq : g*h = q := le_antisymm ((Nat.mul_le_mul uc vc).trans_eq uv) prod
    have Ue : U.sum/m = g := by
      apply le_antisymm _ uc
      exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ vc).trans (uv.trans gpq.symm).le) hp
    have Ve : V.sum/m = h := by
      apply le_antisymm _ vc
      apply Nat.le_of_mul_le_mul_left _ gp
      calc
        g*(V.sum/m) = q := by rw [←Ue,uv]
        _ ≤ g*h := gpq.symm.le
    exact ⟨gpq,uconst Ue (fb U hu).2.1,vconst Ve (fc V hv).2.1⟩
  obtain ⟨U,uB⟩ := exists_mem_of_ne_zero b0
  obtain ⟨V,vC⟩ := exists_mem_of_ne_zero c0
  refine ⟨length (card_pos.mpr b0) (card_pos.mpr c0),g,h,(uniform U uB V vC).1,eq_replicate_card.mpr ?_,eq_replicate_card.mpr ?_⟩
  · intro x hx
    obtain ⟨W,hw,hx⟩ := mem_join.mp hx
    exact (uniform W hw V vC).2.1 x hx
  · intro x hx
    obtain ⟨W,hw,hx⟩ := mem_join.mp hx
    exact (uniform U uB W hw).2.2 x hx
