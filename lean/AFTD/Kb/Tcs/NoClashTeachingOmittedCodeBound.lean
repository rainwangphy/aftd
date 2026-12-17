import AFTD.Prelude
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.C

/-!
# no_clash_teaching_omitted_code_bound

Topic: learning   Node: c6bf92f0e59e

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Extend the puncture argument using opposite corners of squares. Pack omissions having no incoming marks. Distribute the cost of edges between omissions by distance to the packing, and use equal sharing under double coverage.

For binary words H on n coordinates, a no-clash teaching map T assigns each word at most p coordinates, such that any two words differ somewhere on the union of their assigned sets. There exists a set C of omitted words with mutual Hamming distances at least three such that n 2^n + 2 |Hᶜ| ≤ 2p |H| + 2n |Hᶜ| + 2 |C|. In case of equality, if each omitted word outside C is within distance two of two distinct members of C, then every omitted word belongs to C.
-/

open Finset StablePuncture
namespace TeachingCode
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X} {p : ℕ}

structure MapOK (H : Set (Word X)) (T : Word X → Finset X) (p : ℕ) : Prop where
  size : ∀ w ∈ H, (T w).card ≤ p
  nc : ∀ v ∈ H, ∀ w ∈ H, v ≠ w → ∃ i, (i ∈ T v ∨ i ∈ T w) ∧ v i ≠ w i

def charge (H : Set (Word X)) (T : Word X → Finset X) (w : Word X) (i : X) : ℕ :=
  if w ∈ H then if i ∈ T w then 2 else 0 else 2

def cost (H : Set (Word X)) (T : Word X → Finset X) (L : Word X → ℕ) (w : Word X) (i : X) : ℕ :=
  if w ∈ H then 0 else if flip i w ∈ H then (if i ∈ T (flip i w) then 2 else 0)
  else if L (flip i w) < L w then 2 else if L w < L (flip i w) then 0 else 1

lemma edge (g : MapOK H T p) (L : Word X → ℕ) (w : Word X) (i : X) :
    2 + cost H T L w i + cost H T L (flip i w) i ≤
      charge H T w i + charge H T (flip i w) i := by
  have s (a : w∈H) (b : flip i w∈H) : i ∈ T w ∨ i ∈ T (flip i w) := by
    have e : w ≠ flip i w := by
      intro h
      have m := congrFun h i
      rw [same] at m
      revert m; cases w i <;> decide
    obtain ⟨j,t,d⟩ := g.nc _ a _ b e
    have : j=i := by by_contra u; exact d (other u w).symm
    rwa [this] at t
  simp only [cost,charge,twice]
  split_ifs <;> first | omega | solve_by_elim | tauto

lemma twice_total (f : Word X → X → ℕ) :
    (∑ w, ∑ i, f (flip i w) i) = ∑ w, ∑ i, f w i := by
  rw [sum_comm,sum_comm (f:=f)]
  exact sum_congr rfl fun i _ => flip_sum i (fun w => f w i)

lemma pay (g : MapOK H T p) (L : Word X → ℕ) :
    Fintype.card X * 2^Fintype.card X + (∑ w, ∑ i, cost H T L w i) ≤
      2*p*H.ncard + 2*Fintype.card X*(Hᶜ).ncard := by
  have h := sum_le_sum (s:=univ) fun w _ => sum_le_sum (s:=univ) fun i _ => edge g L w i
  simp only [sum_add_distrib,twice_total] at h
  have z (w : Word X) : ∑ i, charge H T w i ≤
      (if w∈H then 2*p else 0)+(if w∈Hᶜ then 2*Fintype.card X else 0) := by
    by_cases m : w∈H
    · simp only [charge,m,ite_true,Set.mem_compl_iff,not_true_eq_false,ite_false,add_zero]
      rw [← sum_filter,sum_const,smul_eq_mul]
      have r : univ.filter (fun i => i∈T w) = T w := by ext; simp
      rw [r,mul_comm]
      exact Nat.mul_le_mul_left _ (g.size _ m)
    simp [charge,m,mul_comm]
  have q := sum_le_sum (s:=univ) fun w _ => z w
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
  have eq (A : Set (Word X)) [DecidablePred (fun w => w∈A)] : (univ.filter (fun w => w∈A)).card = A.ncard := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext; simp
  rw [@eq H _,@eq Hᶜ _] at q
  simp only [sum_const,card_univ,smul_eq_mul,Word,Fintype.card_fun,Fintype.card_bool] at h
  linarith only [h,q]

def Paid (H : Set (Word X)) (T : Word X → Finset X) (w : Word X) (i : X) :=
  flip i w ∈ H ∧ i∈T (flip i w)
def Clean (H : Set (Word X)) (T : Word X → Finset X) (w : Word X) :=
  w∉H ∧ ∀ i, ¬Paid H T w i

def Sparse (C : Finset (Word X)) :=
  ∀ x ∈ C, ∀ y ∈ C, x≠y → 3 ≤ hammingDist x y

lemma packing (H : Set (Word X)) (T : Word X → Finset X) :
    ∃ C : Finset (Word X), Sparse C ∧ (∀ x ∈ C, Clean H T x) ∧
      ∀ z, Clean H T z → z ∉ C → ∃ x ∈ C, hammingDist z x ≤ 2 := by
  let F := (univ : Finset (Finset (Word X))).filter fun C => Sparse C ∧ ∀ x ∈ C,Clean H T x
  have E : ∅ ∈ F := by exact mem_filter.mpr ⟨mem_univ _,by simp [Sparse]⟩
  obtain ⟨C,h,r⟩ := exists_max_image F Finset.card ⟨_,E⟩
  obtain ⟨s,a⟩ := (mem_filter.mp h).2
  refine ⟨C,s,a,?_⟩
  intro z b n
  by_contra! u
  have j : insert z C ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|m <;> rcases mem_insert.mp hy with rfl|l
      · exact False.elim (ne rfl)
      · exact u _ l
      · rw [hammingDist_comm]; exact u _ m
      · exact s _ m _ l ne
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact b
    exact a _ m
  have l := r _ j
  rw [card_insert_of_notMem n] at l
  omega

lemma neighbor (w : Word X) (i : X) : hammingDist w (flip i w) ≤ 1 := by
  exact card_le_one.mpr fun j hj k hk =>
    have nm (a : X) (m : w a ≠ flip i w a) : a=i := by by_contra ne;exact m (other ne w).symm
    (nm j (mem_filter.mp hj).2).trans (nm k (mem_filter.mp hk).2).symm

lemma cross (g : MapOK H T p) (z a : Word X) (ha : Clean H T a)
    (ne : z ≠ a) (d : hammingDist z a ≤ 2) :
    ∃ i, (flip i z ∉ H ∨ Paid H T z i) ∧ hammingDist (flip i z) a ≤ 1 := by
  let F := univ.filter (fun i : X => z i ≠ a i)
  have ne' : F.Nonempty := by
    obtain ⟨i,m⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have drop (i : X) (m : i∈F) : hammingDist (flip i z) a ≤ 1 := by
    have aux : univ.filter (fun j => flip i z j ≠ a j) ⊆ F.erase i := by
      intro j hj
      have q := (mem_filter.mp hj).2
      by_cases e : j=i
      · subst j
        have t := (mem_filter.mp m).2
        rw [same] at q
        exfalso
        revert t q
        cases z i <;> cases a i <;> decide
      exact mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by rwa [other e] at q⟩⟩
    refine (card_le_card aux).trans ?_
    rw [card_erase_of_mem m]
    exact Nat.sub_le_iff_le_add.mpr d
  by_contra! u
  have h (i : X) (m : i∈F) : flip i z ∈ H ∧ i ∉ T (flip i z) := by
    have h := u i
    by_cases e : flip i z ∈ H
    · exact ⟨e,fun b => not_lt_of_ge (drop i m) (h (Or.inr ⟨e,b⟩))⟩
    exact False.elim (not_lt_of_ge (drop i m) (h (Or.inl e)))
  obtain ⟨i,m⟩ := ne'
  have l : hammingDist (flip i z) a = 1 := by
    have n : flip i z ≠ a := fun e => ha.1 (e ▸ (h i m).1)
    have := mt (hammingDist_eq_zero (x:=flip i z) (y:=a)).mp n
    have := drop i m
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp l
  have jd := (mem_filter.mp (show j ∈ univ.filter (fun k => flip i z k ≠ a k) by
    rw [hj];simp)).2
  have ji : j ≠ i := by
    intro e
    subst j
    have t := (mem_filter.mp m).2
    rw [same] at jd
    revert t jd
    cases z i <;> cases a i <;> decide
  have jF : j ∈ F := mem_filter.mpr ⟨mem_univ _,by rwa [other ji] at jd⟩
  have aa : flip j a = flip i z := by
    funext k
    by_cases e : k=j
    · subst k; rw [same];revert jd;cases a j <;> cases flip i z j <;> simp
    rw [other e]
    by_contra n
    have t : k∈univ.filter (fun k => flip i z k ≠ a k) := mem_filter.mpr ⟨mem_univ _,Ne.symm n⟩
    rw [hj,mem_singleton] at t
    exact e t
  have ab : flip i a = flip j z := by
    rw [←twice j (flip i a),commute a j i,aa,twice]
  have w : flip i z ≠ flip j z := by
    intro e
    have t := congrFun e i
    rw [same,other (Ne.symm ji)] at t
    revert t; cases z i <;> decide
  obtain ⟨k,t,r⟩ := g.nc _ (h _ m).1 _ (h _ jF).1 w
  by_cases a1 : k=i
  · subst k
    exact ha.2 i (by rw [Paid,ab];exact ⟨(h j jF).1,t.resolve_left (h i m).2⟩)
  by_cases a2 : k=j
  · subst k
    exact ha.2 j (by rw [Paid,aa];exact ⟨(h i m).1,t.resolve_right (h j jF).2⟩)
  exact r ((other a1 _).trans (other a2 _).symm)

def level (C : Finset (Word X)) (z : Word X) : ℕ :=
  if z∈C then 0 else if ∃ x∈C, hammingDist z x ≤ 1 then 1 else 2

lemma down (g : MapOK H T p) {C : Finset (Word X)}
    (a : ∀ x ∈ C,Clean H T x)
    (b : ∀ z,Clean H T z → z∉C → ∃ x∈C,hammingDist z x ≤ 2)
    (z : Word X) (n : z∉C) (h : z∉H) :
    2 ≤ ∑ i, cost H T (level C) z i := by
  by_cases q : ∃ i,Paid H T z i
  · obtain ⟨i,u,v⟩ := q
    refine le_trans ?_ (single_le_sum (f:=cost H T (level C) z) (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp [cost,h,u,v]
  have cl : Clean H T z := ⟨h,not_exists.mp q⟩
  obtain ⟨x,m,d⟩ := b z cl n
  by_cases t : ∃ y∈C, hammingDist z y ≤ 1
  · obtain ⟨y,my,dy⟩ := t
    have e : hammingDist z y = 1 := by
      have ne : hammingDist z y ≠ 0 := fun e => n ((eq_of_hammingDist_eq_zero e).symm ▸ my)
      omega
    obtain ⟨i,k⟩ := card_eq_one.mp e
    have eq : flip i z = y := by
      funext j
      by_cases r : j=i
      · subst j
        have v := (mem_filter.mp (show i∈univ.filter (fun j => z j ≠ y j) by rw [k];simp)).2
        rw [same]
        revert v
        cases z i <;> cases y i <;> decide
      rw [other r]
      by_contra w
      have v : j∈univ.filter (fun j => z j ≠ y j) := mem_filter.mpr ⟨mem_univ _,w⟩
      rw [k,mem_singleton] at v
      exact r v
    refine le_trans ?_ (single_le_sum (f:=cost H T (level C) z) (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp [cost,h,eq,(a _ my).1,level,my,n,show ∃ y∈C,hammingDist z y ≤ 1 from ⟨y,my,dy⟩]
  obtain ⟨i,r,l⟩ := cross g z x (a x m) (fun e => n (e.symm ▸ m)) d
  have f := r.resolve_right (cl.2 i)
  have u : level C (flip i z)<level C z := by
    simp only [level,n,t,ite_false,show ∃ x∈C,hammingDist (flip i z) x ≤ 1 from ⟨x,m,l⟩,ite_true]
    split <;> omega
  refine le_trans ?_ (single_le_sum (f:=cost H T (level C) z) (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [cost,h,f,u]

lemma account (g : MapOK H T p) {C : Finset (Word X)} (a : ∀ x∈C,Clean H T x)
    (L : Word X → ℕ) (l : ∀ z, z∉C → z∉H → 2 ≤ ∑ i,cost H T L z i) :
    Fintype.card X * 2^Fintype.card X + 2*(Hᶜ).ncard ≤
      2*p*H.ncard + 2*Fintype.card X*(Hᶜ).ncard + 2*C.card ∧
    (Fintype.card X * 2^Fintype.card X + 2*(Hᶜ).ncard =
      2*p*H.ncard + 2*Fintype.card X*(Hᶜ).ncard + 2*C.card →
        ∀ z, (if z∈Hᶜ then 2 else 0) = (∑ i,cost H T L z i) + (if z∈C then 2 else 0)) := by
  have q (z : Word X) : (if z∈Hᶜ then 2 else 0) ≤
      (∑ i,cost H T L z i) + (if z∈C then 2 else 0) := by
    by_cases h : z∈H
    · simp [h]
    by_cases m : z∈C
    · simp [h,m]
    simpa [h,m] using l z m h
  have t := sum_le_sum (s:=univ) fun z _ => q z
  have r := pay g L
  have w : (∑ z, if z∈Hᶜ then (2:ℕ) else 0) = 2*(Hᶜ).ncard := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,←Set.ncard_coe_finset]
    congr 2
    ext; simp
  have j : (∑ z, if z∈C then (2:ℕ) else 0) = 2*C.card := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
    simp
  refine ⟨?_,fun e z => ?_⟩
  · rw [sum_add_distrib,w,j] at t
    omega
  refine (sum_eq_sum_iff_of_le (s:=univ) (fun z _ => q z)).mp ?_ z (mem_univ _)
  rw [sum_add_distrib,w,j]
  rw [sum_add_distrib,w,j] at t
  omega

lemma strict (g : MapOK H T p) {C : Finset (Word X)} (s : Sparse C)
    (a : ∀ x∈C,Clean H T x)
    (b : ∀ z,Clean H T z → z∉C → ∃ x∈C,hammingDist z x ≤ 2)
    (doubleNear : ∀ z, z∉C → z∉H →
      ∃ x∈C, ∃ y∈C, x≠y ∧ hammingDist z x ≤ 2 ∧ hammingDist z y ≤ 2)
    (eq : Fintype.card X * 2^Fintype.card X + 2*(Hᶜ).ncard =
      2*p*H.ncard + 2*Fintype.card X*(Hᶜ).ncard + 2*C.card) :
    ∀ z, z∉H → z∈C := by
  let L := fun _ : Word X => 0
  have two (z : Word X) (n : z∉C) (h : z∉H) :
      2 ≤ ∑ i,cost H T L z i ∧
      ((∑ i,cost H T L z i)=2 → Clean H T z) := by
    obtain ⟨x,hx,y,hy,ne,dx,dy⟩ := doubleNear z n h
    obtain ⟨i,ri,li⟩ := cross g z x (a x hx) (fun e => n (e.symm ▸ hx)) dx
    obtain ⟨j,rj,lj⟩ := cross g z y (a y hy) (fun e => n (e.symm ▸ hy)) dy
    have ij : i≠j := by
      intro e
      subst j
      have := s _ hx _ hy ne
      have := hammingDist_triangle_left x y (flip i z)
      omega
    have pos (k : X) (r : flip k z∉H ∨ Paid H T z k) : 1 ≤ cost H T L z k := by
      rcases r with u|⟨u,v⟩
      · simp [cost,h,L,u]
      simp [cost,h,L,u,v]
    have bound (i j : X) (e : i≠j) :
        cost H T L z i + cost H T L z j ≤ ∑ k,cost H T L z k := by
      have l := sum_le_sum_of_subset (f:=cost H T L z) (subset_univ ({i,j} : Finset X))
      simpa [e] using l
    have a1 := pos _ ri
    have a2 := pos _ rj
    refine ⟨(Nat.add_le_add a1 a2).trans (bound _ _ ij),fun sum => ⟨h,?_⟩⟩
    intro k pk
    have e : cost H T L z k = 2 := by simp [cost,h,pk.1,pk.2]
    by_cases ki : k=i
    · subst k
      have := bound _ _ ij
      omega
    have := bound _ _ ki
    omega
  have w := (account g a L (fun z n h => (two z n h).1)).2 eq
  have alone (x : Word X) (m : x∈C) (i : X) : flip i x∈H := by
    have z : (∑ i,cost H T L x i)=0 := by
      have := w x
      rw [if_pos (show x∈Hᶜ from (a x m).1),if_pos m] at this
      omega
    by_contra v
    have l := single_le_sum (f:=cost H T L x) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [z] at l
    simp [cost,(a x m).1,v,L] at l
  intro z h
  by_contra n
  have c := (two z n h).2 (by simpa [n,h] using (w z).symm)
  obtain ⟨x,m,d⟩ := b z c n
  obtain ⟨i,u,v⟩ := cross g z x (a x m) (fun e => n (e.symm ▸ m)) d
  have r := u.resolve_right (c.2 _)
  by_cases e : flip i z=x
  · exact h (by simpa using (show flip i (flip i z) ∈ H from e.symm ▸ alone x m i))
  have l : hammingDist (flip i z) x = 1 := by
    have := mt (hammingDist_eq_zero (x:=flip i z) (y:=x)).mp e
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp l
  apply r
  convert alone x m j using 1
  funext k
  by_cases k1 : k=j
  · subst k
    have v := (mem_filter.mp (show j∈univ.filter (fun k => flip i z k ≠ x k) by rw [hj];simp)).2
    rw [same];revert v;cases x j <;> cases flip i z j <;> simp
  rw [other k1]
  by_contra w
  have t : k∈univ.filter (fun k => flip i z k ≠ x k) := mem_filter.mpr ⟨mem_univ _,w⟩
  rw [hj,mem_singleton] at t
  exact k1 t
end
end TeachingCode

theorem no_clash_teaching_omitted_code_bound {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (T : (X → Bool) → Finset X) (p : ℕ)
    (ht : ∀ h ∈ H, (T h).card ≤ p)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    ∃ C : Finset (X → Bool), (∀ x∈C, x∉H) ∧
      (∀ x∈C, ∀ y∈C, x≠y → 3 ≤ hammingDist x y) ∧
      Fintype.card X * 2^Fintype.card X + 2*(Hᶜ).ncard ≤
        2*p*H.ncard + 2*Fintype.card X*(Hᶜ).ncard + 2*C.card ∧
      (Fintype.card X * 2^Fintype.card X + 2*(Hᶜ).ncard =
        2*p*H.ncard + 2*Fintype.card X*(Hᶜ).ncard + 2*C.card →
        (∀ z, z∉C → z∉H → ∃ x∈C, ∃ y∈C, x≠y ∧
          hammingDist z x ≤ 2 ∧ hammingDist z y ≤ 2) → ∀ z, z∉H → z∈C) := by
  classical
  have g : TeachingCode.MapOK H T p := ⟨ht,hn⟩
  obtain ⟨C,s,a,b⟩ := TeachingCode.packing H T
  exact ⟨C, fun x m => (a x m).1,s,
    (TeachingCode.account g a _ (TeachingCode.down g a b)).1,
    fun e d => TeachingCode.strict g s a b d e⟩
