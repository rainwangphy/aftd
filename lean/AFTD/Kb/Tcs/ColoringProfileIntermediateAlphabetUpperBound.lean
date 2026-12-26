import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileExistsRadius
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_intermediate_alphabet_upper_bound

Topic: information   Node: 83c4cd8db341

Provenance: helper lemma. step towards coloring_profile_intermediate_alphabet_cut_law

For any real ε > 0, there exists a threshold N ≥ 1 such that for all positive integers q, t, c ≥ 3 in the intermediate alphabet regime (Nq ≤ ct, N c² t ≤ q², and t ≤ Nat.choose q c), there exists a profile F of t rows of size c and an independence radius r such that B r exp(qr) ≤ (1+ε)q, where B = floor(c²/4)t.
-/

namespace AlphU
open Finset

lemma grid {q t c a b m n : ℕ} (hc : a+b=c) (ht : t ≤ Nat.choose q c)
    (space : m*a+n*b ≤ q) (budget : m*n ≤ t) :
    ∃ (F : Finset (Finset (Fin q))) (H L : Finset (Fin q)),
      F.card = t ∧ (∀ I ∈ F, I.card = c) ∧ H.card = m*a ∧ L.card = n*b ∧
      Disjoint H L ∧ ∀ x ∈ H, L ⊆ (F.filter (fun I => x ∈ I)).biUnion id := by
  classical
  obtain ⟨e⟩ : Nonempty (((Fin m × Fin a) ⊕ (Fin n × Fin b)) ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using space)
  let u : Fin m × Fin a → Fin q := fun s => e (.inl s)
  let v : Fin n × Fin b → Fin q := fun s => e (.inr s)
  have iu : Function.Injective u := fun _ _ h => Sum.inl.inj (e.injective h)
  have iv : Function.Injective v := fun _ _ h => Sum.inr.inj (e.injective h)
  have apart (s t) : u s ≠ v t := fun h => Sum.inl_ne_inr (e.injective h)
  let H := univ.image u
  let L := univ.image v
  have dj : Disjoint H L := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,ht⟩ := mem_image.mp hy
    exact apart s t ht.symm
  let A := fun i : Fin m => univ.image (fun s : Fin a => u (i,s))
  let B := fun j : Fin n => univ.image (fun s : Fin b => v (j,s))
  let row := fun p : Fin m × Fin n => A p.1 ∪ B p.2
  have size (p) : (row p).card = c := by
    have dj' : Disjoint (A p.1) (B p.2) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      obtain ⟨t,_,ht⟩ := mem_image.mp hy
      exact apart _ _ ht.symm
    have ia : Function.Injective (fun s : Fin a => u (p.1,s)) :=
      fun _ _ h => congrArg Prod.snd (iu h)
    have ib : Function.Injective (fun s : Fin b => v (p.2,s)) :=
      fun _ _ h => congrArg Prod.snd (iv h)
    unfold row
    rw [card_union_of_disjoint dj']
    simp [A, B, card_image_of_injective _ ia, card_image_of_injective _ ib, hc]
  have sub : univ.image row ⊆ powersetCard c (univ : Finset (Fin q)) := by
    intro I hI
    obtain ⟨p,_,rfl⟩ := mem_image.mp hI
    exact mem_powersetCard.mpr ⟨subset_univ _, size p⟩
  obtain ⟨F,hF,hF',eq⟩ := exists_subsuperset_card_eq (n:=t) sub
    (card_image_le.trans (by simpa using budget)) (by simpa [card_powersetCard] using ht)
  refine ⟨F,H,L,eq,fun _ h => (mem_powersetCard.mp (hF' h)).2,?_,?_,dj,?_⟩
  · simp [H,card_image_of_injective _ iu]
  · simp [L,card_image_of_injective _ iv]
  · intro x hx y hy
    obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,w⟩,_,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨row (i,j),mem_filter.mpr
      ⟨hF (mem_image_of_mem row (mem_univ (i,j))),
        mem_union_left _ (mem_image.mpr ⟨s,mem_univ _,rfl⟩)⟩,
      mem_union_right _ (mem_image.mpr ⟨w,mem_univ _,rfl⟩)⟩

lemma join {q : ℕ} {r : ℝ} {N : Fin q → Finset (Fin q)} {W : Finset (Fin q) → ℝ}
    (empty : W ∅ = 1)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
      W (insert x A) = W A - r * W (A \ N x))
    {H L : Finset (Fin q)} (dj : Disjoint H L) (cov : ∀ x ∈ H, L ⊆ N x) :
    W (H ∪ L) = W H + W L - 1 := by
  induction H using Finset.induction_on with
  | empty => simp [empty]
  | @insert x H hx ih =>
    have hd : Disjoint H L := Disjoint.mono_left (subset_insert x H) dj
    have hxL : x ∉ L := disjoint_left.mp dj (mem_insert_self ..)
    have eq : (H ∪ L) \ N x = H \ N x := by
      ext y
      have hy : y ∈ L → y ∈ N x := fun h => cov x (mem_insert_self ..) h
      simp only [mem_sdiff,mem_union]
      tauto
    rw [insert_union,recW _ x (by simp [hx,hxL]),eq,recW _ x hx,
      ih hd (fun y hy => cov _ (mem_insert_of_mem hy))]
    ring

end AlphU

namespace AlphU

lemma halves {c : ℕ} (hc : 3 ≤ c) :
    ∃ a b : ℕ, a + b = c ∧ 0 < a ∧ 0 < b ∧ b ≤ 2*a ∧ c ≤ 2*b ∧ a*b = c^2/4 := by
  let a := c / 2
  let b := c - a
  have eq : c = 2*a ∨ c = 2*a+1 := by omega
  refine ⟨a,b,by omega,by omega,by omega,by omega,by omega,?_⟩
  rcases eq with eq|eq
  · have eb : b = a := by omega
    have h : c^2 = 4*(a*b) := by rw [eq,eb]; ring
    omega
  · have eb : b = a+1 := by omega
    have h : c^2 = 4*(a*b)+1 := by rw [eq,eb]; ring
    omega

lemma rounded {K N q t c : ℕ} (hK : 2 ≤ K) (hKN : 2*K ≤ N) (hq : 0 < q)
    (hc : 3 ≤ c) (lo : N*q ≤ c*t) (hi : N*c^2*t ≤ q^2) :
    ∃ a b m n : ℕ, a+b=c ∧ m*a+n*b ≤ q ∧ m*n ≤ t ∧ 0 < m*a ∧
      N*(m*a) ≤ q ∧ q ≤ n*b + 2*(m*a) ∧ K*(c^2/4*t) ≤ (K+1)*(m*a)*q := by
  obtain ⟨a,b,eq,ha,hb,ba,cb,ab⟩ := halves hc
  let m := b*t/q
  let h := m*a
  let n := (q-h)/b
  have mk : K ≤ m := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    have cmp := calc
      (2*K)*q ≤ N*q := Nat.mul_le_mul_right q hKN
      _ ≤ c*t := lo
      _ ≤ (2*b)*t := Nat.mul_le_mul_right _ cb
    rw [mul_assoc, mul_assoc 2 b] at cmp
    omega
  have mq : m*q ≤ b*t := Nat.div_mul_le_self _ _
  have mm : b*t ≤ (m+1)*q := by
    have h1 : b*t%q + m*q = b*t := by
      rw [mul_comm m]; exact Nat.mod_add_div _ _
    rw [Nat.succ_mul]
    have h2 := Nat.mod_lt (b*t) hq
    omega
  have bsmall : b ≤ h := ba.trans (Nat.mul_le_mul_right _ (hK.trans mk))
  have hqB : h*q ≤ c^2/4*t := by
    rw [← ab]
    calc
      h*q = a*(m*q) := by unfold h; ring
      _ ≤ a*(b*t) := Nat.mul_le_mul_left _ mq
      _ = _ := by ring
  have Nh : N*h ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      N*h*q = N*(h*q) := mul_assoc ..
      _ ≤ N*(c^2/4*t) := Nat.mul_le_mul_left _ hqB
      _ ≤ N*(c^2*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
      _ ≤ q*q := by simpa [mul_assoc,pow_two] using hi
  have hq' : h ≤ q := (Nat.le_mul_of_pos_left _ (by omega : 0 < N)).trans Nh
  have nb : n*b ≤ q-h := Nat.div_mul_le_self _ _
  have nb' : q-h ≤ n*b+b := by
    have h1 : (q-h)%b + n*b = q-h := by rw [mul_comm n]; exact Nat.mod_add_div _ _
    have h2 := Nat.mod_lt (q-h) hb
    omega
  refine ⟨a,b,m,n,eq,by change h + n*b ≤ q; omega,?_,lt_of_lt_of_le hb bsmall,Nh,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hb
    calc
      m*n*b = m*(n*b) := mul_assoc ..
      _ ≤ m*q := Nat.mul_le_mul_left _ (nb.trans (Nat.sub_le _ _))
      _ ≤ b*t := mq
      _ = _ := mul_comm ..
  · change q ≤ n*b + 2*h
    omega
  · rw [← ab]
    have sk : K*(m+1) ≤ (K+1)*m := by rw [mul_add,add_mul,one_mul,mul_one]; omega
    calc
      K*(a*b*t) = K*a*(b*t) := by ring
      _ ≤ K*a*((m+1)*q) := Nat.mul_le_mul_left _ mm
      _ = K*(m+1)*(a*q) := by ring
      _ ≤ (K+1)*m*(a*q) := Nat.mul_le_mul_right _ sk
      _ = _ := by ring

end AlphU

namespace AlphU

lemma scalar {ε K q B h l r : ℝ} (hε : 0 < ε) (hK : 2 ≤ K) (hKε : 4 ≤ ε*K)
    (hq : 0 < q) (hh : 0 < h) (hr : 0 < r)
    (small : (3+(3*K)^2)*h ≤ q) (full : q ≤ l+2*h) (rounding : K*B ≤ (K+1)*h*q)
    (root : 1 ≤ Real.exp (-(h*r)) + Real.exp (-(l*r))) :
    B*r*Real.exp (q*r) ≤ (1+ε)*q := by
  have Kpos : 0 < K := by linarith
  have Ksub : 0 < K-1 := by linarith
  have bound : h*r ≤ Real.exp ((h-l)*r) := by
    have eq : Real.exp (-(h*r)) * Real.exp (h*r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have eq' : Real.exp (-(l*r)) * Real.exp (h*r) = Real.exp ((h-l)*r) := by
      rw [← Real.exp_add]; congr 1; ring
    have b := mul_le_mul_of_nonneg_right root (Real.exp_pos (h*r)).le
    rw [add_mul,eq,eq',one_mul] at b
    linarith only [b,Real.add_one_le_exp (h*r)]
  have bnd : h*r * Real.exp ((l-h)*r) ≤ 1 := by
    have b := mul_le_mul_of_nonneg_right bound (Real.exp_pos ((l-h)*r)).le
    rwa [← Real.exp_add,show (h-l)*r+(l-h)*r = 0 by ring,Real.exp_zero] at b
  have tiny : 3*K*(h*r) ≤ 1 := by
    have d : (3*K)^2*h ≤ l-h := by linarith only [small,full]
    have sq : (3*K*(h*r))^2 ≤ 1 := calc
      _ = h*r * ((3*K)^2*h*r) := by ring
      _ ≤ h*r * ((l-h)*r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d hr.le) (by positivity)
      _ ≤ h*r * Real.exp ((l-h)*r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [Real.add_one_le_exp ((l-h)*r)]
      _ ≤ 1 := bnd
    nlinarith only [sq]
  have two : (K-1)*Real.exp (3*h*r) ≤ K := by
    have b : K-1 ≤ K*Real.exp (-(3*h*r)) := by
      have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(3*h*r))) Kpos.le
      linarith only [b,tiny]
    have t := mul_le_mul_of_nonneg_right b (Real.exp_pos (3*h*r)).le
    rwa [mul_assoc K,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at t
  have e : h*r*Real.exp (q*r) ≤ Real.exp (3*h*r) := calc
    _ ≤ Real.exp ((h-l)*r)*Real.exp (q*r) :=
      mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
    _ ≤ Real.exp (3*h*r) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right full hr.le]
  have fee : K+1 ≤ (K-1)*(1+ε) := by
    linarith only [hKε,mul_le_mul_of_nonneg_left hK hε.le]
  apply le_of_mul_le_mul_left _ (mul_pos Ksub Kpos)
  calc
    (K-1)*K*(B*r*Real.exp (q*r)) = K*B*((K-1)*r*Real.exp (q*r)) := by ring
    _ ≤ (K+1)*h*q*((K-1)*r*Real.exp (q*r)) :=
      mul_le_mul_of_nonneg_right rounding (by positivity)
    _ = ((K-1)*(h*r*Real.exp (q*r)))*((K+1)*q) := by ring
    _ ≤ K*((K+1)*q) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left e Ksub.le).trans two)
        (by positivity)
    _ ≤ K*((K-1)*(1+ε)*q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee hq.le) Kpos.le
    _ = _ := by ring

end AlphU

/-- Sharp upper bound for the independence radius of an optimal coloring profile in the intermediate alphabet regime. -/
theorem coloring_profile_intermediate_alphabet_upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ q t c : ℕ, 0 < q → 0 < t → 3 ≤ c → t ≤ Nat.choose q c →
        N * q ≤ c * t → N * c ^ 2 * t ≤ q ^ 2 →
        let B : ℝ := ((c ^ 2 / 4 * t : ℕ) : ℝ)
        ∃ (F : Finset (Finset (Fin q))) (r : ℝ),
          F.card = t ∧ (∀ I ∈ F, I.card = c) ∧
          IsGraphIndepRadius (coloring_profile_covered_graph F) r ∧
          B * r * Real.exp (q * r) ≤ (1 + ε) * q := by
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max (2:ℝ) (4/ε))
  have K2 : (2:ℝ) ≤ K := (le_max_left ..).trans hK.le
  have Kε : 4 ≤ ε*K := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right ..).trans hK.le)
  let N := 2*K + (3+(3*K)^2)
  refine ⟨N,by unfold N; omega,?_⟩
  intro q t c hq ht hc tc lo hi B
  obtain ⟨a,b,m,n,eq,room,budget,hpos,small,full,rounding⟩ :=
    AlphU.rounded (K:=K) (by exact_mod_cast K2) (by unfold N; omega) hq hc lo hi
  obtain ⟨F,H,L,hF,hI,hH,hL,dj,cov⟩ := AlphU.grid eq tc room budget
  obtain ⟨r,hr⟩ := coloring_profile_exists_radius hq F
  obtain ⟨W,he,_,hn,hrec,hu⟩ := coloring_profile_radius_values F hr
  refine ⟨F,r,hF,hI,hr,?_⟩
  have contact := AlphU.join (N:=fun x => (F.filter (fun I => x ∈ I)).biUnion id)
    he hrec dj cov
  have root : 1 ≤ Real.exp (-((H.card:ℝ)*r)) + Real.exp (-((L.card:ℝ)*r)) := by
    linarith only [hn (H ∪ L),contact,hu H,hu L]
  rw [hH,hL] at root
  have small' : (3+(3*K)^2)*(m*a) ≤ q :=
    (Nat.mul_le_mul_right _ (show 3+(3*K)^2 ≤ N by unfold N; omega)).trans small
  apply AlphU.scalar (h:=((m*a:ℕ):ℝ)) (l:=((n*b:ℕ):ℝ)) hε K2 Kε (by exact_mod_cast hq) (by exact_mod_cast hpos) hr.1 _ _ _ root
  · exact_mod_cast small'
  · exact_mod_cast full
  · unfold B
    exact_mod_cast rounding
