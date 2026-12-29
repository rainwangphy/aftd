import AFTD.Prelude
import AFTD.Kb.Tcs.WengerBinaryBilinearTours
import AFTD.Kb.Tcs.BilinearSquarePaths
import AFTD.Kb.Tcs.WengerExtensionLongCycles
import AFTD.Kb.Tcs.CyclicJoinDisjointPaths
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerCoarseTour

/-!
# wenger_binary_low_dimension_long_cycles

Topic: graphs   Node: 80911b3c0724

Provenance: original. Related work: IN-3367, OP-4398. arXiv:2612.38329, Conjecture 1 and Theorems 1.1–1.2. Binary low-dimensional range via additive planes, from bilinear.md. Small cell paths from experiments 91185–91196, 91198–91202 and 91204–91208.

Let F be a finite field of characteristic two with q ≥ 3 elements. For n equal to one or two and every natural k with 2q ≤ k ≤ q^(n+1), the graph wengerGraph n F contains a simple cycle of length 2k.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open WGBil

namespace WGBilModels

open Polynomial in
lemma choose_power (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (hd : 1 < d) (large : d < Fintype.card F) : ∃ c : F, c^d ≠ c := by
  classical
  by_contra! h
  have eq : (X : Polynomial F)^d = X := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := (id : F → F)) Function.injective_id
    · intro i
      simpa using h i
    · rw [natDegree_X_pow, natDegree_X]
      omega
  have deq := congrArg Polynomial.natDegree eq
  rw [natDegree_X_pow, natDegree_X] at deq
  omega

lemma casesZ : ∀ a : Z, a = 0 ∨ a = 1 := by decide

noncomputable def bit (F : Type*) [Field F] [CharP F 2] : Z →+* F :=
  ZMod.castHom (dvd_refl 2) F

variable {F : Type*} [Field F] [CharP F 2]

lemma bit_sq (a : Z) : bit F a ^ 2 = bit F a := by
  rcases casesZ a with rfl | rfl <;> simp

noncomputable def plane (c : F) : A →+ F where
  toFun a := bit F a.1 + bit F a.2 * c
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

lemma plane_one (c : F) : plane c (1,0) = 1 := by
  change bit F 1 + bit F 0 * c = 1
  simp

lemma plane_c (c : F) : plane c (0,1) = c := by
  change bit F 0 + bit F 1 * c = c
  simp

lemma plane_kernel {c : F} (hc : c^2 ≠ c) (a b : Z)
    (h : bit F a + bit F b * c = 0) : a = 0 ∧ b = 0 := by
  rcases casesZ a with rfl | rfl <;> rcases casesZ b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · have zero : c = 0 := by simpa using h
    exact (hc (by simp [zero])).elim
  · simp at h
  · have one : c = 1 := (CharTwo.add_eq_zero.mp (show 1+c=0 by simpa using h)).symm
    exact (hc (by simp [one])).elim

lemma plane_inj {c : F} (hc : c^2 ≠ c) : Function.Injective (plane c) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ h
  obtain ⟨rfl,rfl⟩ := plane_kernel hc a b h
  rfl

lemma id_span (c : F) (V : AddSubgroup F) :
    spans (plane c) (AddMonoidHom.id F) V := by
  intro H _ all
  apply top_unique
  intro z _
  simpa [plane_one, smul_eq_mul] using all z (1,0)

noncomputable def tensor (c : F) : T →+ F × F where
  toFun w :=
    (bit F w.1 + bit F w.2.1*c + (bit F w.2.2.1 + bit F w.2.2.2*c)*c,
     bit F w.1 + bit F w.2.1*c + (bit F w.2.2.1 + bit F w.2.2.2*c)*c^2)
  map_zero' := by ext <;> simp
  map_add' w y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> ring

lemma tensor_inj {c : F} (hc : c^2 ≠ c) : Function.Injective (tensor c) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b,d,e⟩ h
  let u := bit F a + bit F b*c
  let v := bit F d + bit F e*c
  change (u + v*c, u + v*c^2) = ((0:F), (0:F)) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hv : v = 0 := by
    have hv' : v * (c^2 - c) = 0 := by linear_combination h₂ - h₁
    exact (mul_eq_zero.mp hv').resolve_right (sub_ne_zero.mpr hc)
  have hu : u = 0 := by simpa [hv] using h₁
  obtain ⟨rfl,rfl⟩ := plane_kernel hc a b hu
  obtain ⟨rfl,rfl⟩ := plane_kernel hc d e hv
  rfl

lemma tensor_mul (c : F) (x t : A) :
    tensor c (μT x t) = plane c x • WGBil.graph F (plane c t) := by
  rcases x with ⟨a,b⟩
  rcases t with ⟨d,e⟩
  change (bit F (a*d) + bit F (b*d)*c + (bit F (a*e) + bit F (b*e)*c)*c,
          bit F (a*d) + bit F (b*d)*c + (bit F (a*e) + bit F (b*e)*c)*c^2) =
    ((bit F a + bit F b*c) * (bit F d + bit F e*c),
     (bit F a + bit F b*c) * (bit F d + bit F e*c)^2)
  apply Prod.ext <;> simp only [map_mul, CharTwo.add_sq, mul_pow, bit_sq] <;> ring

lemma tensor_span {c : F} (hc : c^2 ≠ c) :
    spans (plane c) (WGBil.graph F) (tensor c).range := by
  intro H _ all
  apply top_unique
  rintro ⟨p,q⟩ _
  let d := (q-p) / (c^2-c)
  have hd : d*(c^2-c) = q-p := div_mul_cancel₀ _ (sub_ne_zero.mpr hc)
  have h₁ := all (p-d*c) (1,0)
  have h₂ := all d (0,1)
  rw [plane_one] at h₁
  rw [plane_c] at h₂
  change ((p-d*c)*1, (p-d*c)*(1:F)^2) ∈ H at h₁
  change (d*c, d*c^2) ∈ H at h₂
  have eq : (p,q) = ((p-d*c)*1, (p-d*c)*(1:F)^2) + (d*c, d*c^2) := by
    apply Prod.ext
    · change p = (p-d*c)*1 + d*c
      ring
    · change q = (p-d*c)*1^2 + d*c^2
      linear_combination -hd
  rw [eq]
  exact H.add_mem h₁ h₂

end WGBilModels

open WGBilModels in
theorem wenger_binary_square_model (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (hq : 4 ≤ Fintype.card F) : model (WGBil.graph F) μT := by
  obtain ⟨c,hc⟩ := choose_power F 2 (by decide) (by omega)
  exact ⟨plane c, tensor c, plane_inj hc, tensor_inj hc, tensor_mul c, tensor_span hc⟩

namespace WGBilModels

variable {F : Type*} [Field F] [CharP F 2]

noncomputable def symmetric (c : F) : S →+ F where
  toFun w := bit F w.1 + bit F w.2.1*c + bit F w.2.2*c^2
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

lemma symmetric_inj {c : F} (hc : c^2 ≠ c) (hc4 : c^4 ≠ c) :
    Function.Injective (symmetric c) := by
  have h₀ : c^2 ≠ 0 := pow_ne_zero _ (fun eq => hc (by simp [eq]))
  have h₁ : c^2 ≠ 1 := by
    intro eq
    have ec : c = 1 := CharTwo.sq_inj.mp (by simpa using eq : c^2 = (1:F)^2)
    exact hc (by simp [ec])
  have h₂ : c^2 ≠ 1+c := by
    intro eq
    apply hc4
    calc
      c^4 = (c^2)^2 := by ring
      _ = (1+c)^2 := congrArg (fun v : F => v^2) eq
      _ = c := by rw [CharTwo.add_sq, one_pow, eq, CharTwo.add_cancel_left]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b,d⟩ h
  change bit F a + bit F b*c + bit F d*c^2 = 0 at h
  rcases casesZ d with rfl | rfl
  · have h' : bit F a + bit F b*c = 0 := by simpa using h
    obtain ⟨rfl,rfl⟩ := plane_kernel hc a b h'
    rfl
  · have eq : c^2 = bit F a + bit F b*c := by
      rw [map_one, one_mul] at h
      exact (CharTwo.add_eq_zero.mp h).symm
    exfalso
    rcases casesZ a with rfl | rfl <;> rcases casesZ b with rfl | rfl
    · exact h₀ (by simpa using eq)
    · exact hc (by simpa using eq)
    · exact h₁ (by simpa using eq)
    · exact h₂ (by simpa using eq)

lemma symmetric_mul (c : F) (x t : A) :
    symmetric c (μS x t) = plane c x • AddMonoidHom.id F (plane c t) := by
  rcases x with ⟨a,b⟩
  rcases t with ⟨d,e⟩
  change bit F (a*d) + bit F (a*e+b*d)*c + bit F (b*e)*c^2 =
    (bit F a + bit F b*c) * (bit F d + bit F e*c)
  rw [map_add, map_mul, map_mul, map_mul, map_mul]
  ring

end WGBilModels

open WGBilModels in
theorem wenger_binary_symmetric_model (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (hq : 8 ≤ Fintype.card F) : model (AddMonoidHom.id F) μS := by
  obtain ⟨c,hc4⟩ := choose_power F 4 (by decide) (by omega)
  have hc : c^2 ≠ c := by
    intro eq
    apply hc4
    calc
      c^4 = (c^2)^2 := by ring
      _ = c^2 := congrArg (fun v : F => v^2) eq
      _ = c := eq
  exact ⟨plane c, symmetric c, plane_inj hc, symmetric_inj hc hc4,
    symmetric_mul c, id_span c _⟩

open WGBilModels in
theorem wenger_binary_four_model (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (hq : Fintype.card F = 4) : model (AddMonoidHom.id F) μ4 := by
  obtain ⟨c,hc⟩ := choose_power F 2 (by decide) (by omega)
  have hc0 : c ≠ 0 := fun eq => hc (by simp [eq])
  have hc1 : c ≠ 1 := fun eq => hc (by simp [eq])
  have cube : c^3 = 1 := by
    have e := FiniteField.pow_card_sub_one_eq_one c hc0
    rw [hq] at e
    exact e
  have rel : c^2 = 1+c := by
    have z : (c-1)*(c^2+(1+c)) = 0 := by linear_combination cube
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hc1))
  refine ⟨plane c, plane c, plane_inj hc, plane_inj hc, ?_, id_span c _⟩
  rintro ⟨a,b⟩ ⟨d,e⟩
  change bit F (a*d+b*e) + bit F (a*e+b*d+b*e)*c =
    (bit F a + bit F b*c) * (bit F d + bit F e*c)
  simp only [map_add, map_mul]
  linear_combination -(bit F b * bit F e) * rel

namespace WGBil
open Finset

lemma divide (N m k : ℕ) (size : 6 ≤ N) (lo : m*6 ≤ k) (hi : k ≤ m*N) :
    ∃ L : ℕ → ℕ, ∑ i ∈ range m, L i = k ∧ ∀ i < m, 6 ≤ L i ∧ L i ≤ N := by
  induction m generalizing k with
  | zero =>
    rw [zero_mul] at hi
    exact ⟨fun _ => 0,by simp [Nat.eq_zero_of_le_zero hi],by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at lo hi
    have := Nat.mul_le_mul_left m size
    let last := max 6 (k-m*N)
    have ok : 6 ≤ last ∧ last ≤ N ∧ last ≤ k ∧ m*6 ≤ k-last ∧ k-last ≤ m*N := by
      dsimp only [last]
      omega
    obtain ⟨v,sv,hv⟩ := ih (k-last) ok.2.2.2.1 ok.2.2.2.2
    let L := fun i => if i < m then v i else last
    have old : ∑ i ∈ range m, L i = k-last := by
      refine Eq.trans ?_ sv
      apply sum_congr rfl
      intro i h
      exact if_pos (mem_range.mp h)
    refine ⟨L,?_,?_⟩
    · rw [sum_range_succ, old, show L m = last by simp [L]]
      omega
    intro i hi
    dsimp only [L]
    split
    · exact hv i (by assumption)
    exact ⟨ok.1,ok.2.1⟩

lemma scale (N m k d : ℕ) (size : 12 ≤ N) (lo : m*6 ≤ k) (hi : k ≤ m*2^d*N) :
    ∃ j ≤ d, m*2^j*6 ≤ k ∧ k ≤ m*2^j*N := by
  have exists' : ∃ j, k ≤ m*2^j*N := ⟨d,hi⟩
  let j := Nat.find exists'
  refine ⟨j,Nat.find_min' exists' hi,?_,Nat.find_spec exists'⟩
  by_cases z : j=0
  · simpa [z] using lo
  have prev : ¬ k ≤ m*2^(j-1)*N := Nat.find_min exists' (show j-1<j by omega)
  have rel := Nat.mul_le_mul_left (m*2^(j-1)) size
  rw [show 2^j = 2^(j-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ j by omega)],← mul_assoc]
  omega

variable {F U : Type*} [Field F] [CharP F 2] [AddCommGroup U] [Module F U]
  {B : Type} [AddCommGroup B]
def E (f : F →+ U) (x y : F × U) := x.2 = y.2 + (x.1-y.1) • f y.1
def cyclic (f : F →+ U) (k : ℕ) :=
  ∃ x y : ℕ → F × U, x k = x 0 ∧ Set.InjOn x (Set.Iio k) ∧ Set.InjOn y (Set.Iio k) ∧
    ∀ i < k, E f (x i) (y i) ∧ E f (x (i+1)) (y i)

variable (f : F →+ U) (ι : A →+ F) (J : B →+ U) (μ : A → A → B)
def word (r : F) (y : U) (w : A × B) :=
  (r+ι w.1,y+ι w.1 • f r + J w.2)
def owner (r : F) (y : U) (w : A × B) :=
  (r+ι w.1,y+ι w.1 • f (r+ι w.1) + J w.2)

lemma internal (mul : ∀ a t, J (μ a t) = ι a • f (ι t))
    (r : F) (y : U) (w u : A × B) (e : u.2 = w.2 + μ w.1 u.1) :
    E f (word f ι J r y w) (owner f ι J r y u) := by
  have twice (x : U) : x+x=0 := by
    have z : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
    rw [← two_smul F x,z,zero_smul]
  unfold E word owner
  dsimp only
  rw [e,map_add J,mul,add_sub_add_left_eq_sub,sub_smul,map_add f,smul_add (ι w.1)]
  have h := twice (ι w.1 • f (ι u.1))
  conv_lhs => rw [← add_zero (y+ι w.1 • f r+J w.2),← h]
  abel

omit [CharP F 2] in
lemma external (r r' : F) (y y' : U) (t : A) (b : B)
    (e : J b = y' - y - (r'-r) • f (r + ι t)) :
    E f (word f ι J r' y' 0) (owner f ι J r y (t,b)) := by
  simp only [E,word,owner,Prod.fst_zero,Prod.snd_zero,map_zero,zero_smul,add_zero,e]
  rw [← sub_sub r' r (ι t),sub_smul (r'-r) (ι t)]
  abel

lemma assemble (f : F →+ U) (ι : A →+ F) (J : B →+ U) (μ : A → A → B)
    (hi : Function.Injective ι) (hj : Function.Injective J)
    (mul : ∀ a t, J (μ a t) = ι a • f (ι t))
    (M N k : ℕ) (pos : 0 < M) (size : 6 ≤ N) (lo : M*6 ≤ k) (hu : k ≤ M*N)
    (path : ∀ l, 6 ≤ l → l ≤ N → paths μ l)
    (r : ℕ → F) (y : ℕ → U) (cr : r M = r 0) (cy : y M = y 0)
    (reprs : ∀ i < M, ∀ l < M, ∀ a b : A, r i + ι a = r l + ι b → r i = r l)
    (sep : ∀ i < M, ∀ l < M, ∀ a b : A, r i + ι a = r l + ι b → y i - y l ∈ J.range → i=l)
    (link : ∀ i < M, ∃ t : A, y (i+1) - y i - (r (i+1) - r i) • f (r i + ι t) ∈ J.range) :
    cyclic f k := by
  classical
  have dis (g : F → A → U) (i : ℕ) (a : i < M) (l : ℕ) (b : l < M) (u v : A × B)
      (lev : r i + ι u.1 = r l + ι v.1)
      (et : y i + g (r i) u.1 + J u.2 = y l + g (r l) v.1 + J v.2) : i=l ∧ u=v := by
    have eq := reprs _ a _ b _ _ lev
    have c := hi (add_left_cancel (eq ▸ lev : r l + ι u.1 = r l + ι v.1))
    rw [eq,c,add_right_comm (y i),add_right_comm (y l)] at et
    have ee := add_right_cancel et
    have hsub : y i - y l ∈ J.range := by
      refine ⟨v.2-u.2,?_⟩
      rw [map_sub,sub_eq_sub_iff_add_eq_add,add_comm (J v.2),ee]
    have e := sep i a l b u.1 v.1 lev hsub
    subst l
    exact ⟨rfl,Prod.ext c (hj (add_left_cancel ee))⟩
  obtain ⟨L,tot,ok⟩ := divide N M k size lo hu
  have data (i : ℕ) (a : i < M) : ∃ (t : A) (b : B),
      J b = y (i+1) - y i - (r (i+1) - r i) • f (r i + ι t) := by
    obtain ⟨t,b,e⟩ := link i a
    exact ⟨t,b,e⟩
  choose! t b jump using data
  have inPath (i : ℕ) (a : i < M) := path (L i) (ok i a).1 (ok i a).2 (t i) (b i)
  choose! x z xi zi x0 ze hstep hnext using inPath
  let X := fun i u => word f ι J (r i) (y i) (x i u)
  let Y := fun i u => owner f ι J (r i) (y i) (z i u)
  have hpos : ∀ i < M, 0 < L i := fun i a => lt_of_lt_of_le (by decide) (ok i a).1
  rw [← tot]
  apply cyclic_join_disjoint_paths (E f) M pos L hpos X Y
  · intro i a l b' u hu' v hv' e
    obtain ⟨rfl,eq⟩ := dis (fun r' a' => ι a' • f r') i a l b' (x i u) (x l v)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact ⟨rfl,xi i a hu' hv' eq⟩
  · intro i a l b' u hu' v hv' e
    obtain ⟨rfl,eq⟩ := dis (fun r' a' => ι a' • f (r'+ι a')) i a l b' (z i u) (z l v)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact ⟨rfl,zi i a hu' hv' eq⟩
  · intro i a u hu'
    exact internal f ι J μ mul _ _ _ _ (hstep i a u hu')
  · intro i a u hu'
    exact internal f ι J μ mul _ _ _ _ (hnext i a u hu')
  intro i a
  unfold X Y
  rw [x0 _ (Nat.mod_lt _ pos),ze i a]
  have h := external f ι J (r i) (r (i+1)) (y i) (y (i+1)) (t i) (b i) (jump i a)
  by_cases h' : i+1 < M
  · rwa [Nat.mod_eq_of_lt h']
  rw [show i+1=M by omega, Nat.mod_self]
  rwa [show i+1=M by omega,cr,cy] at h

end WGBil

open WGBil in
theorem wenger_bilinear_cycles {F U : Type*} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup U] [Module F U] [Fintype U]
    {B : Type} [AddCommGroup B] (f : F →+ U) (μ : A → A → B)
    (modl : model f μ) (N k : ℕ) (card : 4 * Nat.card B = N) (size : 12 ≤ N)
    (path : ∀ l, 6 ≤ l → l ≤ N → paths μ l)
    (low : 2*Fintype.card F ≤ k) (hi : k ≤ Fintype.card F * Fintype.card U) :
    WGBil.cyclic f k := by
  obtain ⟨ι,J,ii,ij,mul,sp⟩ := modl
  obtain ⟨m,d,hm,mc,tot,tour⟩ := wenger_binary_bilinear_tours ι ii f J.range
    (fun a t => ⟨μ a t,mul a t⟩) sp
  have eq : Nat.card J.range = Nat.card B := (Nat.card_congr (Equiv.ofBijective J.rangeRestrict ⟨AddMonoidHom.rangeRestrict_injective_iff.mpr ij, J.rangeRestrict_surjective⟩)).symm
  rw [eq,card] at tot
  obtain ⟨j,hj,lo,up⟩ := WGBil.scale N m k d size (by omega) (hi.trans_eq tot.symm)
  obtain ⟨r,y,cr,cy,reprs,sep,link⟩ := tour j hj
  exact WGBil.assemble f ι J μ ii ij mul (m*2^j) N k (by positivity) (by omega) lo up
    path r y cr cy reprs sep link

namespace WGBil
variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
lemma realize {f : F →+ U} {n k : ℕ} (hk : 2 ≤ k)
    (g : F × U → Fin (n+1) → F) (inj : Function.Injective g)
    (emb : ∀ a b, E f a b → WGAssembly.E (g a) (g b))
    (h : cyclic f k) :
    ∃ (x : (Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) (p : (wengerGraph n F).Walk x x),
      p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨x,y,cl,xi,yi,rel⟩ := h
  exact WGAssembly.from_E hk (fun i => g (x i)) (fun i => g (y i)) (congrArg g cl)
    (fun _ hi _ hj eq => xi hi hj (inj eq))
    (fun _ hi _ hj eq => yi hi hj (inj eq))
    (fun i hi => ⟨emb _ _ (rel i hi).1,emb _ _ (rel i hi).2⟩)
end WGBil

open WGBil in

theorem wenger_binary_low_dimension_long_cycles (F : Type*) [Field F] [Fintype F]
    [CharP F 2] (hq : 3 ≤ Fintype.card F) (n k : ℕ) (hn : n=1 ∨ n=2)
    (lo : 2*Fintype.card F ≤ k) (hi : k ≤ Fintype.card F ^ (n+1)) :
    ∃ (x : (Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) (p : (wengerGraph n F).Walk x x),
      p.IsCycle ∧ p.length = 2 * k := by
  have size : Fintype.card F = 4 ∨ 8 ≤ Fintype.card F := by
    let := ZMod.algebra F 2
    have eq : Fintype.card F = 2^Module.finrank (ZMod 2) F := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    rw [eq] at hq ⊢
    by_cases b : 3 ≤ Module.finrank (ZMod 2) F
    · exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) b)
    interval_cases Module.finrank (ZMod 2) F <;> first | exact Or.inl rfl | norm_num at hq
  rcases hn with rfl|rfl
  · let g : F × F → Fin (1+1) → F := fun a => ![a.1,a.2]
    refine WGBil.realize (f := AddMonoidHom.id F) (by omega) g ?_ ?_ ?_
    · intro a b eq
      exact Prod.ext (congrFun eq 0) (congrFun eq 1)
    · intro a b h
      funext i
      fin_cases i
      · simp [g,WGCoarse.v]
      simpa [g,WGCoarse.v,E] using h
    have hu : k ≤ Fintype.card F * Fintype.card F := by simpa [pow_two] using hi
    rcases size with s|s
    · exact wenger_bilinear_cycles _ _ (wenger_binary_four_model F s) 16 k
        (by simp [Nat.card_eq_fintype_card,A,Z]) (by decide) bilinear_four_paths lo hu
    exact wenger_bilinear_cycles _ _ (wenger_binary_symmetric_model F s) 32 k
      (by simp [Nat.card_eq_fintype_card,S,Z]) (by decide) bilinear_symmetric_paths lo hu
  let g : F × (F × F) → Fin (2+1) → F := fun a => ![a.1,a.2.1,a.2.2]
  refine WGBil.realize (f := graph F) (by omega) g ?_ ?_ ?_
  · intro a b eq
    exact Prod.ext (congrFun eq 0) (Prod.ext (congrFun eq 1) (congrFun eq 2))
  · intro a b h
    funext i
    fin_cases i
    · simp [g,WGCoarse.v]
    · simpa [g,WGCoarse.v,graph] using congrArg Prod.fst (show a.2 = b.2 + (a.1-b.1) • graph F b.1 from h)
    simpa [g,WGCoarse.v,graph] using congrArg Prod.snd (show a.2 = b.2 + (a.1-b.1) • graph F b.1 from h)
  refine wenger_bilinear_cycles _ _ (wenger_binary_square_model F (by omega)) 64 k
    (by simp [Nat.card_eq_fintype_card,T,Z]) (by decide) bilinear_square_paths lo ?_
  rw [Fintype.card_prod,← pow_two,← pow_succ']
  exact hi
