import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_linear_pair_omission

Topic: social_choice   Node: 29aa33557110

Provenance: original. Related work: OP-22, IN-3090. Compare arXiv:2007.01795 Q2, arXiv:2302.01989 Proposition 8 on adjacent committees, arXiv:2612.35194 pp. 2–3 on the open question, and arXiv:2504.15157 Theorem 3.1 on reconfiguration within one size. Strengthens ejr_two_level_greedy_obstruction from one pair of sizes. The complete product in experiment 84675 led to a first failed forcing argument in 84693. Use all subsets in its place. After 84718 the cubic denominator passed 84720, with further tests 84754 and 84756.

Let p,q,s be natural numbers with 0<q<p and p+q<sq<2p. There exist positive integers a,b with ap=bq such that for every positive integer h there is an approval election with at least one voter having these properties. At size ha every positive cohesive claim has level at most two. At size hb every positive cohesive claim has level at most s. Each level-two cohesive voter group at ha has exactly twice the electorate divided by ha voters and exactly two candidates common to all its members. Any two such groups are equal or disjoint. Let D be precisely the set of candidates common to the members of some such group. There exist nested EJR committees of sizes ha and hb. For every such nested pair U contained in W, at least h candidates in D are missing from U.
-/

open Finset
namespace EJRGrid

variable {V P : Type} [Fintype V] [Fintype P] [DecidableEq P]
def common (A : V → Finset P) (G : Finset V) := univ.filter (fun c => ∀ i ∈ G, c ∈ A i)
def coh (A : V → Finset P) (k l : ℕ) (G : Finset V) : Prop :=
  l * Fintype.card V ≤ G.card * k ∧ l ≤ (common A G).card
def ok (A : V → Finset P) (k : ℕ) (W : Finset P) : Prop :=
  W.card = k ∧ ∀ l, 1 ≤ l → ∀ G, coh A k l G → ∃ i ∈ G, l ≤ (A i ∩ W).card

set_option maxHeartbeats 800000 in
theorem lift_result (A : V → Finset P) (D : Finset P) (a b s h : ℕ)
    (vp : 0 < Fintype.card V)
    (early : ∀ l, 1 ≤ l → ∀ G, coh A a l G → l ≤ 2)
    (late : ∀ l, 1 ≤ l → ∀ G, coh A b l G → l ≤ s)
    (precise : ∀ G, coh A a 2 G → G.card*a = 2*Fintype.card V ∧ (common A G).card = 2)
    (dis : ∀ G H, coh A a 2 G → coh A a 2 H → G = H ∨ Disjoint G H)
    (allrows : ∀ c, c ∈ D ↔ ∃ G, coh A a 2 G ∧ c ∈ common A G)
    (yes : ∃ U W, ok A a U ∧ ok A b W ∧ U ⊆ W)
    (no : ∀ U W, ok A a U → ok A b W → U ⊆ W → h ≤ (D \ U).card) :
    ∃ (n m : ℕ) (A : Fin n → Finset (Fin m)) (D : Finset (Fin m)), 0 < n ∧
      (∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A a l G → l ≤ 2) ∧
      (∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A b l G → l ≤ s) ∧
      (∀ G, is_ejr_cohesive_group A a 2 G → G.card*a = 2*n ∧
        (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card = 2) ∧
      (∀ G H, is_ejr_cohesive_group A a 2 G → is_ejr_cohesive_group A a 2 H →
        G = H ∨ Disjoint G H) ∧
      (∀ c, c ∈ D ↔ ∃ G, is_ejr_cohesive_group A a 2 G ∧ ∀ i ∈ G, c ∈ A i) ∧
      (∃ U W, is_ejr_committee A a U ∧ is_ejr_committee A b W ∧ U ⊆ W) ∧
      (∀ U W, is_ejr_committee A a U → is_ejr_committee A b W → U ⊆ W → h ≤ (D \ U).card) := by

  let f := (Fintype.equivFin V).symm
  let g := (Fintype.equivFin P).symm
  let B : Fin (Fintype.card V) → Finset (Fin (Fintype.card P)) :=
    fun i => (A (f i)).map g.symm.toEmbedding
  have ontoV (K : Finset V) :
      ∃ G : Finset (Fin (Fintype.card V)), G.map f.toEmbedding = K :=
    f.finsetCongr.surjective K
  have ontoP (T : Finset P) :
      ∃ U : Finset (Fin (Fintype.card P)), U.map g.toEmbedding = T :=
    g.finsetCongr.surjective T
  have approve (i : Fin (Fintype.card V)) (c : Fin (Fintype.card P)) :
      c ∈ B i ↔ g c ∈ A (f i) := by
    simp only [B, mem_map_equiv, Equiv.symm_symm]
  have shared (c : Fin (Fintype.card P)) (G : Finset (Fin (Fintype.card V))) :
      g c ∈ common A (G.map f.toEmbedding) ↔ ∀ i ∈ G, c ∈ B i := by
    simp only [common, mem_filter, mem_univ, true_and]
    constructor
    · intro m i hi
      exact (approve i c).mpr (m _ (mem_map.mpr ⟨i, hi, rfl⟩))
    · intro m i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact (approve j c).mp (m j hj)
  have commons (G : Finset (Fin (Fintype.card V))) :
      common A (G.map f.toEmbedding) = (common B G).map g.toEmbedding := by
    ext x
    obtain ⟨c, rfl⟩ := g.surjective x
    rw [shared, mem_map_equiv, Equiv.symm_apply_apply]
    simp only [common, mem_filter, mem_univ, true_and]
  have eqB (G : Finset (Fin (Fintype.card V))) :
      common B G = (univ.filter fun c => ∀ i ∈ G, c ∈ B i) := by
    ext c
    simp [common]
  have groups (k l : ℕ) (G : Finset (Fin (Fintype.card V))) :
      is_ejr_cohesive_group B k l G ↔ coh A k l (G.map f.toEmbedding) := by
    unfold is_ejr_cohesive_group coh
    rw [commons, card_map, card_map, eqB]
  have scores (i : Fin (Fintype.card V)) (U : Finset (Fin (Fintype.card P))) :
      (A (f i) ∩ U.map g.toEmbedding).card = (B i ∩ U).card := by
    have back : (B i).map g.toEmbedding = A (f i) :=
      g.finsetCongr.apply_symm_apply (A (f i))
    rw [← back, ← map_inter, card_map]
  have committees (k : ℕ) (U : Finset (Fin (Fintype.card P))) :
      is_ejr_committee B k U ↔ ok A k (U.map g.toEmbedding) := by
    constructor
    · intro hU
      refine ⟨(card_map _).trans hU.1, ?_⟩
      intro l hl K hK
      obtain ⟨G, rfl⟩ := ontoV K
      obtain ⟨i, hi, val⟩ := hU.2 l hl G ((groups k l G).mpr hK)
      exact ⟨f i, mem_map.mpr ⟨i, hi, rfl⟩, by rw [scores]; exact val⟩
    · intro hU
      refine ⟨by simpa only [card_map] using hU.1, ?_⟩
      intro l hl G hG
      obtain ⟨i, hi, val⟩ := hU.2 l hl _ ((groups k l G).mp hG)
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact ⟨j, hj, by rw [← scores]; exact val⟩
  obtain ⟨D', rfl⟩ := ontoP D
  refine ⟨Fintype.card V, Fintype.card P, B, D', vp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun l hl G hG => early l hl _ ((groups a l G).mp hG)
  · exact fun l hl G hG => late l hl _ ((groups b l G).mp hG)
  · intro G hG
    have p := precise _ ((groups a 2 G).mp hG)
    rw [commons, card_map, card_map, eqB] at p
    exact p
  · intro G H hG hH
    rcases dis _ _ ((groups a 2 G).mp hG) ((groups a 2 H).mp hH) with eq | sep
    · exact Or.inl (f.finsetCongr.injective eq)
    · exact Or.inr ((disjoint_map f.toEmbedding).mp sep)
  · intro c
    have row := allrows (g c)
    rw [mem_map_equiv, Equiv.symm_apply_apply] at row
    rw [row]
    constructor
    · rintro ⟨K, hK, hc⟩
      obtain ⟨G, rfl⟩ := ontoV K
      exact ⟨G, (groups a 2 G).mpr hK, (shared c G).mp hc⟩
    · rintro ⟨G, hG, hc⟩
      exact ⟨_, (groups a 2 G).mp hG, (shared c G).mpr hc⟩
  · obtain ⟨T, R, hT, hR, tr⟩ := yes
    obtain ⟨U, rfl⟩ := ontoP T
    obtain ⟨W, rfl⟩ := ontoP R
    exact ⟨U, W, (committees a U).mpr hT, (committees b W).mpr hR, map_subset_map.mp tr⟩
  · intro U W hU hW uw
    have bound := no _ _ ((committees a U).mp hU) ((committees b W).mp hW)
      (map_subset_map.mpr uw)
    rwa [← Finset.map_sdiff, card_map] at bound

end EJRGrid

-- Section Bound
namespace EJRGrid
theorem bound (r D M x a b h rx rz nx nz w e f g : ℕ)
    (dp : 0 < D) (mp : 0 < M) (sizes : rx+2*rz=a) (scale : D*x+M=D*M)
    (blocks : (r+1)*nz=(r+2)*nx)
    (gapX : b+h+(r+3) ≤ a+(r+2)*rx) (gapZ : b+h+D*(h+1) ≤ a+(r+2)*nx)
    (early : rx*M < M + e*M + f*x) (cost : w+e+f=a) (latecost : w+e+g ≤ b)
    (late : (r+3)*(rx*M) ≤ (r+3)*M+(e+g)*M ∨ (r+1)*nz ≤ g) :
    w+h ≤ 2*rz := by
  by_contra! excess
  rcases late with hl | hl
  · rw [← Nat.mul_assoc, ← Nat.add_mul] at hl
    have hx := Nat.le_of_mul_le_mul_right hl mp
    rw [show (r+3)*rx = (r+2)*rx + rx by ring] at hx
    omega
  · rw [blocks] at hl
    have count : 1+e+f ≤ rx+(h+1) := by omega
    have hf : f*M < D*(h+1)*M := by
      have hmain : D*rx*M + f*M < D*rx*M + D*(h+1)*M := by
        calc
          _ = D*(rx*M) + f*M := by ring
          _ < D*(M + e*M + f*x) + f*M :=
            Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left early dp) _
          _ = D*(1+e)*M + f*(D*x+M) := by ring
          _ = D*(1+e)*M + f*(D*M) := by rw [scale]
          _ = D*(1+e+f)*M := by ring
          _ ≤ D*(rx+(h+1))*M :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)
          _ = _ := by ring
      exact Nat.lt_of_add_lt_add_left hmain
    have short := Nat.lt_of_mul_lt_mul_right hf
    omega

-- Section Dimensions
set_option maxHeartbeats 1600000 in
theorem dimensions (r p q : ℕ) (hq : 0 < q) (hp : q < p)
    (hl : p + q < (r+3)*q) (hu : (r+3)*q < 2*p) :
    ∃ L A B R T : ℕ, 0 < L ∧ 0 < A ∧ 0 < B ∧ 0 < R ∧ 0 < T ∧
      ∀ h : ℕ, 0 < h →
        let u := h*L
        let a := h*A
        let b := h*B
        let rx := h*R
        let rz := h*T
        let nx := u*(r+1)
        let nz := u*(r+2)
        rx+2*rz=a ∧ a*p=b*q ∧ rx+h≤nx ∧ nx+rz≤a ∧
          (r+3)*nx+rz≤b ∧ b+h+(r+3)≤a+(r+2)*rx ∧
          b+h+2*p^3*(h+1)≤a+(r+2)*nx ∧ 2*p^3*rx+nx=2*p^3*nx ∧
          (rx*nz+2*rz*nx)*p=(r+3)*q*(nx*nz) := by
  have hp0 : 0 < p := hq.trans hp
  have hcut : p < (r+2)*q := by nlinarith
  let d := (r+2)*q - p
  have hd : 0 < d := Nat.sub_pos_of_lt hcut
  have he : p + d = (r+2)*q := Nat.add_sub_of_le hcut.le
  have hdl : d < p := by nlinarith
  have hr : (r+1)*q ≤ 2*p := by nlinarith
  have hrp : 0 < (r+1)*q := by positivity
  have hr' : r+1 ≤ 2*p := by
    have h := Nat.mul_le_mul_left (r+1) (show 1 ≤ q from hq)
    omega
  let M := 2*p^3 - 1
  let N := 2*p^2*(q+d) + 1
  have hpp : 0 < p^3 := by positivity
  have hM : M + 1 = 2*p^3 := Nat.sub_add_cancel (by omega)
  have hm : 0 < M := by omega
  have hN : (r+3)*((r+1)*q) < N := by
    calc
      (r+3)*((r+1)*q) = (r+3)*q*(r+1) := by ring
      _ ≤ 2*p*(2*p) := Nat.mul_le_mul hu.le hr'
      _ = 2*p^2*2 := by ring
      _ ≤ 2*p^2*(q+d) := Nat.mul_le_mul_left _ (by omega)
      _ < N := Nat.lt_succ_self _
  have hN' : 2*((r+1)*q) < N :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ r+3 by omega)) hN
  have hn : 0 < N := by omega
  have hdN : N ≤ d*N := by
    simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ d by omega)
  have hMN : M+N = 2*p^2*(r+3)*q := by
    calc
      M+N = (M+1) + 2*p^2*(q+d) := by unfold N; ring
      _ = 2*p^2*(p+d+q) := by rw [hM]; ring
      _ = _ := by rw [he]; ring
  let L := 4*p^3*q
  let C := 2*(r+1)*M + 2*(r+2)*N
  let A := C*q
  let B := C*p
  let R := (r+1)*q*(2*M)
  let T := (r+2)*q*N
  have hL : 0 < L := by unfold L; positivity
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hsum : R+2*T=A := by unfold R T A C; ring
  have hrow : T = p*N + d*N := by
    unfold T
    rw [← he, add_mul]
  have hx : L*(r+1) = R + 2*((r+1)*q) := by
    calc
      L*(r+1) = 2*((r+1)*q)*(2*p^3) := by unfold L; ring
      _ = _ := by rw [← hM]; unfold R; ring
  have hb : B = (r+3)*(L*(r+1)) + 2*(p*N) := by
    calc
      B = 2*(r+1)*p*(M+N) + 2*(p*N) := by unfold B C; ring
      _ = _ := by rw [hMN]; unfold L; ring
  have hx1 : R+1 ≤ L*(r+1) := by omega
  have hx2 : L*(r+1)+T ≤ A := by omega
  have hx3 : (r+3)*(L*(r+1))+T ≤ B := by
    have h := Nat.mul_le_mul_right N hdl.le
    omega
  have hx4 : B+1 ≤ A+(r+2)*R := by
    have h : (r+3)*(L*(r+1)) = R+(r+2)*R + 2*((r+3)*((r+1)*q)) := by
      rw [hx]
      ring
    omega
  have hx5 : B+1 ≤ A+(r+2)*(L*(r+1)) := by
    have h := Nat.mul_le_mul_left (r+2) (show R ≤ L*(r+1) by omega)
    omega
  have hD : 2*p^3*R+L*(r+1) = 2*p^3*(L*(r+1)) := by
    calc
      2*p^3*R+L*(r+1) = 2*p^3*(R+2*((r+1)*q)) := by unfold L; ring
      _ = _ := by rw [← hx]
  let K := 4*p^3+r+5
  have hK : 0 < K := by unfold K; omega
  refine ⟨K*L, K*A, K*B, K*R, K*T, by positivity, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  intro h hh
  dsimp only
  rw [← mul_assoc h K L, ← mul_assoc h K A, ← mul_assoc h K B,
    ← mul_assoc h K R, ← mul_assoc h K T]
  let c := h*K
  have hlarge : h+(r+3) ≤ c := by
    calc
      h+(r+3) ≤ h+h*(r+3) := by
        have h' := Nat.mul_le_mul_right (r+3) (show 1 ≤ h from hh)
        omega
      _ = h*(1+(r+3)) := by ring
      _ ≤ c := Nat.mul_le_mul_left h (show 1+(r+3) ≤ K by unfold K; omega)
  have hlarge' : h+2*p^3*(h+1) ≤ c := by
    calc
      h+2*p^3*(h+1) ≤ h+2*p^3*(h+h) := by
        have h' := Nat.mul_le_mul_left (2*p^3) (show h+1 ≤ h+h by omega)
        omega
      _ = h*(1+4*p^3) := by ring
      _ ≤ c := Nat.mul_le_mul_left h (show 1+4*p^3 ≤ K by unfold K; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      c*R + 2*(c*T) = c*(R+2*T) := by ring
      _ = c*A := by rw [hsum]
  · unfold A B
    ring
  · calc
      c*R+h ≤ c*R+c := by omega
      _ = c*(R+1) := by ring
      _ ≤ c*(L*(r+1)) := Nat.mul_le_mul_left c hx1
      _ = c*L*(r+1) := by ring
  · calc
      c*L*(r+1)+c*T = c*(L*(r+1)+T) := by ring
      _ ≤ c*A := Nat.mul_le_mul_left c hx2
  · calc
      (r+3)*(c*L*(r+1))+c*T = c*((r+3)*(L*(r+1))+T) := by ring
      _ ≤ c*B := Nat.mul_le_mul_left c hx3
  · calc
      c*B+h+(r+3) ≤ c*B+c := by omega
      _ = c*(B+1) := by ring
      _ ≤ c*(A+(r+2)*R) := Nat.mul_le_mul_left c hx4
      _ = c*A+(r+2)*(c*R) := by ring
  · calc
      c*B+h+2*p^3*(h+1) ≤ c*B+c := by omega
      _ = c*(B+1) := by ring
      _ ≤ c*(A+(r+2)*(L*(r+1))) := Nat.mul_le_mul_left c hx5
      _ = c*A+(r+2)*(c*L*(r+1)) := by ring
  · calc
      2*p^3*(c*R)+c*L*(r+1) = c*(2*p^3*R+L*(r+1)) := by ring
      _ = 2*p^3*(c*L*(r+1)) := by rw [hD]; ring
  · calc
      (c*R*(c*L*(r+2))+2*(c*T)*(c*L*(r+1)))*p =
          c^2*L*(r+1)*(r+2)*q*(2*p*(M+N)) := by unfold R T; ring
      _ = (r+3)*q*(c*L*(r+1)*(c*L*(r+2))) := by rw [hMN]; unfold L; ring

-- Section Base
variable {r u rx rz : ℕ}
abbrev X (r u : ℕ) := Fin u × Fin (r+1)
abbrev Z (r u : ℕ) := Fin u × Fin (r+2)
abbrev C (r u rx rz : ℕ) := Fin rx ⊕ (Fin rz × Fin 2) ⊕ X r u × Z r u × Fin (r+3)
def zone (j : Fin rx) : C r u rx rz := .inl j
def pair (j : Fin rz) (e : Fin 2) : C r u rx rz := .inr (.inl (j,e))
def arm (i : X r u) (j : Z r u) (e : Fin (r+3)) : C r u rx rz := .inr (.inr (i,j,e))
def rows (r u rx rz : ℕ) : Finset (C r u rx rz) :=
  univ.image (fun x : Fin rz × Fin 2 => pair x.1 x.2)
def zones (r u rx rz : ℕ) : Finset (C r u rx rz) :=
  univ.image (fun x : Fin rx => zone x)
def left (i : X r u) (j : Fin rx) : Finset (C r u rx rz) :=
  insert (zone j) (univ.image fun x : Z r u × Fin (r+3) => arm i x.1 x.2)
def right (i : Z r u) (j : Fin rz) : Finset (C r u rx rz) :=
  (univ.image (fun e : Fin 2 => pair j e)) ∪
  (univ.image fun x : X r u × Fin (r+3) => arm x.1 i x.2)

-- Section Good
private theorem good_extra {α : Type} [DecidableEq α] {k : ℕ}
    {S : Finset α} (b : α) (f : Fin k → α)
    (hb : b ∈ S) (hf : ∀ a, f a ∈ S)
    (hi : Function.Injective f) (hd : ∀ a, b ≠ f a) :
    k + 1 ≤ S.card := by
  have miss : b ∉ univ.image f := by
    intro h
    obtain ⟨a, _, eq⟩ := mem_image.mp h
    exact hd a eq.symm
  have sub : insert b (univ.image f) ⊆ S :=
    insert_subset hb (image_subset_iff.mpr fun a _ => hf a)
  simpa only [card_insert_of_notMem miss, card_image_of_injective _ hi, card_univ,
    Fintype.card_fin] using card_le_card sub

set_option maxHeartbeats 800000 in
theorem good (r u rx rz : ℕ) (hu : 0 < u) :
    ∃ U W : Finset (C r u rx rz), U ⊆ W ∧ U.card ≤ u*(r+1)+rz ∧
      W.card ≤ (r+3)*(u*(r+1))+rz ∧
      (∀ i j, 1 ≤ (left i j ∩ U).card) ∧
      (∀ i j, 1 ≤ (right i j ∩ U).card) ∧
      (∀ j, ∃ i, 2 ≤ (right i j ∩ U).card) ∧
      (∀ i j, r+3 ≤ (left i j ∩ W).card) ∧
      (∀ i j, r+2 ≤ (right i j ∩ W).card) := by
  let e : Fin (r+3) := ⟨1, by omega⟩
  have he : e ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let P : Finset (C r u rx rz) := univ.image (fun j : Fin rz => pair j 0)
  let D : Finset (C r u rx rz) := univ.image (fun i : X r u => arm i (i.1,0) e)
  let L : Finset (C r u rx rz) :=
    univ.image (fun x : X r u × Fin (r+2) => arm x.1 (x.1.1,x.2) 0)
  let U := D ∪ P
  let W := L ∪ U
  have sub : U ⊆ W := subset_union_right
  have pc : P.card ≤ rz := card_image_le.trans (by simp)
  have dc : D.card ≤ u*(r+1) := card_image_le.trans (by simp [X])
  have lc : L.card ≤ u*(r+1)*(r+2) := card_image_le.trans (by simp [X])
  have uc : U.card ≤ u*(r+1)+rz := (card_union_le D P).trans (Nat.add_le_add dc pc)
  have wc : W.card ≤ (r+3)*(u*(r+1))+rz := by
    refine (card_union_le L U).trans ((Nat.add_le_add lc uc).trans ?_)
    exact le_of_eq (by ring)
  have ep (j : Fin rz) : pair j 0 ∈ U :=
    mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  have ed (i : X r u) : arm i (i.1,0) e ∈ U :=
    mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have late (i : X r u) (k : Fin (r+2)) : arm i (i.1,k) 0 ∈ W :=
    mem_union_left _ (mem_image.mpr ⟨(i,k), mem_univ _, rfl⟩)
  have onLeft (i : X r u) (j : Fin rx) (z : Z r u) (a : Fin (r+3)) :
      arm i z a ∈ (left i j : Finset (C r u rx rz)) :=
    mem_insert_of_mem (mem_image.mpr ⟨(z,a), mem_univ _, rfl⟩)
  have onRight (z : Z r u) (j : Fin rz) (i : X r u) (a : Fin (r+3)) :
      arm i z a ∈ (right z j : Finset (C r u rx rz)) :=
    mem_union_right _ (mem_image.mpr ⟨(i,a), mem_univ _, rfl⟩)
  have rp (z : Z r u) (j : Fin rz) : pair j 0 ∈ right z j ∩ U :=
    mem_inter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨0, mem_univ _, rfl⟩), ep j⟩
  refine ⟨U, W, sub, uc, wc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact card_pos.mpr ⟨_, mem_inter.mpr ⟨onLeft i j _ _, ed i⟩⟩
  · intro z j
    exact card_pos.mpr ⟨_, rp z j⟩
  · intro j
    let i : X r u := (⟨0,hu⟩,0)
    let z : Z r u := (i.1,0)
    refine ⟨z, one_lt_card.mpr ⟨_, rp z j, _, mem_inter.mpr
      ⟨onRight z j i e, ed i⟩, ?_⟩⟩
    simp [pair, arm]
  · intro i j
    refine good_extra (k := r+2) (arm i (i.1,0) e)
      (fun k => arm i (i.1,k) 0)
      (mem_inter.mpr ⟨onLeft i j _ _, sub (ed i)⟩)
      (fun k => mem_inter.mpr ⟨onLeft i j _ _, late i k⟩) ?_ ?_
    · intro a b h
      simpa [arm] using h
    · intro a
      simp [arm, he]
  · intro z j
    refine good_extra (k := r+1) (pair j 0)
      (fun k => arm (z.1,k) z 0)
      (mem_inter.mpr ⟨(mem_inter.mp (rp z j)).1, sub (ep j)⟩)
      (fun k => mem_inter.mpr ⟨onRight z j _ _, late (z.1,k) z.2⟩) ?_ ?_
    · intro a b h
      simpa [arm] using h
    · intro a
      simp [pair, arm]

-- Section Data
abbrev nx (r u : ℕ) := u*(r+1)
abbrev nz (r u : ℕ) := u*(r+2)
abbrev unitN (r u : ℕ) := nx r u * nz r u
abbrev xsize (r u rx : ℕ) := rx * nz r u
abbrev zsize (r u rz : ℕ) := 2 * rz * nx r u

abbrev L (r u rx : ℕ) := X r u × Fin rx × Fin (nz r u)
abbrev R (r u rz : ℕ) := Z r u × Fin rz × Fin (2*nx r u)
abbrev Voters (r u rx rz : ℕ) := L r u rx ⊕ R r u rz
abbrev Pts (r u rx rz : ℕ) :=
  Finset (L r u rx) ⊕ (Fin rz × Fin 2) ⊕ (Finset (L r u rx) × Z r u × Fin (r+3))
def lhs : Pts r u rx rz → Finset (L r u rx)
  | .inl T => if T.card = unitN r u then T else ∅
  | .inr (.inl _) => ∅
  | .inr (.inr (T,_,_)) => if T.card = xsize r u rx then T else ∅
def rhs : Pts r u rx rz → Finset (R r u rz)
  | .inl _ => ∅
  | .inr (.inl (j,_)) => univ.filter fun v => v.2.1 = j
  | .inr (.inr (_,z,_)) => univ.filter fun v => v.1 = z
noncomputable def ballot (r u rx rz : ℕ) (i : Voters r u rx rz) : Finset (Pts r u rx rz) :=
  by
    classical
    exact univ.filter fun c : Pts r u rx rz => i ∈ (lhs c).disjSum (rhs c)
theorem mem_ballot {c : Pts r u rx rz} {i : Voters r u rx rz} :
    c ∈ ballot r u rx rz i ↔ i ∈ (lhs c).disjSum (rhs c) := by
  classical
  simp only [ballot, mem_filter, mem_univ, true_and]
def rowV (r u rx : ℕ) (j : Fin rz) : Finset (Voters r u rx rz) :=
  (∅ : Finset (L r u rx)).disjSum (univ.filter fun v => v.2.1 = j)
def rowD (r u rx rz : ℕ) : Finset (Pts r u rx rz) :=
  univ.image fun v : Fin rz × Fin 2 => Sum.inr (Sum.inl v)

def fixed (r u rx rz a b : ℕ) : Prop :=
  0 < u ∧ 0 < rx ∧ 0 < rz ∧ rx+2*rz=a ∧ 0 < b ∧
  nx r u+rz ≤ a ∧ (r+3)*nx r u+rz ≤ b ∧ xsize r u rx < unitN r u ∧
  unitN r u < xsize r u rx + zsize r u rz ∧
  xsize r u rx + zsize r u rz < 2*unitN r u ∧
  (xsize r u rx + zsize r u rz)*b = (r+3)*Fintype.card (Voters r u rx rz)

-- Section Size
theorem vsize (r u rx rz : ℕ) :
    Fintype.card (Voters r u rx rz) = (rx+2*rz)*unitN r u := by
  simp [Voters,L,R,X,Z,unitN,nx,nz]
  ring

theorem lsize (r u rx : ℕ) : Fintype.card (L r u rx) = rx*unitN r u := by
  simp [L,X,unitN,nx,nz]
  ring

theorem rsize (r u rx : ℕ) (j : Fin rz) : (rowV r u rx j).card = 2*unitN r u := by
  rw [rowV,card_disjSum,card_empty,zero_add]
  let f := fun v : Z r u × Fin (2*nx r u) => (v.1,j,v.2)
  have hf : Function.Injective f := by
    rintro ⟨v,w⟩ ⟨x,y⟩ h
    simpa [f] using h
  have eq : (univ.filter fun v : R r u rz => v.2.1 = j) = univ.image f := by
    ext ⟨x,i,y⟩
    simp [f,eq_comm]
  rw [eq,card_image_of_injective _ hf]
  simp [Z,unitN,nx,nz]
  ring

theorem zcard (rz : ℕ) (k : Z r u) :
    ((univ : Finset (R r u rz)).filter fun v => v.1 = k).card = zsize r u rz := by
  let f := fun v : Fin rz × Fin (2*nx r u) => (k,v)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have eq : (univ.filter fun v : R r u rz => v.1 = k) = univ.image f := by
    ext ⟨x,y⟩
    simp [f,eq_comm]
  rw [eq,card_image_of_injective _ hf]
  simp [zsize]
  ring

theorem dsize (r u rx rz : ℕ) : (rowD r u rx rz).card = 2*rz := by
  rw [rowD,card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]
  simp [mul_comm]

theorem psize {a b : ℕ} (hf : fixed r u rx rz a b) : b ≤ Fintype.card (Pts r u rx rz) := by
  obtain ⟨hu,hr,ht,hs,hb,_,_,hx,_,hbig,ratio⟩ := hf
  have unitp : 0 < unitN r u := by unfold unitN nx nz; positivity
  have small : b ≤ (r+3)*a := by
    apply Nat.le_of_mul_le_mul_right _ unitp
    have t := Nat.mul_le_mul_right b (show unitN r u ≤ xsize r u rx + zsize r u rz by omega)
    rw [ratio,vsize,hs,← mul_assoc] at t
    simpa [mul_comm b] using t
  have bounds : rx ≤ nx r u ∧ rz ≤ nz r u := by
    constructor
    · exact Nat.le_of_mul_le_mul_right hx.le (by unfold nz; positivity)
    · have hz : 2*rz*nx r u ≤ 2*unitN r u := by
        change zsize r u rz ≤ _
        omega
      have hz' : 2*rz*nx r u ≤ 2*nz r u*nx r u := hz.trans_eq (by unfold unitN; ring)
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hz'
        (show 0 < nx r u by unfold nx; positivity)) (show 0 < (2:ℕ) by decide)
  have ar : a ≤ Fintype.card (Finset (L r u rx)) * Fintype.card (Z r u) := by
    have ll : 0 < nx r u := by unfold nx; positivity
    have large : 2 ≤ Fintype.card (L r u rx) := by
      rw [lsize]
      have zl : 2 ≤ nz r u := (show 2 ≤ r+2 by omega).trans (Nat.le_mul_of_pos_left _ hu)
      exact zl.trans ((Nat.le_mul_of_pos_left _ ll).trans (Nat.le_mul_of_pos_left _ hr))
    have js : 3 ≤ Fintype.card (Finset (L r u rx)) := by
      rw [Fintype.card_finset]
      exact (show 3 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) large)
    have le : nx r u ≤ nz r u := Nat.mul_le_mul_left _ (by omega)
    rw [← hs,show Fintype.card (Z r u) = nz r u by simp [Z,nz]]
    exact (show rx+2*rz ≤ 3*nz r u by omega).trans (Nat.mul_le_mul_right _ js)
  let f : Fin (r+3) × (Finset (L r u rx) × Z r u) → Pts r u rx rz :=
    fun e => .inr (.inr (e.2.1,e.2.2,e.1))
  have inj : Function.Injective f := by
    rintro ⟨e,i,x⟩ ⟨j,l,y⟩ h
    simp [f] at h
    exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
  apply small.trans
  exact (Nat.mul_le_mul_left _ ar).trans (by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj)

-- Section Character
set_option maxHeartbeats 1200000 in
theorem characterize {a b : ℕ} (hf : fixed r u rx rz a b) :
    let A := ballot r u rx rz
    (∀ l, 1 ≤ l → ∀ G, coh A a l G → l ≤ 2) ∧
    (∀ G, coh A a 2 G → ∃ j : Fin rz, G = rowV r u rx j) ∧
    (∀ G, coh A a 2 G → G.card*a = 2*Fintype.card (Voters r u rx rz) ∧
      (common A G).card = 2) ∧
    (∀ G H, coh A a 2 G → coh A a 2 H → G = H ∨ Disjoint G H) ∧
    (∀ c, c ∈ rowD r u rx rz ↔ ∃ G, coh A a 2 G ∧ c ∈ common A G) ∧
    (∀ l, r+3 ≤ l → ∀ G, coh A b l G →
      l ≤ r+3 ∧ ∃ v : L r u rx, Sum.inl v ∈ G) := by
  intro A
  obtain ⟨hu, hrx, hrz, ha, hb, _, _, _, hmid, htop, hlate⟩ := hf
  have ha0 : 0 < a := by omega
  have hunit : 0 < unitN r u := by unfold unitN nx nz; positivity
  have hxp : 0 < xsize r u rx := by unfold xsize nz; positivity
  have htotal : Fintype.card (Voters r u rx rz) = a * unitN r u := by
    rw [vsize, ha]
  have hvp : 0 < Fintype.card (Voters r u rx rz) := by rw [htotal]; positivity
  let supp (c : Pts r u rx rz) := (lhs c).disjSum (rhs c)
  let p (j : Fin rz) (e : Fin 2) : Pts r u rx rz := .inr (.inl (j,e))
  let D (j : Fin rz) := univ.image (p j)
  have link (c : Pts r u rx rz) (G : Finset (Voters r u rx rz)) :
      c ∈ common A G ↔ G ⊆ supp c := by
    classical
    unfold common
    rw [mem_filter]
    exact ⟨fun h i hi => mem_ballot.mp (h.2 i hi), fun h => ⟨mem_univ _,fun i hi => mem_ballot.mpr (h hi)⟩⟩
  have dsize (j : Fin rz) : (D j).card = 2 := by
    have hi : Function.Injective (p j) := by
      intro e e' he
      simpa [p] using he
    unfold D
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have shape (c : Pts r u rx rz) :
      (∃ j e, c = p j e) ∨
      ((supp c).card ≤ xsize r u rx + zsize r u rz ∧ (rhs c).card ≤ zsize r u rz) := by
    rcases c with T | (⟨j,e⟩ | ⟨T,k,e⟩)
    · right
      constructor
      · simp only [supp, card_disjSum, lhs, rhs, card_empty, Nat.add_zero]
        split
        · rename_i h
          exact h.le.trans hmid.le
        · exact Nat.zero_le _
      · simp [rhs]
    · exact Or.inl ⟨j,e,rfl⟩
    · right
      constructor
      · simp only [supp, card_disjSum, lhs, rhs, zcard rz k]
        apply Nat.add_le_add_right
        split
        · rename_i h
          exact h.le
        · exact Nat.zero_le _
      · exact (zcard rz k).le
  have sep (j k : Fin rz) (hne : j ≠ k) :
      Disjoint (rowV r u rx j) (rowV r u rx k) := by
    refine disjoint_left.mpr ?_
    intro v hj hk
    cases v with
    | inl v => simp [rowV] at hj
    | inr v =>
      simp only [rowV, inr_mem_disjSum, mem_filter] at hj hk
      exact hne (hj.2.symm.trans hk.2)
  have rowcommon (j : Fin rz) : common A (rowV r u rx j) = D j := by
    ext c
    rw [link]
    constructor
    · intro hs
      rcases shape c with ⟨k,e,rfl⟩ | ⟨hbound,_⟩
      · have hjk : j = k := by
          by_contra hn
          have hpos : 0 < (rowV r u rx j).card := by rw [rsize]; positivity
          obtain ⟨v,hv⟩ := card_pos.mp hpos
          exact disjoint_left.mp (sep j k hn) hv (hs hv)
        subst k
        exact mem_image.mpr ⟨e, mem_univ _, rfl⟩
      · have h := (card_le_card hs).trans hbound
        rw [rsize] at h
        exact False.elim (not_lt_of_ge h htop)
    · intro hc
      obtain ⟨e,_,rfl⟩ := mem_image.mp hc
      exact Finset.Subset.refl _
  have rowquota (j : Fin rz) :
      (rowV r u rx j).card*a = 2*Fintype.card (Voters r u rx rz) := by
    rw [rsize, htotal]
    ring
  have rowpair (j : Fin rz) : (common A (rowV r u rx j)).card = 2 := by
    rw [rowcommon, dsize]
  have valid (j : Fin rz) : coh A a 2 (rowV r u rx j) :=
    ⟨(rowquota j).ge, (rowpair j).ge⟩
  have early (l : ℕ) (hl : 2 ≤ l) (G : Finset (Voters r u rx rz)) (hG : coh A a l G) :
      ∃ j : Fin rz, G = rowV r u rx j := by
    have hcard : 2*unitN r u ≤ G.card := by
      apply Nat.le_of_mul_le_mul_right _ ha0
      calc
        2*unitN r u*a = 2*Fintype.card (Voters r u rx rz) := by rw [htotal]; ring
        _ ≤ l*Fintype.card (Voters r u rx rz) := Nat.mul_le_mul_right _ hl
        _ ≤ G.card*a := hG.1
    obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < l) hG.2)
    have hs := (link c G).mp hc
    rcases shape c with ⟨j,e,rfl⟩ | ⟨hbound,_⟩
    · change G ⊆ rowV r u rx j at hs
      refine ⟨j, eq_of_subset_of_card_le hs ?_⟩
      rw [rsize]
      exact hcard
    · exact False.elim (not_lt_of_ge (hcard.trans ((card_le_card hs).trans hbound)) htop)
  refine ⟨?_, early 2 le_rfl, ?_, ?_, ?_, ?_⟩
  · intro l _ G hG
    rcases le_total l 2 with h | h
    · exact h
    obtain ⟨j,rfl⟩ := early l h G hG
    exact hG.2.trans (rowpair j).le
  · intro G hG
    obtain ⟨j,rfl⟩ := early 2 le_rfl G hG
    exact ⟨rowquota j, rowpair j⟩
  · intro G H hG hH
    obtain ⟨j,rfl⟩ := early 2 le_rfl G hG
    obtain ⟨k,rfl⟩ := early 2 le_rfl H hH
    by_cases h : j = k
    · exact Or.inl (congrArg (rowV r u rx) h)
    · exact Or.inr (sep j k h)
  · intro c
    constructor
    · intro hc
      obtain ⟨⟨j,e⟩,_,rfl⟩ := mem_image.mp hc
      refine ⟨_, valid j, ?_⟩
      rw [rowcommon]
      exact mem_image.mpr ⟨e, mem_univ _, rfl⟩
    · rintro ⟨G,hG,hc⟩
      obtain ⟨j,rfl⟩ := early 2 le_rfl G hG
      rw [rowcommon] at hc
      obtain ⟨e,_,rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨(j,e), mem_univ _, rfl⟩
  · intro l hl G hG
    have hcard : xsize r u rx + zsize r u rz ≤ G.card := by
      apply Nat.le_of_mul_le_mul_right _ hb
      exact hlate.le.trans ((Nat.mul_le_mul_right _ hl).trans hG.1)
    have pick : ∃ c ∈ common A G,
        (supp c).card ≤ xsize r u rx + zsize r u rz ∧ (rhs c).card ≤ zsize r u rz := by
      by_contra hnone
      have onlyRows (c) (hc : c ∈ common A G) : ∃ j e, c = p j e :=
        (shape c).resolve_right (fun hn => hnone ⟨c,hc,hn⟩)
      obtain ⟨v,hv⟩ := card_pos.mp (hunit.trans_le (hmid.le.trans hcard))
      obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < l) hG.2)
      obtain ⟨j,e,rfl⟩ := onlyRows c hc
      have sub : common A G ⊆ D j := by
        intro d hd
        obtain ⟨k,f,rfl⟩ := onlyRows d hd
        have hjk : j = k := by
          by_contra hn
          exact disjoint_left.mp (sep j k hn) ((link _ G).mp hc hv) ((link _ G).mp hd hv)
        subst k
        exact mem_image.mpr ⟨f, mem_univ _, rfl⟩
      have hle := hG.2.trans ((card_le_card sub).trans (dsize j).le)
      omega
    obtain ⟨c,hc,hbound,hright⟩ := pick
    have eq : G = supp c :=
      eq_of_subset_of_card_le ((link c G).mp hc) (hbound.trans hcard)
    have hle : G.card ≤ xsize r u rx + zsize r u rz := by rw [eq]; exact hbound
    constructor
    · apply Nat.le_of_mul_le_mul_right _ hvp
      exact hG.1.trans ((Nat.mul_le_mul_right b hle).trans hlate.le)
    · rw [eq] at hcard ⊢
      unfold supp at hcard ⊢
      rw [card_disjSum] at hcard
      have hpos : 0 < (lhs c).card := by omega
      obtain ⟨v,hv⟩ := card_pos.mp hpos
      exact ⟨v,inl_mem_disjSum.mpr hv⟩

-- Section Count
set_option maxHeartbeats 800000 in
private theorem count_lhs (S : Finset (Pts r u rx rz)) :
    (∑ i : L r u rx, (ballot r u rx rz (.inl i) ∩ S).card) =
      ∑ c ∈ S \ rowD r u rx rz, (lhs c).card := by
  let rel : L r u rx → Pts r u rx rz → Prop := fun i c => i ∈ lhs c
  letI : ∀ i c, Decidable (rel i c) := fun i c => inferInstanceAs (Decidable (i ∈ lhs c))
  have ha (i : L r u rx) : ballot r u rx rz (.inl i) ∩ S =
      (S \ rowD r u rx rz).bipartiteAbove rel i := by
    ext c
    rw [mem_inter, mem_bipartiteAbove, mem_sdiff]
    have hh : c ∈ ballot r u rx rz (.inl i) ↔ i ∈ lhs c := by
      simp only [ballot, mem_filter, mem_univ, true_and, inl_mem_disjSum]
    rw [hh]
    constructor
    · rintro ⟨hi, hc⟩
      refine ⟨⟨hc, ?_⟩, hi⟩
      intro hd
      obtain ⟨⟨j,e⟩, _, rfl⟩ := mem_image.mp hd
      simp [lhs] at hi
    · exact fun h => ⟨h.2, h.1.1⟩
  have hb (c : Pts r u rx rz) :
      (univ : Finset (L r u rx)).bipartiteBelow rel c = lhs c := by
    ext i
    simp only [mem_bipartiteBelow, mem_univ, true_and, rel]
  simp_rw [ha]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  simp_rw [hb]

private theorem count_arm (j : R r u rz) (c : Pts r u rx rz)
    (hc : c ∈ ballot r u rx rz (.inr j)) (hr : c ∉ rowD r u rx rz) :
    ∃ T e, c = Sum.inr (Sum.inr (T, j.1, e)) := by
  have hh : j ∈ rhs c := inr_mem_disjSum.mp (mem_ballot.mp hc)
  rcases c with T | (p | ⟨T,k,e⟩)
  · simp [rhs] at hh
  · exact (hr (mem_image.mpr ⟨p, mem_univ _, rfl⟩)).elim
  · have he : j.1 = k := (mem_filter.mp hh).2
    exact ⟨T,e,by rw [he]⟩

set_option maxHeartbeats 1200000 in
private theorem count_right (W E : Finset (Pts r u rx rz))
    (hE : ∀ c ∈ E, c.isLeft = true)
    (hit : ∀ k : Z r u, ∃ j : R r u rz, j.1=k ∧
      r+3 ≤ (ballot r u rx rz (.inr j) ∩ W).card) :
    (r+1)*nz r u ≤ ((W \ rowD r u rx rz) \ E).card := by
  choose j hj hg using hit
  let D := rowD r u rx rz
  let Q : Z r u → Finset (Pts r u rx rz) :=
    fun k => ballot r u rx rz (.inr (j k)) ∩ (W \ D)
  have low (k : Z r u) : r+1 ≤ (Q k).card := by
    let P : Finset (Pts r u rx rz) :=
      univ.image fun t : Fin 2 => Sum.inr (Sum.inl ((j k).2.1, t))
    have hp : P.card ≤ 2 := card_image_le.trans (by simp)
    have hs : ballot r u rx rz (.inr (j k)) ∩ W ⊆ P ∪ Q k := by
      intro c hc
      obtain ⟨ha, hw⟩ := mem_inter.mp hc
      by_cases hd : c ∈ D
      · obtain ⟨⟨v,t⟩, _, rfl⟩ := mem_image.mp hd
        have hv : (j k).2.1 = v :=
          (mem_filter.mp (inr_mem_disjSum.mp (mem_ballot.mp ha))).2
        exact mem_union_left _ (mem_image.mpr ⟨t, mem_univ _, by simp only [hv]⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, mem_sdiff.mpr ⟨hw, hd⟩⟩)
    have hb := (hg k).trans ((card_le_card hs).trans (card_union_le P (Q k)))
    omega
  have form (k : Z r u) (c : Pts r u rx rz) (hc : c ∈ Q k) :
      ∃ T e, c = Sum.inr (Sum.inr (T, k, e)) := by
    obtain ⟨ha, hw⟩ := mem_inter.mp hc
    obtain ⟨T,e,hh⟩ := count_arm (j k) c ha (mem_sdiff.mp hw).2
    rw [hj k] at hh
    exact ⟨T,e,hh⟩
  have hd : ((univ : Finset (Z r u)) : Set (Z r u)).PairwiseDisjoint Q := by
    intro k _ l _ hkl
    refine disjoint_left.mpr ?_
    intro c hk hl
    obtain ⟨T,e,h⟩ := form k c hk
    obtain ⟨S,f,h'⟩ := form l c hl
    have hh := Sum.inr.inj (Sum.inr.inj (h.symm.trans h'))
    exact hkl (Prod.mk.inj (Prod.mk.inj hh).2).1
  have hs : univ.biUnion Q ⊆ (W \ D) \ E := by
    intro c hc
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hc
    refine mem_sdiff.mpr ⟨(mem_inter.mp hk).2, ?_⟩
    intro he
    obtain ⟨T,e,rfl⟩ := form k c hk
    exact Bool.false_ne_true (hE _ he)
  calc
    _ = ∑ _k : Z r u, (r+1) := by simp [Z, nz, Nat.mul_comm]
    _ ≤ ∑ k : Z r u, (Q k).card := sum_le_sum fun k _ => low k
    _ = (univ.biUnion Q).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hs

private theorem count_limit (c : Pts r u rx rz) (small : xsize r u rx < unitN r u) :
    (lhs c).card ≤ unitN r u := by
  rcases c with T | (⟨v,t⟩ | ⟨T,k,e⟩)
  · simp only [lhs]
    split
    · exact le_of_eq (by assumption)
    · simp
  · simp [lhs]
  · simp only [lhs]
    split
    · exact le_trans (le_of_eq (by assumption)) small.le
    · simp

set_option maxHeartbeats 1400000 in
theorem count {a b : ℕ} (hf : fixed r u rx rz a b) (U W : Finset (Pts r u rx rz))
    (inc : U ⊆ W) (ua : U.card = a) (wb : W.card = b) :
    let A := ballot r u rx rz
    let w := (U ∩ rowD r u rx rz).card
    ∃ e f g : ℕ, w+e+f=a ∧ w+e+g ≤ b ∧
      (∑ i : L r u rx, (A (Sum.inl i) ∩ U).card) ≤ e*unitN r u + f*xsize r u rx ∧
      (∑ i : L r u rx, (A (Sum.inl i) ∩ W).card) ≤ (e+g)*unitN r u ∧
      ((∀ k : Z r u, ∃ j : R r u rz, j.1=k ∧ r+3 ≤ (A (.inr j) ∩ W).card) →
        (r+1)*nz r u ≤ g) := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,small,_⟩ := hf
  let D := rowD r u rx rz
  let E := (U \ D).filter fun c => c.isLeft = true
  have he : E ⊆ U \ D := filter_subset _ _
  have he' : E ⊆ W \ D := he.trans (fun _ hc => mem_sdiff.mpr ⟨inc (mem_sdiff.mp hc).1, (mem_sdiff.mp hc).2⟩)
  have h1 := card_sdiff_add_card_eq_card he
  have h2 := card_sdiff_add_card_eq_card he'
  have p1 := card_sdiff_add_card_inter U D
  have p2 := card_sdiff_add_card_inter W D
  have hh : U ∩ D ⊆ W ∩ D :=
    fun _ h => mem_inter.mpr ⟨inc (mem_inter.mp h).1, (mem_inter.mp h).2⟩
  have h3 := card_le_card hh
  refine ⟨E.card, ((U \ D) \ E).card, ((W \ D) \ E).card, ?_, ?_, ?_, ?_, ?_⟩
  · change (U ∩ D).card + _ + _ = a
    omega
  · change (U ∩ D).card + _ + _ ≤ b
    omega
  · rw [count_lhs]
    change (∑ c ∈ U \ D, (lhs c).card) ≤ _
    rw [← sum_sdiff he]
    have hu : (∑ c ∈ E, (lhs c).card) ≤ E.card * unitN r u := by
      simpa only [sum_const, smul_eq_mul] using
        (sum_le_sum (s := E) (fun c _ => count_limit c small))
    have hf : (∑ c ∈ (U \ D) \ E, (lhs c).card) ≤ ((U \ D) \ E).card * xsize r u rx := by
      calc
        _ ≤ ∑ _c ∈ (U \ D) \ E, xsize r u rx := by
          refine sum_le_sum ?_
          intro c hc
          obtain ⟨hU, hn⟩ := mem_sdiff.mp hc
          rcases c with T | (⟨v,t⟩ | ⟨T,k,e⟩)
          · exact (hn (mem_filter.mpr ⟨hU, rfl⟩)).elim
          · simp [lhs]
          · simp only [lhs]
            split
            · exact le_of_eq (by assumption)
            · simp
        _ = _ := by simp
    exact (Nat.add_le_add hf hu).trans_eq (Nat.add_comm _ _)
  · rw [count_lhs, Nat.add_comm E.card, h2]
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := W \ D) (fun c _ => count_limit c small))
  · exact count_right W E (fun _ hc => (mem_filter.mp hc).2)

-- Section Extend
private def extZone (r u : ℕ) (j : Fin rx) : Finset (L r u rx) :=
  univ.image fun p : X r u × Fin (nz r u) => (p.1,j,p.2)

private def extSide (rx : ℕ) (i : X r u) : Finset (L r u rx) :=
  univ.image fun p : Fin rx × Fin (nz r u) => (i,p)

private def extPoint : C r u rx rz → Pts r u rx rz
  | .inl j => .inl (extZone r u j)
  | .inr (.inl p) => .inr (.inl p)
  | .inr (.inr (i,z,e)) => .inr (.inr (extSide rx i,z,e))

private theorem extPoint_inj (hu : 0 < u) (hx : 0 < rx) :
    Function.Injective (extPoint : C r u rx rz → Pts r u rx rz) := by
  let i : X r u := (⟨0,hu⟩,0)
  let j : Fin rx := ⟨0,hx⟩
  let k : Fin (nz r u) := ⟨0,by unfold nz; positivity⟩
  have zi : Function.Injective (extZone r u : Fin rx → Finset (L r u rx)) := by
    intro a b h
    have m : (i,a,k) ∈ extZone r u b := by
      rw [← h]
      exact mem_image.mpr ⟨(i,k),mem_univ _,rfl⟩
    obtain ⟨p,_,e⟩ := mem_image.mp m
    exact (congrArg (fun v : L r u rx => v.2.1) e).symm
  have si : Function.Injective (extSide rx : X r u → Finset (L r u rx)) := by
    intro a b h
    have m : (a,j,k) ∈ extSide rx b := by
      rw [← h]
      exact mem_image.mpr ⟨(j,k),mem_univ _,rfl⟩
    obtain ⟨p,_,e⟩ := mem_image.mp m
    exact (congrArg (fun v : L r u rx => v.1) e).symm
  rintro (a | p | ⟨x,z,e⟩) (b | q | ⟨y,w,d⟩) <;>
    simp [extPoint, zi.eq_iff, si.eq_iff]

private theorem extLeft (i : X r u) (j : Fin rx) (k : Fin (nz r u)) :
    ∀ c ∈ (left i j : Finset (C r u rx rz)),
      extPoint c ∈ ballot r u rx rz (.inl (i,j,k)) := by
  have zc : (extZone r u j).card = unitN r u := by
    have inj : Function.Injective (fun p : X r u × Fin (nz r u) => (p.1,j,p.2)) := by
      rintro ⟨a,b⟩ ⟨d,e⟩
      simp
    unfold extZone
    rw [card_image_of_injective _ inj]
    simp [unitN, nx, X]
  have sc : (extSide rx i).card = xsize r u rx := by
    have inj : Function.Injective (fun p : Fin rx × Fin (nz r u) => (i,p)) := by
      intro p q
      simp
    unfold extSide
    rw [card_image_of_injective _ inj]
    simp [xsize]
  intro c hc
  unfold left at hc
  apply mem_ballot.mpr
  apply inl_mem_disjSum.mpr
  rcases mem_insert.mp hc with h | h
  · subst c
    simp only [zone, extPoint, lhs, if_pos zc]
    exact mem_image.mpr ⟨(i,k),mem_univ _,rfl⟩
  · obtain ⟨⟨z,e⟩,_,rfl⟩ := mem_image.mp h
    simp only [arm, extPoint, lhs, if_pos sc]
    exact mem_image.mpr ⟨(j,k),mem_univ _,rfl⟩

private theorem extRight (z : Z r u) (j : Fin rz) (k : Fin (2*nx r u)) :
    ∀ c ∈ (right z j : Finset (C r u rx rz)),
      extPoint c ∈ ballot r u rx rz (.inr (z,j,k)) := by
  intro c hc
  unfold right at hc
  apply mem_ballot.mpr
  apply inr_mem_disjSum.mpr
  rcases mem_union.mp hc with h | h
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h
    simp [pair,extPoint,rhs]
  · obtain ⟨⟨i,e⟩,_,rfl⟩ := mem_image.mp h
    simp [arm,extPoint,rhs]

private theorem extScore (hu : 0 < u) (hx : 0 < rx)
    {S T : Finset (C r u rx rz)} {B W : Finset (Pts r u rx rz)}
    (ha : ∀ c ∈ S, extPoint c ∈ B) (ht : T.image extPoint ⊆ W) :
    (S ∩ T).card ≤ (B ∩ W).card := by
  rw [← card_image_of_injective (S ∩ T) (extPoint_inj hu hx)]
  apply card_le_card
  intro p hp
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
  obtain ⟨cs,ct⟩ := mem_inter.mp hc
  exact mem_inter.mpr ⟨ha c cs,ht (mem_image.mpr ⟨c,ct,rfl⟩)⟩

private theorem extSizes {a b : ℕ} (hf : fixed r u rx rz a b) : a ≤ b := by
  obtain ⟨hu,_,_,e,_,_,bd,small,_,limit,_⟩ := hf
  have x : rx ≤ nx r u := by
    by_contra! h
    exact small.not_ge (Nat.mul_le_mul_right (nz r u) h.le)
  have z : rz ≤ nz r u := by
    by_contra! h
    have rev : 2*unitN r u ≤ zsize r u rz := by
      calc
        2*unitN r u = 2*nz r u*nx r u := by unfold unitN; ring
        _ ≤ zsize r u rz := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h.le)
    omega
  have ub : nz r u ≤ (r+2)*nx r u := by
    rw [Nat.mul_comm (r+2)]
    exact Nat.mul_le_mul_right _ (show u ≤ nx r u by unfold nx; nlinarith)
  have eq : (r+3)*nx r u = nx r u + (r+2)*nx r u := by ring
  omega

set_option maxHeartbeats 1200000 in
theorem «extend» {a b : ℕ} (hf : fixed r u rx rz a b)
    (hb : b ≤ Fintype.card (Pts r u rx rz))
    (early2 : ∀ G, coh (ballot r u rx rz) a 2 G → ∃ j : Fin rz, G = rowV r u rx j)
    (earlymax : ∀ l, 1 ≤ l → ∀ G, coh (ballot r u rx rz) a l G → l ≤ 2)
    (largelate : ∀ l, r+3 ≤ l → ∀ G, coh (ballot r u rx rz) b l G →
      l ≤ r+3 ∧ ∃ v : L r u rx, Sum.inl v ∈ G) :
    ∃ U W, ok (ballot r u rx rz) a U ∧ ok (ballot r u rx rz) b W ∧ U ⊆ W := by
  have ab := extSizes hf
  obtain ⟨hu,hx,hz,_,_,ua,wb,_⟩ := hf
  obtain ⟨U₀,W₀,sub,cu,cw,lf,rt,two,ll,rr⟩ := good r u rx rz hu
  have au : (U₀.image extPoint).card ≤ a := card_image_le.trans (cu.trans ua)
  have bw : (W₀.image extPoint).card ≤ b := card_image_le.trans (cw.trans wb)
  obtain ⟨W,ws,_,wc⟩ := exists_subsuperset_card_eq (subset_univ (W₀.image extPoint)) bw
    (by rw [card_univ]; exact hb)
  obtain ⟨U,us,uw,uc⟩ := exists_subsuperset_card_eq
    ((image_subset_image (f := extPoint) sub).trans ws) au (by rw [wc]; exact ab)
  let k₀ : Fin (2*nx r u) := ⟨0,by unfold nx; positivity⟩
  have pop : 0 < Fintype.card (Voters r u rx rz) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨.inr ((⟨0,hu⟩,0),⟨0,hz⟩,k₀)⟩
  have inhabitedG (k l : ℕ) (hl : 1 ≤ l) (G : Finset (Voters r u rx rz))
      (hG : coh (ballot r u rx rz) k l G) : G.Nonempty := by
    apply card_pos.mp
    have pos := (Nat.mul_pos hl pop).trans_le hG.1
    by_contra! h
    rw [show G.card = 0 by omega, zero_mul] at pos
    exact lt_irrefl _ pos
  refine ⟨U,W,⟨uc,?_⟩,⟨wc,?_⟩,uw⟩
  · intro l hl G hG
    have high := earlymax l hl G hG
    by_cases e : l = 2
    · subst l
      obtain ⟨j,rfl⟩ := early2 G hG
      obtain ⟨z,hz'⟩ := two j
      refine ⟨.inr (z,j,k₀), by simp [rowV], ?_⟩
      exact hz'.trans (extScore hu hx (extRight z j k₀) us)
    · obtain ⟨v,hv⟩ := inhabitedG a l hl G hG
      refine ⟨v,hv,?_⟩
      have l1 : l ≤ 1 := by omega
      rcases v with (⟨i,j,k⟩ | ⟨z,j,k⟩)
      · exact l1.trans ((lf i j).trans (extScore hu hx (extLeft i j k) us))
      · exact l1.trans ((rt z j).trans (extScore hu hx (extRight z j k) us))
  · intro l hl G hG
    by_cases h : r+3 ≤ l
    · obtain ⟨le,⟨i,j,k⟩,hv⟩ := largelate l h G hG
      exact ⟨.inl (i,j,k),hv,le.trans ((ll i j).trans (extScore hu hx (extLeft i j k) ws))⟩
    · obtain ⟨v,hv⟩ := inhabitedG b l hl G hG
      refine ⟨v,hv,?_⟩
      rcases v with (⟨i,j,k⟩ | ⟨z,j,k⟩)
      · exact (show l ≤ r+3 by omega).trans ((ll i j).trans (extScore hu hx (extLeft i j k) ws))
      · exact (show l ≤ r+2 by omega).trans ((rr z j).trans (extScore hu hx (extRight z j k) ws))

-- Section Force
private theorem escount {α : Type} [Fintype α] (f : α → ℕ) (l q : ℕ)
    (low : (univ.filter fun i => f i < l).card ≤ q) :
    l * Fintype.card α ≤ l*q + ∑ i, f i := by
  classical
  let S := univ.filter fun i => f i < l
  have step (i : α) : l ≤ (if i ∈ S then l else 0) + f i := by
    by_cases inS : i ∈ S
    · rw [if_pos inS]; omega
    · rw [if_neg inS,zero_add]
      exact le_of_not_gt (fun lt => inS (mem_filter.mpr ⟨mem_univ _, lt⟩))
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_comm S.card] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left l low) _)

private theorem coreDemand {a b : ℕ} (hf : fixed r u rx rz a b)
    (U : Finset (Pts r u rx rz)) (hu : ok (ballot r u rx rz) a U) :
    rx*unitN r u < unitN r u +
      ∑ i : L r u rx, (ballot r u rx rz (.inl i) ∩ U).card := by
  classical
  let f (i : L r u rx) := (ballot r u rx rz (.inl i) ∩ U).card
  let S := univ.filter fun i => f i < 1
  have small : S.card < unitN r u := by
    by_contra! le
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq le
    let G : Finset (Voters r u rx rz) := T.disjSum ∅
    have co : coh (ballot r u rx rz) a 1 G := by
      constructor
      · rw [vsize,hf.2.2.2.1,one_mul,show G.card = unitN r u by simp [G,tc],mul_comm]
      · apply card_pos.mpr
        refine ⟨.inl T,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        intro i hi
        apply mem_filter.mpr
        exact ⟨mem_univ _,by simpa [lhs,rhs,tc] using (show i ∈ T.disjSum (∅ : Finset (R r u rz)) from hi)⟩
    obtain ⟨i,hi,w⟩ := hu.2 1 le_rfl G co
    cases i with
    | inl i => exact (mem_filter.mp (ts (inl_mem_disjSum.mp hi))).2.not_ge w
    | inr j => exact notMem_empty _ (inr_mem_disjSum.mp hi)
  have h := escount f 1 S.card le_rfl
  rw [one_mul,one_mul,lsize] at h
  exact lt_of_le_of_lt h (Nat.add_lt_add_right small _)

private theorem highDemand {a b : ℕ} (hf : fixed r u rx rz a b)
    (W : Finset (Pts r u rx rz)) (hw : ok (ballot r u rx rz) b W) :
    (r+3)*(rx*unitN r u) ≤ (r+3)*unitN r u +
      (∑ i : L r u rx, (ballot r u rx rz (.inl i) ∩ W).card) ∨
    (∀ k : Z r u, ∃ j : R r u rz, j.1=k ∧ r+3 ≤ (ballot r u rx rz (.inr j) ∩ W).card) := by
  classical
  let f (i : L r u rx) := (ballot r u rx rz (.inl i) ∩ W).card
  let S := univ.filter fun i => f i < r+3
  obtain ⟨_,_,_,_,_,_,_,xlt,_,_,ratio⟩ := hf
  by_cases small : S.card < xsize r u rx
  · left
    rw [← lsize]
    exact escount f (r+3) _ (small.le.trans xlt.le)
  right
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (le_of_not_gt small)
  intro k
  let B := (univ : Finset (R r u rz)).filter fun j => j.1 = k
  let G := T.disjSum B
  have co : coh (ballot r u rx rz) b (r+3) G := by
    constructor
    · rw [← ratio,show G.card = xsize r u rx + zsize r u rz by unfold G B; rw [card_disjSum,tc,zcard]]
    · let g : Fin (r+3) → Pts r u rx rz := fun l => .inr (.inr (T,k,l))
      have inj : Function.Injective g := by intro i j h; simpa [g] using h
      have sub : univ.image g ⊆ common (ballot r u rx rz) G := by
        intro c hc
        obtain ⟨l,_,rfl⟩ := mem_image.mp hc
        apply mem_filter.mpr
        refine ⟨mem_univ _, fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        simpa only [g,lhs,rhs,tc,if_true] using (show i ∈ T.disjSum B from hi)
      simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub
  obtain ⟨i,hi,w⟩ := hw.2 (r+3) (by omega) G co
  cases i with
  | inl i => exact ((mem_filter.mp (ts (inl_mem_disjSum.mp hi))).2.not_ge w).elim
  | inr j => exact ⟨j,(mem_filter.mp (inr_mem_disjSum.mp hi)).2,w⟩

set_option maxHeartbeats 800000 in
theorem force {D a b h : ℕ} (hf : fixed r u rx rz a b) (dp : 0 < D)
    (scale : D*rx+nx r u=D*nx r u) (gapX : b+h+(r+3) ≤ a+(r+2)*rx)
    (gapZ : b+h+D*(h+1) ≤ a+(r+2)*nx r u)
    (U W : Finset (Pts r u rx rz))
    (ua : ok (ballot r u rx rz) a U) (wb : ok (ballot r u rx rz) b W) (inc : U ⊆ W) :
    h ≤ (rowD r u rx rz \ U).card := by
  obtain ⟨e,f,g,cost,cost',early,left,right⟩ := count hf U W inc ua.1 wb.1
  let w := (U ∩ rowD r u rx rz).card
  have sizes := hf.2.2.2.1
  have mp : 0 < unitN r u := by
    have := hf.1
    unfold unitN nx nz
    positivity
  have sc : D*xsize r u rx + unitN r u = D*unitN r u := by
    unfold xsize unitN
    rw [← mul_assoc,← add_mul,scale, mul_assoc]
  have bl : (r+1)*nz r u = (r+2)*nx r u := by unfold nx nz; ring
  have bd : w+h ≤ 2*rz := by
    refine bound r D (unitN r u) (xsize r u rx) a b h rx rz (nx r u) (nz r u) w e f g
      dp mp sizes sc bl gapX gapZ ?_ cost cost' ?_
    · have h := coreDemand hf U ua
      omega
    · rcases highDemand hf W wb with h₁ | h₂
      · exact Or.inl (h₁.trans (Nat.add_le_add_left left _))
      · exact Or.inr (right h₂)
  rw [card_sdiff,dsize]
  unfold w at bd
  omega

end EJRGrid

theorem ejr_linear_pair_omission (p q s : ℕ) (hq : 0 < q) (hp : q < p)
    (hl : p+q < s*q) (hu : s*q < 2*p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*p = b*q ∧ ∀ h : ℕ, 0 < h →
    ∃ (n m : ℕ) (A : Fin n → Finset (Fin m)) (D : Finset (Fin m)), 0 < n ∧
      (∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A (h*a) l G → l ≤ 2) ∧
      (∀ l, 1 ≤ l → ∀ G, is_ejr_cohesive_group A (h*b) l G → l ≤ s) ∧
      (∀ G, is_ejr_cohesive_group A (h*a) 2 G → G.card*(h*a) = 2*n ∧
        (Finset.univ.filter fun c => ∀ i ∈ G, c ∈ A i).card = 2) ∧
      (∀ G H, is_ejr_cohesive_group A (h*a) 2 G → is_ejr_cohesive_group A (h*a) 2 H →
        G = H ∨ Disjoint G H) ∧
      (∀ c, c ∈ D ↔ ∃ G, is_ejr_cohesive_group A (h*a) 2 G ∧ ∀ i ∈ G, c ∈ A i) ∧
      (∃ U W, is_ejr_committee A (h*a) U ∧ is_ejr_committee A (h*b) W ∧ U ⊆ W) ∧
      (∀ U W, is_ejr_committee A (h*a) U → is_ejr_committee A (h*b) W → U ⊆ W → h ≤ (D \ U).card) := by
  have hs : 3 ≤ s := by
    by_contra! small
    have := Nat.mul_le_mul_right q (show s ≤ 2 by omega)
    omega
  obtain ⟨r,eq⟩ : ∃ r, s=r+3 := ⟨s-3,by omega⟩
  subst s
  obtain ⟨l,a,b,R,T,lp,ap,bp,rp,tp,dims⟩ := EJRGrid.dimensions r p q hq hp hl hu
  refine ⟨a,b,ap,bp,by simpa using (dims 1 (by decide)).2.1,?_⟩
  intro h hh
  obtain ⟨add,rat,sm,ae,be,gn,gm,sc,sz⟩ := dims h hh
  have hf : EJRGrid.fixed r (h*l) (h*R) (h*T) (h*a) (h*b) := by
    have pp : 0 < p := by omega
    have mp : 0 < EJRGrid.unitN r (h*l) := by
      unfold EJRGrid.unitN EJRGrid.nx EJRGrid.nz
      positivity
    refine ⟨by positivity,by positivity,by positivity,add,by positivity,ae,be,?_,?_,?_,?_⟩
    · exact Nat.mul_lt_mul_of_pos_right (show h*R < h*l*(r+1) by omega)
        (show 0 < h*l*(r+2) by positivity)
    · apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
      rw [sz]
      have gt : p < (r+3)*q := by omega
      rw [mul_comm _ p]
      exact Nat.mul_lt_mul_of_pos_right gt mp
    · apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
      rw [sz]
      exact (Nat.mul_lt_mul_of_pos_right hu mp).trans_eq (by
        unfold EJRGrid.unitN EJRGrid.nx EJRGrid.nz; ring)
    · rw [EJRGrid.vsize,add]
      apply Nat.eq_of_mul_eq_mul_right pp
      calc
        _ = ((h*R*EJRGrid.nz r (h*l)+2*(h*T)*EJRGrid.nx r (h*l))*p)*(h*b) := by
          unfold EJRGrid.xsize EJRGrid.zsize; ring
        _ = _ := by
          unfold EJRGrid.unitN EJRGrid.nx EJRGrid.nz
          rw [sz]
          rw [show (r+3)*q*(h*l*(r+1)*(h*l*(r+2)))*(h*b) =
            (r+3)*(h*l*(r+1)*(h*l*(r+2)))*(h*b*q) by ring, ← rat]
          ring
  obtain ⟨em,e2,prec,dis,rows,late⟩ := EJRGrid.characterize hf
  have vp : 0 < Fintype.card (EJRGrid.Voters r (h*l) (h*R) (h*T)) := by
    rw [EJRGrid.vsize,add]
    unfold EJRGrid.unitN EJRGrid.nx EJRGrid.nz
    positivity
  refine EJRGrid.lift_result _ _ (h*a) (h*b) (r+3) h vp em ?_ prec dis rows
    (EJRGrid.«extend» hf (EJRGrid.psize hf) e2 em late)
    (EJRGrid.force hf (show 0 < 2*p^3 by have : 0 < p := hq.trans hp; positivity) sc gn gm)
  intro t _ G hg
  rcases le_total t (r+3) with le|le
  · exact le
  · exact (late t le G hg).1
