import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteFallingFactorialMomentSeparation
import AFTD.Kb.Tcs.PermTwoBlockFiberCard
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# grouped_skeleton_single_extra_layer_sums

Topic: graphs   Node: 1005dfb0a92e

Provenance: helper lemma. Orbit-rank layer criterion for the one-extra-record method related to arXiv:2612.02091v1, Conjecture 4.4.

Take a finite tree skeleton with common-length A positive terminal arms attached at at least two occupied skeleton vertices, with every skeleton terminal occupied. Put one distinct mandatory token on each arm terminal and one extra token at a variable core vertex. Any rational vertex weighting whose complete one-extra prefix-hull words sum to zero has zero total weight among arm vertices at each fixed terminal distance d<A and fixed number s of arms at their common hub, and zero total weight among hubs with exactly s arms. No automorphism invariance is needed; hubs of the same arm count need not be distinguishable.
-/

open Finset SimpleGraph

namespace GroupedSkeletonCore

abbrev Vertex (b q A : ℕ) := Fin b ⊕ (Fin q × Fin A)

def forward {b q A : ℕ} (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) :
    Vertex b q A → Vertex b q A → Prop
  | Sum.inl i, Sum.inl j => K.Adj i j
  | Sum.inl i, Sum.inr (j,k) => i = g j ∧ k.val = 0
  | Sum.inr (i,k), Sum.inr (j,l) => i = j ∧ l.val = k.val + 1
  | _, _ => False

def graph {b q A : ℕ} (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) :
    SimpleGraph (Vertex b q A) where
  Adj x y := forward K g x y ∨ forward K g y x
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl i => simp [forward]
    | inr p => rcases p with ⟨i,k⟩; simp [forward]⟩

def groupSize {b q : ℕ} (g : Fin q → Fin b) (i : Fin b) : ℕ :=
  ((univ : Finset (Fin q)).filter fun j => g j = i).card

noncomputable def record {b q A : ℕ} (ha : 0 < A) (K : SimpleGraph (Fin b))
    (g : Fin q → Fin b) (x : Vertex b q A) (w : Fin (q+1) → ℕ) : ℕ := by
  classical
  let G : SimpleGraph (Vertex b q A) := graph K g
  let last : Fin A := ⟨A-1, by omega⟩
  let token : Fin (q+1) → Vertex b q A := Fin.lastCases x (fun j => Sum.inr (j,last))
  exact ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p => ∀ j,
    ((univ : Finset (Vertex b q A)).filter fun z => ∃ i k : Fin (q+1),
      i ≤ j ∧ k ≤ j ∧ G.dist (token (p i)) z + G.dist z (token (p k)) =
        G.dist (token (p i)) (token (p k))).card = w j).card
end GroupedSkeletonCore

namespace GroupedSkeletonGlue
open Finset SimpleGraph Classical GroupedSkeletonCore

variable {b q A : ℕ}

abbrev Gr (A : ℕ) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) : SimpleGraph (Vertex b q A) :=
  graph K g

def R {W : Type*} (G : SimpleGraph W) (u v : W) (n : ℕ) : Prop := ∃ w : G.Walk u v, w.length = n

lemma R_trans {W : Type*} {G : SimpleGraph W} {u v w : W} {n m : ℕ} (h1 : R G u v n)
    (h2 : R G v w m) : R G u w (n+m) := by
  obtain ⟨w1, rfl⟩ := h1; obtain ⟨w2, rfl⟩ := h2
  exact ⟨w1.append w2, by simp⟩

lemma R_adj {W : Type*} {G : SimpleGraph W} {u v : W} (h : G.Adj u v) : R G u v 1 :=
  ⟨h.toWalk, by simp⟩

lemma R_symm {W : Type*} {G : SimpleGraph W} {u v : W} {n : ℕ} (h : R G u v n) : R G v u n := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.reverse, by simp⟩

lemma R_cast {W : Type*} {G : SimpleGraph W} {u v : W} {n m : ℕ} (h : R G u v n) (e : n = m) :
    R G u v m := e ▸ h

lemma R_arm (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) (j : Fin q) :
    ∀ (n : ℕ) (l l' : Fin A), l'.val = l.val + n →
      R (Gr A K g) (Sum.inr (j, l)) (Sum.inr (j, l')) n := by
  intro n
  induction n with
  | zero =>
    intro l l' h
    have : l' = l := Fin.ext (by omega)
    subst this
    exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro l l' h
    have h1 := ih l ⟨l.val + n, by omega⟩ rfl
    refine R_trans h1 (R_adj ?_)
    exact Or.inl ⟨rfl, by show l'.val = l.val + n + 1; omega⟩

def inlHom (A : ℕ) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) : K →g Gr A K g :=
  ⟨Sum.inl, fun h => Or.inl h⟩

lemma R_hub {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (i i' : Fin b) :
    R (Gr A K g) (Sum.inl i) (Sum.inl i') (K.dist i i') := by
  obtain ⟨w, hw⟩ := hK.exists_walk_length_eq_dist i i'
  have h : (w.map (inlHom A K g)).length = K.dist i i' := by rw [Walk.length_map, hw]
  exact ⟨w.map (inlHom A K g), h⟩

noncomputable def dl (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) :
    Vertex b q A → Vertex b q A → ℕ
  | Sum.inl i, Sum.inl i' => K.dist i i'
  | Sum.inl i, Sum.inr (j,l) => K.dist i (g j) + l.val + 1
  | Sum.inr (j,l), Sum.inl i => K.dist (g j) i + l.val + 1
  | Sum.inr (j,l), Sum.inr (j',l') =>
      if j = j' then (l.val - l'.val) + (l'.val - l.val)
      else l.val + l'.val + 2 + K.dist (g j) (g j')

lemma R_hubarm {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected)
    (i : Fin b) (j : Fin q) (l : Fin A) :
    R (Gr A K g) (Sum.inl i) (Sum.inr (j,l)) (K.dist i (g j) + l.val + 1) := by
  have h1 := R_hub (A := A) (g := g) hK i (g j)
  have hA : 0 < A := by have := l.2; omega
  have h2 : R (Gr A K g) (Sum.inl (g j)) (Sum.inr (j, (⟨0, hA⟩ : Fin A))) 1 :=
    R_adj (Or.inl ⟨rfl, rfl⟩)
  have h3 := R_arm K g j l.val ⟨0, hA⟩ l (by simp)
  exact R_cast (R_trans (R_trans h1 h2) h3) (by omega)

lemma R_dl {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) :
    ∀ u v : Vertex b q A, R (Gr A K g) u v (dl K g u v)
  | Sum.inl i, Sum.inl i' => R_hub hK i i'
  | Sum.inl i, Sum.inr (j,l) => R_hubarm hK i j l
  | Sum.inr (j,l), Sum.inl i =>
      R_cast (R_symm (R_hubarm hK i j l)) (by simp only [dl]; rw [SimpleGraph.dist_comm])
  | Sum.inr (j,l), Sum.inr (j',l') => by
      by_cases h : j = j'
      · subst h
        rcases le_total l.val l'.val with h | h
        · exact R_cast (R_arm K g j (l'.val - l.val) l l' (by omega))
            (by simp only [dl, ↓reduceIte]; omega)
        · exact R_cast (R_symm (R_arm K g j (l.val - l'.val) l' l (by omega)))
            (by simp only [dl, ↓reduceIte]; omega)
      · exact R_cast (R_trans (R_symm (R_hubarm hK (g j) j l)) (R_hubarm hK (g j) j' l'))
          (by simp only [dl, if_neg h, SimpleGraph.dist_self]; omega)

lemma dl_self (K : SimpleGraph (Fin b)) (g : Fin q → Fin b) :
    ∀ u : Vertex b q A, dl K g u u = 0
  | Sum.inl i => by simp [dl]
  | Sum.inr (j,l) => by simp [dl]

lemma dl_lip_aux {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected)
    (u u' : Vertex b q A) (hf : forward K g u u') (v : Vertex b q A) :
    dl K g u v ≤ dl K g u' v + 1 ∧ dl K g u' v ≤ dl K g u v + 1 := by
  have tri : ∀ a c e : Fin b, K.dist a e ≤ K.dist a c + K.dist c e :=
    fun a c e => hK.dist_triangle
  have cm : ∀ a c : Fin b, K.dist a c = K.dist c a := fun a c => SimpleGraph.dist_comm
  rcases u with i | ⟨j, l⟩ <;> rcases u' with i' | ⟨j', l'⟩
  · have e1 : K.dist i i' = 1 := dist_eq_one_iff_adj.2 hf
    rcases v with c | ⟨jc, lc⟩
    · have := tri i i' c; have := tri i' i c; have := cm i i'
      simp only [dl]; omega
    · have := tri i i' (g jc); have := tri i' i (g jc); have := cm i i'
      simp only [dl]; omega
  · obtain ⟨rfl, h0⟩ : i = g j' ∧ l'.val = 0 := hf
    rcases v with c | ⟨jc, lc⟩
    · simp only [dl]; omega
    · by_cases hh : j' = jc
      · subst hh; simp only [dl, ↓reduceIte, SimpleGraph.dist_self]; omega
      · simp only [dl, if_neg hh]; omega
  · exact absurd hf (by simp [forward])
  · obtain ⟨rfl, h1⟩ : j = j' ∧ l'.val = l.val + 1 := hf
    rcases v with c | ⟨jc, lc⟩
    · simp only [dl]; omega
    · by_cases hh : j = jc
      · subst hh; simp only [dl, ↓reduceIte]; omega
      · simp only [dl, if_neg hh]; omega

lemma dl_le_walk {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) :
    ∀ {u v : Vertex b q A} (w : (Gr A K g).Walk u v), dl K g u v ≤ w.length := by
  intro u v w
  induction w with
  | nil => simp [dl_self]
  | @cons a c e h p ih =>
    have h' : forward K g a c ∨ forward K g c a := h
    have : dl K g a e ≤ dl K g c e + 1 := by
      rcases h' with h' | h'
      · exact (dl_lip_aux hK a c h' e).1
      · exact (dl_lip_aux hK c a h' e).2
    rw [Walk.length_cons]; omega

lemma dist_eq {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected)
    (u v : Vertex b q A) : (Gr A K g).dist u v = dl K g u v := by
  obtain ⟨w, hw⟩ := R_dl (A := A) (g := g) hK u v
  apply le_antisymm
  · rw [← hw]; exact dist_le w
  · obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
    rw [← hw']; exact dl_le_walk hK w'

lemma Gr_conn {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b) :
    (Gr A K g).Connected :=
  (connected_iff_exists_forall_reachable _).2
    ⟨Sum.inl ⟨0, hb⟩, fun v => (R_dl hK _ v).elim fun w _ => w.reachable⟩

lemma walk_split {W : Type*} {G : SimpleGraph W} : ∀ {u v : W} (w : G.Walk u v) (t : ℕ),
    t ≤ w.length → ∃ z, R G u z t ∧ R G z v (w.length - t) := by
  intro u v w
  induction w with
  | nil =>
    intro t ht
    obtain rfl : t = 0 := by simpa using ht
    exact ⟨_, ⟨Walk.nil, rfl⟩, ⟨Walk.nil, rfl⟩⟩
  | @cons a c e h p ih =>
    intro t ht
    rcases t with _ | t
    · exact ⟨_, ⟨Walk.nil, rfl⟩, ⟨Walk.cons h p, rfl⟩⟩
    · rw [Walk.length_cons] at ht
      obtain ⟨z, ⟨w1, h1⟩, ⟨w2, h2⟩⟩ := ih t (by omega)
      exact ⟨z, ⟨Walk.cons h w1, by rw [Walk.length_cons, h1]⟩,
        ⟨w2, by rw [h2, Walk.length_cons]; omega⟩⟩

noncomputable def Iv {W : Type*} [Fintype W] (G : SimpleGraph W) (u v : W) : Finset W :=
  univ.filter fun z => G.dist u z + G.dist z v = G.dist u v

lemma mem_Iv {W : Type*} [Fintype W] (G : SimpleGraph W) (u v z : W) :
    z ∈ Iv G u v ↔ G.dist u z + G.dist z v = G.dist u v := by simp [Iv]

lemma Iv_comm {W : Type*} [Fintype W] (G : SimpleGraph W) (u v : W) : Iv G u v = Iv G v u := by
  ext z
  rw [mem_Iv, mem_Iv, SimpleGraph.dist_comm (u := u) (v := z), SimpleGraph.dist_comm (u := z) (v := v),
    SimpleGraph.dist_comm (u := u) (v := v), add_comm]

lemma Iv_card_ge {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected) (u v : W) :
    G.dist u v + 1 ≤ (Iv G u v).card := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u v
  have ex : ∀ t, ∃ z, t ≤ G.dist u v → G.dist u z = t ∧ G.dist z v = G.dist u v - t := by
    intro t
    by_cases ht : t ≤ G.dist u v
    · obtain ⟨z, ⟨w1, h1⟩, ⟨w2, h2⟩⟩ := walk_split w t (hw ▸ ht)
      refine ⟨z, fun _ => ?_⟩
      have a1 := dist_le w1
      have a2 := dist_le w2
      have a3 := hG.dist_triangle (u := u) (v := z) (w := v)
      omega
    · exact ⟨u, fun h => absurd h ht⟩
  choose f hf using ex
  have hmaps : Set.MapsTo f ↑(range (G.dist u v + 1)) ↑(Iv G u v) := by
    intro t ht
    have ht' : t ≤ G.dist u v := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 ht); omega
    have := hf t ht'
    exact Finset.mem_coe.2 ((mem_Iv G u v _).2 (by omega))
  have hinj : Set.InjOn f ↑(range (G.dist u v + 1)) := by
    intro t ht t' ht' e
    have h1 := (hf t (by have := Finset.mem_range.1 (Finset.mem_coe.1 ht); omega)).1
    have h2 := (hf t' (by have := Finset.mem_range.1 (Finset.mem_coe.1 ht'); omega)).1
    rw [e] at h1; omega
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using this

def T (ha : 0 < A) (j : Fin q) : Vertex b q A := Sum.inr (j, ⟨A-1, by omega⟩)

abbrev tok (ha : 0 < A) (x : Vertex b q A) : Fin (q+1) → Vertex b q A :=
  Fin.lastCases x (fun j => Sum.inr (j, (⟨A-1, by omega⟩ : Fin A)))

lemma tok_cs (ha : 0 < A) (x : Vertex b q A) (j : Fin q) : tok ha x j.castSucc = T ha j := by
  simp [tok, T]

lemma tok_last (ha : 0 < A) (x : Vertex b q A) : tok ha x (Fin.last q) = x := by simp [tok]

noncomputable def H (ha : 0 < A) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b)
    (x : Vertex b q A) (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) : Finset (Vertex b q A) :=
  univ.filter fun z => ∃ i k : Fin (q+1), i ≤ j ∧ k ≤ j ∧
    (Gr A K g).dist (tok ha x (p i)) z + (Gr A K g).dist z (tok ha x (p k)) =
      (Gr A K g).dist (tok ha x (p i)) (tok ha x (p k))

lemma record_eq (ha : 0 < A) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b)
    (x : Vertex b q A) (w : Fin (q+1) → ℕ) :
    record ha K g x w = (univ.filter fun p => ∀ j, (H ha K g x p j).card = w j).card := by
  unfold record H
  rfl

lemma fin_lt_two (hq : 2 ≤ q) (i : Fin (q+1)) (h : i.val < 2) :
    i = ⟨0, Nat.succ_pos q⟩ ∨ i = ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ := by
  rcases i with ⟨n, hn⟩
  simp only [Fin.mk.injEq]
  simp only at h
  omega

lemma Iv_arm {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (j : Fin q) (m : Fin A) :
    (Iv (Gr A K g) (Sum.inr (j,m)) (T ha j)).card = A - m.val := by
  have : Iv (Gr A K g) (Sum.inr (j,m)) (T ha j) =
      (Finset.Ici m).image (fun m' => (Sum.inr (j,m') : Vertex b q A)) := by
    ext z
    rw [mem_Iv, mem_image]
    simp only [dist_eq hK, T]
    rcases z with i | ⟨j', m'⟩
    · simp only [dl, ↓reduceIte]
      constructor
      · intro h; have := m.2; omega
      · rintro ⟨m', _, h⟩; exact absurd h (by simp)
    · by_cases hj : j = j'
      · subst hj
        simp only [dl, ↓reduceIte, Finset.mem_Ici]
        constructor
        · intro h; exact ⟨m', by rw [Fin.le_def]; have := m'.2; omega, rfl⟩
        · rintro ⟨m'', hm, h⟩
          have : m'' = m' := by simpa using h
          subst this; rw [Fin.le_def] at hm; have := m''.2; omega
      · simp only [dl, if_neg hj, if_neg (Ne.symm hj), ↓reduceIte]
        constructor
        · intro h; have := m.2; omega
        · rintro ⟨m'', _, h⟩; exact absurd h (by simp [hj])
  rw [this, card_image_of_injective _ (by intro a c h; simpa using h), Fin.card_Ici]

lemma Iv_hub {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (j : Fin q) :
    (Iv (Gr A K g) (Sum.inl (g j)) (T ha j)).card = A + 1 := by
  have : Iv (Gr A K g) (Sum.inl (g j)) (T ha j) =
      insert (Sum.inl (g j)) (univ.image (fun m' => (Sum.inr (j,m') : Vertex b q A))) := by
    ext z
    rw [mem_Iv, mem_insert, mem_image]
    simp only [dist_eq hK, T]
    rcases z with i | ⟨j', m'⟩
    · simp only [dl, Fin.val_mk, SimpleGraph.dist_self]
      constructor
      · intro h
        left
        have h0 : K.dist (g j) i = 0 := by omega
        rw [(hK.dist_eq_zero_iff).1 h0]
      · rintro (h | ⟨m', _, h⟩)
        · have : i = g j := by simpa using h
          subst this; simp
        · exact absurd h (by simp)
    · by_cases hj : j' = j
      · subst hj
        simp only [dl, ↓reduceIte, Fin.val_mk, SimpleGraph.dist_self]
        constructor
        · intro _; right; exact ⟨m', mem_univ _, rfl⟩
        · intro _; have := m'.2; omega
      · simp only [dl, if_neg hj, Fin.val_mk, SimpleGraph.dist_self]
        constructor
        · intro h; omega
        · rintro (h | ⟨m'', _, h⟩)
          · exact absurd h (by simp)
          · exact absurd h (by simp [Ne.symm hj])
  rw [this, card_insert_of_notMem (by simp), card_image_of_injective _ (by intro a c h; simpa using h)]
  simp

def Xf (g : Fin q → Fin b) (x : Vertex b q A) (j : Fin q) : Prop :=
  (∃ m, x = Sum.inr (j,m)) ∨ x = Sum.inl (g j)

lemma d_xT {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (x : Vertex b q A) (j : Fin q) (h : (Gr A K g).dist x (T ha j) ≤ A) : Xf g x j := by
  rw [dist_eq hK] at h
  rcases x with i | ⟨j', m⟩
  · simp only [T, dl] at h
    right
    have h0 : K.dist i (g j) = 0 := by omega
    rw [(hK.dist_eq_zero_iff).1 h0]
  · by_cases hj : j' = j
    · subst hj; left; exact ⟨m, rfl⟩
    · simp only [T, dl, if_neg hj] at h
      omega

lemma d_TT {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (l l' : Fin q) (h : l ≠ l') :
    (Gr A K g).dist (T ha l) (T ha l') = 2 * A + K.dist (g l) (g l') := by
  rw [dist_eq hK]
  simp only [T, dl, if_neg h]
  omega

lemma d_small {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (x : Vertex b q A) (a c : Fin (q+1)) (hac : a ≠ c)
    (h : (Gr A K g).dist (tok ha x a) (tok ha x c) ≤ A) :
    ∃ j, ((a = Fin.last q ∧ c = j.castSucc) ∨ (a = j.castSucc ∧ c = Fin.last q)) ∧ Xf g x j := by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨l, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last c with ⟨l', rfl⟩ | rfl
  · have hne : l ≠ l' := fun e => hac (by rw [e])
    rw [tok_cs, tok_cs, d_TT hK ha l l' hne] at h
    omega
  · rw [tok_cs, tok_last, SimpleGraph.dist_comm] at h
    exact ⟨l, Or.inr ⟨rfl, rfl⟩, d_xT hK ha x l h⟩
  · rw [tok_cs, tok_last] at h
    exact ⟨l', Or.inl ⟨rfl, rfl⟩, d_xT hK ha x l' h⟩
  · exact absurd rfl hac

lemma Iv_good {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (x : Vertex b q A) (j : Fin q) (hx : Xf g x j) :
    (Iv (Gr A K g) x (T ha j)).card = (Gr A K g).dist x (T ha j) + 1 := by
  rcases hx with ⟨m, rfl⟩ | rfl
  · rw [Iv_arm hK ha, dist_eq hK]
    simp only [T, dl, ↓reduceIte]
    have := m.2; omega
  · rw [Iv_hub hK ha, dist_eq hK]
    simp only [T, dl, Fin.val_mk, SimpleGraph.dist_self]
    omega

lemma Iv_tok_card {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (x : Vertex b q A) (a c : Fin (q+1)) (hac : a ≠ c) (dd : ℕ) (hdd : dd ≤ A) :
    (Iv (Gr A K g) (tok ha x a) (tok ha x c)).card = dd + 1 ↔
      (Gr A K g).dist (tok ha x a) (tok ha x c) = dd := by
  have key : (Gr A K g).dist (tok ha x a) (tok ha x c) ≤ A →
      (Iv (Gr A K g) (tok ha x a) (tok ha x c)).card =
        (Gr A K g).dist (tok ha x a) (tok ha x c) + 1 := by
    intro h
    obtain ⟨j, hj | hj, hx⟩ := d_small hK ha x a c hac h
    · obtain ⟨rfl, rfl⟩ := hj
      rw [tok_last, tok_cs]; exact Iv_good hK ha x j hx
    · obtain ⟨rfl, rfl⟩ := hj
      rw [tok_last, tok_cs, Iv_comm, SimpleGraph.dist_comm]; exact Iv_good hK ha x j hx
  have ge := Iv_card_ge (Gr_conn (A := A) (g := g) hK hb) (tok ha x a) (tok ha x c)
  constructor
  · intro h; have := key (by omega); omega
  · intro h; have := key (by omega); omega

lemma H_one {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (x : Vertex b q A) (p : Equiv.Perm (Fin (q+1))) :
    H ha K g x p ⟨1, by omega⟩ =
      Iv (Gr A K g) (tok ha x (p ⟨0, by omega⟩)) (tok ha x (p ⟨1, by omega⟩)) := by
  have hG := Gr_conn (A := A) (g := g) hK hb
  ext z
  simp only [H, mem_filter, mem_univ, true_and, mem_Iv]
  have c1 := SimpleGraph.dist_comm (G := Gr A K g) (u := z) (v := tok ha x (p ⟨0, by omega⟩))
  have c2 := SimpleGraph.dist_comm (G := Gr A K g) (u := z) (v := tok ha x (p ⟨1, by omega⟩))
  have c3 := SimpleGraph.dist_comm (G := Gr A K g) (u := tok ha x (p ⟨1, by omega⟩))
    (v := tok ha x (p ⟨0, by omega⟩))
  constructor
  · rintro ⟨i, k, hi, hk, h⟩
    rcases fin_lt_two hq i (by have : i.val ≤ 1 := hi; omega) with rfl | rfl <;>
      rcases fin_lt_two hq k (by have : k.val ≤ 1 := hk; omega) with rfl | rfl
    · rw [SimpleGraph.dist_self] at h
      have h0 : (Gr A K g).dist (tok ha x (p ⟨0, by omega⟩)) z = 0 := by omega
      rw [hG.dist_eq_zero_iff] at h0
      rw [← h0]; simp
    · exact h
    · omega
    · rw [SimpleGraph.dist_self] at h
      have h0 : (Gr A K g).dist z (tok ha x (p ⟨1, by omega⟩)) = 0 := by omega
      rw [hG.dist_eq_zero_iff] at h0
      rw [h0]; simp
  · intro h
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.le_def], le_refl _, h⟩

/-- the hub-`h` star on the arm set `L`. -/
def U (L : Finset (Fin q)) (h : Fin b) (z : Vertex b q A) : Prop :=
  z = Sum.inl h ∨ ∃ l ∈ L, ∃ m, z = Sum.inr (l,m)

lemma gate {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected)
    (L : Finset (Fin q)) (h : Fin b) (hL : ∀ l ∈ L, g l = h) (u z : Vertex b q A)
    (hu : U L h u) (hz : ¬ U L h z) :
    (Gr A K g).dist u z = (Gr A K g).dist u (Sum.inl h) + (Gr A K g).dist (Sum.inl h) z ∧
      0 < (Gr A K g).dist (Sum.inl h) z := by
  simp only [dist_eq hK]
  rcases z with i | ⟨l', m'⟩
  · have hi : i ≠ h := fun e => hz (Or.inl (by rw [e]))
    have hpos : 0 < K.dist h i :=
      Nat.pos_of_ne_zero (fun e => hi ((hK.dist_eq_zero_iff.1 e).symm))
    rcases hu with rfl | ⟨l, hl, m, rfl⟩
    · simp only [dl, SimpleGraph.dist_self]; omega
    · have := hL l hl; subst this
      simp only [dl, SimpleGraph.dist_self]; omega
  · rcases hu with rfl | ⟨l, hl, m, rfl⟩
    · simp only [dl, SimpleGraph.dist_self]; omega
    · have hne : l ≠ l' := fun e => hz (Or.inr ⟨l', e ▸ hl, m', rfl⟩)
      have := hL l hl; subst this
      simp only [dl, if_neg hne, SimpleGraph.dist_self]; omega

lemma convex {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (L : Finset (Fin q)) (h : Fin b) (hL : ∀ l ∈ L, g l = h) (u v z : Vertex b q A)
    (hu : U L h u) (hv : U L h v)
    (e : (Gr A K g).dist u z + (Gr A K g).dist z v = (Gr A K g).dist u v) : U L h z := by
  by_contra hz
  have g1 := gate hK L h hL u z hu hz
  have g2 := gate hK L h hL v z hv hz
  have t := (Gr_conn (A := A) (g := g) hK hb).dist_triangle (u := u) (v := Sum.inl h) (w := v)
  have c1 := SimpleGraph.dist_comm (G := Gr A K g) (u := z) (v := v)
  have c2 := SimpleGraph.dist_comm (G := Gr A K g) (u := Sum.inl h) (v := v)
  omega

def Pair (hq : 2 ≤ q) (j : Fin q) (p : Equiv.Perm (Fin (q+1))) : Prop :=
  (p ⟨0, by omega⟩ = Fin.last q ∧ p ⟨1, by omega⟩ = j.castSucc) ∨
  (p ⟨0, by omega⟩ = j.castSucc ∧ p ⟨1, by omega⟩ = Fin.last q)

lemma pair_pos (hq : 2 ≤ q) (j : Fin q) (p : Equiv.Perm (Fin (q+1))) (hp : Pair hq j p)
    (i : Fin (q+1)) (hi : 2 ≤ i.val) : ∃ l, p i = l.castSucc ∧ l ≠ j := by
  have n0 : p i ≠ p ⟨0, by omega⟩ := fun e => by
    have h : i.val = 0 := congrArg Fin.val (p.injective e)
    omega
  have n1 : p i ≠ p ⟨1, by omega⟩ := fun e => by
    have h : i.val = 1 := congrArg Fin.val (p.injective e)
    omega
  rcases Fin.eq_castSucc_or_eq_last (p i) with ⟨l, hl⟩ | hl
  · refine ⟨l, hl, ?_⟩
    rintro rfl
    rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact n1 (hl.trans h1.symm)
    · exact n0 (hl.trans h0.symm)
  · rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd (hl.trans h0.symm) n0
    · exact absurd (hl.trans h1.symm) n1

lemma pair_unique (hq : 2 ≤ q) (j j' : Fin q) (p : Equiv.Perm (Fin (q+1))) (hp : Pair hq j p)
    (hp' : Pair hq j' p) : j = j' := by
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hp' with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · exact Fin.castSucc_injective _ (h1.symm.trans h1')
  · exact absurd (h0'.symm.trans h0) (Fin.castSucc_ne_last j')
  · exact absurd (h0.symm.trans h0') (Fin.castSucc_ne_last j)
  · exact Fin.castSucc_injective _ (h0.symm.trans h0')

noncomputable def Ls (p : Equiv.Perm (Fin (q+1))) (kk : Fin (q+1)) : Finset (Fin q) :=
  univ.filter fun l => ∃ i, i ≤ kk ∧ p i = l.castSucc

lemma mem_Ls (p : Equiv.Perm (Fin (q+1))) (kk : Fin (q+1)) (l : Fin q) :
    l ∈ Ls p kk ↔ ∃ i, i ≤ kk ∧ p i = l.castSucc := by simp [Ls]

lemma j_mem (hq : 2 ≤ q) (j : Fin q) (p : Equiv.Perm (Fin (q+1))) (hp : Pair hq j p)
    (kk : Fin (q+1)) (hk : 1 ≤ kk.val) : j ∈ Ls p kk := by
  rw [mem_Ls]
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨_, by rw [Fin.le_def]; exact hk, h1⟩
  · exact ⟨_, by rw [Fin.le_def]; exact Nat.zero_le _, h0⟩

lemma Ls_card (hq : 2 ≤ q) (j : Fin q) (p : Equiv.Perm (Fin (q+1))) (hp : Pair hq j p)
    (kk : Fin (q+1)) (hk : 1 ≤ kk.val) : (Ls p kk).card = kk.val := by
  have e : (Ls p kk).image Fin.castSucc = ((Finset.Iic kk).image p).erase (Fin.last q) := by
    ext y
    simp only [mem_image, mem_Ls, mem_erase, Finset.mem_Iic]
    constructor
    · rintro ⟨l, ⟨i, hi, hpi⟩, rfl⟩
      exact ⟨Fin.castSucc_ne_last l, i, hi, hpi⟩
    · rintro ⟨hy, i, hi, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last (p i) with ⟨l, hl⟩ | hl
      · exact ⟨l, ⟨i, hi, hl⟩, hl.symm⟩
      · exact absurd hl hy
  have hmem : Fin.last q ∈ (Finset.Iic kk).image p := by
    rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact mem_image.2 ⟨_, Finset.mem_Iic.2 (by rw [Fin.le_def]; exact Nat.zero_le _), h0⟩
    · exact mem_image.2 ⟨_, Finset.mem_Iic.2 (by rw [Fin.le_def]; exact hk), h1⟩
  have := congrArg Finset.card e
  rw [card_image_of_injective _ (Fin.castSucc_injective _), card_erase_of_mem hmem,
    card_image_of_injective _ p.injective, Fin.card_Iic] at this
  omega

lemma H_sup {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (x : Vertex b q A) (p : Equiv.Perm (Fin (q+1))) (kk : Fin (q+1)) (l l' : Fin q)
    (hl : l ∈ Ls p kk) (hl' : l' ∈ Ls p kk) (hne : l ≠ l') :
    (∀ m, Sum.inr (l,m) ∈ H ha K g x p kk) ∧ Sum.inl (g l) ∈ H ha K g x p kk := by
  obtain ⟨i, hi, hpi⟩ := (mem_Ls _ _ _).1 hl
  obtain ⟨k, hk, hpk⟩ := (mem_Ls _ _ _).1 hl'
  constructor
  · intro m
    simp only [H, mem_filter, mem_univ, true_and]
    refine ⟨i, k, hi, hk, ?_⟩
    rw [hpi, hpk, tok_cs, tok_cs]
    simp only [dist_eq hK, T, dl, if_neg hne, ↓reduceIte]
    have := m.2; omega
  · simp only [H, mem_filter, mem_univ, true_and]
    refine ⟨i, k, hi, hk, ?_⟩
    rw [hpi, hpk, tok_cs, tok_cs]
    simp only [dist_eq hK, T, dl, if_neg hne, Fin.val_mk, SimpleGraph.dist_self]
    omega

lemma tok_U (ha : 0 < A) (hq : 2 ≤ q) {g : Fin q → Fin b} (x : Vertex b q A) (j : Fin q)
    (hx : Xf g x j) (p : Equiv.Perm (Fin (q+1))) (hp : Pair hq j p) (kk : Fin (q+1))
    (hk : 1 ≤ kk.val) (i : Fin (q+1)) (hi : i ≤ kk) :
    U (Ls p kk) (g j) (tok ha x (p i)) := by
  rcases Fin.eq_castSucc_or_eq_last (p i) with ⟨l, hl⟩ | hl
  · rw [hl, tok_cs]; exact Or.inr ⟨l, (mem_Ls _ _ _).2 ⟨i, hi, hl⟩, _, rfl⟩
  · rw [hl, tok_last]
    rcases hx with ⟨m, rfl⟩ | rfl
    · exact Or.inr ⟨j, j_mem hq j p hp kk hk, m, rfl⟩
    · exact Or.inl rfl

def Cond (g : Fin q → Fin b) (j : Fin q) (p : Equiv.Perm (Fin (q+1))) (kk : Fin (q+1)) : Prop :=
  ∀ i : Fin (q+1), 2 ≤ i.val → i ≤ kk → ∃ l, p i = l.castSucc ∧ g l = g j

lemma Ls_hub (hq : 2 ≤ q) {g : Fin q → Fin b} (j : Fin q) (p : Equiv.Perm (Fin (q+1)))
    (hp : Pair hq j p) (kk : Fin (q+1)) (hc : Cond g j p kk) : ∀ l ∈ Ls p kk, g l = g j := by
  intro l hl
  obtain ⟨i, hi, hpi⟩ := (mem_Ls _ _ _).1 hl
  by_cases h2 : 2 ≤ i.val
  · obtain ⟨l', hl', hg⟩ := hc i h2 hi
    have : l = l' := Fin.castSucc_injective _ (hpi.symm.trans hl')
    rw [this]; exact hg
  · rcases fin_lt_two hq i (by omega) with rfl | rfl <;> rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd (hpi.symm.trans h0) (Fin.castSucc_ne_last l)
    · rw [Fin.castSucc_injective _ (hpi.symm.trans h0)]
    · rw [Fin.castSucc_injective _ (hpi.symm.trans h1)]
    · exact absurd (hpi.symm.trans h1) (Fin.castSucc_ne_last l)

def armsOf (L : Finset (Fin q)) : Finset (Vertex b q A) :=
  (L ×ˢ (univ : Finset (Fin A))).image Sum.inr

lemma armsOf_card (L : Finset (Fin q)) : (armsOf L : Finset (Vertex b q A)).card = L.card * A := by
  rw [armsOf, card_image_of_injective _ Sum.inr_injective, card_product]; simp

lemma mem_armsOf (L : Finset (Fin q)) (z : Vertex b q A) :
    z ∈ armsOf L ↔ ∃ l ∈ L, ∃ m, z = Sum.inr (l,m) := by
  simp only [armsOf, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨l, m, hl, rfl⟩; exact ⟨l, hl, m, rfl⟩
  · rintro ⟨l, hl, m, rfl⟩; exact ⟨l, m, hl, rfl⟩

lemma H_step {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (x : Vertex b q A) (j : Fin q) (hx : Xf g x j)
    (p : Equiv.Perm (Fin (q+1))) (hp : Pair hq j p) (kk : Fin (q+1)) (hk : 2 ≤ kk.val) :
    (H ha K g x p kk).card = kk.val * A + 1 ↔ Cond g j p kk := by
  have hj := j_mem hq j p hp kk (by omega)
  obtain ⟨l2, hl2, hne2⟩ := pair_pos hq j p hp ⟨2, by omega⟩ (le_refl _)
  have hl2m : l2 ∈ Ls p kk := (mem_Ls _ _ _).2 ⟨⟨2, by omega⟩, by rw [Fin.le_def]; exact hk, hl2⟩
  have other : ∀ l ∈ Ls p kk, ∃ l' ∈ Ls p kk, l ≠ l' := by
    intro l hl
    by_cases h : l = j
    · exact ⟨l2, hl2m, by rw [h]; exact hne2.symm⟩
    · exact ⟨j, hj, h⟩
  have sup : ∀ l ∈ Ls p kk, (∀ m, Sum.inr (l,m) ∈ H ha K g x p kk) ∧
      Sum.inl (g l) ∈ H ha K g x p kk := by
    intro l hl
    obtain ⟨l', hl', hne⟩ := other l hl
    exact H_sup hK ha x p kk l l' hl hl' hne
  have harms : armsOf (Ls p kk) ⊆ H ha K g x p kk := by
    intro z hz
    obtain ⟨l, hl, m, rfl⟩ := (mem_armsOf _ _).1 hz
    exact (sup l hl).1 m
  have hcard := Ls_card hq j p hp kk (by omega)
  constructor
  · intro hH
    by_contra hc
    simp only [Cond, not_forall] at hc
    obtain ⟨i, hi2, hik, hno⟩ := hc
    obtain ⟨l, hl, _⟩ := pair_pos hq j p hp i hi2
    have hgl : g l ≠ g j := fun e => hno ⟨l, hl, e⟩
    have hlm : l ∈ Ls p kk := (mem_Ls _ _ _).2 ⟨i, hik, hl⟩
    have hsub : insert (Sum.inl (g j)) (insert (Sum.inl (g l)) (armsOf (Ls p kk))) ⊆
        H ha K g x p kk := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact (sup j hj).2
      · rcases mem_insert.1 hz with rfl | hz
        · exact (sup l hlm).2
        · exact harms hz
    have n1 : (Sum.inl (g l) : Vertex b q A) ∉ armsOf (Ls p kk) := by
      rw [mem_armsOf]; rintro ⟨_, _, _, h⟩; exact absurd h (by simp)
    have n2 : (Sum.inl (g j) : Vertex b q A) ∉ insert (Sum.inl (g l)) (armsOf (Ls p kk)) := by
      rw [mem_insert, mem_armsOf]
      rintro (h | ⟨_, _, _, h⟩)
      · exact hgl (Sum.inl.inj h).symm
      · exact absurd h (by simp)
    have hc2 := card_le_card hsub
    rw [card_insert_of_notMem n2, card_insert_of_notMem n1, armsOf_card, hcard] at hc2
    omega
  · intro hc
    have hL := Ls_hub hq j p hp kk hc
    have n1 : (Sum.inl (g j) : Vertex b q A) ∉ armsOf (Ls p kk) := by
      rw [mem_armsOf]; rintro ⟨_, _, _, h⟩; exact absurd h (by simp)
    have : H ha K g x p kk = insert (Sum.inl (g j)) (armsOf (Ls p kk)) := by
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [H, mem_filter, mem_univ, true_and] at hz
        obtain ⟨i, k, hi, hk', e⟩ := hz
        have hU := convex hK hb (Ls p kk) (g j) hL _ _ z
          (tok_U ha hq x j hx p hp kk (by omega) i hi)
          (tok_U ha hq x j hx p hp kk (by omega) k hk') e
        rcases hU with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((mem_armsOf _ _).2 h)
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact (sup j hj).2
        · exact harms hz
    rw [this, card_insert_of_notMem n1, armsOf_card, hcard]

def A1 (hq : 2 ≤ q) : Finset (Fin (q+1)) := {⟨0, by omega⟩, ⟨1, by omega⟩}

def A2 (hq : 2 ≤ q) (kk : Fin (q+1)) : Finset (Fin (q+1)) := Finset.Icc ⟨2, by omega⟩ kk

def B1 (j : Fin q) : Finset (Fin (q+1)) := {Fin.last q, j.castSucc}

noncomputable def Cj (g : Fin q → Fin b) (j : Fin q) : Finset (Fin (q+1)) :=
  ((univ.filter fun l => g l = g j).erase j).image Fin.castSucc

lemma mem_A2 (hq : 2 ≤ q) (kk i : Fin (q+1)) : i ∈ A2 hq kk ↔ 2 ≤ i.val ∧ i ≤ kk := by
  unfold A2
  rw [Finset.mem_Icc]
  exact Iff.rfl

lemma mem_Cj (g : Fin q → Fin b) (j : Fin q) (y : Fin (q+1)) :
    y ∈ Cj g j ↔ ∃ l, g l = g j ∧ l ≠ j ∧ l.castSucc = y := by
  simp only [Cj, mem_image, mem_erase, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩; exact ⟨l, h2, h1, rfl⟩
  · rintro ⟨l, h2, h1, rfl⟩; exact ⟨l, ⟨h1, h2⟩, rfl⟩

lemma Cj_card (g : Fin q → Fin b) (j : Fin q) : (Cj g j).card = groupSize g (g j) - 1 := by
  rw [Cj, card_image_of_injective _ (Fin.castSucc_injective _), card_erase_of_mem (by simp)]
  rfl

lemma pair_iff (hq : 2 ≤ q) (j : Fin q) (p : Equiv.Perm (Fin (q+1))) :
    (∀ i ∈ A1 hq, p i ∈ B1 j) ↔ Pair hq j p := by
  simp only [A1, B1, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h0, h1⟩
    have hne : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ := fun e => by
      have h : (0:ℕ) = 1 := congrArg Fin.val (p.injective e)
      omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hne
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨Or.inl h0, Or.inr h1⟩
    · exact ⟨Or.inr h0, Or.inl h1⟩

noncomputable def Blk (hq : 2 ≤ q) (g : Fin q → Fin b) (j : Fin q) (kk : Fin (q+1)) :
    Finset (Equiv.Perm (Fin (q+1))) :=
  univ.filter fun p => (∀ i ∈ A1 hq, p i ∈ B1 j) ∧ (∀ i ∈ A2 hq kk, p i ∈ Cj g j)

lemma Blk_card (hq : 2 ≤ q) (g : Fin q → Fin b) (j : Fin q) (kk : Fin (q+1)) (hk : 1 ≤ kk.val) :
    (Blk hq g j kk).card = (groupSize g (g j) - 1).choose (kk.val - 1) *
      (2 * (kk.val-1).factorial * (q - kk.val).factorial) := by
  have hA1 : (A1 hq).card = 2 := by
    rw [A1, card_pair]; simp [Fin.ext_iff]
  have hA2 : (A2 hq kk).card = kk.val - 1 := by
    rw [A2, Fin.card_Icc]
    show kk.val + 1 - 2 = kk.val - 1
    omega
  have hB1 : (B1 j).card = 2 := by
    rw [B1, card_pair]; exact (Fin.castSucc_ne_last j).symm
  have hdA : Disjoint (A1 hq) (A2 hq kk) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    rw [mem_A2] at hi2
    simp only [A1, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact absurd hi2.1 (by simp)
    · exact absurd hi2.1 (by simp)
  have hmaps : Set.MapsTo (fun p : Equiv.Perm (Fin (q+1)) => (A2 hq kk).image p)
      ↑(Blk hq g j kk) ↑(powersetCard (kk.val - 1) (Cj g j)) := by
    intro p hp
    have hp' := (mem_filter.1 (Finset.mem_coe.1 hp)).2
    refine Finset.mem_coe.2 (mem_powersetCard.2 ⟨?_, ?_⟩)
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact hp'.2 i hi
    · rw [card_image_of_injective _ p.injective, hA2]
  have hfib : ∀ S ∈ powersetCard (kk.val - 1) (Cj g j),
      ((Blk hq g j kk).filter fun p => (fun p : Equiv.Perm (Fin (q+1)) => (A2 hq kk).image p) p = S).card =
        2 * (kk.val-1).factorial * (q - kk.val).factorial := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    have hdB : Disjoint (B1 j) S := by
      rw [Finset.disjoint_left]
      intro y hy hyS
      obtain ⟨l, _, hlj, rfl⟩ := (mem_Cj g j _).1 (hS1 hyS)
      simp only [B1, mem_insert, mem_singleton] at hy
      rcases hy with hy | hy
      · exact Fin.castSucc_ne_last l hy
      · exact hlj (Fin.castSucc_injective _ hy)
    have := perm_two_block_fiber_card (A1 hq) (A2 hq kk) (B1 j) S hdA hdB
      (by rw [hA1, hB1]) (by rw [hA2, hS2])
    rw [hA1, hA2, Fintype.card_fin] at this
    have e : q + 1 - 2 - (kk.val - 1) = q - kk.val := by omega
    rw [e, Nat.factorial_two] at this
    rw [← this]
    apply congrArg Finset.card
    ext p
    simp only [Blk, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, fun i hi => h3 ▸ mem_image_of_mem p hi⟩
    · rintro ⟨h1, h2⟩
      have hsub : (A2 hq kk).image p ⊆ S := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        exact h2 i hi
      have heq := eq_of_subset_of_card_le hsub
        (by rw [card_image_of_injective _ p.injective, hA2, hS2])
      exact ⟨⟨h1, fun i hi => hS1 (h2 i hi)⟩, heq⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine (Finset.sum_congr rfl hfib).trans ?_
  rw [sum_const, card_powersetCard, Cj_card, smul_eq_mul]

/-- the permutations selected by the two hull-size tests. -/
noncomputable def Good (ha : 0 < A) (hq : 2 ≤ q) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b)
    (x : Vertex b q A) (dd : ℕ) (kk : Fin (q+1)) : Finset (Equiv.Perm (Fin (q+1))) :=
  univ.filter fun p => (H ha K g x p ⟨1, by omega⟩).card = dd + 1 ∧
    (kk.val = 1 ∨ (H ha K g x p kk).card = kk.val * A + 1)

noncomputable def Pt (ha : 0 < A) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b)
    (x : Vertex b q A) (dd : ℕ) : Finset (Fin q) :=
  univ.filter fun j => (Gr A K g).dist x (T ha j) = dd

lemma good_iff {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (x : Vertex b q A) (dd : ℕ) (hdd : dd ≤ A) (kk : Fin (q+1))
    (hk : 1 ≤ kk.val) (p : Equiv.Perm (Fin (q+1))) :
    p ∈ Good ha hq K g x dd kk ↔ ∃ j ∈ Pt ha K g x dd, p ∈ Blk hq g j kk := by
  have hne : (⟨0, by omega⟩ : Fin (q+1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hpne : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ := fun e => hne (p.injective e)
  simp only [Good, Pt, Blk, mem_filter, mem_univ, true_and]
  rw [H_one hK hb ha hq, Iv_tok_card hK hb ha x _ _ hpne dd hdd]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, hx⟩ := d_small hK ha x _ _ hpne (h1.le.trans hdd)
    have hp : Pair hq j p := hj
    refine ⟨j, ?_, (pair_iff hq j p).2 hp, ?_⟩
    · rcases hj with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · rw [h0, h1', tok_last, tok_cs] at h1; exact h1
      · rw [h0, h1', tok_last, tok_cs, SimpleGraph.dist_comm] at h1; exact h1
    · intro i hi
      rw [mem_A2] at hi
      have hk2 : 2 ≤ kk.val := le_trans hi.1 hi.2
      rcases h2 with h2 | h2
      · omega
      · obtain ⟨l, hl, hg⟩ := (H_step hK hb ha hq x j hx p hp kk hk2).1 h2 i hi.1 hi.2
        obtain ⟨l', hl', hne'⟩ := pair_pos hq j p hp i hi.1
        have : l = l' := Fin.castSucc_injective _ (hl.symm.trans hl')
        exact (mem_Cj g j _).2 ⟨l, hg, this ▸ hne', hl.symm⟩
  · rintro ⟨j, hj, h1, h2⟩
    have hp : Pair hq j p := (pair_iff hq j p).1 h1
    have hx : Xf g x j := d_xT hK ha x j (by omega)
    constructor
    · rcases hp with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · rw [h0, h1', tok_last, tok_cs]; exact hj
      · rw [h0, h1', tok_last, tok_cs, SimpleGraph.dist_comm]; exact hj
    · by_cases hk1 : kk.val = 1
      · exact Or.inl hk1
      · right
        rw [H_step hK hb ha hq x j hx p hp kk (by omega)]
        intro i hi2 hik
        obtain ⟨l, hg, _, hl⟩ := (mem_Cj g j _).1 (h2 i ((mem_A2 hq kk i).2 ⟨hi2, hik⟩))
        exact ⟨l, hl.symm, hg⟩

lemma good_card {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (x : Vertex b q A) (dd : ℕ) (hdd : dd ≤ A) (kk : Fin (q+1))
    (hk : 1 ≤ kk.val) :
    (Good ha hq K g x dd kk).card = ∑ j ∈ Pt ha K g x dd,
      (groupSize g (g j) - 1).choose (kk.val - 1) *
        (2 * (kk.val-1).factorial * (q - kk.val).factorial) := by
  have hset : Good ha hq K g x dd kk = (Pt ha K g x dd).biUnion (fun j => Blk hq g j kk) := by
    ext p
    rw [good_iff hK hb ha hq x dd hdd kk hk, mem_biUnion]
  rw [hset, card_biUnion]
  · exact Finset.sum_congr rfl (fun j _ => Blk_card hq g j kk hk)
  · intro j _ j' _ hjj
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    have h1 := (pair_iff hq j p).1 (mem_filter.1 hp).2.1
    have h2 := (pair_iff hq j' p).1 (mem_filter.1 hp').2.1
    exact hjj (pair_unique hq j j' p h1 h2)

lemma sum_good {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (ha : 0 < A) (hq : 2 ≤ q)
    (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0) (dd : ℕ) (kk : Fin (q+1)) :
    ∑ x, a x * ((Good ha hq K g x dd kk).card : ℚ) = 0 := by
  let prof : Vertex b q A → Equiv.Perm (Fin (q+1)) → Fin (q+1) → ℕ :=
    fun x p j => (H ha K g x p j).card
  let Qw : (Fin (q+1) → ℕ) → Prop :=
    fun w => w ⟨1, by omega⟩ = dd + 1 ∧ (kk.val = 1 ∨ w kk = kk.val * A + 1)
  let W : Finset (Fin (q+1) → ℕ) :=
    ((univ : Finset (Vertex b q A × Equiv.Perm (Fin (q+1)))).image
      (fun xp => prof xp.1 xp.2)).filter Qw
  have hcard : ∀ x, (Good ha hq K g x dd kk).card = ∑ w ∈ W, record ha K g x w := by
    intro x
    have hmaps : Set.MapsTo (prof x) ↑(Good ha hq K g x dd kk) ↑W := by
      intro p hp
      have hp' : Qw (prof x p) := (mem_filter.1 (Finset.mem_coe.1 hp)).2
      exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨(x,p), mem_univ _, rfl⟩, hp'⟩)
    rw [card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro w hw'
    have hQ : Qw w := (mem_filter.1 hw').2
    rw [record_eq]
    apply congrArg Finset.card
    ext p
    simp only [Good, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩ j; exact congrFun h j
    · intro h
      have e : prof x p = w := funext h
      subst e
      exact ⟨hQ, rfl⟩
  calc ∑ x, a x * ((Good ha hq K g x dd kk).card : ℚ)
      = ∑ x, ∑ w ∈ W, a x * (record ha K g x w : ℚ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hcard x]; push_cast; rw [Finset.mul_sum]
    _ = ∑ w ∈ W, ∑ x, a x * (record ha K g x w : ℚ) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero (fun w _ => hw w)

lemma key_sum {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0) (dd : ℕ) (hdd : dd ≤ A)
    (kk : Fin (q+1)) (hk : 1 ≤ kk.val) :
    ∑ x, a x * ∑ j ∈ Pt ha K g x dd,
      ((groupSize g (g j) - 1).descFactorial (kk.val - 1) : ℚ) = 0 := by
  have h := sum_good ha hq a hw dd kk
  have hc : ∀ x, ((Good ha hq K g x dd kk).card : ℚ) =
      ((2 * (q - kk.val).factorial : ℕ) : ℚ) * ∑ j ∈ Pt ha K g x dd,
        ((groupSize g (g j) - 1).descFactorial (kk.val - 1) : ℚ) := by
    intro x
    rw [good_card hK hb ha hq x dd hdd kk hk]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have h2 : ((2 * (q - kk.val).factorial : ℕ) : ℚ) * ∑ x, a x * ∑ j ∈ Pt ha K g x dd,
      ((groupSize g (g j) - 1).descFactorial (kk.val - 1) : ℚ) = 0 := by
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hc x]; ring
  have hne : ((2 * (q - kk.val).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (by norm_num) (Nat.factorial_pos _)).ne'
  exact (mul_eq_zero.1 h2).resolve_left hne

lemma Pt_inl_lt {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (i : Fin b) (dd : ℕ) (hdd : dd < A) : Pt ha K g (Sum.inl i) dd = ∅ := by
  ext j
  simp only [Pt, mem_filter, mem_univ, true_and, dist_eq hK, T, dl, Finset.notMem_empty,
    iff_false]
  omega

lemma Pt_inr_lt {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (j0 : Fin q) (m : Fin A) (dd : ℕ) (hdd : dd < A) :
    Pt ha K g (Sum.inr (j0,m)) dd = if m.val = A-1-dd then {j0} else ∅ := by
  ext j
  simp only [Pt, mem_filter, mem_univ, true_and, dist_eq hK, T]
  by_cases hj : j0 = j
  · subst hj
    simp only [dl, ↓reduceIte]
    split_ifs with hm
    · rw [mem_singleton]; exact ⟨fun _ => rfl, fun _ => by have := m.2; omega⟩
    · exact ⟨fun h => by exfalso; have := m.2; omega, fun h => absurd h (Finset.notMem_empty _)⟩
  · simp only [dl, if_neg hj]
    split_ifs with hm
    · rw [mem_singleton]; exact ⟨fun h => by exfalso; omega, fun h => absurd h.symm hj⟩
    · exact ⟨fun h => by exfalso; omega, fun h => absurd h (Finset.notMem_empty _)⟩

lemma Pt_inl_A {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (i : Fin b) : Pt ha K g (Sum.inl i) A = univ.filter (fun j => g j = i) := by
  ext j
  simp only [Pt, mem_filter, mem_univ, true_and, dist_eq hK, T, dl]
  constructor
  · intro h
    have h0 : K.dist i (g j) = 0 := by omega
    exact (hK.dist_eq_zero_iff.1 h0).symm
  · intro h
    subst h
    simp only [SimpleGraph.dist_self]; omega

lemma Pt_inr_A {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (ha : 0 < A)
    (jm : Fin q × Fin A) : Pt ha K g (Sum.inr jm) A = ∅ := by
  obtain ⟨j0, m⟩ := jm
  ext j
  simp only [Pt, mem_filter, mem_univ, true_and, dist_eq hK, T, Finset.notMem_empty, iff_false]
  by_cases hj : j0 = j
  · subst hj
    simp only [dl, ↓reduceIte]
    have := m.2; omega
  · simp only [dl, if_neg hj]
    omega

lemma gs_le (g : Fin q → Fin b) (i : Fin b) : groupSize g i ≤ q := by
  unfold groupSize
  exact (card_filter_le _ _).trans (by simp)

lemma moment_arm {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0) (dd : ℕ) (hdd : dd < A) (m : ℕ) :
    ∑ j : Fin q, a (Sum.inr (j, ⟨A-1-dd, by omega⟩)) *
      ((groupSize g (g j) - 1).descFactorial m : ℚ) = 0 := by
  by_cases hm : m < q
  · have h := key_sum hK hb ha hq a hw dd hdd.le ⟨m+1, by omega⟩ (by simp)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
    simp only [Pt_inl_lt hK ha _ dd hdd, sum_empty, mul_zero, sum_const_zero, zero_add,
      Nat.add_sub_cancel] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    symm
    rw [Finset.sum_eq_single (⟨A-1-dd, by omega⟩ : Fin A)]
    · rw [Pt_inr_lt hK ha j _ dd hdd, if_pos rfl, sum_singleton]
    · intro m' _ hm'
      rw [Pt_inr_lt hK ha j m' dd hdd, if_neg (fun e => hm' (Fin.ext e))]
      simp
    · intro h'; exact absurd (mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro j _
    have h1 := gs_le g (g j)
    have : groupSize g (g j) - 1 < m := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.2 this]; simp

lemma moment_hub {K : SimpleGraph (Fin b)} {g : Fin q → Fin b} (hK : K.Connected) (hb : 0 < b)
    (ha : 0 < A) (hq : 2 ≤ q) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0) (m : ℕ) :
    ∑ i : Fin b, (a (Sum.inl i) * (groupSize g i : ℚ)) *
      ((groupSize g i - 1).descFactorial m : ℚ) = 0 := by
  by_cases hm : m < q
  · have h := key_sum hK hb ha hq a hw A le_rfl ⟨m+1, by omega⟩ (by simp)
    rw [Fintype.sum_sum_type] at h
    simp only [Pt_inr_A hK ha, sum_empty, mul_zero, sum_const_zero, add_zero,
      Nat.add_sub_cancel] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pt_inl_A hK ha i]
    have hh : ∀ j ∈ univ.filter (fun j => g j = i),
        ((groupSize g (g j) - 1).descFactorial m : ℚ) =
          ((groupSize g i - 1).descFactorial m : ℚ) := by
      intro j hj; rw [(mem_filter.1 hj).2]
    rw [Finset.sum_congr rfl hh, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun j => g j = i)).card = groupSize g i := rfl
    rw [hcard]; ring
  · apply Finset.sum_eq_zero
    intro i _
    have h1 := gs_le g i
    have : groupSize g i - 1 < m := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.2 this]; simp

lemma sep {ι : Type*} [Fintype ι] (f : ι → ℕ) (c : ι → ℚ)
    (h : ∀ m, ∑ i, c i * ((f i).descFactorial m : ℚ) = 0) (t : ℕ) :
    ∑ i ∈ univ.filter (fun i => f i = t), c i = 0 := by
  by_cases ht : t ∈ univ.image f
  · refine finite_falling_factorial_moment_separation (univ.image f)
      (fun t => ∑ i ∈ univ.filter (fun i => f i = t), c i) ?_ t ht
    intro m
    beta_reduce
    have e := Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
      (fun i _ => mem_image_of_mem f (mem_univ i)) (fun i => c i * ((f i).descFactorial m : ℚ))
    rw [h m] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(mem_filter.1 hi).2]
  · apply Finset.sum_eq_zero
    intro i hi
    exact absurd (mem_image.2 ⟨i, mem_univ _, (mem_filter.1 hi).2⟩) ht

end GroupedSkeletonGlue

open Finset SimpleGraph in
theorem grouped_skeleton_single_extra_layer_sums
    {b q A : ℕ} (hb : 2 ≤ b) (ha : 0 < A)
    (K : SimpleGraph (Fin b)) [DecidableRel K.Adj] (ht : K.IsTree)
    (g : Fin q → Fin b)
    (hterminal : ∀ i, K.degree i = 1 → 0 < GroupedSkeletonCore.groupSize g i)
    (hgroups : ∃ i j, i ≠ j ∧ 0 < GroupedSkeletonCore.groupSize g i ∧
      0 < GroupedSkeletonCore.groupSize g j)
    (a : GroupedSkeletonCore.Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (GroupedSkeletonCore.record ha K g x w : ℚ) = 0)
    (s : ℕ) (hs : 0 < s) :
    (∀ d : ℕ, ∀ hd : d < A,
      ∑ j ∈ (Finset.univ : Finset (Fin q)).filter
        (fun j => GroupedSkeletonCore.groupSize g (g j) = s),
        a (Sum.inr (j, ⟨A-1-d, by omega⟩)) = 0) ∧
    (∑ i ∈ (Finset.univ : Finset (Fin b)).filter
      (fun i => GroupedSkeletonCore.groupSize g i = s), a (Sum.inl i)) = 0 := by
  have hK : K.Connected := ht.connected
  have hb0 : 0 < b := by omega
  have hq : 2 ≤ q := by
    obtain ⟨i, j, hij, hi, hj⟩ := hgroups
    obtain ⟨l, hl⟩ := Finset.card_pos.1 hi
    obtain ⟨l', hl'⟩ := Finset.card_pos.1 hj
    have h1 := (Finset.mem_filter.1 hl).2
    have h2 := (Finset.mem_filter.1 hl').2
    have hne : l ≠ l' := fun e => hij (by rw [← h1, ← h2, e])
    have := l.2
    have := l'.2
    have : l.val ≠ l'.val := fun e => hne (Fin.ext e)
    omega
  constructor
  · intro d hd
    have h := GroupedSkeletonGlue.sep
      (fun j : Fin q => GroupedSkeletonCore.groupSize g (g j) - 1)
      (fun j => a (Sum.inr (j, ⟨A-1-d, by omega⟩)))
      (fun m => GroupedSkeletonGlue.moment_arm hK hb0 ha hq a hw d hd m) (s - 1)
    rw [← h]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : 0 < GroupedSkeletonCore.groupSize g (g j) :=
      Finset.card_pos.2 ⟨j, by simp⟩
    omega
  · have h := GroupedSkeletonGlue.sep
      (fun i : Fin b => GroupedSkeletonCore.groupSize g i - 1)
      (fun i => a (Sum.inl i) * (GroupedSkeletonCore.groupSize g i : ℚ))
      (fun m => GroupedSkeletonGlue.moment_hub hK hb0 ha hq a hw m) (s - 1)
    have h3 : ∑ i ∈ (Finset.univ : Finset (Fin b)).filter
        (fun i => GroupedSkeletonCore.groupSize g i = s),
        a (Sum.inl i) * (GroupedSkeletonCore.groupSize g i : ℚ) = 0 := by
      rw [← h]
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      · intro i hi hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
        have : GroupedSkeletonCore.groupSize g i = 0 := by omega
        rw [this]; simp
    have h4 : ∀ i ∈ (Finset.univ : Finset (Fin b)).filter
        (fun i => GroupedSkeletonCore.groupSize g i = s),
        a (Sum.inl i) * (GroupedSkeletonCore.groupSize g i : ℚ) = a (Sum.inl i) * (s : ℚ) :=
      fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl h4, ← Finset.sum_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right (by exact_mod_cast hs.ne')
