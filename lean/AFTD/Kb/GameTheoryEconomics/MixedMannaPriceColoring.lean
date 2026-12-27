import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceGrid
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceRegular

/-!
# mixed_manna_price_coloring

Topic: fair_division   Node: aac16dee03a9

Provenance: helper lemma. OP-13, arXiv:1807.10684. Part of the weighted allocation argument for mixed_manna_price_alternative.

Use a selector and constants D,d as in mixed_manna_price_regular, and log weights on the nonnegative simplex of sum 20D. Label each assignment with a source and target in the three agents, giving an actual EF1 failure at every selected assignment. At each point let R list each item’s possible owners within distance d/4 in maximum norm. When at most one item can vary, suppose there is a common real ranking of the three agents strictly increasing along the labels of every assignment fitting R. When at least two items can vary, suppose a color depending only on R never forms three different colors with the two targets of any two assignments fitting R and differing on at most one item. These hypotheses are contradictory.
-/

set_option maxHeartbeats 2400000
namespace MannaMesh

theorem fork_order : ∀ a b u w : I, a ≠ b → u ≠ w →
    ¬ ((u = a ∨ u = b) ∧ (w = a ∨ w = b)) →
    ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      (i = a ∨ i = b) ∧ (k = a ∨ k = b) ∧ (j = u ∨ j = w) ∧ (k = u ∨ k = w) := by
  decide +kernel

theorem fork_index (e : Equiv.Perm I) (i : I) :
    i = e 0 ∨ i = e 1 ∨ i = e 2 := by
  obtain ⟨x,rfl⟩ := e.surjective i
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr rfl)

theorem fork_cover {m : ℕ} (R S : Reln m) (hf : forest S) (hd : double R)
    (le : ∀ x i, R x i → S x i) :
    ∃ (g c : Fin m) (e : Equiv.Perm I), g ≠ c ∧
      R g (e 0) ∧ R g (e 2) ∧ R c (e 1) ∧ R c (e 2) ∧
      (∀ i, S g i → i = e 0 ∨ i = e 2) ∧
      (∀ i, S c i → i = e 1 ∨ i = e 2) ∧
      ∀ x, x ≠ g → x ≠ c → ¬ changes S x := by
  obtain ⟨g,c,gc,⟨a,b,ga,gb,ab⟩,⟨u,w,cu,cw,uw⟩⟩ := hd
  have rg (i : I) (hi : i = a ∨ i = b) : R g i := hi.elim (fun h => h.symm ▸ ga) (fun h => h.symm ▸ gb)
  have rc (i : I) (hi : i = u ∨ i = w) : R c i := hi.elim (fun h => h.symm ▸ cu) (fun h => h.symm ▸ cw)
  have sep : ¬ ((u = a ∨ u = b) ∧ (w = a ∨ w = b)) := by
    rintro ⟨hu,hw⟩
    exact gc (hf.1 g c u w (le _ _ (rg u hu)) (le _ _ (rg w hw)) (le _ _ cu) (le _ _ cw) uw)
  obtain ⟨i,j,k,ij,jk,ki,gi,gk,cj,ck⟩ := fork_order a b u w ab uw sep
  let f : I → I := ![i,j,k]
  have fi : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f,ij,jk,ki,ij.symm,jk.symm,ki.symm]
  let e : Equiv.Perm I := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have g0 : R g (e 0) := rg i gi
  have g2 : R g (e 2) := rg k gk
  have c1 : R c (e 1) := rc j cj
  have c2 : R c (e 2) := rc k ck
  have G := le g (e 0) g0
  have H := le g (e 2) g2
  have C := le c (e 1) c1
  have D := le c (e 2) c2
  have n01 : e 0 ≠ e 1 := ij
  have n12 : e 1 ≠ e 2 := jk
  have n20 : e 2 ≠ e 0 := ki
  refine ⟨g,c,e,gc,g0,g2,c1,c2,?_,?_,?_⟩
  · intro t ht
    rcases fork_index e t with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact (gc (hf.1 g c _ _ ht H C D n12)).elim
    exact Or.inr rfl
  · intro t ht
    rcases fork_index e t with rfl|rfl|rfl
    · exact (gc (hf.1 g c _ _ H G D ht n20)).elim
    · exact Or.inl rfl
    exact Or.inr rfl
  intro x xg xc
  rintro ⟨l,r,L,P,lr⟩
  have no01 (a : S x (e 0)) (b : S x (e 1)) : False :=
    hf.2 x c g _ _ _ a b C D H G n01 n12 n20 xc gc.symm xg.symm
  have no02 (a : S x (e 0)) (b : S x (e 2)) : False :=
    xg (hf.1 x g _ _ a b G H n20.symm)
  have no12 (a : S x (e 1)) (b : S x (e 2)) : False :=
    xc (hf.1 x c _ _ a b C D n12)
  rcases fork_index e l with rfl|rfl|rfl <;> rcases fork_index e r with rfl|rfl|rfl
  · exact lr rfl
  · exact no01 L P
  · exact no02 L P
  · exact no01 P L
  · exact lr rfl
  · exact no12 L P
  · exact no02 P L
  · exact no12 P L
  exact lr rfl

theorem shape {m : ℕ} (R : Reln m) (hf : forest R) (hd : double R) :
    ∃ (g c : Fin m) (e : Equiv.Perm I), g ≠ c ∧
      (∀ i, R g i ↔ i = e 0 ∨ i = e 2) ∧ (∀ i, R c i ↔ i = e 1 ∨ i = e 2) ∧
      ∀ x, x ≠ g → x ≠ c → ¬ changes R x := by
  obtain ⟨g,c,e,gc,g0,g2,c1,c2,G,C,singles⟩ := fork_cover R R hf hd (fun _ _ h => h)
  refine ⟨g,c,e,gc,fun i => ⟨G i,?_⟩,fun i => ⟨C i,?_⟩,singles⟩
  · rintro (rfl|rfl)
    · exact g0
    exact g2
  rintro (rfl|rfl)
  · exact c1
  exact c2

theorem rigid {m : ℕ} (R S : Reln m) (hf : forest S) (hd : double R)
    (le : ∀ x i, R x i → S x i) (ex : ∀ x, ∃ i, R x i) : R = S := by
  obtain ⟨g,c,e,_,g0,g2,c1,c2,G,C,singles⟩ := fork_cover R S hf hd le
  funext x i
  apply propext
  refine ⟨le x i,?_⟩
  intro hi
  by_cases xg : x = g
  · subst x
    rcases G i hi with rfl|rfl
    · exact g0
    exact g2
  by_cases xc : x = c
  · subst x
    rcases C i hi with rfl|rfl
    · exact c1
    exact c2
  obtain ⟨j,hj⟩ := ex x
  have ji : j = i := by
    by_contra ne
    exact singles x xg xc ⟨j,i,le x j hj,hi,ne⟩
  exact ji ▸ hj

theorem bounded {m : ℕ} (R : Reln m) (hf : forest R) (hd : double R) {D : ℝ}
    {s : Point} (ha : apart D s R) : ∀ i j, s i ≤ s j + 2*D := by
  obtain ⟨g,c,e,_,G,C,_⟩ := shape R hf hd
  have shared (i : I) : ∃ x, R x i ∧ R x (e 2) := by
    rcases fork_index e i with h|h|h
    · exact ⟨g,(G i).mpr (Or.inl h),(G _).mpr (Or.inr rfl)⟩
    · exact ⟨c,(C i).mpr (Or.inl h),(C _).mpr (Or.inr rfl)⟩
    exact ⟨g,(G i).mpr (Or.inr h),(G _).mpr (Or.inr rfl)⟩
  intro i j
  obtain ⟨x,xi,xe⟩ := shared i
  obtain ⟨y,yj,ye⟩ := shared j
  linarith only [ha x _ _ xi xe,ha y _ _ ye yj]
end MannaMesh
namespace MannaMesh

def simplex (D : ℝ) (s : Point) := (∀ i, 0 ≤ s i) ∧ s 0 + s 1 + s 2 = 20 * D

def high (D : ℝ) (s : Point) (i : I) := ∀ j, j ≠ i → s j + 4 * D ≤ s i

theorem side_ok {D : ℝ} (hb : 1 ≤ D) (s : Point) (hs : simplex D s)
    (i j : I) (ne : i ≠ j) (gap : s i ≤ s j + D) (low : ¬ ∃ h, high D s h) :
    s j ≠ 0 := by
  intro hj
  have large : ∃ k, 6 * D ≤ s k := by
    by_contra! h
    linarith only [h 0,h 1,h 2,hs.2,hb]
  obtain ⟨k,hk⟩ := large
  have ki : k ≠ i := by rintro rfl; linarith
  have kj : k ≠ j := by rintro rfl; linarith
  have rest : ∀ a b c : I, a ≠ b → c ≠ a → c ≠ b →
      ∀ t : I, t ≠ c → t = a ∨ t = b := by decide +kernel
  refine low ⟨k,?_⟩
  intro t ht
  rcases rest i j k ne ki kj t ht with rfl | rfl <;> linarith

noncomputable def sample (n : ℕ) (r : ℝ) (i j : ℕ) : Point :=
  ![(i : ℝ) * r, (j : ℝ) * r, ((n : ℝ) - i - j) * r]

theorem sample_in {D r : ℝ} {n : ℕ} (hr : 0 < r) (hn : (n : ℝ) * r = 20 * D)
    (i j : ℕ) (h : i + j ≤ n) : simplex D (sample n r i j) := by
  have h' : (i : ℝ) + j ≤ n := by exact_mod_cast h
  constructor
  · intro t
    have tri : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
    rcases tri t with rfl|rfl|rfl
    · change 0 ≤ (i : ℝ) * r
      positivity
    · change 0 ≤ (j : ℝ) * r
      positivity
    · change 0 ≤ ((n : ℝ) - i - j) * r
      exact mul_nonneg (by linarith only [h']) hr.le
  · change (i : ℝ) * r + (j : ℝ) * r + ((n : ℝ) - i - j) * r = 20 * D
    rw [← hn]
    ring

theorem sample_close {r d : ℝ} (hr : 0 < r) (hs : r ≤ d / 8) (n a b c e : ℕ)
    (hac : a ≤ c + 1) (hca : c ≤ a + 1) (hbe : b ≤ e + 1) (heb : e ≤ b + 1) :
    close (d / 4) (sample n r a b) (sample n r c e) := by
  have step (i j : ℕ) (h : i ≤ j + 1) : (i : ℝ) * r ≤ (j : ℝ) * r + r := by
    have h' : (i : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast h
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h' hr.le
  intro t
  have tri : ∀ z : I, z = 0 ∨ z = 1 ∨ z = 2 := by decide +kernel
  rcases tri t with rfl|rfl|rfl
  · change |(a : ℝ) * r - (c : ℝ) * r| ≤ d / 4
    rw [abs_le]
    constructor <;> linarith only [hr,hs,step a c hac,step c a hca]
  · change |(b : ℝ) * r - (e : ℝ) * r| ≤ d / 4
    rw [abs_le]
    constructor <;> linarith only [hr,hs,step b e hbe,step e b heb]
  · change |((n : ℝ) - a - b) * r - ((n : ℝ) - c - e) * r| ≤ d / 4
    rw [abs_le]
    constructor <;> linarith only [hs,step a c hac,step c a hca,step b e hbe,step e b heb]

theorem triangle {D d : ℝ} (hb : 1 ≤ D) (hd : 0 < d) (C : Point → I)
    (side : ∀ s, simplex D s → s (C s) ≠ 0) :
    ∃ P : I → Point, (∀ i, simplex D (P i)) ∧
      (∀ i j, close (d / 4) (P i) (P j)) ∧ (∀ i, C (P i) = i) := by
  have hD : 0 < D := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (20 * D / (d / 8))
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let r := 20 * D / (n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ d / 8 := by
    apply (div_le_iff₀ hn0).mpr
    linarith only [(div_lt_iff₀ (show 0 < d / 8 by positivity)).mp hn]
  have hrn : (n : ℝ) * r = 20 * D := by unfold r; field_simp
  let f : ℕ → ℕ → I := fun i j => C (sample n r i j)
  have avoid (i j : ℕ) (h : i + j ≤ n) : sample n r i j (f i j) ≠ 0 :=
    side _ (sample_in hr hrn i j h)
  have left (j : ℕ) (h : j ≤ n) : f 0 j ≠ 0 := by
    intro eq
    have h' := avoid 0 j (by omega)
    rw [eq] at h'
    change (0 : ℕ) * r ≠ (0 : ℝ) at h'
    simp at h'
  have bottom (i : ℕ) (h : i ≤ n) : f i 0 ≠ 1 := by
    intro eq
    have h' := avoid i 0 h
    rw [eq] at h'
    change (0 : ℕ) * r ≠ (0 : ℝ) at h'
    simp at h'
  have diag (i j : ℕ) (h : i + j = n) : f i j ≠ 2 := by
    intro eq
    have h' := avoid i j h.le
    rw [eq] at h'
    change ((n : ℝ) - i - j) * r ≠ 0 at h'
    have hij : (i : ℝ) + j = n := by exact_mod_cast h
    exact h' (by rw [← hij]; ring)
  obtain ⟨i,j,htri⟩ := mixed_manna_price_grid n f left bottom diag
  have points (t : I) : ∃ a b : ℕ,
      (i ≤ a ∧ a ≤ i + 1 ∧ j ≤ b ∧ b ≤ j + 1) ∧ a + b ≤ n ∧ f a b = t := by
    rcases htri with ⟨h,colors⟩|⟨h,colors⟩
    · rcases colors t with h'|h'|h'
      · exact ⟨i,j,by omega,h.le,h'.symm⟩
      · exact ⟨i + 1,j,by omega,by omega,h'.symm⟩
      · exact ⟨i,j + 1,by omega,by omega,h'.symm⟩
    · rcases colors t with h'|h'|h'
      · exact ⟨i + 1,j + 1,by omega,by omega,h'.symm⟩
      · exact ⟨i + 1,j,by omega,by omega,h'.symm⟩
      · exact ⟨i,j + 1,by omega,by omega,h'.symm⟩
  choose a b h using points
  refine ⟨fun t => sample n r (a t) (b t),
    fun t => sample_in hr hrn _ _ (h t).2.1,?_,fun t => (h t).2.2⟩
  intro u v
  have hu := (h u).1
  have hv := (h v).1
  exact sample_close hr hs n (a u) (b u) (a v) (b v)
    (by omega) (by omega) (by omega) (by omega)

end MannaMesh
namespace MannaMesh
variable {m : ℕ}
def adjacent (A B : Alloc m) := ∀ g c, A g ≠ B g → A c ≠ B c → g = c
def safe (T : Alloc m → I) (R : Reln m) (i : I) :=
  ∀ A B, fits R A → fits R B → adjacent A B →
    ¬ MannaPrice.tri i (T A) (T B)
def oneRank (S T : Alloc m → I) (R : Reln m) :=
  ∃ r : Point, ∀ A, fits R A → r (S A) < r (T A)
def step (m : ℕ) : Prop :=
  ∀ (v : Table m) (g c : Fin m) (A : MannaWindow.Corners m),
    MannaCycle.same v → MannaWindow.cell v g c A → 0 < v 2 g → v 2 c < 0 →
    MannaWindow.pattern v A → MannaWindow.rescue v A
end MannaMesh
namespace MannaMesh
variable {m : ℕ} {D d : ℝ}

theorem in_box {s : Point} (hs : simplex D s) : ∀ i, 0 ≤ s i ∧ s i ≤ 20 * D := by
  intro i
  refine ⟨hs.1 i,?_⟩
  fin_cases i <;> simp <;> linarith only [hs.1 0,hs.1 1,hs.1 2,hs.2]

theorem inside (F : Point → Alloc m) (s : Point) (hd : 0 < d) :
    fits (near F d s) (F s) := by
  intro x
  exact ⟨s,fun i => by simp [hd.le],rfl⟩

theorem nonempty (F : Point → Alloc m) (s : Point) (hd : 0 < d) :
    ∀ x, ∃ i, near F d s x i := fun x => ⟨F s x,inside F s hd x⟩

theorem expand (F : Point → Alloc m) (p q : Point) (hd : 0 < d) (h : close (d/4) p q) :
    ∀ x i, near F (d/4) q x i → near F d p x i := by
  rintro x i ⟨t,ht,e⟩
  refine ⟨t,fun r => ?_,e⟩
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h r)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (ht r)
  constructor <;> linarith

theorem thin_pair {R : Reln m} {A B : Alloc m} (h : ¬ double R) (ha : fits R A)
    (hb : fits R B) : adjacent A B := by
  intro g c a b
  by_contra ne
  exact h ⟨g,c,ne,⟨_,_,ha _,hb _,a⟩,⟨_,_,ha _,hb _,b⟩⟩

theorem subGraph {R S : Reln m} (h : ∀ x i, R x i → S x i) :
    (forest S → forest R) ∧ (∀ s : Point, apart D s S → apart D s R) ∧
    (∀ v w, best v w S → best v w R) := by
  refine ⟨fun hf => ⟨?_,?_⟩,?_,?_⟩
  · exact fun x y i j u v w z => hf.1 x y i j (h _ _ u) (h _ _ v) (h _ _ w) (h _ _ z)
  · exact fun x y z i j k a b c e f g =>
      hf.2 x y z i j k (h _ _ a) (h _ _ b) (h _ _ c) (h _ _ e) (h _ _ f) (h _ _ g)
  · exact fun s ha x i j a b => ha x i j (h _ _ a) (h _ _ b)
  exact fun v w hw x i a => hw x i (h _ _ a)

theorem noHighWithSpread {s t : Point} (hD : 1 ≤ D) (hd : d ≤ 1) (h : close (d/4) s t)
    (small : ∀ i j, s i ≤ s j + 2*D) : ¬ ∃ i, high D t i := by
  rintro ⟨i,hi⟩
  have ex : ∃ j : I, j ≠ i := by fin_cases i <;> decide
  obtain ⟨j,hj⟩ := ex
  linarith only [hi j hj,small i j,(abs_le.mp (h i)).1,(abs_le.mp (h j)).2,hd,hD]

end MannaMesh
open MannaMesh

theorem mixed_manna_price_coloring {m : ℕ} {D d : ℝ} (v : Table m) (F : Point → Alloc m) (h : regular v D d F)
    (S T : Alloc m → I)
    (bad : ∀ s, simplex D s → MannaSplit.fails v (F s) (S (F s)) (T (F s)))
    (ranked : ∀ s, simplex D s → ¬ double (near F (d/4) s) → oneRank S T (near F (d/4) s))
    (L : Reln m → I)
    (patch : ∀ s, simplex D s → double (near F (d/4) s) →
      safe T (near F (d/4) s) (L (near F (d/4) s))) : False := by
  classical
  obtain ⟨hD,hd,hu,reg,gap⟩ := h
  have pos : 0 < d/4 := by positivity
  let R := near F (d/4)
  have close0 (s : Point) : close (d/4) s s := fun i => by simp [pos.le]
  have small (s : Point) (hs : simplex D s) (h2 : double (R s)) : ∀ i j, s i ≤ s j + 2*D := by
    have sub := subGraph (D:=D) (expand F s s hd (close0 s))
    have big := reg s (in_box hs)
    exact bounded _ (sub.1 big.1) h2 (sub.2.1 s big.2.1)
  let C : Point → I := fun s =>
    if double (R s) then L (R s)
    else if hh : ∃ i, high D s i then hh.choose else T (F s)
  have side (s : Point) (hs : simplex D s) : s (C s) ≠ 0 := by
    by_cases h2 : double (R s)
    · have le := small s hs h2
      intro hz
      linarith only [le 0 (C s),le 1 (C s),le 2 (C s),hD,hz,hs.2]
    by_cases hh : ∃ i, high D s i
    · have hi := hh.choose_spec
      have ex : ∃ j : I, j ≠ hh.choose := by exact exists_ne _
      obtain ⟨j,hj⟩ := ex
      simp only [C,if_neg h2,dif_pos hh]
      linarith only [hi j hj,hs.1 j,hD]
    simp only [C,if_neg h2,dif_neg hh]
    have u := bad s hs
    have e : S (F s) ≠ T (F s) := by intro e; rw [e] at u; exact lt_irrefl _ u.1
    exact side_ok hD s hs _ _ e (gap s _ _ u) hh
  obtain ⟨P,sp,cl,col⟩ := triangle (d:=d) hD hd C side
  have fit (i j : I) : fits (R (P i)) (F (P j)) := fun x => ⟨P j,cl i j,rfl⟩
  by_cases multiple : ∃ i, double (R (P i))
  · obtain ⟨i,h2⟩ := multiple
    have local_eq (j : I) (hj : double (R (P j))) : R (P j) = near F d (P i) :=
      rigid _ _ (reg _ (in_box (sp i))).1 hj (expand F _ _ hd (cl i j)) (nonempty F _ pos)
    have li : L (R (P i)) = i := by simpa only [C,if_pos h2] using col i
    have rest (j : I) (ji : j ≠ i) : ¬ double (R (P j)) ∧ T (F (P j)) = j := by
      have nd : ¬ double (R (P j)) := by
        intro h2j
        have lj : L (R (P j)) = j := by simpa only [C,if_pos h2j] using col j
        rw [local_eq j h2j,← local_eq i h2,li] at lj
        exact ji lj.symm
      have lo := noHighWithSpread hD hu (cl i j) (small _ (sp i) h2)
      exact ⟨nd,by simpa only [C,if_neg nd,dif_neg lo] using col j⟩
    have jk : ∃ j k : I, j ≠ i ∧ k ≠ i ∧ j ≠ k := by fin_cases i <;> decide
    obtain ⟨j,k,ji,ki,jk⟩ := jk
    apply patch _ (sp i) h2 _ _ (fit i j) (fit i k) (thin_pair (rest j ji).1 (fit j j) (fit j k))
    rw [li,(rest j ji).2,(rest k ki).2]
    exact ⟨ji.symm,ki.symm,jk⟩
  push Not at multiple
  obtain ⟨r,lt⟩ := ranked _ (sp 0) (multiple 0)
  have better (i : I) (low : ¬ ∃ j, high D (P i) j) :
      r (S (F (P i))) < r i ∧ P i (S (F (P i))) ≤ P i i + D := by
    have ti : T (F (P i)) = i := by simpa only [C,if_neg (multiple i),dif_neg low] using col i
    have u := lt _ (fit 0 i)
    have g := gap _ _ _ (bad _ (sp i))
    rw [ti] at u g
    exact ⟨u,g⟩
  by_cases hi : ∃ i, ∃ j, high D (P i) j
  · obtain ⟨i,j,hij⟩ := hi
    have ne : (Finset.univ.erase j).Nonempty := by
      obtain ⟨k,hk⟩ := exists_ne j
      exact ⟨k,by simp [hk]⟩
    obtain ⟨k,hk,mn⟩ := Finset.exists_min_image _ r ne
    have kj := (Finset.mem_erase.mp hk).1
    have spread : P k k + D < P k j := by
      linarith only [hij k kj,(abs_le.mp (cl i k k)).1,(abs_le.mp (cl i k j)).2,hD,hu]
    have low : ¬ ∃ l, high D (P k) l := by
      intro hx
      have e : hx.choose = k := by simpa only [C,if_neg (multiple k),dif_pos hx] using col k
      have hh := hx.choose_spec
      rw [e] at hh
      linarith only [hh j kj.symm,spread,hD]
    have b := better k low
    have nk : S (F (P k)) ≠ j := fun eq => by rw [eq] at b; exact spread.not_ge b.2
    exact b.1.not_ge (mn _ (Finset.mem_erase.mpr ⟨nk,Finset.mem_univ _⟩))
  push Not at hi
  obtain ⟨i,_,mn⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  exact (better i (by rintro ⟨j,hj⟩; exact hi i j hj)).1.not_ge (mn _ (Finset.mem_univ _))
