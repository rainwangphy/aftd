import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.FinsetTransversalNumberDisjointUnion

/-!
# finset_transversal_deficit_le_two_structure

Topic: combinatorics   Node: 9a4e8935f5b8

Provenance: helper lemma. Structural step of the deficit-two reduction: matching obstruction and classification of intersection graphs with matching number at most two, arXiv:2612.00371v1, Section 7 (Lemma 6.1, Lemma 7.1, Lemma 7.4, Theorem 7.7, Theorem 7.11).

Let H be a finite family of nonempty finite subsets (lists) of a finite type V whose deficit, the number of lists minus the transversal number (natural subtraction), is at most two. Then at least one of four structures holds. (C) There are two distinct lists A, D of H such that the lists of H other than A and D are pairwise disjoint. (T) There are four distinct lists A, T1, T2, T3 of H with T1 ∩ T2 ∩ T3 empty such that the lists of H other than these four are pairwise disjoint and each of them is disjoint from T1, T2 and T3. (S) There is a subfamily K of at most five lists such that the lists outside K are pairwise disjoint and disjoint from every list of K. (D) H is the union of two subfamilies F and G, every list of F disjoint from every list of G, each of deficit at most one.
-/

namespace DeficitTwoStructure
variable {α : Type*} [DecidableEq α]

structure Ctx (H : Finset α) (adj : α → α → Prop) : Prop where
  symm : ∀ x y, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x
  m3 : ∀ e1 ∈ H, ∀ e2 ∈ H, ∀ e3 ∈ H, ∀ e4 ∈ H, ∀ e5 ∈ H, ∀ e6 ∈ H,
    adj e1 e2 → adj e3 e4 → adj e5 e6 →
    e1 = e3 ∨ e1 = e4 ∨ e1 = e5 ∨ e1 = e6 ∨ e2 = e3 ∨ e2 = e4 ∨ e2 = e5 ∨ e2 = e6 ∨
      e3 = e5 ∨ e3 = e6 ∨ e4 = e5 ∨ e4 = e6

def Concl (H : Finset α) (adj : α → α → Prop) : Prop :=
  (∃ A ∈ H, ∃ D ∈ H, A ≠ D ∧
      ∀ E ∈ H, ∀ F ∈ H, E ≠ A → E ≠ D → F ≠ A → F ≠ D → ¬ adj E F) ∨
  (∃ A ∈ H, ∃ T1 ∈ H, ∃ T2 ∈ H, ∃ T3 ∈ H,
      A ≠ T1 ∧ A ≠ T2 ∧ A ≠ T3 ∧ T1 ≠ T2 ∧ T1 ≠ T3 ∧ T2 ≠ T3 ∧
      (∃ B ∈ H, B ≠ A ∧ B ≠ T1 ∧ B ≠ T2 ∧ B ≠ T3 ∧ adj A B) ∧
      ∀ E ∈ H, E ≠ A → E ≠ T1 → E ≠ T2 → E ≠ T3 → ∀ F ∈ H, F ≠ A → ¬ adj E F) ∨
  (∃ K ⊆ H, K.card ≤ 5 ∧ ∀ E ∈ H, E ∉ K → ∀ F ∈ H, ¬ adj E F) ∨
  (∃ F ⊆ H, (∀ E ∈ F, ∀ E' ∈ H, E' ∉ F → ¬ adj E E') ∧ (∃ p ∈ F, ∃ q ∈ F, adj p q) ∧
      (∃ p ∈ H, ∃ q ∈ H, p ∉ F ∧ q ∉ F ∧ adj p q))

def P (H : Finset α) (adj : α → α → Prop) (a b c d q : α) : Prop :=
  ∃ z ∈ H, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ adj z q

def Two (H : Finset α) (adj : α → α → Prop) (a b c d : α) : Prop :=
  ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) ∧ (y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d) ∧
    (∃ q ∈ H, adj x q) ∧ (∃ q ∈ H, adj y q)

omit [DecidableEq α] in
theorem P_perm {H : Finset α} {adj : α → α → Prop} {a b c d q : α} (h : P H adj a b c d q) :
    P H adj c d a b q := by
  obtain ⟨z, hz, h1, h2, h3, h4, e⟩ := h; exact ⟨z, hz, h3, h4, h1, h2, e⟩
omit [DecidableEq α] in
theorem P_sw1 {H : Finset α} {adj : α → α → Prop} {a b c d q : α} (h : P H adj a b c d q) :
    P H adj b a c d q := by
  obtain ⟨z, hz, h1, h2, h3, h4, e⟩ := h; exact ⟨z, hz, h2, h1, h3, h4, e⟩
omit [DecidableEq α] in
theorem P_sw2 {H : Finset α} {adj : α → α → Prop} {a b c d q : α} (h : P H adj a b c d q) :
    P H adj a b d c q := by
  obtain ⟨z, hz, h1, h2, h3, h4, e⟩ := h; exact ⟨z, hz, h1, h2, h4, h3, e⟩
omit [DecidableEq α] in
theorem Two_perm {H : Finset α} {adj : α → α → Prop} {a b c d : α} (h : Two H adj a b c d) :
    Two H adj c d a b := by
  obtain ⟨x, hx, y, hy, hxy, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, hq, hq'⟩ := h
  exact ⟨x, hx, y, hy, hxy, ⟨x3, x4, x1, x2⟩, ⟨y3, y4, y1, y2⟩, hq, hq'⟩
omit [DecidableEq α] in
theorem Two_sw1 {H : Finset α} {adj : α → α → Prop} {a b c d : α} (h : Two H adj a b c d) :
    Two H adj b a c d := by
  obtain ⟨x, hx, y, hy, hxy, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, hq, hq'⟩ := h
  exact ⟨x, hx, y, hy, hxy, ⟨x2, x1, x3, x4⟩, ⟨y2, y1, y3, y4⟩, hq, hq'⟩
omit [DecidableEq α] in
theorem Two_sw2 {H : Finset α} {adj : α → α → Prop} {a b c d : α} (h : Two H adj a b c d) :
    Two H adj a b d c := by
  obtain ⟨x, hx, y, hy, hxy, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, hq, hq'⟩ := h
  exact ⟨x, hx, y, hy, hxy, ⟨x1, x2, x4, x3⟩, ⟨y1, y2, y4, y3⟩, hq, hq'⟩

/-- p, q cover every edge: r, s are not adjacent and have no outside neighbours. -/
theorem cover {H : Finset α} {adj : α → α → Prop} (sym : ∀ x y, adj x y → adj y x)
    (irr : ∀ x, ¬ adj x x) {p q r s : α} (hp : p ∈ H) (hq : q ∈ H) (hpq : p ≠ q)
    (ind : ∀ z ∈ H, ∀ w ∈ H, z ≠ p → z ≠ q → z ≠ r → z ≠ s →
      w ≠ p → w ≠ q → w ≠ r → w ≠ s → ¬ adj z w)
    (nrs : ¬ adj r s)
    (nr : ∀ z ∈ H, z ≠ p → z ≠ q → z ≠ r → z ≠ s → ¬ adj z r)
    (ns : ∀ z ∈ H, z ≠ p → z ≠ q → z ≠ r → z ≠ s → ¬ adj z s) : Concl H adj := by
  refine Or.inl ⟨p, hp, q, hq, hpq, ?_⟩
  intro E hE F hF Ep Eq Fp Fq e
  by_cases Er : E = r
  · rw [Er] at e
    by_cases Fr : F = r
    · rw [Fr] at e; exact irr _ e
    by_cases Fs : F = s
    · rw [Fs] at e; exact nrs e
    exact nr F hF Fp Fq Fr Fs (sym _ _ e)
  by_cases Es : E = s
  · rw [Es] at e
    by_cases Fr : F = r
    · rw [Fr] at e; exact nrs (sym _ _ e)
    by_cases Fs : F = s
    · rw [Fs] at e; exact irr _ e
    exact ns F hF Fp Fq Fr Fs (sym _ _ e)
  by_cases Fr : F = r
  · rw [Fr] at e; exact nr E hE Ep Eq Er Es e
  by_cases Fs : F = s
  · rw [Fs] at e; exact ns E hE Ep Eq Er Es e
  exact ind E hE F hF Ep Eq Er Es Fp Fq Fr Fs e


section
variable {H : Finset α} {adj : α → α → Prop} (cx : Ctx H adj) {a b c d : α}
  (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
  (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
  (eab : adj a b) (ecd : adj c d)
include cx ha hb hc hd hab hac had hbc hbd hcd eab ecd

theorem indep : ∀ z ∈ H, ∀ w ∈ H, z ≠ a → z ≠ b → z ≠ c → z ≠ d →
    w ≠ a → w ≠ b → w ≠ c → w ≠ d → ¬ adj z w := by
  intro z hz w hw _ _ _ _ _ _ _ _ e
  have := cx.m3 a ha b hb c hc d hd z hz w hw eab ecd e
  grind

/-- a and b share the outside neighbour x1; y is another outside vertex adjacent to c. -/
theorem X1c {x1 y : α} (hx1 : x1 ∈ H) (x1a : x1 ≠ a) (x1b : x1 ≠ b) (x1c : x1 ≠ c) (x1d : x1 ≠ d)
    (e1a : adj x1 a) (e1b : adj x1 b)
    (hy : y ∈ H) (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (yd : y ≠ d) (hy1 : y ≠ x1)
    (eyc : adj y c) : Concl H adj := by
  have ind := indep cx ha hb hc hd hab hac had hbc hbd hcd eab ecd
  have ua : ∀ z ∈ H, z ≠ a → z ≠ b → z ≠ c → z ≠ d → adj z a → z = x1 := by
    intro z hz _ _ _ _ e
    have := cx.m3 z hz a ha x1 hx1 b hb c hc d hd e e1b ecd
    grind
  have ub : ∀ z ∈ H, z ≠ a → z ≠ b → z ≠ c → z ≠ d → adj z b → z = x1 := by
    intro z hz _ _ _ _ e
    have := cx.m3 z hz b hb x1 hx1 a ha c hc d hd e e1a ecd
    grind
  have nda : ¬ adj d a := by
    intro e
    have := cx.m3 d hd a ha x1 hx1 b hb y hy c hc e e1b eyc
    grind
  have ndb : ¬ adj d b := by
    intro e
    have := cx.m3 d hd b hb x1 hx1 a ha y hy c hc e e1a eyc
    grind
  have sym := cx.symm
  have irr := cx.irrefl
  by_cases Pd : ∃ z ∈ H, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ adj z d
  · obtain ⟨y0, hy0, y0a, y0b, y0c, y0d, e0d⟩ := Pd
    have hyy : y0 = y := by
      by_contra hne
      have := cx.m3 y hy c hc y0 hy0 d hd a ha b hb eyc e0d eab
      grind
    subst hyy
    have uc : ∀ z ∈ H, z ≠ a → z ≠ b → z ≠ c → z ≠ d → adj z c → z = y0 := by
      intro z hz _ _ _ _ e
      have := cx.m3 z hz c hc y0 hy0 d hd a ha b hb e e0d eab
      grind
    have ud : ∀ z ∈ H, z ≠ a → z ≠ b → z ≠ c → z ≠ d → adj z d → z = y0 := by
      intro z hz _ _ _ _ e
      have := cx.m3 z hz d hd y0 hy0 c hc a ha b hb e eyc eab
      grind
    have nca : ¬ adj c a := by
      intro e
      have := cx.m3 c hc a ha x1 hx1 b hb y0 hy0 d hd e e1b e0d
      grind
    have ncb : ¬ adj c b := by
      intro e
      have := cx.m3 c hc b hb x1 hx1 a ha y0 hy0 d hd e e1a e0d
      grind
    refine Or.inr (Or.inr (Or.inr ⟨{a, b, x1}, ?_, ?_, ⟨a, by simp, b, by simp, eab⟩,
      ⟨c, hc, d, hd, by simp; grind, by simp; grind, ecd⟩⟩))
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · intro E hE E' hE' hnot e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE hnot
      have e' := sym _ _ e
      by_cases h1 : E' = c
      · subst h1; rcases hE with rfl | rfl | rfl
        · exact nca e'
        · exact ncb e'
        · exact hy1 (uc E hx1 x1a x1b x1c x1d e).symm
      by_cases h2 : E' = d
      · subst h2; rcases hE with rfl | rfl | rfl
        · exact nda e'
        · exact ndb e'
        · exact hy1 (ud E hx1 x1a x1b x1c x1d e).symm
      have h3 : E' ≠ a := fun h => hnot (Or.inl h)
      have h4 : E' ≠ b := fun h => hnot (Or.inr (Or.inl h))
      have h5 : E' ≠ x1 := fun h => hnot (Or.inr (Or.inr h))
      rcases hE with rfl | rfl | rfl
      · exact h5 (ua E' hE' h3 h4 h1 h2 e')
      · exact h5 (ub E' hE' h3 h4 h1 h2 e')
      · exact ind E hx1 E' hE' x1a x1b x1c x1d h3 h4 h1 h2 e
  · refine Or.inr (Or.inl ⟨c, hc, a, ha, b, hb, x1, hx1, hac.symm, hbc.symm, x1c.symm, hab,
      x1a.symm, x1b.symm, ⟨y, hy, yc, ya, yb, hy1, sym _ _ eyc⟩, ?_⟩)
    intro E hE Ec Ea Eb E1 F hF Fc e
    have e' := sym _ _ e
    by_cases hEd : E = d
    · subst hEd
      by_cases hFa : F = a
      · subst hFa; exact nda e
      by_cases hFb : F = b
      · subst hFb; exact ndb e
      by_cases hFd : F = E
      · subst hFd; exact irr _ e
      exact Pd ⟨F, hF, hFa, hFb, Fc, hFd, e'⟩
    · by_cases hFa : F = a
      · subst hFa; exact E1 (ua E hE Ea Eb Ec hEd e)
      by_cases hFb : F = b
      · subst hFb; exact E1 (ub E hE Ea Eb Ec hEd e)
      by_cases hFd : F = d
      · subst hFd; exact Pd ⟨E, hE, Ea, Eb, Ec, hEd, e⟩
      exact ind E hE F hF Ea Eb Ec hEd hFa hFb Fc hFd e

theorem X1 (Pa : P H adj a b c d a) (Pb : P H adj a b c d b) (two : Two H adj a b c d) :
    Concl H adj := by
  have ind := indep cx ha hb hc hd hab hac had hbc hbd hcd eab ecd
  obtain ⟨x0, hx0, x0a, x0b, x0c, x0d, e0a⟩ := Pa
  obtain ⟨x1, hx1, x1a, x1b, x1c, x1d, e1b⟩ := Pb
  have h01 : x1 = x0 := by
    by_contra hne
    have := cx.m3 x0 hx0 a ha x1 hx1 b hb c hc d hd e0a e1b ecd
    grind
  rw [h01] at e1b
  have key : ∀ y ∈ H, y ≠ a → y ≠ b → y ≠ c → y ≠ d → y ≠ x0 → (∃ q ∈ H, adj y q) →
      Concl H adj := by
    intro y hy ya yb yc yd y0 ⟨q, hq, e⟩
    have qa : q ≠ a := by
      intro h; rw [h] at e
      have := cx.m3 y hy a ha x0 hx0 b hb c hc d hd e e1b ecd
      grind
    have qb : q ≠ b := by
      intro h; rw [h] at e
      have := cx.m3 y hy b hb x0 hx0 a ha c hc d hd e e0a ecd
      grind
    by_cases qc : q = c
    · rw [qc] at e
      exact X1c cx ha hb hc hd hab hac had hbc hbd hcd eab ecd hx0 x0a x0b x0c x0d e0a e1b
        hy ya yb yc yd y0 e
    by_cases qd : q = d
    · rw [qd] at e
      exact X1c cx ha hb hd hc hab had hac hbd hbc (Ne.symm hcd) eab (cx.symm _ _ ecd)
        hx0 x0a x0b x0d x0c e0a e1b hy ya yb yd yc y0 e
    exact absurd e (ind y hy q hq ya yb yc yd qa qb qc qd)
  obtain ⟨x, hx, y, hy, hxy, ⟨xa, xb, xc, xd⟩, ⟨ya, yb, yc, yd⟩, hxq, hyq⟩ := two
  by_cases h : x = x0
  · exact key y hy ya yb yc yd (by rw [← h]; exact hxy.symm) hyq
  · exact key x hx xa xb xc xd h hxq

theorem X2 (Pb : ¬ P H adj a b c d b) (Pc : ¬ P H adj a b c d c) (Pd : ¬ P H adj a b c d d)
    (two : Two H adj a b c d) : Concl H adj := by
  have ind := indep cx ha hb hc hd hab hac had hbc hbd hcd eab ecd
  have sym := cx.symm
  have irr := cx.irrefl
  obtain ⟨x, hx, y, hy, hxy, ⟨xa, xb, xc, xd⟩, _, ⟨q, hq, e⟩, _⟩ := two
  have exa : adj x a := by
    by_cases qa : q = a
    · rw [qa] at e; exact e
    exfalso
    by_cases qb : q = b
    · rw [qb] at e; exact Pb ⟨x, hx, xa, xb, xc, xd, e⟩
    by_cases qc : q = c
    · rw [qc] at e; exact Pc ⟨x, hx, xa, xb, xc, xd, e⟩
    by_cases qd : q = d
    · rw [qd] at e; exact Pd ⟨x, hx, xa, xb, xc, xd, e⟩
    exact ind x hx q hq xa xb xc xd qa qb qc qd e
  by_cases ebc : adj b c
  · by_cases ebd : adj b d
    · refine Or.inr (Or.inl ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
        ⟨x, hx, xa, xb, xc, xd, sym _ _ exa⟩, ?_⟩)
      intro E hE Ea Eb Ec Ed F hF Fa e
      by_cases Fb : F = b
      · rw [Fb] at e; exact Pb ⟨E, hE, Ea, Eb, Ec, Ed, e⟩
      by_cases Fc : F = c
      · rw [Fc] at e; exact Pc ⟨E, hE, Ea, Eb, Ec, Ed, e⟩
      by_cases Fd : F = d
      · rw [Fd] at e; exact Pd ⟨E, hE, Ea, Eb, Ec, Ed, e⟩
      exact ind E hE F hF Ea Eb Ec Ed Fa Fb Fc Fd e
    · exact cover sym irr ha hc hac
        (fun z hz w hw z1 z2 z3 z4 w1 w2 w3 w4 => ind z hz w hw z1 z3 z2 z4 w1 w3 w2 w4)
        ebd (fun z hz z1 z2 z3 z4 e => Pb ⟨z, hz, z1, z3, z2, z4, e⟩)
        (fun z hz z1 z2 z3 z4 e => Pd ⟨z, hz, z1, z3, z2, z4, e⟩)
  · exact cover sym irr ha hd had
      (fun z hz w hw z1 z2 z3 z4 w1 w2 w3 w4 => ind z hz w hw z1 z3 z4 z2 w1 w3 w4 w2)
      ebc (fun z hz z1 z2 z3 z4 e => Pb ⟨z, hz, z1, z3, z4, z2, e⟩)
      (fun z hz z1 z2 z3 z4 e => Pc ⟨z, hz, z1, z3, z4, z2, e⟩)

theorem X3 (Pb : ¬ P H adj a b c d b) (Pd : ¬ P H adj a b c d d) (Pa : P H adj a b c d a)
    (Pc : P H adj a b c d c) (two : Two H adj a b c d) : Concl H adj := by
  have ind := indep cx ha hb hc hd hab hac had hbc hbd hcd eab ecd
  have sym := cx.symm
  have irr := cx.irrefl
  by_cases ebd : adj b d
  · exfalso
    obtain ⟨xa, hxa, xaa, xab, xac, xad, ea⟩ := Pa
    obtain ⟨xc, hxc, xca, xcb, xcc, xcd, ec⟩ := Pc
    have h01 : xc = xa := by
      by_contra hne
      have := cx.m3 xa hxa a ha xc hxc c hc b hb d hd ea ec ebd
      grind
    rw [h01] at ec
    have uq : ∀ z ∈ H, z ≠ a → z ≠ b → z ≠ c → z ≠ d → (∃ q ∈ H, adj z q) → z = xa := by
      intro z hz za zb zc zd ⟨q, hq, e⟩
      by_cases qa : q = a
      · rw [qa] at e
        by_contra hne
        have := cx.m3 z hz a ha xa hxa c hc b hb d hd e ec ebd
        grind
      by_cases qc : q = c
      · rw [qc] at e
        by_contra hne
        have := cx.m3 z hz c hc xa hxa a ha b hb d hd e ea ebd
        grind
      exfalso
      by_cases qb : q = b
      · rw [qb] at e; exact Pb ⟨z, hz, za, zb, zc, zd, e⟩
      by_cases qd : q = d
      · rw [qd] at e; exact Pd ⟨z, hz, za, zb, zc, zd, e⟩
      exact ind z hz q hq za zb zc zd qa qb qc qd e
    obtain ⟨x, hx, y, hy, hxy, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, hxq, hyq⟩ := two
    exact hxy ((uq x hx x1 x2 x3 x4 hxq).trans (uq y hy y1 y2 y3 y4 hyq).symm)
  · exact cover sym irr ha hc hac
      (fun z hz w hw z1 z2 z3 z4 w1 w2 w3 w4 => ind z hz w hw z1 z3 z2 z4 w1 w3 w2 w4)
      ebd (fun z hz z1 z2 z3 z4 e => Pb ⟨z, hz, z1, z3, z2, z4, e⟩)
      (fun z hz z1 z2 z3 z4 e => Pd ⟨z, hz, z1, z3, z2, z4, e⟩)

theorem caseC (Pb : ¬ P H adj a b c d b) (Pd : ¬ P H adj a b c d d) (two : Two H adj a b c d) :
    Concl H adj := by
  by_cases Pc : P H adj a b c d c
  · by_cases Pa : P H adj a b c d a
    · exact X3 cx ha hb hc hd hab hac had hbc hbd hcd eab ecd Pb Pd Pa Pc two
    · exact X2 cx hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab ecd eab
        (fun h => Pd (P_perm h)) (fun h => Pa (P_perm h)) (fun h => Pb (P_perm h)) (Two_perm two)
  · exact X2 cx ha hb hc hd hab hac had hbc hbd hcd eab ecd Pb Pc Pd two

end

theorem graphB {H : Finset α} {adj : α → α → Prop} (cx : Ctx H adj) : Concl H adj := by
  classical
  by_cases h0 : ∃ a ∈ H, ∃ b ∈ H, adj a b
  swap
  · by_cases hc5 : H.card ≤ 5
    · exact Or.inr (Or.inr (Or.inl ⟨H, subset_rfl, hc5, fun E hE hE' => absurd hE hE'⟩))
    · obtain ⟨A, hA, D, hD, hAD⟩ := Finset.one_lt_card.1 (by omega : 1 < H.card)
      exact Or.inl ⟨A, hA, D, hD, hAD, fun E hE F hF _ _ _ _ e => h0 ⟨E, hE, F, hF, e⟩⟩
  obtain ⟨a, ha, b, hb, eab⟩ := h0
  have hab : a ≠ b := by intro h; rw [h] at eab; exact cx.irrefl _ eab
  by_cases h1 : ∃ c ∈ H, ∃ d ∈ H, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ adj c d
  swap
  · exact Or.inl ⟨a, ha, b, hb, hab,
      fun E hE F hF ea eb fa fb e => h1 ⟨E, hE, F, hF, ea, eb, fa, fb, e⟩⟩
  obtain ⟨c, hc, d, hd, hca, hcb, hda, hdb, ecd⟩ := h1
  have hcd : c ≠ d := by intro h; rw [h] at ecd; exact cx.irrefl _ ecd
  have hac := Ne.symm hca
  have had := Ne.symm hda
  have hbc := Ne.symm hcb
  have hbd := Ne.symm hdb
  have sym := cx.symm
  by_cases two : Two H adj a b c d
  swap
  · by_cases h3 : ∃ x ∈ H, (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) ∧ ∃ q ∈ H, adj x q
    · obtain ⟨x, hx, hxQ, hxq⟩ := h3
      refine Or.inr (Or.inr (Or.inl ⟨{x, a, b, c, d}, ?_, Finset.card_le_five, ?_⟩))
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h | h <;> rw [h] <;> assumption
      · intro E hE hEK F hF e
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hEK
        exact two ⟨x, hx, E, hE, fun h => hEK.1 h.symm, hxQ, hEK.2, hxq, ⟨F, hF, e⟩⟩
    · refine Or.inr (Or.inr (Or.inl ⟨{a, b, c, d}, ?_,
        Finset.card_le_four.trans (by norm_num), ?_⟩))
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> rw [h] <;> assumption
      · intro E hE hEK F hF e
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hEK
        exact h3 ⟨E, hE, hEK, F, hF, e⟩
  by_cases Pab : P H adj a b c d a ∧ P H adj a b c d b
  · exact X1 cx ha hb hc hd hab hac had hbc hbd hcd eab ecd Pab.1 Pab.2 two
  by_cases Pcd : P H adj a b c d c ∧ P H adj a b c d d
  · exact X1 cx hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab ecd eab
      (P_perm Pcd.1) (P_perm Pcd.2) (Two_perm two)
  rcases not_and_or.1 Pab with Pa | Pb <;> rcases not_and_or.1 Pcd with Pc | Pd
  · exact caseC cx hb ha hd hc hab.symm hbd hbc had hac hcd.symm (sym _ _ eab) (sym _ _ ecd)
      (fun h => Pa (P_sw1 (P_sw2 h))) (fun h => Pc (P_sw1 (P_sw2 h))) (Two_sw2 (Two_sw1 two))
  · exact caseC cx hb ha hc hd hab.symm hbc hbd hac had hcd (sym _ _ eab) ecd
      (fun h => Pa (P_sw1 h)) (fun h => Pd (P_sw1 h)) (Two_sw1 two)
  · exact caseC cx ha hb hd hc hab had hac hbd hbc hcd.symm eab (sym _ _ ecd)
      (fun h => Pb (P_sw2 h)) (fun h => Pc (P_sw2 h)) (Two_sw2 two)
  · exact caseC cx ha hb hc hd hab hac had hbc hbd hcd eab ecd Pb Pd two

theorem hit_bound {V : Type*} [Fintype V] [DecidableEq V] (H G : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty) (T : Finset V) (hT : ∀ E ∈ G, (T ∩ E).Nonempty) :
    finset_transversal_number H ≤ T.card + (H \ G).card := by
  classical
  choose f hf using hne
  have hT' : ∀ S ∈ H, ((T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)) ∩ S).Nonempty := by
    intro S hS
    by_cases hSG : S ∈ G
    · obtain ⟨v, hv⟩ := hT S hSG
      rw [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hv.1, hv.2⟩⟩
    · refine ⟨f S hS, Finset.mem_inter.2 ⟨Finset.mem_union_right _ ?_, hf S hS⟩⟩
      exact Finset.mem_image.2 ⟨⟨S, Finset.mem_sdiff.2 ⟨hS, hSG⟩⟩, Finset.mem_attach _ _, rfl⟩
  have h1 : finset_transversal_number H ≤ (T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)).card :=
    Nat.sInf_le ⟨_, hT', rfl⟩
  have h2 : (T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)).card ≤ T.card + (H \ G).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_image_le.trans (by rw [Finset.card_attach])
  exact h1.trans h2

theorem pair_bound {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (hne : ∀ E ∈ F, E.Nonempty) (p q : Finset V) (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    (hnd : ¬ Disjoint p q) : finset_transversal_number F + 1 ≤ F.card := by
  classical
  obtain ⟨v, hvp, hvq⟩ := Finset.not_disjoint_iff.1 hnd
  have hsub : ({p, q} : Finset (Finset V)) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h <;> rw [h] <;> assumption
  have h := hit_bound F {p, q} hne {v} (by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with h | h <;> rw [h]
    · exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, hvp⟩⟩
    · exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, hvq⟩⟩)
  have h2 : ({p, q} : Finset (Finset V)).card = 2 := Finset.card_pair hpq
  have h3 := Finset.card_sdiff_of_subset hsub
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h
  omega

theorem key_bound {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty) (hδ : H.card - finset_transversal_number H ≤ 2)
    (G : Finset (Finset V)) (hGH : G ⊆ H) (T : Finset V) (hT : ∀ E ∈ G, (T ∩ E).Nonempty) :
    G.card ≤ T.card + 2 := by
  have h := hit_bound H G hne T hT
  have h3 := Finset.card_sdiff_of_subset hGH
  have h4 := Finset.card_le_card hGH
  omega

def sadj {V : Type*} [DecidableEq V] (E F : Finset V) : Prop := E ≠ F ∧ ¬ Disjoint E F

theorem ctx_of_deficit {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty) (hδ : H.card - finset_transversal_number H ≤ 2) :
    Ctx H sadj := by
  classical
  refine ⟨fun x y h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩, fun x h => h.1 rfl, ?_⟩
  intro e1 h1 e2 h2 e3 h3 e4 h4 e5 h5 e6 h6 a12 a34 a56
  by_contra hall
  obtain ⟨v1, hv1, hv1'⟩ := Finset.not_disjoint_iff.1 a12.2
  obtain ⟨v2, hv2, hv2'⟩ := Finset.not_disjoint_iff.1 a34.2
  obtain ⟨v3, hv3, hv3'⟩ := Finset.not_disjoint_iff.1 a56.2
  have n12 := a12.1
  have n34 := a34.1
  have n56 := a56.1
  have hc : ({e1, e2, e3, e4, e5, e6} : Finset (Finset V)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
  have hsub : ({e1, e2, e3, e4, e5, e6} : Finset (Finset V)) ⊆ H := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h] <;> assumption
  have hk := key_bound H hne hδ _ hsub {v1, v2, v3} (by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with h | h | h | h | h | h <;> rw [h]
    · exact ⟨v1, Finset.mem_inter.2 ⟨by simp, hv1⟩⟩
    · exact ⟨v1, Finset.mem_inter.2 ⟨by simp, hv1'⟩⟩
    · exact ⟨v2, Finset.mem_inter.2 ⟨by simp, hv2⟩⟩
    · exact ⟨v2, Finset.mem_inter.2 ⟨by simp, hv2'⟩⟩
    · exact ⟨v3, Finset.mem_inter.2 ⟨by simp, hv3⟩⟩
    · exact ⟨v3, Finset.mem_inter.2 ⟨by simp, hv3'⟩⟩)
  have hT3 : ({v1, v2, v3} : Finset V).card ≤ 3 := Finset.card_le_three
  omega

theorem structure_main {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty)
    (hδ : H.card - finset_transversal_number H ≤ 2) :
    (∃ A ∈ H, ∃ D ∈ H, A ≠ D ∧
        ((H \ {A, D} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) ∨
    (∃ A ∈ H, ∃ T1 ∈ H, ∃ T2 ∈ H, ∃ T3 ∈ H,
        A ≠ T1 ∧ A ≠ T2 ∧ A ≠ T3 ∧ T1 ≠ T2 ∧ T1 ≠ T3 ∧ T2 ≠ T3 ∧ T1 ∩ T2 ∩ T3 = ∅ ∧
        ((H \ {A, T1, T2, T3} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ B ∈ H \ {A, T1, T2, T3}, Disjoint B T1 ∧ Disjoint B T2 ∧ Disjoint B T3) ∨
    (∃ K ⊆ H, K.card ≤ 5 ∧
        ((H \ K : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ B ∈ H \ K, ∀ E ∈ K, Disjoint B E) ∨
    (∃ F G : Finset (Finset V), H = F ∪ G ∧ (∀ A ∈ F, ∀ B ∈ G, Disjoint A B) ∧
        F.card - finset_transversal_number F ≤ 1 ∧
        G.card - finset_transversal_number G ≤ 1) := by
  classical
  rcases graphB (ctx_of_deficit H hne hδ) with
    ⟨A, hA, D, hD, hAD, hcl⟩ |
    ⟨A, hA, T1, h1, T2, h2, T3, h3, n1, n2, n3, n12, n13, n23, ⟨B, hB, BA, B1, B2, B3, eAB⟩, hcl⟩ |
    ⟨K, hK, hcard, hcl⟩ |
    ⟨F, hF, hcl, ⟨p, hp, q, hq, epq⟩, ⟨p', hp', q', hq', p'F, q'F, e'⟩⟩
  · refine Or.inl ⟨A, hA, D, hD, hAD, ?_⟩
    intro E hE F hF hEF
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hE hF
    show Disjoint E F
    by_contra h
    exact hcl E hE.1 F hF.1 hE.2.1 hE.2.2 hF.2.1 hF.2.2 ⟨hEF, h⟩
  · refine Or.inr (Or.inl ⟨A, hA, T1, h1, T2, h2, T3, h3, n1, n2, n3, n12, n13, n23, ?_, ?_, ?_⟩)
    · by_contra hcom
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hcom
      simp only [Finset.mem_inter] at hv
      obtain ⟨w, hwA, hwB⟩ := Finset.not_disjoint_iff.1 eAB.2
      have hc : ({T1, T2, T3, A, B} : Finset (Finset V)).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
      have hsub : ({T1, T2, T3, A, B} : Finset (Finset V)) ⊆ H := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h | h <;> rw [h] <;> assumption
      have hk := key_bound H hne hδ _ hsub {v, w} (by
        intro E hE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with h | h | h | h | h <;> rw [h]
        · exact ⟨v, Finset.mem_inter.2 ⟨by simp, hv.1.1⟩⟩
        · exact ⟨v, Finset.mem_inter.2 ⟨by simp, hv.1.2⟩⟩
        · exact ⟨v, Finset.mem_inter.2 ⟨by simp, hv.2⟩⟩
        · exact ⟨w, Finset.mem_inter.2 ⟨by simp, hwA⟩⟩
        · exact ⟨w, Finset.mem_inter.2 ⟨by simp, hwB⟩⟩)
      have hT2 : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    · intro E hE F hF hEF
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hE hF
      show Disjoint E F
      by_contra h
      exact hcl E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2 F hF.1 hF.2.1 ⟨hEF, h⟩
    · intro E hE
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hE
      refine ⟨?_, ?_, ?_⟩
      · by_contra h
        exact hcl E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2 T1 h1 (Ne.symm n1) ⟨hE.2.2.1, h⟩
      · by_contra h
        exact hcl E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2 T2 h2 (Ne.symm n2) ⟨hE.2.2.2.1, h⟩
      · by_contra h
        exact hcl E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2 T3 h3 (Ne.symm n3) ⟨hE.2.2.2.2, h⟩
  · refine Or.inr (Or.inr (Or.inl ⟨K, hK, hcard, ?_, ?_⟩))
    · intro E hE F hF hEF
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hE hF
      show Disjoint E F
      by_contra h
      exact hcl E hE.1 hE.2 F hF.1 ⟨hEF, h⟩
    · intro B hB E hE
      simp only [Finset.mem_sdiff] at hB
      by_contra h
      exact hcl B hB.1 hB.2 E (hK hE) ⟨fun hBE => hB.2 (hBE ▸ hE), h⟩
  · have hHFG : H = F ∪ (H \ F) := (Finset.union_sdiff_of_subset hF).symm
    have hdisj : ∀ A ∈ F, ∀ B ∈ H \ F, Disjoint A B := by
      intro A hA B hB
      simp only [Finset.mem_sdiff] at hB
      by_contra h
      exact hcl A hA B hB.1 hB.2 ⟨fun hAB => hB.2 (hAB ▸ hA), h⟩
    refine Or.inr (Or.inr (Or.inr ⟨F, H \ F, hHFG, hdisj, ?_, ?_⟩))
    all_goals
      have hadd := finset_transversal_number_disjoint_union F (H \ F)
        (by rw [← hHFG]; exact hne) hdisj
      rw [← hHFG] at hadd
      have hF1 := pair_bound F (fun E hE => hne E (hF hE)) p q hp hq epq.1 epq.2
      have hG1 := pair_bound (H \ F) (fun E hE => hne E (Finset.mem_sdiff.1 hE).1) p' q'
        (Finset.mem_sdiff.2 ⟨hp', p'F⟩) (Finset.mem_sdiff.2 ⟨hq', q'F⟩) e'.1 e'.2
      have hcs := Finset.card_sdiff_of_subset hF
      have hcl' := Finset.card_le_card hF
      omega

end DeficitTwoStructure

theorem finset_transversal_deficit_le_two_structure
    {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty)
    (hδ : H.card - finset_transversal_number H ≤ 2) :
    (∃ A ∈ H, ∃ D ∈ H, A ≠ D ∧
        ((H \ {A, D} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) ∨
    (∃ A ∈ H, ∃ T1 ∈ H, ∃ T2 ∈ H, ∃ T3 ∈ H,
        A ≠ T1 ∧ A ≠ T2 ∧ A ≠ T3 ∧ T1 ≠ T2 ∧ T1 ≠ T3 ∧ T2 ≠ T3 ∧ T1 ∩ T2 ∩ T3 = ∅ ∧
        ((H \ {A, T1, T2, T3} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ B ∈ H \ {A, T1, T2, T3}, Disjoint B T1 ∧ Disjoint B T2 ∧ Disjoint B T3) ∨
    (∃ K ⊆ H, K.card ≤ 5 ∧
        ((H \ K : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ B ∈ H \ K, ∀ E ∈ K, Disjoint B E) ∨
    (∃ F G : Finset (Finset V), H = F ∪ G ∧ (∀ A ∈ F, ∀ B ∈ G, Disjoint A B) ∧
        F.card - finset_transversal_number F ≤ 1 ∧
        G.card - finset_transversal_number G ≤ 1) := by
  exact DeficitTwoStructure.structure_main H hne hδ
