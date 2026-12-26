import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_four_gift_price_bounds

Topic: fair_division   Node: 0e92e7bf7c9e

Provenance: helper lemma. OP-4191, IN-2741, session 10 (December 26). A case of cake_four_one_pair_query_bound. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

Let K be a linearly ordered field, let b,c map {0,1,2,3} to K, and let w,bP,bQ,cS,cP,cQ be elements of K. Think of b(i),c(i) as the prices of four gifts in two rows, called b and c. An assignment is an ordered quadruple (a,s,u,v) of four distinct indices. Its four awards are X,S,P,Q. In row b they are worth X=b(a), S=b(s), P=bP+b(u), Q=bQ+b(v). In row c they are worth X=c(a), S=cS+c(s), P=cP+c(u), Q=cQ+c(v).
Assume 0<=w, bP<=0, bQ<=0, b(1)<=b(0), b(2)<=b(1), b(3)<=b(2) and b(0)-b(3)<=w/100. Assume further, for every assignment and every U in K with 0<=U<=w, the following implications, for the ordered pair of rows (r,r')=(b,c) and also for (r,r')=(c,b).
(1) If in row r each of S,P,Q is at most X+U, then in row r' each of S,P,Q is strictly less than X+(253/250)U.
(2) If in row r each of S,P,Q plus (253/250)U is at most X, then in row r' each of S,P,Q plus U is strictly less than X.
Write d1=b(0)-b(1), d2=b(0)-b(2), d3=b(0)-b(3). Then all of the following hold.
b(1)<b(0). Each of cS,cP,cQ is at most (3/250)d1, and cS>=-(9/250)d1. For i=1,2,3, c(i)<=c(0)+(3/250)d1-(250/253)di and cS+c(0)<c(i)+(253/250)di. Also cS+c(1)+(250/253)d1<c(0). Finally, c(0)<cS+c(1)+(253/250)d1 or c(0)<cP+c(2)+(253/250)d1 or c(0)<cQ+c(3)+(253/250)d1.
-/

namespace CakeNear
noncomputable section
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- four different indices -/
def D4 (a s u v : Fin 4) : Prop := a ≠ s ∧ a ≠ u ∧ a ≠ v ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v

lemma bounds (b c : Fin 4 → K) (w bP bQ cS cP cQ : K) (w0 : 0 ≤ w) (hP : bP ≤ 0) (hQ : bQ ≤ 0)
    (o₁ : b 1 ≤ b 0) (o₂ : b 2 ≤ b 1) (o₃ : b 3 ≤ b 2) (tight : b 0 - b 3 ≤ w/100)
    (U₁ : ∀ a s u v, D4 a s u v → ∀ U, 0 ≤ U → U ≤ w → b s ≤ b a+U → bP+b u ≤ b a+U → bQ+b v ≤ b a+U →
      cS+c s < c a+253/250*U ∧ cP+c u < c a+253/250*U ∧ cQ+c v < c a+253/250*U)
    (U₂ : ∀ a s u v, D4 a s u v → ∀ U, 0 ≤ U → U ≤ w → cS+c s ≤ c a+U → cP+c u ≤ c a+U → cQ+c v ≤ c a+U →
      b s < b a+253/250*U ∧ bP+b u < b a+253/250*U ∧ bQ+b v < b a+253/250*U)
    (D₁ : ∀ a s u v, D4 a s u v → ∀ U, 0 ≤ U → U ≤ w →
      b s+253/250*U ≤ b a → bP+b u+253/250*U ≤ b a → bQ+b v+253/250*U ≤ b a →
      cS+c s+U < c a ∧ cP+c u+U < c a ∧ cQ+c v+U < c a)
    (D₂ : ∀ a s u v, D4 a s u v → ∀ U, 0 ≤ U → U ≤ w →
      cS+c s+253/250*U ≤ c a → cP+c u+253/250*U ≤ c a → cQ+c v+253/250*U ≤ c a →
      b s+U < b a ∧ bP+b u+U < b a ∧ bQ+b v+U < b a) :
      b 1 < b 0 ∧ cS ≤ 3/250*(b 0-b 1) ∧ cP ≤ 3/250*(b 0-b 1) ∧ cQ ≤ 3/250*(b 0-b 1) ∧
      -(9/250*(b 0-b 1)) ≤ cS ∧
      c 1 ≤ c 0+3/250*(b 0-b 1)-250/253*(b 0-b 1) ∧
      c 2 ≤ c 0+3/250*(b 0-b 1)-250/253*(b 0-b 2) ∧
      c 3 ≤ c 0+3/250*(b 0-b 1)-250/253*(b 0-b 3) ∧
      cS+c 0 < c 1+253/250*(b 0-b 1) ∧ cS+c 0 < c 2+253/250*(b 0-b 2) ∧ cS+c 0 < c 3+253/250*(b 0-b 3) ∧
      cS+c 1+250/253*(b 0-b 1) < c 0 ∧
      (c 0 < cS+c 1+253/250*(b 0-b 1) ∨ c 0 < cP+c 2+253/250*(b 0-b 1) ∨ c 0 < cQ+c 3+253/250*(b 0-b 1)) := by
  have Ua_1023 := U₁ 1 0 2 3 (by simp [D4])
  have Db_1023 := D₂ 1 0 2 3 (by simp [D4])
  have Da_0123 := D₁ 0 1 2 3 (by simp [D4])
  have Da_0231 := D₁ 0 2 3 1 (by simp [D4])
  have Da_0312 := D₁ 0 3 1 2 (by simp [D4])
  have Db_0123 := D₂ 0 1 2 3 (by simp [D4])
  have Ua_2013 := U₁ 2 0 1 3 (by simp [D4])
  have Ua_3012 := U₁ 3 0 1 2 (by simp [D4])
  have Ua_1203 := U₁ 1 2 0 3 (by simp [D4])
  have Ua_1230 := U₁ 1 2 3 0 (by simp [D4])
  have Ub_1023 := U₂ 1 0 2 3 (by simp [D4])
  have Ub_2013 := U₂ 2 0 1 3 (by simp [D4])
  have Ub_3012 := U₂ 3 0 1 2 (by simp [D4])
  clear U₁ U₂ D₁ D₂
  generalize b 0 = b0 at *
  generalize b 1 = b1 at *
  generalize b 2 = b2 at *
  generalize b 3 = b3 at *
  generalize c 0 = c0 at *
  generalize c 1 = c1 at *
  generalize c 2 = c2 at *
  generalize c 3 = c3 at *

  -- the two best gifts have different prices
  have pos : b1 < b0 := by
    by_contra h
    have e : b1 = b0 := le_antisymm o₁ (not_lt.mp h)
    obtain ⟨x,y,z⟩ := Ua_1023 0 le_rfl w0 (by linarith only [e]) (by linarith only [hP, o₂]) (by linarith only [hQ, o₂, o₃])
    have := (Db_1023 0 le_rfl w0 (by linarith only [x]) (by linarith only [y]) (by linarith only [z])).1
    linarith only [e, this]
  obtain ⟨d₁,h₁⟩ : ∃ d, d = b0 - b1 := ⟨_,rfl⟩
  obtain ⟨d₂,h₂⟩ : ∃ d, d = b0 - b2 := ⟨_,rfl⟩
  obtain ⟨d₃,h₃⟩ : ∃ d, d = b0 - b3 := ⟨_,rfl⟩
  have p₁ : 0 < d₁ := by linarith only [pos, h₁]
  have p₂ : d₁ ≤ d₂ := by linarith only [o₂, h₁, h₂]
  have p₃ : d₂ ≤ d₃ := by linarith only [o₃, h₂, h₃]
  have p₄ : d₃ ≤ w/100 := by linarith only [tight, h₃]
  -- leads of the short award with the best gift
  obtain ⟨l₁,l₂,l₃⟩ := Da_0123 (250/253*d₁) (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄])
    (by linarith only [h₁]) (by linarith only [hP, h₂, p₂]) (by linarith only [hQ, h₃, p₂, p₃])
  obtain ⟨l₄,l₅,l₆⟩ := Da_0231 (250/253*d₁) (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄])
    (by linarith only [h₂, p₂]) (by linarith only [hP, h₃, p₂, p₃]) (by linarith only [hQ, h₁])
  obtain ⟨l₇,l₈,l₉⟩ := Da_0312 (250/253*d₁) (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄])
    (by linarith only [h₃, p₂, p₃]) (by linarith only [hP, h₁]) (by linarith only [hQ, h₂, p₂])
  have L : c0 < cS+c1+253/250*d₁ ∨ c0 < cP+c2+253/250*d₁ ∨ c0 < cQ+c3+253/250*d₁ := by
    by_contra h
    rw [not_or,not_or,not_lt,not_lt,not_lt] at h
    have := (Db_0123 d₁ p₁.le (by linarith only [p₁, p₂, p₃, p₄]) h.1 h.2.1 h.2.2).1
    linarith only [h₁, this]
  -- deficits of the short award
  have u₁ := (Ua_1023 d₁ (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄]) (by linarith only [h₁]) (by linarith only [hP, h₁, h₂, p₁, p₂]) (by linarith only [hQ, h₁, h₃, p₁, p₂, p₃])).1
  have u₂ := (Ua_2013 d₂ (by linarith only [p₁, p₂]) (by linarith only [p₁, p₂, p₃, p₄]) (by linarith only [h₂]) (by linarith only [hP, h₁, h₂, p₁]) (by linarith only [hQ, h₂, h₃, p₁, p₂, p₃])).1
  have u₃ := (Ua_3012 d₃ (by linarith only [p₁, p₂, p₃]) (by linarith only [p₁, p₂, p₃, p₄]) (by linarith only [h₃]) (by linarith only [hP, h₁, h₃, p₁]) (by linarith only [hQ, h₂, h₃, p₁, p₂])).1
  have v₂ := (Ua_1203 d₁ (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄]) (by linarith only [h₁, h₂, p₁, p₂]) (by linarith only [hP, h₁]) (by linarith only [hQ, h₁, h₃, p₁, p₂, p₃])).2.1
  have v₃ := (Ua_1230 d₁ (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄]) (by linarith only [h₁, h₂, p₁, p₂]) (by linarith only [hP, h₁, h₃, p₁, p₂, p₃]) (by linarith only [hQ, h₁])).2.2
  have G₁ : c1+250/253*d₁ < cS+c0 ∨ c1+250/253*d₁ < cP+c2 ∨ c1+250/253*d₁ < cQ+c3 := by
    by_contra h
    rw [not_or,not_or,not_lt,not_lt,not_lt] at h
    have := (Ub_1023 (250/253*d₁) (by linarith only [p₁]) (by linarith only [p₁, p₂, p₃, p₄]) h.1 h.2.1 h.2.2).1
    linarith only [h₁, this]
  have G₂ : c2+250/253*d₂ < cS+c0 ∨ c2+250/253*d₂ < cP+c1 ∨ c2+250/253*d₂ < cQ+c3 := by
    by_contra h
    rw [not_or,not_or,not_lt,not_lt,not_lt] at h
    have := (Ub_2013 (250/253*d₂) (by linarith only [p₁, p₂]) (by linarith only [p₁, p₂, p₃, p₄]) h.1 h.2.1 h.2.2).1
    linarith only [h₂, this]
  have G₃ : c3+250/253*d₃ < cS+c0 ∨ c3+250/253*d₃ < cP+c1 ∨ c3+250/253*d₃ < cQ+c2 := by
    by_contra h
    rw [not_or,not_or,not_lt,not_lt,not_lt] at h
    have := (Ub_3012 (250/253*d₃) (by linarith only [p₁, p₂, p₃]) (by linarith only [p₁, p₂, p₃, p₄]) h.1 h.2.1 h.2.2).1
    linarith only [h₃, this]
  have mS : cS ≤ 3/250*d₁ := by linarith only [p₁, l₁, u₁]
  have mP : cP ≤ 3/250*d₁ := by linarith only [p₁, l₈, v₂]
  have mQ : cQ ≤ 3/250*d₁ := by linarith only [p₁, l₆, v₃]
  have nS : -(9/250*d₁) ≤ cS := by
    rcases L with h|h|h
    · rcases G₁ with g|g|g <;> linarith only [mS, h, g, l₁, l₂, l₆, l₇]
    · rcases G₂ with g|g|g <;> linarith only [p₂, l₂, l₃, mP, h, g, l₈, mS]
    · rcases G₃ with g|g|g <;> linarith only [p₂, p₃, l₃, l₈, mQ, h, g, mS, l₉]
  have c₁ : c1 ≤ c0+3/250*d₁-250/253*d₁ := by rcases G₁ with g|g|g <;> linarith only [mS, g, l₄, mP, nS, l₇, v₃]
  have c₂ : c2 ≤ c0+3/250*d₁-250/253*d₂ := by rcases G₂ with g|g|g <;> linarith only [mS, g, l₇, v₃, nS, c₁, mP]
  have c₃ : c3 ≤ c0+3/250*d₁-250/253*d₃ := by rcases G₃ with g|g|g <;> linarith only [mS, g, mP, nS, c₁, l₉]
  clear l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ G₁ G₂ G₃ v₂ v₃
  subst h₁ h₂ h₃
  exact ⟨pos,mS,mP,mQ,nS,c₁,c₂,c₃,u₁,u₂,u₃,l₁,L⟩
end
end CakeNear

theorem cake_four_gift_price_bounds
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b c : Fin 4 → K) (w bP bQ cS cP cQ : K) (w0 : 0 ≤ w) (hP : bP ≤ 0) (hQ : bQ ≤ 0)
    (o₁ : b 1 ≤ b 0) (o₂ : b 2 ≤ b 1) (o₃ : b 3 ≤ b 2) (tight : b 0 - b 3 ≤ w/100)
    (U₁ : ∀ a s u v : Fin 4, a ≠ s ∧ a ≠ u ∧ a ≠ v ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v → ∀ U, 0 ≤ U → U ≤ w → b s ≤ b a+U → bP+b u ≤ b a+U → bQ+b v ≤ b a+U →
      cS+c s < c a+253/250*U ∧ cP+c u < c a+253/250*U ∧ cQ+c v < c a+253/250*U)
    (U₂ : ∀ a s u v : Fin 4, a ≠ s ∧ a ≠ u ∧ a ≠ v ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v → ∀ U, 0 ≤ U → U ≤ w → cS+c s ≤ c a+U → cP+c u ≤ c a+U → cQ+c v ≤ c a+U →
      b s < b a+253/250*U ∧ bP+b u < b a+253/250*U ∧ bQ+b v < b a+253/250*U)
    (D₁ : ∀ a s u v : Fin 4, a ≠ s ∧ a ≠ u ∧ a ≠ v ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v → ∀ U, 0 ≤ U → U ≤ w →
      b s+253/250*U ≤ b a → bP+b u+253/250*U ≤ b a → bQ+b v+253/250*U ≤ b a →
      cS+c s+U < c a ∧ cP+c u+U < c a ∧ cQ+c v+U < c a)
    (D₂ : ∀ a s u v : Fin 4, a ≠ s ∧ a ≠ u ∧ a ≠ v ∧ s ≠ u ∧ s ≠ v ∧ u ≠ v → ∀ U, 0 ≤ U → U ≤ w →
      cS+c s+253/250*U ≤ c a → cP+c u+253/250*U ≤ c a → cQ+c v+253/250*U ≤ c a →
      b s+U < b a ∧ bP+b u+U < b a ∧ bQ+b v+U < b a) :
      b 1 < b 0 ∧ cS ≤ 3/250*(b 0-b 1) ∧ cP ≤ 3/250*(b 0-b 1) ∧ cQ ≤ 3/250*(b 0-b 1) ∧
      -(9/250*(b 0-b 1)) ≤ cS ∧
      c 1 ≤ c 0+3/250*(b 0-b 1)-250/253*(b 0-b 1) ∧
      c 2 ≤ c 0+3/250*(b 0-b 1)-250/253*(b 0-b 2) ∧
      c 3 ≤ c 0+3/250*(b 0-b 1)-250/253*(b 0-b 3) ∧
      cS+c 0 < c 1+253/250*(b 0-b 1) ∧ cS+c 0 < c 2+253/250*(b 0-b 2) ∧ cS+c 0 < c 3+253/250*(b 0-b 3) ∧
      cS+c 1+250/253*(b 0-b 1) < c 0 ∧
      (c 0 < cS+c 1+253/250*(b 0-b 1) ∨ c 0 < cP+c 2+253/250*(b 0-b 1) ∨ c 0 < cQ+c 3+253/250*(b 0-b 1)) :=
  CakeNear.bounds b c w bP bQ cS cP cQ w0 hP hQ o₁ o₂ o₃ tight U₁ U₂ D₁ D₂
