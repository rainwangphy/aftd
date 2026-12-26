import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourGiftPriceBounds
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# cake_four_gift_exchange_arithmetic

Topic: fair_division   Node: 379cef309cf5

Provenance: helper lemma. OP-4191, IN-2741, session 10 (December 26). A case of cake_four_one_pair_query_bound. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

Let K be a linearly ordered field, let b,c map {0,1,2,3} to K, and let w,bP,bQ,cS,cP,cQ be elements of K. Think of b(i),c(i) as the prices of four gifts in two rows, called b and c. An assignment is an ordered quadruple (a,s,u,v) of four distinct indices. Its four awards are X,S,P,Q. In row b they are worth X=b(a), S=b(s), P=bP+b(u), Q=bQ+b(v). In row c they are worth X=c(a), S=cS+c(s), P=cP+c(u), Q=cQ+c(v).
Definitions used below. For Y equal to S or P, an assignment is balanced at Y if in both rows twice the value of each of the two awards other than X and Y is at most X+Y. For t in K it is nearly tied at Y by t if in both rows X is at most Y+t, Y+(9/10)t is at most X, and each of the two awards other than X and Y plus t/10 is at most Y.
Assume 0<=w, bP<=0, bQ<=0, b(1)<=b(0), b(2)<=b(1), b(3)<=b(2) and b(0)-b(3)<=w/100. Assume further, for every assignment and every U in K with 0<=U<=w, the following implications, for the ordered pair of rows (r,r')=(b,c) and also for (r,r')=(c,b).
(1) If in row r each of S,P,Q is at most X+U, then in row r' each of S,P,Q is strictly less than X+(253/250)U.
(2) If in row r each of S,P,Q plus (253/250)U is at most X, then in row r' each of S,P,Q plus U is strictly less than X.
Finally assume that at least one of (A),(B) holds.
(A) (1,0,2,3) is not balanced at S.
(B) All of the following hold. It is not the case that both b(1)<=bP+b(0) and (1,2,0,3) is balanced at P. For no t with 0<=t<=w is (1,2,0,3) nearly tied at P by t. And either (2,0,1,3) is not balanced at S, or both of the following hold: (3,0,1,2) is not balanced at S; and either for no t with 0<=t<=w is (0,1,2,3) nearly tied at S by t, or both for no t with 0<=t<=w is (0,2,1,3) nearly tied at S by t and (2,1,0,3) is not balanced at S.
Then these assumptions are contradictory.
-/

namespace CakeNear
noncomputable section
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma core (b c : Fin 4 → K) (w bP bQ cS cP cQ : K) (w0 : 0 ≤ w) (hP : bP ≤ 0) (hQ : bQ ≤ 0)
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
      b s+U < b a ∧ bP+b u+U < b a ∧ bQ+b v+U < b a)
    (T : (¬ (2*(bP+b 2) ≤ b 1+b 0 ∧ 2*(bQ+b 3) ≤ b 1+b 0 ∧
            2*(cP+c 2) ≤ c 1+(cS+c 0) ∧ 2*(cQ+c 3) ≤ c 1+(cS+c 0))) ∨
      (¬ (b 1 ≤ bP+b 0 ∧ 2*b 2 ≤ b 1+(bP+b 0) ∧ 2*(bQ+b 3) ≤ b 1+(bP+b 0) ∧
            2*(cS+c 2) ≤ c 1+(cP+c 0) ∧ 2*(cQ+c 3) ≤ c 1+(cP+c 0)) ∧
       (∀ u, 0 ≤ u → u ≤ w → ¬ ((b 1 ≤ bP+b 0+u ∧ bP+b 0+9/10*u ≤ b 1 ∧
            b 2+1/10*u ≤ bP+b 0 ∧ bQ+b 3+1/10*u ≤ bP+b 0) ∧
            (c 1 ≤ cP+c 0+u ∧ cP+c 0+9/10*u ≤ c 1 ∧
            cS+c 2+1/10*u ≤ cP+c 0 ∧ cQ+c 3+1/10*u ≤ cP+c 0))) ∧
       (¬ (2*(bP+b 1) ≤ b 2+b 0 ∧ 2*(bQ+b 3) ≤ b 2+b 0 ∧
            2*(cP+c 1) ≤ c 2+(cS+c 0) ∧ 2*(cQ+c 3) ≤ c 2+(cS+c 0)) ∨
        (¬ (2*(bP+b 1) ≤ b 3+b 0 ∧ 2*(bQ+b 2) ≤ b 3+b 0 ∧
            2*(cP+c 1) ≤ c 3+(cS+c 0) ∧ 2*(cQ+c 2) ≤ c 3+(cS+c 0)) ∧
         ((∀ u, 0 ≤ u → u ≤ w → ¬ ((b 0 ≤ b 1+u ∧ b 1+9/10*u ≤ b 0 ∧
              bP+b 2+1/10*u ≤ b 1 ∧ bQ+b 3+1/10*u ≤ b 1) ∧
              (c 0 ≤ cS+c 1+u ∧ cS+c 1+9/10*u ≤ c 0 ∧
              cP+c 2+1/10*u ≤ cS+c 1 ∧ cQ+c 3+1/10*u ≤ cS+c 1))) ∨
          ((∀ u, 0 ≤ u → u ≤ w → ¬ ((b 0 ≤ b 2+u ∧ b 2+9/10*u ≤ b 0 ∧
              bP+b 1+1/10*u ≤ b 2 ∧ bQ+b 3+1/10*u ≤ b 2) ∧
              (c 0 ≤ cS+c 2+u ∧ cS+c 2+9/10*u ≤ c 0 ∧
              cP+c 1+1/10*u ≤ cS+c 2 ∧ cQ+c 3+1/10*u ≤ cS+c 2))) ∧
           ¬ (2*(bP+b 0) ≤ b 2+b 1 ∧ 2*(bQ+b 3) ≤ b 2+b 1 ∧
              2*(cP+c 0) ≤ c 2+(cS+c 1) ∧ 2*(cQ+c 3) ≤ c 2+(cS+c 1)))))))) : False := by
  obtain ⟨pos,mS,mP,mQ,nS,c₁,c₂,c₃,u₁,u₂,u₃,l₁,L⟩ := cake_four_gift_price_bounds b c w bP bQ cS cP cQ w0 hP hQ o₁ o₂ o₃ tight U₁ U₂ D₁ D₂
  have Db_1203 := D₂ 1 2 0 3 (by simp [D4])
  have Da_1203 := D₁ 1 2 0 3 (by simp [D4])
  have Ub_1203 := U₂ 1 2 0 3 (by simp [D4])
  have Db_0213 := D₂ 0 2 1 3 (by simp [D4])
  clear U₁ U₂ D₁ D₂
  generalize b 0 = b0 at *
  generalize b 1 = b1 at *
  generalize b 2 = b2 at *
  generalize b 3 = b3 at *
  generalize c 0 = c0 at *
  generalize c 1 = c1 at *
  generalize c 2 = c2 at *
  generalize c 3 = c3 at *
  obtain ⟨d₁,h₁⟩ : ∃ d, d = b0 - b1 := ⟨_,rfl⟩
  obtain ⟨d₂,h₂⟩ : ∃ d, d = b0 - b2 := ⟨_,rfl⟩
  obtain ⟨d₃,h₃⟩ : ∃ d, d = b0 - b3 := ⟨_,rfl⟩
  rw [←h₁] at mS mP mQ nS c₁ c₂ c₃ u₁ l₁ L
  rw [←h₂] at c₂ u₂
  rw [←h₃] at c₃ u₃
  have p₁ : 0 < d₁ := by linarith only [pos,h₁]
  have p₂ : d₁ ≤ d₂ := by linarith only [h₁,h₂,o₂]
  have p₃ : d₂ ≤ d₃ := by linarith only [h₂,h₃,o₃]
  have p₄ : d₃ ≤ w/100 := by linarith only [h₃,tight]
  rcases T with T|⟨T₃,T₄,T⟩
  · exact T ⟨by linarith only [hP, o₂, pos],by linarith only [hQ, o₁, o₂, o₃],by linarith only [p₂, u₁, mP, nS, c₁, c₂],by linarith only [p₂, p₃, u₁, mQ, nS, c₁, c₃]⟩
  have ex : ∀ U, 0 ≤ U → U ≤ w → -(bP+d₁) ≤ U → U < d₂-d₁ ∨ U = 0 →
      c1 < cS+c2+253/250*U ∨ c1 < cP+c0+253/250*U ∨ c1 < cQ+c3+253/250*U := by
    intro U U0 U1 h _
    by_contra g
    rw [not_or,not_or,not_lt,not_lt,not_lt] at g
    have := (Db_1203 U U0 U1 g.1 g.2.1 g.2.2).2.1
    linarith only [h₁, h, this]
  -- the slightly lower award next to the short one
  have finish : (d₁-d₂/2 < bP ∧ d₁ < 61/100*d₂) ∨ (87/100*d₁-51/100*d₂ < cP ∧ d₁ < 61/100*d₂) ∨
      (73/50*d₁ < d₂ ∧ 8/5*d₁ < d₃ ∧ (-(d₁+d₂)/2 < bP ∨ -(57/100*d₁)-51/100*d₂ < cP)) → False := by
    intro far
    have sep : 73/50*d₁ < d₂ := by 
      rcases far with h|h|h
      · linarith [h.2]
      · linarith [h.2]
      exact h.1
    have sep' : 8/5*d₁ < d₃ := by
      rcases far with h|h|h
      · linarith [h.2]
      · linarith [h.2]
      exact h.2.1
    clear T
    rcases le_or_gt 0 (bP+d₁) with x|x
    · have y : c1 < cP+c0 := by
        rcases ex 0 le_rfl w0 (by linarith only [x]) (.inr rfl) with g|g|g <;> linarith only [u₁, nS, c₁, c₂, sep, g, mQ, c₃, sep']
      exact T₃ ⟨by linarith only [h₁, x],by linarith only [h₁, h₂, p₁, sep, x],by linarith only [hQ, h₁, h₃, p₁, sep', x],by linarith only [u₁, nS, c₁, c₂, sep, y],by linarith only [u₁, mQ, nS, c₁, c₃, sep', y]⟩
    obtain ⟨z,hz⟩ : ∃ z, z = -(bP+d₁) := ⟨_,rfl⟩
    have z0 : 0 < z := by linarith only [x, hz]
    have neg := (Da_1203 0 le_rfl w0 (by linarith only [h₁, h₂, p₂]) (by linarith only [h₁, x]) (by linarith only [hQ, o₂, o₃])).2.1
    have small : z ≤ 517/1000*d₂-38/100*d₁ := by
      have a : bP > -(d₁+d₂)/2 ∨ cP > -(57/100*d₁)-51/100*d₂ := by
        rcases far with h|h|h
        · left; linarith [h.1]
        · right; linarith [h.1]
        exact h.2.2
      rcases a with h|h
      · linarith
      by_contra g
      have := (Da_1203 (c1-(cP+c0)) (by linarith only [neg]) (by linarith)
        (by linarith) (by linarith) (by linarith)).2.1
      linarith only [this]
    have up := (Da_1203 (250/253*z) (by linarith only [z0]) (by linarith only [p₁, p₂, p₃, p₄, small])
      (by linarith only [h₁, h₂, p₁, sep, small]) (by linarith only [h₁, hz]) (by linarith only [hQ, h₁, h₃, p₂, p₃, sep', small])).2.1
    have low : c1 < cP+c0+253/250*z := by
      rcases ex z z0.le (by linarith only [p₁, p₂, p₃, p₄, small]) (by linarith only [hz]) (.inl (by linarith only [sep, z0, small])) with g|g|g <;> linarith only [p₃, u₁, mQ, nS, c₃, sep, sep', small, g, c₂, z0]
    exact T₄ (103/100*z) (by linarith only [up, low]) (by linarith only [p₁, p₂, p₃, p₄, small])
      ⟨⟨by linarith only [h₁, x, hz],by linarith only [h₁, x, hz],by linarith only [h₂, sep, x, hz, small],by linarith only [hQ, h₃, p₃, sep', x, hz, small]⟩,by linarith only [up, low],by linarith only [up, low],by linarith only [u₁, c₂, sep, small, up, low],by linarith only [p₃, u₁, mQ, nS, c₃, sep', small, up, low]⟩
  rcases T with T₂|⟨T₇,T⟩
  · have far : d₁-d₂/2 < bP ∨ 87/100*d₁-51/100*d₂ < cP := by
      by_contra h
      rw [not_or,not_lt,not_lt] at h
      exact T₂ ⟨by linarith,by linarith only [hQ, o₁, o₂, o₃],by linarith,by linarith only [p₂, p₃, u₂, mQ, nS, c₂, c₃]⟩
    rcases far with h|h
    · exact finish (.inl ⟨h,by linarith only [hP, mS, nS, h]⟩)
    · exact finish (.inr (.inl ⟨h,by linarith only [mS, mP, nS, h]⟩))
  have wide : d₁ < 57/100*d₃ := by
    by_contra h
    exact T₇ ⟨by linarith,by linarith,by linarith,by linarith⟩
  have good : -(85/100*d₁) ≤ bP ∨ -(7/10*d₁) ≤ cP → False := by
    intro h
    have x : 0 ≤ bP+d₁ := by
      rcases h with h|h
      · linarith only [mS, nS, h]
      by_contra g
      have := (Da_1203 0 le_rfl w0 (by linarith only [h₁, h₂, p₂]) (by linarith) (by linarith only [hQ, o₂, o₃])).2.1
      linarith only [mP, c₁, h, this]
    have y : c1+1/10*d₁ < cP+c0 := by
      rcases h with h|h
      · by_contra g
        have := (Ub_1203 (1/10*d₁) (by linarith only [mS, nS]) (by linarith only [p₁, p₂, p₃, p₄])
          (by linarith only [p₂, u₁, nS, c₁, c₂]) (by linarith) (by linarith only [u₁, mQ, nS, c₁, c₃, wide])).2.1
        linarith only [h₁, p₁, h, this]
      linarith only [u₁, nS, c₁, h]
    exact T₃ ⟨by linarith only [h₁, x],by linarith only [h₁, h₂, p₂, x],by linarith only [hQ, h₁, h₃, p₁, wide, x],by linarith only [p₂, u₁, nS, c₁, c₂, y],by linarith only [u₁, mQ, nS, c₁, c₃, wide, y]⟩
  rcases T with T₅|⟨T₆,T₈⟩
  · by_cases h : -(85/100*d₁) ≤ bP ∨ -(7/10*d₁) ≤ cP
    · exact good h
    rw [not_or,not_le,not_le] at h
    have s : c0 < cS+c1+253/250*d₁ := by rcases L with g|g|g <;> linarith
    exact T₅ (103/100*d₁) (by linarith only [mS, nS]) (by linarith only [p₁, p₂, p₃, p₄])
      ⟨⟨by linarith only [h₁, p₁],by linarith only [h₁, p₁],by linarith,by linarith only [hQ, h₁, h₃, p₁, wide]⟩,by linarith only [mS, c₁, s],by linarith only [mS, nS, c₁],by linarith,by linarith only [mS, mQ, c₁, c₃, wide, s]⟩
  by_cases h : -(85/100*d₁) ≤ bP ∨ -(7/10*d₁) ≤ cP
  · exact good h
  rw [not_or,not_le,not_le] at h
  rcases le_or_gt d₂ (73/50*d₁) with e|e
  · have s : c0 < cS+c2+253/250*d₂ := by
      by_contra g
      have := (Db_0213 d₂ (by linarith only [p₁, p₂]) (by linarith only [p₁, p₂, p₃, p₄])
        (by linarith) (by linarith) (by linarith only [mS, mQ, nS, c₃, wide, e])).1
      linarith only [h₂, this]
    exact T₆ (103/100*d₂) (by linarith only [p₁, p₂]) (by linarith only [p₁, p₂, p₃, p₄])
      ⟨⟨by linarith only [h₂, p₁, p₂],by linarith only [h₂, p₁, p₂],by linarith,by linarith only [hQ, h₂, h₃, p₁, wide, e]⟩,by linarith only [p₂, e, s],by linarith only [p₂, mS, c₂, e],by linarith,by linarith only [u₂, mQ, nS, c₂, c₃, wide, e]⟩
  have far : -(d₁+d₂)/2 < bP ∨ -(57/100*d₁)-51/100*d₂ < cP := by
    by_contra g
    rw [not_or,not_lt,not_lt] at g
    exact T₈ ⟨by linarith,by linarith only [hQ, o₂, o₃],by linarith,by linarith only [p₃, u₁, u₂, mQ, nS, c₂, c₃, e]⟩
  exact finish (.inr (.inr ⟨by linarith only [e],by linarith only [mS, nS, wide],far⟩))
end
end CakeNear

theorem cake_four_gift_exchange_arithmetic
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
      b s+U < b a ∧ bP+b u+U < b a ∧ bQ+b v+U < b a)
    (T : (¬ (2*(bP+b 2) ≤ b 1+b 0 ∧ 2*(bQ+b 3) ≤ b 1+b 0 ∧
            2*(cP+c 2) ≤ c 1+(cS+c 0) ∧ 2*(cQ+c 3) ≤ c 1+(cS+c 0))) ∨
      (¬ (b 1 ≤ bP+b 0 ∧ 2*b 2 ≤ b 1+(bP+b 0) ∧ 2*(bQ+b 3) ≤ b 1+(bP+b 0) ∧
            2*(cS+c 2) ≤ c 1+(cP+c 0) ∧ 2*(cQ+c 3) ≤ c 1+(cP+c 0)) ∧
       (∀ u, 0 ≤ u → u ≤ w → ¬ ((b 1 ≤ bP+b 0+u ∧ bP+b 0+9/10*u ≤ b 1 ∧
            b 2+1/10*u ≤ bP+b 0 ∧ bQ+b 3+1/10*u ≤ bP+b 0) ∧
            (c 1 ≤ cP+c 0+u ∧ cP+c 0+9/10*u ≤ c 1 ∧
            cS+c 2+1/10*u ≤ cP+c 0 ∧ cQ+c 3+1/10*u ≤ cP+c 0))) ∧
       (¬ (2*(bP+b 1) ≤ b 2+b 0 ∧ 2*(bQ+b 3) ≤ b 2+b 0 ∧
            2*(cP+c 1) ≤ c 2+(cS+c 0) ∧ 2*(cQ+c 3) ≤ c 2+(cS+c 0)) ∨
        (¬ (2*(bP+b 1) ≤ b 3+b 0 ∧ 2*(bQ+b 2) ≤ b 3+b 0 ∧
            2*(cP+c 1) ≤ c 3+(cS+c 0) ∧ 2*(cQ+c 2) ≤ c 3+(cS+c 0)) ∧
         ((∀ u, 0 ≤ u → u ≤ w → ¬ ((b 0 ≤ b 1+u ∧ b 1+9/10*u ≤ b 0 ∧
              bP+b 2+1/10*u ≤ b 1 ∧ bQ+b 3+1/10*u ≤ b 1) ∧
              (c 0 ≤ cS+c 1+u ∧ cS+c 1+9/10*u ≤ c 0 ∧
              cP+c 2+1/10*u ≤ cS+c 1 ∧ cQ+c 3+1/10*u ≤ cS+c 1))) ∨
          ((∀ u, 0 ≤ u → u ≤ w → ¬ ((b 0 ≤ b 2+u ∧ b 2+9/10*u ≤ b 0 ∧
              bP+b 1+1/10*u ≤ b 2 ∧ bQ+b 3+1/10*u ≤ b 2) ∧
              (c 0 ≤ cS+c 2+u ∧ cS+c 2+9/10*u ≤ c 0 ∧
              cP+c 1+1/10*u ≤ cS+c 2 ∧ cQ+c 3+1/10*u ≤ cS+c 2))) ∧
           ¬ (2*(bP+b 0) ≤ b 2+b 1 ∧ 2*(bQ+b 3) ≤ b 2+b 1 ∧
              2*(cP+c 0) ≤ c 2+(cS+c 1) ∧ 2*(cQ+c 3) ≤ c 2+(cS+c 1)))))))) : False :=
  CakeNear.core b c w bP bQ cS cP cQ w0 hP hQ o₁ o₂ o₃ tight U₁ U₂ D₁ D₂ T
