import AFTD.Prelude

/-!
# subsidy_mark_order_42

Topic: fair_division   Node: f605dfa56d26

Provenance: original. Related work: OP-4525, IN-2974, experiments 83179, 83371 and 83377. An extremal sequence for the two-pair mark count.

There exist functions A and B taking indices 0 through 41 to ordered pairs of goods numbered 0 through 5 and functions p and q on the same indices taking values in those six goods, and h on these indices with values 0 or 1. For every index i each pair A(i) and B(i) is written in strictly increasing order, and their four entries and p(i) and q(i) are all distinct. For every j<i, if either A(j)=A(i) or B(j)=A(i), then p(j) is one of the two entries of B(i). For all i and j, if A(j)=A(i) and p(j)=q(i) then h(j)<h(i).
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace SubsidyOrderCheck
def data : Fin 42 → (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × Fin 6 × Fin 6 × Fin 2 := ![
  ((0,1),(4,5),2,3,0),
  ((1,4),(2,5),3,0,0),
  ((0,2),(1,4),5,3,1),
  ((3,5),(0,1),2,4,0),
  ((1,4),(3,5),2,0,0),
  ((2,3),(1,4),0,5,0),
  ((0,4),(2,5),3,1,1),
  ((1,5),(0,4),3,2,1),
  ((3,4),(0,1),2,5,0),
  ((0,2),(1,5),3,4,0),
  ((4,5),(2,3),0,1,0),
  ((4,5),(0,2),3,1,0),
  ((0,3),(4,5),1,2,0),
  ((2,4),(0,3),1,5,1),
  ((3,5),(2,4),1,0,1),
  ((1,5),(3,4),2,0,0),
  ((1,2),(4,5),0,3,0),
  ((1,3),(0,2),5,4,1),
  ((0,2),(3,5),1,4,0),
  ((0,4),(1,3),5,2,0),
  ((3,5),(1,2),0,4,0),
  ((0,4),(3,5),1,2,0),
  ((2,3),(0,4),1,5,0),
  ((1,3),(4,5),0,2,0),
  ((0,5),(3,4),2,1,0),
  ((1,2),(0,4),5,3,0),
  ((2,4),(1,5),3,0,0),
  ((3,4),(0,2),1,5,0),
  ((2,4),(1,3),5,0,0),
  ((2,5),(3,4),1,0,1),
  ((0,1),(2,4),5,3,0),
  ((2,5),(1,3),0,4,0),
  ((0,1),(2,5),4,3,0),
  ((2,3),(0,1),4,5,0),
  ((0,5),(2,3),4,1,0),
  ((1,2),(0,5),4,3,0),
  ((0,5),(2,4),3,1,0),
  ((1,3),(0,5),4,2,0),
  ((0,3),(1,2),5,4,1),
  ((3,4),(1,2),0,5,0),
  ((1,5),(2,3),4,0,0),
  ((0,3),(1,5),4,2,0)]
end SubsidyOrderCheck

theorem subsidy_mark_order_42 :
    ∃ (A B : Fin 42 → Fin 6 × Fin 6) (p q : Fin 42 → Fin 6) (h : Fin 42 → Fin 2),
    ∀ i, (A i).1 < (A i).2 ∧ (B i).1 < (B i).2 ∧
      [(A i).1,(A i).2,(B i).1,(B i).2,p i,q i].Nodup ∧
      ∀ j, (j < i → A j = A i ∨ B j = A i → p j = (B i).1 ∨ p j = (B i).2) ∧
        (A j = A i → p j = q i → h j < h i) := by
  refine ⟨fun i => (SubsidyOrderCheck.data i).1, fun i => (SubsidyOrderCheck.data i).2.1,
    fun i => (SubsidyOrderCheck.data i).2.2.1, fun i => (SubsidyOrderCheck.data i).2.2.2.1,
    fun i => (SubsidyOrderCheck.data i).2.2.2.2, ?_⟩
  decide +kernel
