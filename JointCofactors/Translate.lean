module

public import JointCofactors.BasisData
public import JointCofactors.Interval

/-! # Translating the cell and its group coordinate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ}

/-- Translate the interval by a prime, or integrate first with respect to the prime. -/
theorem translates (P Q : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    ∑ p ∈ Q,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p) =
      ∑ S ∈ P.powerset,atom P r (-1) S*primeCell Q r z w (a/label w S)
        (x-loc z S) (y-loc z S) := by
  simp only [cell,primeCell,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro p _
  rw [mul_left_comm]
  simp only [test,eq_div_iff_mul_eq',sub_lt_iff_lt_add,le_sub_iff_add_le,
    add_comm (loc z S),mul_comm (label w S)]

/-- One marked jump, with an explicit adjustment for the possibility of coincidence. -/
theorem mark_cell (hr : admissible P r) (hz : ∀ p ∈ P,0≤z p)
    (he : ∀ p ∈ P,r p ≤ ε) (hε : 0≤ε) (hy : 0≤y) (ht : y≤4) (w : ℕ → G) (a : G) (x : ℝ) :
    |markedCell P r z w a x y +
        ∑ p ∈ P,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p)| ≤ 8*ε := by
  let f (S : Finset ℕ) := test a (label w S) x y (loc z S)
  let g (p : ℕ) (S : Finset ℕ) :=
    test (a/label w S) (w p) (x-loc z S) (y-loc z S) (z p)
  have hi (p) (_ : p∈P) (S) (_ : S∈P.powerset) (h : p∉S) : f (insert p S)=g p S := by
    simp only [f,g,label,loc,prod_insert h,sum_insert h,test,sub_lt_iff_lt_add,
      le_sub_iff_add_le,eq_div_iff_mul_eq']
  have hg (p) (hp : p∈P) (S) (_ : S∈P.powerset) :
      |g p S| ≤ if loc z S ≤ y then 1 else 0 := by
    dsimp [g]
    apply (test_bound _ _ _ _ _).trans
    split_ifs <;> linarith [hz p hp]
  have h := repeat_bound (s:=-1) hr (by norm_num) hz he hε hi (fun S _ => test_bound _ _ _ _ _) hg
  rw [neg_one_mul,sub_neg_eq_add] at h
  rw [translates]
  apply h.trans
  apply (mul_le_of_le_one_right (by positivity) (cdf_range hr z y).2).trans
  nlinarith

end
end JointCofactors
end
