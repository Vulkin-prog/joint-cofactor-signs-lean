module

public import JointCofactors.BasisData
public import JointCofactors.Comparison
public import JointCofactors.Unsigned

/-! # Quadratic bounds on a family of output cells -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}
variable {ι : Type} {I : Finset ι} {a : ι → G} {x y h : ι → ℝ}

omit [CommGroup G] in
theorem test_nn (a u : G) (x y t : ℝ) : 0≤test a u x y t := by
  unfold test
  split <;> simp

omit [CommGroup G] in
theorem grid_point (hl : layout I a x y δ) (h : ι → ℝ) (t : ℝ) (u : G) :
    (grid I a x y h t u)^2 ≤ grid I a x y (fun i => (h i)^2) t u ∧
    grid I a x y (fun i => (h i)^2) t u ≤ (∑ i ∈ I,(h i)^2) := by
  have hh (i) (_ : i∈I) := test_nn (a i) u (x i) (y i) t
  constructor
  · apply (sum_sq_le_sum_mul_sum_of_sq_le_mul I hh
      (g:=fun i => (h i)^2*test (a i) u (x i) (y i) t)
      (fun i hi => mul_nonneg (sq_nonneg _) (hh i hi)) ?_).trans
    · apply mul_le_of_le_one_left _ (hl.2 t u)
      exact sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hh i hi)
    intro i _
    exact le_of_eq (by ring)
  · apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (sq_nonneg _)
    unfold test
    split <;> simp

omit [CommGroup G] in
theorem grid_sup (hl : layout I a x y δ) (h : ι → ℝ) :
    ∀ t u, |grid I a x y h t u| ≤ √(∑ i ∈ I,(h i)^2) := by
  intro t u
  rw [←sqrt_sq_eq_abs]
  exact sqrt_le_sqrt ((grid_point hl h t u).1.trans (grid_point hl h t u).2)

theorem truncation (a b u : G) (x y t v θ : ℝ) :
    (if θ<v then test a (b*u) x y (t+v) else 0) =
      test (a/b) u (max (x-t) θ) (y-t) v := by
  simp only [test,eq_div_iff_mul_eq',max_lt_iff,sub_lt_iff_lt_add,le_sub_iff_add_le,
    add_comm v t]
  split_ifs <;> grind

theorem backwards (z : ℕ → ℝ) (w : ℕ → G) (t : ℝ) (b : G) (a : G) (x y θ : ℝ) :
    mean P r (fun S => if θ<loc z S then
      test a (b*label w S) x y (t+loc z S) else 0) =
      unsignedCell P r z w (a/b) (max (x-t) θ) (y-t) := by
  simp only [mean,truncation,unsignedCell]

end
end JointCofactors
end
