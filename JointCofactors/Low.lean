module

public import JointCofactors.BasisData
public import JointCofactors.Paired

/-! # A one-sided Cauchy bound for a small exclusive product -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}
variable {ι : Type} {I : Finset ι} {a : ι → G} {x y h : ι → ℝ}

theorem mean_sum (P : Finset ℕ) (r : ℕ → ℝ) (I : Finset ι) (h : ι → ℝ)
    (f : ι → Finset ℕ → ℝ) :
    mean P r (fun S => ∑ i ∈ I,h i*f i S) = ∑ i ∈ I,h i*mean P r (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem mean_pair (hr : admissible P r) (hz : ∀ p∈P,0≤z p) (hu : 0≤U)
    (hb : positiveBound P r z w δ U) (hl : layout I a x y δ) (h : ι → ℝ) :
    mean P r (fun C => mean P r fun S =>
      grid I a x y (fun i => (h i)^2) (loc z C+loc z S) (label w C*label w S))
      ≤ 2*U*(∑ i ∈ I,(h i)^2) := by
  simp only [grid,mean_sum]
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm (2*U)]
  exact mul_le_mul_of_nonneg_left
    (paired_cell hr hz hu hb _ (hl.1 i hi).1 (hl.1 i hi).2.1 (hl.1 i hi).2.2) (sq_nonneg _)

theorem low_point (hr : admissible P r) (hl : layout I a x y δ) (h : ι → ℝ) (θ t : ℝ) (b : G) :
    (low P r z w θ (move t b (grid I a x y h)))^2 ≤
      cdf P r z 1 θ * mean P r (fun S =>
        grid I a x y (fun i => (h i)^2) (t+loc z S) (b*label w S)) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun S hs => mul_nonneg (atom_nn hr hs) (by split <;> simp)
  · exact fun S hs => mul_nonneg (atom_nn hr hs)
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (test_nn _ _ _ _ _))
  intro S hS
  have he : (atom P r (-1) S)^2=(atom P r 1 S)^2 := by
    rw [←sq_abs (atom _ _ (-1) _), atom_abs hr (by norm_num) hS]
  have hh := (grid_point hl h (t+loc z S) (b*label w S)).1
  dsimp only [move]
  rw [mul_pow,he]
  split
  · rw [mul_one,←mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  · ring_nf
    exact le_rfl

theorem low_mass (hr : admissible P r) (hz : ∀ p∈P,0≤z p) (hu : 0≤U)
    (hb : positiveBound P r z w δ U) (hl : layout I a x y δ) (h : ι → ℝ) (θ : ℝ) :
    mean P r (fun C => (low P r z w θ (move (loc z C) (label w C) (grid I a x y h)))^2)
      ≤ cdf P r z 1 θ * (2*U*(∑ i ∈ I,(h i)^2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mean_pair hr hz hu hb hl h)
    (cdf_range hr z θ).1)
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro C hC
  rw [mul_left_comm (cdf _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (low_point hr hl h θ _ _) (atom_nn hr hC)

end
end JointCofactors
end
