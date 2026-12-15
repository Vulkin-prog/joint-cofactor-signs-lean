module

public import JointCofactors.BasisData
public import JointCofactors.Low

/-! # The large exclusive contribution from a single signed bound -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}
variable {ι : Type} {I : Finset ι} {a : ι → G} {x y h : ι → ℝ}

theorem draw_parts (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (θ : ℝ) (F : ℝ → G → ℝ) :
    draw P r z w F = low P r z w θ F + high P r z w θ F := by
  unfold low high draw
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  dsimp only
  split_ifs <;> grind

theorem high_formula (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (θ t : ℝ) (b : G)
    (I : Finset ι) (a : ι → G) (x y h : ι → ℝ) :
    high P r z w θ (move t b (grid I a x y h)) =
      ∑ i ∈ I,h i*cell P r z w (a i/b) (max (x i-t) θ) (y i-t) := by
  unfold high draw move grid cell
  simp only [mul_sum]
  rw [sum_comm (s:=I)]
  apply sum_congr rfl
  intro S _
  rw [show (0:ℝ)=(∑ _i ∈ I,(0:ℝ)) by simp, ←Finset.sum_ite_irrel, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←truncation]
  split <;> ring

theorem high_point (hs : signedBound P r z w θ δ H) (hH : 0≤H)
    (hl : layout I a x y δ) (h : ι → ℝ) {t : ℝ} (ht : 0≤t) (b : G) :
    (high P r z w θ (move t b (grid I a x y h)))^2 ≤
      I.card*H^2*(∑ i ∈ I,(h i)^2) := by
  rw [high_formula]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_pow,mul_comm (H^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg hH]
  rcases le_total (max (x i-t) θ) (y i-t) with h₁|h₁
  · exact hs _ _ _ (le_max_right _ _) h₁ (by linarith [(hl.1 i hi).2.1])
      (by linarith [(hl.1 i hi).2.2,le_max_left (x i-t) θ])
  · have he : cell P r z w (a i/b) (max (x i-t) θ) (y i-t)=0 := by
      apply sum_eq_zero
      intro S _
      unfold test
      split
      next hm => linarith [hm.1,hm.2.1]
      simp
    rw [he,abs_zero]
    exact hH

end
end JointCofactors
end
