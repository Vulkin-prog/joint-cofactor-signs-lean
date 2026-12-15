module

public import JointCofactors.High

/-! # A bound for the entire signed histogram channel -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}
variable {ι : Type} {I : Finset ι} {a : ι → G} {x y h : ι → ℝ}

theorem split_square (hr : admissible P r) (z : ℕ → ℝ) (w : ℕ → G) (θ : ℝ) (F : ℝ → G → ℝ) :
    independent P r z w F ≤
      2*mean P r (fun C => (low P r z w θ (move (loc z C) (label w C) F))^2) +
      2*mean P r (fun C => (high P r z w θ (move (loc z C) (label w C) F))^2) := by
  unfold independent mean
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro C hC
  dsimp only
  rw [draw_parts P r z w θ,mul_left_comm 2,mul_left_comm 2,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr hC)
  rw [←mul_add]
  exact add_sq_le

/-- The full quadratic estimate for the fair split. The low contribution
uses only an unsigned bound at fixed distance from the origin. The
remaining cells require signed bounds on translated partial intervals. -/
theorem channel (hr : admissible P (fun p => 4*r p)) (hz : ∀ p∈P,0≤z p)
    (hu : 0≤U) (hb : positiveBound P r z w δ U) (hH : 0≤H)
    (hs : signedBound P r z w θ δ H) (hl : layout I a x y δ) (h : ι → ℝ) :
    observed P r z w (grid I a x y h) ≤
      (4*cdf P r z 1 θ*U + 2*I.card*H^2 + 8*(∑ p ∈ P,(r p)^2)) * ∑ i ∈ I,(h i)^2 := by
  have hr' : admissible P r := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := hr p hp
    constructor <;> linarith
  have h₁ := split_square hr' z w θ (grid I a x y h)
  have h₂ := low_mass hr' hz hu hb hl h θ
  have h₃ := mean_le (f:=fun C => (high P r z w θ
    (move (loc z C) (label w C) (grid I a x y h)))^2) hr'
    (fun _ hC => high_point hs hH hl h (loc_nn hz hC) _)
  apply (comparison hr z w (grid_sup hl h)).trans
  rw [sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  linarith

end
end JointCofactors
end
