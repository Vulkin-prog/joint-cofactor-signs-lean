module

public import JointCofactors.BasisData
public import JointCofactors.Parity

/-! # Uniform and exact bounds for the disclosure constant -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {k : ℕ} {α : Type} {D N : ℝ}

theorem displacement_one : displacement 1=1 := by
  unfold displacement walkMass
  rw [split_walk (k:=0)]
  norm_num [walk_cons,walk,Fin.sum_univ_succ,bit]

theorem even_displacement (k : ℕ) : displacement (2*k+1+1)=displacement (2*k+1) := by
  rw [displacement,displacement,odd_mass,pow_succ]
  ring

theorem odd_recurrence (k : ℕ) : (2*k:ℝ)*displacement (2*k+1) =
    (2*k+1:ℝ)*displacement (2*k) := by
  rw [displacement,displacement,pow_succ]
  field_simp
  linarith [even_mass k]

theorem positive_displacement (k : ℕ) : 0 ≤ displacement k := by
  unfold displacement walkMass
  positivity

theorem odd_lower (k : ℕ) : (k:ℝ)+1 ≤ (displacement (2*k+1))^2 := by
  induction k with
  | zero => norm_num [displacement_one]
  | succ k ih =>
    have hr := odd_recurrence (k+1)
    rw [show 2*(k+1)=2*k+1+1 by omega,even_displacement] at hr
    rw [show 2*(k+1)=2*k+1+1 by omega]
    push_cast at hr ⊢
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(2*((k:ℝ)+1))^2 by positivity)
    rw [←mul_pow,hr,mul_pow _ (displacement _) ]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem walk_lower (k : ℕ) : (k:ℝ)/2 ≤ (displacement k)^2 := by
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨m,rfl⟩ := he
    cases m with
    | zero => simp [sq_nonneg]
    | succ m =>
      rw [show m+1+(m+1)=2*m+1+1 by omega,even_displacement]
      push_cast
      linarith [odd_lower m]
  · obtain ⟨m,rfl⟩ := ho
    push_cast
    linarith [odd_lower m]

theorem walk_positive (hk : 0<k) : 0<displacement k := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr hk
  exact (positive_displacement _).lt_of_ne (fun h => by
    have hh := walk_lower k
    rw [←h] at hh
    linarith)

/-- The optimal factor for the real sign test is bounded by the
square root of twice the alphabet size. Equality occurs for two letters. -/
theorem factor_bound (hk : 0<k) : (k:ℝ)/displacement k ≤ √(2*k:ℝ) := by
  have hp := walk_positive hk
  rw [←sq_le_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt (by positivity),
    div_pow,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (walk_lower k) (Nat.cast_nonneg (α:=ℝ) k)]

end
end JointCofactors
end
