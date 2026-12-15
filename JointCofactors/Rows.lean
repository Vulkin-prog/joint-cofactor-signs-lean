module

public import JointCofactors.BasisData
public import JointCofactors.Factor

/-! # An exact real sign test for a row of disclosed errors -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {k : ℕ} {α : Type} {D N : ℝ}

theorem reflect_twice (v : Fin k → ℝ) : Function.Involutive (reflect v) := by
  intro e
  funext i
  by_cases h : 0≤v i <;> simp [reflect,h]

theorem reflected (v : Fin k → ℝ) (e : Fin k → Bool) (i : Fin k) :
    bit (e i)*v i = bit (reflect v e i)*|v i| := by
  by_cases h : 0≤v i
  · simp [reflect,h,abs_of_nonneg h]
  · cases he : e i <;> simp [reflect,h,he,bit,abs_of_neg (not_le.mp h)]

theorem row_exact (v : Fin k → ℝ) (i : Fin k) :
    (∑ e : Fin k → Bool,rowMark v e*probe v e) = influence i*(∑ j,|v j|) := by
  let s := (reflect_twice v).toPerm
  calc
    _ = ∑ e : Fin k → Bool,orient (walk e) * ∑ j,bit (e j)*|v j| := by
      apply Fintype.sum_equiv s
      intro e
      simp only [rowMark,probe]
      congr 1
      exact sum_congr rfl fun j _ => reflected v e j
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [exchangeable i j,influence,sum_mul]
      simp only [mul_assoc]

theorem matrix_mass (W : Finset α) (v : α → Fin k → ℝ) (hd : signBound W v D) (i : Fin k) :
    influence i*(∑ w ∈ W,∑ j,|v w j|) ≤ 2^k*D := by
  rw [mul_sum]
  simp_rw [←row_exact _ i]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e : Fin k → Bool,D := sum_le_sum fun e _ =>
      (le_abs_self _).trans (hd e (fun w => rowMark (v w) e) (fun _ _ => orient_abs _))
    _ = _ := by simp

/-- The exact finite alphabet factor in the row argument of Theorem 1.2. -/
theorem disclosure (W : Finset α) (v : α → Fin k → ℝ) (hk : 0<k) (hd : signBound W v D) :
    (∑ w ∈ W,∑ j,|v w j|) ≤ k / displacement k * D := by
  let i : Fin k := ⟨0,hk⟩
  have hp := walk_positive hk
  have hm : displacement k=(k:ℝ)*influence i/2^k := by rw [displacement,total_influence]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,hm,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (matrix_mass W v hd i) (Nat.cast_nonneg (α:=ℝ) k)]

end
end JointCofactors
end
