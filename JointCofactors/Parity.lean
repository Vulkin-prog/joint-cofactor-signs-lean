module

public import JointCofactors.Walk

/-! # An elementary two-step recurrence for the walk mass -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {k : ℕ} {α : Type} {D N : ℝ}

theorem walk_parity (e : Fin k → Bool) : ∃ z : ℤ, walk e=(k:ℝ)+2*z := by
  induction k with
  | zero => exact ⟨0,by simp [walk]⟩
  | succ k ih =>
    obtain ⟨⟨b,u⟩,rfl⟩ := (Fin.consEquiv (n:=k) fun _ => Bool).surjective e
    obtain ⟨z,h⟩ := ih u
    rw [Fin.consEquiv_apply]
    dsimp only
    rw [walk_cons,h]
    cases b
    · exact ⟨z-1,by norm_num [bit];ring⟩
    · exact ⟨z,by norm_num [bit];ring⟩

theorem step_even (e : Fin (2*k) → Bool) :
    |1+walk e| + |-1+walk e| =
      2*|walk e| + (orient (1+walk e)-orient (-1+walk e)) := by
  obtain ⟨z,h⟩ := walk_parity e
  have he : walk e≤-2 ∨ walk e=0 ∨ 2≤walk e := by
    rw [h]
    push_cast
    exact_mod_cast (show 2*(k:ℤ)+2*z≤-2 ∨ 2*(k:ℤ)+2*z=0 ∨ 2≤2*(k:ℤ)+2*z by omega)
  unfold orient
  rcases he with he|he|he
  · rw [abs_of_neg (by linarith : 1+walk e<0),abs_of_neg (by linarith : -1+walk e<0),
      abs_of_neg (by linarith : walk e<0)]
    split_ifs <;> linarith
  · norm_num [he]
  · rw [abs_of_nonneg (by linarith : 0≤1+walk e),abs_of_nonneg (by linarith : 0≤ -1+walk e),
      abs_of_nonneg (by linarith : 0≤walk e)]
    split_ifs <;> linarith

theorem step_odd (e : Fin (2*k+1) → Bool) :
    |1+walk e| + |-1+walk e| = 2*|walk e| := by
  obtain ⟨z,h⟩ := walk_parity e
  have he : walk e≤-1 ∨ 1≤walk e := by
    rw [h]
    push_cast
    exact_mod_cast (show 2*(k:ℤ)+1+2*z≤-1 ∨ 1≤2*(k:ℤ)+1+2*z by omega)
  rcases he with he|he
  · rw [abs_of_nonpos (by linarith : 1+walk e≤0),abs_of_nonpos (by linarith : -1+walk e≤0),
      abs_of_nonpos (by linarith : walk e≤0)]
    ring
  · rw [abs_of_nonneg (by linarith : 0≤1+walk e),abs_of_nonneg (by linarith : 0≤ -1+walk e),
      abs_of_nonneg (by linarith : 0≤walk e)]
    ring

theorem odd_mass (k : ℕ) : walkMass (2*k+1+1)=2*walkMass (2*k+1) := by
  unfold walkMass
  rw [split_walk,mul_sum]
  exact sum_congr rfl fun e _ => by simpa [walk_cons,bit] using step_odd e

theorem even_mass (k : ℕ) :
    (2*k:ℝ)*walkMass (2*k+1) = (2*k+1:ℝ)*2*walkMass (2*k) := by
  have h : walkMass (2*k+1) = 2*walkMass (2*k) + influence (0 : Fin (2*k+1)) := by
    unfold walkMass influence
    rw [split_walk,split_walk (k:=2*k) (f:=fun e => orient (walk e)*bit (e 0)),
      mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simpa [walk_cons,bit,sub_eq_add_neg] using step_even e
  have he := total_influence (0 : Fin (2*k+1))
  push_cast at he
  linear_combination (2*(k:ℝ)+1)*h + he

end
end JointCofactors
end
