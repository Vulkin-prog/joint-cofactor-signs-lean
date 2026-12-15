module

public import JointCofactors.BasisData
public import JointCofactors.Interval

/-! # Site expectation and a signed split including the shift -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}

theorem mean_le {f : Finset ℕ → ℝ} (hr : admissible P r)
    (h : ∀ S ∈ P.powerset, f S ≤ M) : mean P r f ≤ M := by
  calc
    _ ≤ ∑ S ∈ P.powerset,atom P r 1 S*M :=
      sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (h S hs) (atom_nn hr hs)
    _ = M := by rw [←sum_mul,atom_total,one_mul]

theorem draw_le (hr : admissible P r) (z : ℕ → ℝ) (w : ℕ → G)
    (h : ∀ x a, |F x a|≤M) : |draw P r z w F| ≤ M := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mean_le (f:=fun S => |F (loc z S) (label w S)|) hr (fun _ _ => h _ _))
  apply sum_le_sum
  intro S hS
  rw [abs_mul,atom_abs hr (by norm_num) hS]

theorem extend {s : ℝ} (hp : p∉P) (r : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    (∑ S ∈ (insert p P).powerset,atom (insert p P) r s S*f S) =
    (1-r p)*(∑ S ∈ P.powerset,atom P r s S*f S)+s*r p*
      (∑ S ∈ P.powerset,atom P r s S*f (insert p S)) := by
  rw [sum_powerset_insert hp,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have ht : p∉S := fun h => hp (mem_powerset.mp hS h)
    have he : insert p P \ S=insert p (P \ S) := by ext q;by_cases hq : q=p <;> simp_all
    rw [atom,he,prod_insert (by simp [hp]),atom]
    ring
  · apply sum_congr rfl
    intro S hS
    have ht : p∉S := fun h => hp (mem_powerset.mp hS h)
    have he : insert p P \ insert p S=P \ S := by ext q;by_cases hq : q=p <;> simp_all
    rw [atom,he,prod_insert ht,atom]
    ring

theorem draw_insert (hp : p∉P) (r z : ℕ → ℝ) (w : ℕ → G) (F : ℝ → G → ℝ) :
    draw (insert p P) r z w F = (1-r p)*draw P r z w F -
      r p*draw P r z w (move (z p) (w p) F) := by
  unfold draw
  rw [extend hp,neg_one_mul,neg_mul,sub_eq_add_neg]
  congr 3
  apply sum_congr rfl
  intro S hS
  have ht : p∉S := fun h => hp (mem_powerset.mp hS h)
  simp only [loc,label,sum_insert ht,prod_insert ht,move]

end
end JointCofactors
end
