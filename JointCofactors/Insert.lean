module

public import JointCofactors.Site

/-! # A finite insertion formula with the repeated-prime term kept explicit -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


variable {P : Finset ℕ} {r z : ℕ → ℝ} {s x ε : ℝ} {p : ℕ}
  {f : Finset ℕ → ℝ} {g : ℕ → Finset ℕ → ℝ}

theorem swap_prime (hp : p ∈ P) (r : ℕ → ℝ) (s : ℝ)
    (hg : ∀ S ∈ P.powerset,p ∉ S → f (insert p S)=g p S) :
    (∑ S ∈ P.powerset,if p ∈ S then atom P r s S*f S else 0) -
     s*r p*(∑ S ∈ P.powerset,atom P r s S*g p S) =
      ∑ S ∈ P.powerset,if p ∈ S then atom P r s S*r p*(f S-s*g p S) else 0 := by
  let T := P.erase p
  have ht : p ∉ T := notMem_erase _ _
  have he : insert p T=P := insert_erase hp
  have h (u : Finset ℕ → ℝ) : ∑ S ∈ P.powerset,u S =
      ∑ S ∈ T.powerset,u S + ∑ S ∈ T.powerset,u (insert p S) := by
    simpa only [he] using sum_powerset_insert ht u
  rw [h,h (fun S => atom P r s S*g p S),h (fun S => if p ∈ S then
    atom P r s S*r p*(f S-s*g p S) else 0)]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  have hm : p ∉ S := fun h => ht (mem_powerset.mp hS h)
  have hi : S ∈ P.powerset := mem_powerset.mpr ((mem_powerset.mp hS).trans (erase_subset _ _))
  simp only [ite_eq_right hm,mem_insert_self,↓reduceIte,zero_add,hg S hi hm]
  linear_combination g p S * atom_switch hp hm r s

/-- The error of adding an independent jump instead of marking a present
factor is an exact diagonal sum. The added jump may repeat a prime. -/
theorem insertion (r z : ℕ → ℝ) (s : ℝ)
    (hg : ∀ p ∈ P,∀ S ∈ P.powerset,p ∉ S → f (insert p S)=g p S) :
    (∑ S ∈ P.powerset, atom P r s S * (loc z S*f S)) -
      s*(∑ S ∈ P.powerset, atom P r s S*(∑ p ∈ P,z p*r p*g p S)) =
      ∑ S ∈ P.powerset, atom P r s S*(∑ p ∈ S,z p*r p*(f S-s*g p S)) := by
  have h := sum_congr (s₁:=P) (s₂:=P) rfl (fun p hp =>
    congrArg (fun t : ℝ => z p*t) (swap_prime hp r s (hg p hp)))
  conv_lhs at h => arg 2; ext; rw [mul_sub]
  simp only [mul_sum] at h
  rw [sum_sub_distrib] at h
  rw [sum_comm,sum_comm (s:=P) (t:=P.powerset),sum_comm (s:=P) (t:=P.powerset)] at h
  rw [mul_sum,←sum_sub_distrib]
  apply Eq.trans _ (Eq.trans h _)
  · rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro S hS
    simp only [mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hS),
      loc,mul_sum,sum_mul]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  apply sum_congr rfl
  intro S hS
  simp only [mul_ite,mul_zero,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hS),mul_sum]
  apply sum_congr rfl
  intros
  ring

end
end JointCofactors
end
