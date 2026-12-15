module

public import JointCofactors.Insert

/-! # The insertion error is bounded by the mass in the same prefix -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


variable {P : Finset ℕ} {r z : ℕ → ℝ} {s x ε : ℝ}
  {f : Finset ℕ → ℝ} {g : ℕ → Finset ℕ → ℝ}

/-- Retaining the unsigned prefix on the right is important near zero. -/
theorem repeat_bound (hr : admissible P r) (hs : |s|=1) (hz : ∀ p ∈ P,0 ≤ z p)
    (he : ∀ p ∈ P,r p ≤ ε) (hε : 0≤ε)
    (hg : ∀ p ∈ P,∀ S ∈ P.powerset,p ∉ S → f (insert p S)=g p S)
    (hf : ∀ S ∈ P.powerset, |f S| ≤ if loc z S ≤ x then 1 else 0)
    (hb : ∀ p ∈ P,∀ S ∈ P.powerset, |g p S| ≤ if loc z S ≤ x then 1 else 0) :
    |(∑ S ∈ P.powerset, atom P r s S*(loc z S*f S)) -
      s*(∑ S ∈ P.powerset, atom P r s S*(∑ p ∈ P,z p*r p*g p S))| ≤
        2*ε*x*cdf P r z 1 x := by
  rw [insertion _ _ _ hg,cdf,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  rw [abs_mul,atom_abs hr hs hS,mul_left_comm (2*ε*x)]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr hS)
  apply (abs_sum_le_sum_abs _ _).trans
  let A := if loc z S ≤ x then (1:ℝ) else 0
  have ha : 0 ≤ A := (abs_nonneg _).trans (hf S hS)
  have h (p) (hp : p ∈ S) : |z p*r p*(f S-s*g p S)| ≤ z p*(ε*(2*A)) := by
    have hu := mem_powerset.mp hS hp
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hz p hu) (hr p hu).1),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hz p hu)
    apply mul_le_mul (he p hu) _ (abs_nonneg _) hε
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,hs,one_mul,two_mul]
    exact add_le_add (hf S hS) (hb p hu S hS)
  apply (sum_le_sum h).trans
  rw [←sum_mul]
  change loc z S*(ε*(2*A)) ≤ 2*ε*x*A
  dsimp [A]
  split
  next h => nlinarith [mul_le_mul_of_nonneg_left h hε]
  simp

theorem shift_estimate {A B : Finset ℕ → ℝ} {u : ℝ}
    (hr : admissible P r) (hs : |s|=1)
    (h : ∀ S ∈ P.powerset,|A S-B S| ≤ u*(if loc z S ≤ x then 1 else 0)) :
    |(∑ S ∈ P.powerset,atom P r s S * A S) -
     ∑ S ∈ P.powerset,atom P r s S * B S| ≤ u*cdf P r z 1 x := by
  rw [←sum_sub_distrib,cdf,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  rw [←mul_sub,abs_mul,atom_abs hr hs hS,mul_left_comm u]
  exact mul_le_mul_of_nonneg_left (h S hS) (atom_nn hr hS)

end
end JointCofactors
end
