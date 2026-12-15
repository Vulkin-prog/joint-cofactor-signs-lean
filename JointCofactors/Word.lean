module

public import JointCofactors.BasisData
public import JointCofactors.Phases

/-! # Numerical phases survive every vertex restriction -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section


open scoped ComplexConjugate
variable {ι Ω : Type} {ζ : ι → ℂ}

theorem unit_phase (h : ∀ i,‖ζ i‖=1) (l : List (ι × Bool)) :
    ‖phase ζ l‖ = 1 := by
  induction l with
  | nil => simp [phase]
  | cons e l ih =>
    rw [show phase ζ (e::l)=stepFactor ζ e*phase ζ l by simp [phase],norm_mul,ih,mul_one]
    simp [stepFactor,apply_ite (fun z : ℂ => ‖z‖),h]

/-- A pointwise factorization for a fixed word of any length. Vertex
weights or restrictions may be arbitrary functions of the state. -/
theorem word_phase (ζ : ι → ℂ) (l : List (ι × Bool))
    (F : ι × Bool → Ω → ℂ) (V : Ω → ℂ) (x : Ω) :
    word l (marked ζ F) V x = phase ζ l * word l F V x := by
  induction l with
  | nil => simp [word,phase]
  | cons e l ih =>
    have h (A : ι × Bool → Ω → ℂ) : word (e::l) A V x=A e x*word l A V x := by
      simp [word];ring
    rw [h,h,ih,marked,show phase ζ (e::l)=stepFactor ζ e*phase ζ l by simp [phase]]
    ring

/-- A single word has exactly the same cost under a finite signed law,
including a difference of two probability laws. -/
theorem marked_law (h : ∀ i,‖ζ i‖=1) (l : List (ι × Bool))
    (F : ι × Bool → Ω → ℂ) (V : Ω → ℂ) (X : Finset Ω) (P : Ω → ℂ) :
    ‖∑ x∈X,P x * word l (marked ζ F) V x‖ = ‖∑ x∈X,P x*word l F V x‖ := by
  simp_rw [word_phase,mul_left_comm (P _) (phase ζ l)]
  rw [←mul_sum,norm_mul,unit_phase h,one_mul]

/-- Recover a directed form from the two Hermitian forms on any
choice of test vectors. -/
theorem directed (z u : ℂ) :
    z=((z+u)-Complex.I*(Complex.I*z+conj Complex.I*u))/2 := by
  rw [Complex.conj_I]
  linear_combination (z-u)/2 * Complex.I_sq

theorem directed_bound (z u : ℂ) {D : ℝ} (h₁ : ‖z+u‖≤D)
    (h₂ : ‖Complex.I*z+conj Complex.I*u‖≤D) : ‖z‖≤D := by
  rw [directed z u,norm_div]
  norm_num
  have ht := norm_sub_le (z+u) (Complex.I*(Complex.I*z+conj Complex.I*u))
  rw [norm_mul,Complex.norm_I,one_mul] at ht
  norm_num at ht h₂
  linarith

end
end JointCofactors
end
