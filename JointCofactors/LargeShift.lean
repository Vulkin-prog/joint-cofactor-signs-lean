module

public import JointCofactors.Rough

/-! # Arbitrary fixed shifts in the paired substitution -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

open scoped ComplexConjugate
variable {a b c m u v j k n i d : ℕ} {χ G H : ℕ → ℂ} {Y Z : ℝ}

/-- With shift d the amplified lag is the original lag times d. -/
theorem scaled_forward (hc : 0<c) (h : a=b+k*c) (hu : a*m+d=c*u) (hv : b*m+d=c*v) :
    b*u+k*d=a*v := by
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    _ = b*(c*u)+k*c*d := by ring
    _ = a*(b*m+d) := by rw [←hu,h];ring
    _ = _ := by rw [hv];ring

/-- The inverse only requires the selected denominator to exceed the shift. -/
theorem scaled_inverse (ha : 0<a) (hc : d<c) (hu : 0<u)
    (h : a=b+k*c) (hk : a.Coprime k) (he : b*u+k*d=a*v) :
    ∃! m : ℕ, 0<m ∧ a*m+d=c*u ∧ b*m+d=c*v := by
  have h₁ : d<c*u := lt_of_lt_of_le hc (Nat.le_mul_of_pos_right _ hu)
  have hs : a*u=a*v+k*(c*u-d) := by
    rw [←he,Nat.mul_sub,h,add_mul,mul_assoc k c u]
    have ht := Nat.mul_le_mul_left k h₁.le
    omega
  have hd : a ∣ k*(c*u-d) := by
    have h₀ : a ∣ a*v+k*(c*u-d) := hs ▸ (dvd_mul_right a u)
    exact (Nat.dvd_add_iff_right (dvd_mul_right a v)).mpr h₀
  obtain ⟨m,hm⟩ := hk.dvd_of_dvd_mul_left hd
  have h₂ : a*m+d=c*u := by omega
  have h₃ : b*m+d=c*v := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      _ = b*(a*m)+a*d := by ring
      _ = b*(a*m+d)+k*c*d := by rw [h];ring
      _ = c*(b*u+k*d) := by rw [h₂];ring
      _ = _ := by rw [he];ring
  have h₄ : 0<m := Nat.pos_of_ne_zero fun h₅ => by simp [h₅] at h₂;omega
  exact ⟨m,⟨h₄,h₂,h₃⟩,fun n hn => Nat.eq_of_mul_eq_mul_left ha (by linarith [hn.2.1])⟩

end
end JointCofactors
end
