module

public import JointCofactors.LargeShift

/-! # The exact reindexing of the two off-diagonal endpoints -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

open scoped ComplexConjugate
variable {a b c m u v j k n i d : ℕ} {χ G H : ℕ → ℂ} {Y Z : ℝ}

/-- Forward substitution for an ordered off-diagonal term. -/
theorem anchor_forward (hc : 0<c) (h : a=b+k*c) (hu : a*m+1=c*u) (hv : b*m+1=c*v) :
    b*u+k=a*v := by
  simpa using scaled_forward (d:=1) hc h hu hv

/-- Given the two endpoints, the common index is unique and positive.
Coprimality of the larger coefficient with the lag suffices. -/
theorem anchor_inverse (ha : 0<a) (hc : 1<c) (hu : 0<u)
    (h : a=b+k*c) (hk : a.Coprime k) (he : b*u+k=a*v) :
    ∃! m : ℕ, 0<m ∧ a*m+1=c*u ∧ b*m+1=c*v := by
  exact scaled_inverse ha hc hu h hk (by simpa using he)

end
end JointCofactors
end
