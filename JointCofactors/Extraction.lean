module

public import JointCofactors.BasisData
public import JointCofactors.Phases

/-! # Two real signs in place of a pair of Fourier filters -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section


theorem odd_nil (s : ℂ) : oddPart s []=0 := by simp [oddPart,polynomialMask]

theorem odd_single (s x : ℂ) : oddPart s [x]=2/3*x := by
  simp [oddPart,polynomialMask]
  ring

theorem odd_pair (s x y : ℂ) : oddPart s [x,y]=2/3*s*(x+y) := by
  simp [oddPart,polynomialMask]
  ring

/-- Eight bounded masks with total coefficient norm at most 27/4
extract the two marked sums when the combined degree is at most three.
Repeated entries count with their multiplicities. -/
theorem mixed_extraction (l r : List ℂ) (hd : l.length+r.length≤3) :
    l.sum*r.sum = 9/2*oddPart (1/3) l*oddPart (1/3) r -
      9/4*oddPart (-1/3) l*oddPart (-1/3) r := by
  cases l with
  | nil => simp [odd_nil]
  | cons x l =>
    cases r with
    | nil => simp [odd_nil]
    | cons y r =>
      cases l with
      | nil =>
        cases r with
        | nil => simp only [odd_single,List.sum_cons,List.sum_nil];ring
        | cons z r =>
          cases r with
          | nil => simp only [odd_single,odd_pair,List.sum_cons,List.sum_nil];ring
          | cons _ _ => simp at hd;omega
      | cons z l =>
        have hl : l=[] ∧ r=[] := by simp at hd;rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff];omega
        rw [hl.1,hl.2]
        simp only [odd_single,odd_pair,List.sum_cons,List.sum_nil]
        ring

theorem mask_bounded (s t : ℂ) (l : List ℂ) (hs : ‖s‖+‖t‖≤1)
    (hl : ∀ x∈l, ‖x‖≤1) : ‖polynomialMask s t l‖≤1 := by
  induction l with
  | nil => simp [polynomialMask]
  | cons x l ih =>
    have hh := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have h₁ : ‖s+t*x‖≤1 := calc
      _ ≤ ‖s‖+‖t*x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _)
          (hl _ List.mem_cons_self))) hs
    rw [show polynomialMask s t (x::l)=(s+t*x)*polynomialMask s t l by simp [polynomialMask],
      norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans h₁

end
end JointCofactors
end
