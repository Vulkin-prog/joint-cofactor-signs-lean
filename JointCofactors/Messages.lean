module

public import JointCofactors.BasisData
public import JointCofactors.Optimal

/-! # An exact loss for finite message kernels -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {α β γ : Type} {W : Finset α} {M : Finset β} {K : Finset γ}
  {m : α → β → ℝ} {v : α → ℝ}

theorem total_score (hm : reports W M m) (v : α → ℝ) :
    ∑ b∈M,reported W m v b = ∑ w∈W,v w := by
  unfold reported
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [←sum_mul,hm.2 w hw,one_mul]

theorem score_defect (hm : reports W M m) (v : α → ℝ) {b : β} (hb : b∈M) :
    reported W m (fun w => |v w|) b - |reported W m v b| =
      2 * min (reported W m (fun w => max (v w) 0) b)
        (reported W m (fun w => max (-v w) 0) b) := by
  let p := fun w => max (v w) 0
  let q := fun w => max (-v w) 0
  have h₁ : reported W m v b = reported W m p b - reported W m q b := by
    unfold reported
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    rw [←mul_sub]
    dsimp [p,q]
    congr 1
    grind
  have h₂ : reported W m (fun w => |v w|) b = reported W m p b + reported W m q b := by
    unfold reported
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rw [←mul_add]
    dsimp [p,q]
    congr 1
    rw [abs_eq_max_neg]
    grind
  have hp : 0≤reported W m p b := sum_nonneg fun w hw =>
    mul_nonneg (hm.1 w hw b hb) (le_max_right _ _)
  rw [h₁,h₂]
  change _=2*min (reported W m p b) (reported W m q b)
  rw [abs_eq_max_neg]
  grind

/-- Twice the smaller mass of the positive and negative scores is lost
in each message. This quantifies the possible equality cases of the
one-bit principle in Theorem 6.2. -/
theorem loss (hm : reports W M m) (v : α → ℝ) :
    (∑ w∈W, |v w|) - (∑ b∈M, |reported W m v b|) =
      2 * ∑ b∈M,min (reported W m (fun w => max (v w) 0) b)
        (reported W m (fun w => max (-v w) 0) b) := by
  rw [←total_score hm (fun w => |v w|),←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ hb => score_defect hm v hb

theorem bit_reports (W : Finset α) (v : α → ℝ) : reports W univ (oneBit v) := by
  constructor
  · intros;unfold oneBit;split <;> simp
  · intro w _
    simp [oneBit]

theorem one_bit (W : Finset α) (v : α → ℝ) :
    ∑ b : Bool,|reported W (oneBit v) v b| = ∑ w∈W, |v w| := by
  have he := loss (bit_reports W v) v
  have hp : reported W (oneBit v) (fun w => max (v w) 0) false=0 := by
    apply sum_eq_zero
    intro w _
    simp only [oneBit,decide_eq_false_iff_not,not_lt]
    split <;> grind
  have hn : reported W (oneBit v) (fun w => max (-v w) 0) true=0 := by
    apply sum_eq_zero
    intro w _
    simp only [oneBit,decide_eq_true_eq]
    split <;> grind
  have hu (f : α → ℝ) (b : Bool) :
      0≤reported W (oneBit v) (fun w => max (f w) 0) b :=
    sum_nonneg fun w hw => mul_nonneg ((bit_reports W v).1 w hw b (mem_univ _)) (le_max_right _ _)
  have hh := hu (fun w => -v w) false
  rw [Fintype.sum_bool,Fintype.sum_bool,hp,hn,min_eq_right (hu v true),min_eq_left hh] at he
  rw [Fintype.sum_bool]
  linarith

end
end JointCofactors
end
