module

public import JointCofactors.BasisData
public import JointCofactors.Grid

/-! # Controlling a translated product by forcing one large coordinate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}
variable {ι : Type} {I : Finset ι} {a : ι → G} {x y h : ι → ℝ}

theorem paired_cell (hr : admissible P r) (hz : ∀ p∈P,0≤z p) (hu : 0≤U)
    (hb : positiveBound P r z w δ U) (a : G) {x y : ℝ} (hx : 1/2≤x) (hy : y≤4)
    (hxy : y-x≤δ) :
    mean P r (fun C => mean P r fun S =>
      test a (label w C*label w S) x y (loc z C+loc z S)) ≤ 2*U := by
  let f (C S : Finset ℕ) := test a (label w C*label w S) x y (loc z C+loc z S)
  let g (C S : Finset ℕ) := if 1/4<loc z S then f C S else 0
  have hg : mean P r (fun C => mean P r (g C)) ≤ U := by
    apply mean_le hr
    intro C hC
    have ht := loc_nn hz hC
    unfold g f
    rw [backwards]
    rcases le_total (max (x-loc z C) (1/4)) (y-loc z C) with h|h
    · exact hb _ _ _ (le_max_right _ _) h (by linarith)
        (by linarith [le_max_left (x-loc z C) ((1:ℝ)/4)])
    · apply le_trans _ hu
      apply sum_nonpos
      intro S _
      unfold test
      split
      next h' => linarith [h'.1,h'.2.1]
      simp
  have hg' : mean P r (fun C => mean P r fun S => g S C) ≤ U := by
    unfold mean at hg ⊢
    simp only [mul_sum] at hg ⊢
    rw [sum_comm]
    simpa only [mul_left_comm] using hg
  rw [two_mul]
  apply le_trans _ (add_le_add hg hg')
  unfold mean
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro C hC
  rw [←mul_add,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr hC)
  apply sum_le_sum
  intro S hS
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hr hS)
  have he : f S C = f C S := by unfold f;rw [mul_comm,add_comm]
  change f C S ≤ g C S + g S C
  unfold g
  rw [he]
  have hp : 0≤f C S := test_nn _ _ _ _ _
  split_ifs <;> first | linarith | unfold f test;split <;> grind

end
end JointCofactors
end
