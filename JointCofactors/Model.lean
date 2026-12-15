module

public import JointCofactors.BasisData
public import JointCofactors.Average

/-! # One actual split and three independent products -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}

theorem draw_toss (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (x : ℝ) (a : G)
    (F : ℝ → G → ℝ) :
    draw P r z w (toss x a F) = (draw P r z w F-draw P r z w (move x a F))/2 := by
  simp only [draw,toss,←sum_sub_distrib,sum_div,mul_div_assoc',mul_sub]

theorem observed_insert (hp : p∉P) (r z : ℕ → ℝ) (w : ℕ → G) (F : ℝ → G → ℝ) :
    observed (insert p P) r z w F =
      (1-4*r p)*observed P r z w F + 4*r p*observed P r z w (toss (z p) (w p) F) := by
  unfold observed mean
  rw [extend hp,one_mul]
  congr 2
  apply sum_congr rfl
  intro S hS
  have ht : p∉S := fun h => hp (mem_powerset.mp hS h)
  simp only [draw_insert ht,draw_toss]
  ring

theorem move_comm (x y : ℝ) (a b : G) (F : ℝ → G → ℝ) :
    move x a (move y b F) = move y b (move x a F) := by
  funext u s
  simp only [move,add_left_comm y x,mul_left_comm b a]

theorem move_toss (x y : ℝ) (a b : G) (F : ℝ → G → ℝ) :
    move x a (toss y b F) = toss y b (move x a F) := by
  funext u s
  simp only [move,toss,add_left_comm y x,mul_left_comm b a]

theorem toss_bound {x : ℝ} {a : G} (h : ∀ y b, |F y b|≤M) :
    ∀ y b, |toss x a F y b|≤M := by
  intro y b
  rw [toss,move,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (F y b) (F (x+y) (a*b)),h y b,h (x+y) (a*b)]

end
end JointCofactors
end
