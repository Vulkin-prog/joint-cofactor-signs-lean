module

public import JointCofactors.Model

/-! # Comparing a fair split to the independent law without a coupling -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {p : ℕ} {F : ℝ → G → ℝ} {M L H U θ δ : ℝ}

theorem jump_cost {u v b t : ℝ} (ht : 0≤t) (ht' : t≤1)
    (hu : |u|≤M) (hv : |v|≤M) (hb : |b|≤M) :
    (1-4*t)*u^2+4*t*((u-v)/2)^2 ≤
    (1-t)*((1-t)*u-t*v)^2 + t*((1-t)*v-t*b)^2 + 8*t^2*M^2 := by
  have hu' := sq_le_sq.mpr (hu.trans (le_abs_self M))
  have hv' := sq_le_sq.mpr (hv.trans (le_abs_self M))
  have hb' := sq_le_sq.mpr (hb.trans (le_abs_self M))
  have hh : -2*u*(u+v)+2*v*(v+b) ≤ 8*M^2 := by
    nlinarith [sq_nonneg (u+v),sq_nonneg (v-b)]
  have hx := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
  linarith [show 0≤t^2*(1-t)*(u+v)^2 from
    mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht')) (sq_nonneg _),
    show 0≤t^3*(v+b)^2 by positivity]

theorem comparison_step (hp : p∉P) (hr : admissible P r) (ht : 0≤r p) (ht' : r p≤1)
    (w : ℕ → G) (z : ℕ → ℝ) (h : ∀ x a, |F x a|≤M) :
    (1-4*r p)*independent P r z w F + 4*r p*independent P r z w (toss (z p) (w p) F)
      ≤ independent (insert p P) r z w F + 8*(r p)^2*M^2 := by
  unfold independent mean
  rw [extend hp,one_mul]
  conv_rhs => arg 2;rw [←one_mul (8*(r p)^2*M^2),←atom_total P r,sum_mul]
  rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro C hC
  have htC : p∉C := fun hh => hp (mem_powerset.mp hC hh)
  let U := move (loc z C) (label w C) F
  let V := move (z p) (w p) U
  let W := move (z p) (w p) V
  have he : move (loc z (insert p C)) (label w (insert p C)) F = V := by
    funext y b
    simp only [V,U,move,loc,label,prod_insert htC,sum_insert htC]
    congr 1
    · ring
    · ac_rfl
  have h₁ := draw_le (F:=U) hr z w (fun _ _ => h _ _)
  have h₂ := draw_le (F:=V) hr z w (fun _ _ => h _ _)
  have h₃ := draw_le (F:=W) hr z w (fun _ _ => h _ _)
  have hj := mul_le_mul_of_nonneg_left (jump_cost ht ht' h₁ h₂ h₃) (atom_nn hr hC)
  simp only [he,move_toss,draw_toss,draw_insert hp]
  dsimp [U,V,W] at hj
  linarith

/-- The price of replacing common and exclusive products by independent
draws is at most eight times the sum of squared exclusive intensities. -/
theorem comparison (hr : admissible P (fun p => 4*r p)) (z : ℕ → ℝ) (w : ℕ → G)
    (h : ∀ x a, |F x a|≤M) :
    observed P r z w F ≤ independent P r z w F + 8*(∑ p ∈ P,(r p)^2)*M^2 := by
  induction P using Finset.induction_on generalizing F with
  | empty => simp [observed,independent,mean,draw,label,loc,move,atom]
  | @insert p P hp ih =>
    have ht := hr p (mem_insert_self _ _)
    have hr' : admissible P (fun p => 4*r p) := fun q hq => hr q (mem_insert_of_mem hq)
    have hr'' : admissible P r := by
      intro q hq
      have hh := hr' q hq
      constructor <;> linarith [hh.1,hh.2]
    have h₁ := mul_le_mul_of_nonneg_left (ih hr' h) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left
      (ih hr' (toss_bound (x:=z p) (a:=w p) h)) ht.1
    have h₃ := comparison_step hp hr'' (by linarith [ht.1]) (by linarith [ht.2]) w z h
    rw [observed_insert hp,sum_insert hp]
    linarith

end
end JointCofactors
end
