module

public import JointCofactors.Renewal

/-! # Right derivatives keep all boundary atoms -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


variable {P : Finset ℕ} {r z : ℕ → ℝ} {s x D : ℝ}

/-- The derivative from the right at a knot includes that knot. -/
theorem kink (a x : ℝ) :
    HasDerivWithinAt (fun t : ℝ => max (t-a) 0) (if a≤x then 1 else 0) (Set.Ici x) x := by
  split
  next h =>
    apply ((hasDerivAt_id' x).sub_const a).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      _ (Set.mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact max_eq_left (sub_nonneg.mpr (h.trans (Set.mem_Ici.mp hy)))
  next h =>
    apply (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      _ (Set.mem_Ici.mpr le_rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp h))] with y hy
    exact max_eq_right (sub_nonpos.mpr (le_of_lt hy))

theorem smooth_hinge (P : Finset ℕ) (r z : ℕ → ℝ) (s : ℝ) : Continuous (hinge P r z s) := by
  unfold hinge
  fun_prop

theorem derivative (P : Finset ℕ) (r z : ℕ → ℝ) (s x : ℝ) :
    HasDerivWithinAt (hinge P r z s) (cdf P r z s x) (Set.Ici x) x := by
  exact HasDerivWithinAt.fun_sum (fun S _ => (kink (loc z S) x).const_mul (atom P r s S))

variable {a b t u : ℝ} {F G : ℝ → ℝ}

/-- Right-derivative comparison for a shifted power. -/
theorem power_bound (ht : a ≤ b) (ha : 0 < a+t)
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b,HasDerivWithinAt F (G x) (Set.Ici x) x)
    (he : ∀ x ∈ Set.Ico a b,(x+t)*G x ≤ u*F x) :
    F b/(b+t)^u ≤ F a/(a+t)^u := by
  let f (x : ℝ) := F x * (x+t)^(-u)
  let g (x : ℝ) := (x+t)^(-u)/(x+t)*((x+t)*G x-u*F x)
  have hp {x : ℝ} (h : a≤x) : 0 < x+t := by linarith
  have hf : ContinuousOn f (Set.Icc a b) :=
    hc.mul ((continuous_id'.add continuous_const).continuousOn.rpow_const
      (fun _ h => Or.inl (hp h.1).ne'))
  have hg (x : ℝ) (h : x ∈ Set.Ico a b) : HasDerivWithinAt f (g x) (Set.Ici x) x := by
    have hp' := hp h.1
    have hr := ((hasDerivAt_id' x).add_const t).rpow_const
      (p:=-u) (Or.inl hp'.ne')
    convert (hd x h).mul hr.hasDerivWithinAt using 1
    dsimp [g]
    rw [rpow_sub_one hp'.ne']
    field_simp
    ring
  have hs (x : ℝ) (h : x ∈ Set.Ico a b) : g x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.rpow_nonneg (hp h.1).le _) (hp h.1).le)
      (sub_nonpos.mpr (he x h))
  have hh : f b ≤ f a := image_le_of_deriv_right_le_deriv_boundary hf hg
    (B:=fun _ => f a) le_rfl continuousOn_const (fun x _ =>
      (hasDerivAt_const x _).hasDerivWithinAt) hs ⟨ht,le_rfl⟩
  simpa only [f,Real.rpow_neg (hp ht).le,Real.rpow_neg ha.le,div_eq_mul_inv] using hh

end
end JointCofactors
end
