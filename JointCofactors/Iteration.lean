module

public import JointCofactors.OneStep

/-! # An estimate independent of the order of the residue group -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ}

/-- The error from small marks decays geometrically, even for partial cells
and arbitrary finite or infinite commutative groups. -/
theorem iteration (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 2*D≤η)
    (hε : 0≤ε) (he : ∀ p ∈ P,r p≤ε) (hE : 0≤E)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (n : ℕ) (a : G) (hx : 2*t+n*η≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ) :
    |cell P r z w a x y| ≤ price D t δ ε E c/t + (η/t)^n := by
  have hd := hu.2.2.1
  have hp := hd.trans_le ht
  have ha : 0 < η := by linarith
  have hl' : 0 ≤ δ := by linarith
  have hz : 0 ≤ price D t δ ε E c := by unfold price; positivity
  induction n generalizing a x y with
  | zero =>
    simpa only [pow_zero] using (cell_le_one hu.1 z w a x y).trans
      (le_add_of_nonneg_left (div_nonneg hz hp.le))
  | succ n ih =>
    push_cast at hx
    have h₂ : 2*t ≤ x := by linarith [show 0 ≤ ((n:ℝ)+1)*η by positivity]
    let A := price D t δ ε E c
    let H := (η/t)^n
    have hA : 0 ≤ A := hz
    have hH : 0 ≤ H := by unfold H;positivity
    have hK : 0 ≤ A/t + H := by positivity
    have hm (v : ℝ) (hv : x≤v) (hv' : v≤y) :
        |markedCell P r z w a x v| ≤ A + η*(A/t+H) := by
      apply amplitude hu ht hη hη' hε he hc hb h₂ hv (hv'.trans hy) (by linarith) hK
      intro p h₁ h₃
      apply ih
      · linarith
      · linarith
      · linarith [hu.2.1 p h₁]
      · linarith
    have hpos : 0 < x := by linarith
    apply (unweight_cell hpos hxy hm).trans
    rw [pow_succ,div_le_iff₀ hpos]
    change A+η*(A/t+H) ≤ (A/t+H*(η/t))*x
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hη hA,mul_nonneg hH (mul_nonneg ha.le hp.le)]

end
end JointCofactors
end
