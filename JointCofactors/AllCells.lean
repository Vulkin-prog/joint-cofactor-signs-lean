module

public import JointCofactors.Endpoint

/-! # The full shrinking interval estimate for signed masses -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

/-- All interval conventions and arbitrary bandwidths, not only the cells
of the median mesh. No implicit constant or threshold depends on the modulus. -/
theorem all_cells (H : swInput) : ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    ∀ a : (ZMod d)ˣ, ∀ δ : ℝ, 0≤δ → ∀ J : Set ℝ, J.OrdConnected →
    J ⊆ Set.Icc (theta B) 4 → (∀ x ∈ J,∀ y ∈ J,y-x≤δ) →
    |signedMass B a J|≤allowance B δ d := by
  filter_upwards [local_half_open H,scales] with B hb hs
  intro d hd hd' a δ hδ J hJ hJ' hw
  have hp : 0<B := by linarith [hs.1]
  have hl : 0<log (B^1000) := by linarith [hs.2.1]
  have ht : 0<theta B := by unfold theta;positivity
  by_cases h : ∃ S ∈ (primes B).powerset, loc (ell B) S ∈ J
  · obtain ⟨x,hx,y,hy,hxy,he⟩ := finite_interval _ _ J hJ h
    have h₁ := hw x hx y hy
    have h₂ := (hJ' hx).1
    have hlm : Tendsto (fun u : ℝ => allowance B (δ+u) d) (𝓝[>] 0) (𝓝 (allowance B δ d)) := by
      have hc : Continuous (fun u : ℝ => allowance B (δ+u) d) := by unfold allowance;fun_prop
      simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
    apply ge_of_tendsto hlm
    filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0<theta B/4 by positivity) : Set.Iio (theta B/4) ∈ 𝓝 (0:ℝ)),
      self_mem_nhdsWithin] with u hu hu' hu''
    have hu₁ : u < theta B/4 := hu'
    have hu₂ : 0<u := hu''
    rw [cell_agrees J a hu]
    exact hb d hd hd' a _ _ _ (by linarith) (by linarith) (hJ' hy).2 (by linarith)
  · have hz : signedMass B a J = 0 := by
      push Not at h
      apply sum_eq_zero
      intro S hS
      simp [h S hS]
    rw [hz,abs_zero]
    unfold allowance R localConstant
    positivity

end
end JointCofactors
end
