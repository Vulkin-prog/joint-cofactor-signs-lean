module

public import JointCofactors.BasisData
public import JointCofactors.Mesh

/-! # Combining the three contributions to the operator norm -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem channel_cost {μ C z v : ℝ} {n : ℕ} (hμ : 0≤μ) (hz : 0≤z) (hz' : z≤1)
    (hn : n*μ≤4) (hc : C≤9*z) (hv : v≤μ*z) :
    4*C*(5*μ)+2*n*((localConstant+1)*μ*z)^2 + v ≤ channelConstant * μ * z := by
  have hx : 2*n*((localConstant+1)*μ*z)^2 ≤ 8*(localConstant+1)^2 * μ * z := calc
    _ = 2*(n*μ)*(localConstant+1)^2*μ*z*z := by ring
    _ ≤ 2*4*(localConstant+1)^2*μ*z*1 := by gcongr
    _ = _ := by ring
  unfold channelConstant
  linarith [mul_le_mul_of_nonneg_right hc hμ]

theorem large_part (hB : 1≤B) (hL : 0<log (B^1000)) (ht : log (B^1000) ≤ √B)
    (hμ : 1/B^3≤δ/d.totient)
    (hb : ∀ a : (ZMod d)ˣ, ∀ x y δ : ℝ, 3*theta B/4≤x → x≤y → y≤4 → y-x≤δ →
      |cell (primes B) rate (ell B) (residue d) a x y| ≤ allowance B δ d) :
    signedBound (primes B) rate (ell B) (residue d) (theta B) δ
      ((localConstant+1)*(δ/d.totient)*decay B) := by
  intro a x y hx hxy hy hl
  have hp : 0<B := by linarith
  exact (hb a x y δ (by linarith [show 0<theta B by unfold theta;positivity]) hxy hy hl).trans
    (mesh_allowance hB hL ht hμ)

theorem positive_part (hB : 1≤B) (hμ : 1/B^3≤δ/d.totient)
    (hb : ∀ a : (ZMod d)ˣ, ∀ x y δ : ℝ, 1/4≤x → x≤y → y≤4 → y-x≤δ →
      unsignedCell (primes B) rate (ell B) (residue d) a x y ≤ 4*(δ/d.totient) + 1/B^80) :
    positiveBound (primes B) rate (ell B) (residue d) δ (5*(δ/d.totient)) := by
  intro a x y hx hxy hy hl
  have hp : 0<B := by linarith
  have hμ' := le_trans (by positivity) hμ
  have he := (residual hB hμ).trans (mul_le_of_le_one_right hμ' (decay_range hB).2)
  linarith [hb a x y δ hx hxy hy hl]

end
end JointCofactors
end
