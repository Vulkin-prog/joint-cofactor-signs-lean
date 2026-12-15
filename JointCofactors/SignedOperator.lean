module

public import JointCofactors.BasisData
public import JointCofactors.Costs

/-! # Uniform decay of the signed split operator -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section


/-- The full operator conclusion in Appendix B. The optional build removes
the prime-progression premise. -/
theorem signed_operator (H : swInput) : channelEstimate := by
  filter_upwards [scales,local_half_open H,unsigned_prime H,eventually_ge_atTop 64]
    with B hs ha hu hB
  intro d hd hd' ι I a x y δ hμ hn hl h
  obtain ⟨h₁,hL,hD,hη⟩ := hs
  have hp : 0<B := by linarith
  have hμ' : 0≤δ/d.totient := le_trans (by positivity) hμ
  have ht : 2*budget B ≤ cutoff B := by
    unfold budget cutoff
    field_simp
    linarith
  have h₀ : 0<cutoff B := by unfold cutoff;positivity
  have hc := low_cost h₁ hL (by linarith)
  have hH := large_part h₁ (by linarith) (by linarith) hμ (ha d hd hd')
  have hh := positive_part h₁ hμ (hu d hd hd')
  have hz : 0≤decay B := by unfold decay;positivity
  have hC : 0≤localConstant := by unfold localConstant;positivity
  apply (channel (site_rates (by linarith : 2≤B)) (site_uniform h₁ hL).2.1
    (by positivity) hh (by positivity) hH hl h).trans
  exact mul_le_mul_of_nonneg_right (channel_cost hμ' hz (decay_range h₁).2 hn hc
    ((collision_cost hB hL).trans (residual h₁ hμ))) (sum_nonneg fun _ _ => sq_nonneg _)

end
end JointCofactors
end
