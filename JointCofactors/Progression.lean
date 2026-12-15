module

public import JointCofactors.BasisData
public import JointCofactors.AbelError
public import JointCofactors.SiteUniform

/-! # The single arithmetic input and its precise range -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem residue_cast (hd : 0<d) (hp : p.Prime) (hp' : d<p) :
    ↑(residue d p)=(p:ZMod d) := by
  have hu := (ZMod.isUnit_iff_coprime p d).mpr
    (hp.coprime_iff_not_dvd.mpr fun h => hp'.not_ge (Nat.le_of_dvd hd h))
  rw [residue,dite_eq_left hu,hu.unit_spec]

/-- The estimate is simultaneous over all levels up to the parameter and
all real endpoints starting at the exponential of its square root. -/
theorem sw_range (H : swInput) :
    ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B → ∀ a : (ZMod d)ˣ,
    ∀ X : ℝ,exp (√B) ≤ X →
    |partialSum (primeIn (a:ZMod d)) X - X*(d.totient:ℝ)⁻¹| ≤ 1/B^104 * X := by
  obtain ⟨K,hK,hs⟩ := H
  obtain ⟨L,hL⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop K,
    (tendsto_exp_atTop.comp tendsto_sqrt_atTop).eventually (eventually_ge_atTop L)]
    with B hB hK' h
  intro d hd hd' a X hX
  let : NeZero d := ⟨hd.ne'⟩
  have hB' : 0<B := by linarith
  have hX' := (exp_pos _).trans_le hX
  have ht := log_le_log (exp_pos _) hX
  rw [log_exp] at ht
  have hq : B ≤ (log X)^2 := by
    simpa [sq_sqrt hB'.le] using pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [←div_eq_mul_inv]
  apply (hL X (le_trans h hX) d a a.isUnit (hd'.trans hq)).trans
  have he : B^105 ≤ (log X)^210 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ hB'.le hq 105
  calc
    _ ≤ B*X/B^105 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hK' hX'.le) (by positivity) he
    _ = _ := by field_simp

end
end JointCofactors
end
