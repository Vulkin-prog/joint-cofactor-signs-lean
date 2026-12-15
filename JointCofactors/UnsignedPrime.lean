module

public import JointCofactors.UnsignedBound
public import JointCofactors.Price

/-! # Uniform positive cell mass for the large part of a pair -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem unsigned_prime (H : swInput) : ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    ∀ a : (ZMod d)ˣ, ∀ x y δ : ℝ, 1/4≤x → x≤y → y≤4 → y-x≤δ →
    unsignedCell (primes B) rate (ell B) (residue d) a x y ≤ 4*(δ/d.totient) + 1/B^80 := by
  filter_upwards [levels H,scales,eventually_ge_atTop (40+4^250),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_ge_atTop 4)]
    with B hb hs hC ht'
  intro d hd hd' a x y δ hx hxy hy hl
  obtain ⟨hB,hL,hD,hη⟩ := hs
  have hu := site_uniform hB hL
  have hp : 0<B := by linarith
  have h₀ : 0<cutoff B := by unfold cutoff;positivity
  have hθ : theta B ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) ht'
  have ht : cutoff B ≤ 1/16 := by linarith
  have h' : 2*budget B ≤ cutoff B := by
    unfold budget cutoff
    field_simp
    linarith
  have he := hb (by linarith) d hd hd'
  apply (unsigned_iteration hu (by linarith) ht h' (by positivity : 0≤1/B^1000)
    (fun _ hh => (small_rate hB hh).2) (by positivity) (by unfold density;positivity) he
    250 a (by push_cast;linarith) hxy hy hl).trans
  have hpos : 0<theta B := by unfold theta;positivity
  have hm : theta B/4 ≤ 1/16 := by linarith
  have hd' : 0<theta B/4 := by positivity
  have ho := div_le_div_of_nonneg_left
    (show 0≤8*(1/B^1000)+2*(1/B^100) by positivity) hd' hm
  have hi := pow_le_pow_left₀ (by positivity : 0 ≤ cutoff B/(1/16))
    (div_le_div_of_nonneg_left h₀.le hd' hm) 250
  unfold density
  have hmain : (1/(4*(d.totient:ℝ))*δ)/(1/16) = 4*(δ/d.totient) := by ring
  linarith [negligible hB hC]

end
end JointCofactors
end
