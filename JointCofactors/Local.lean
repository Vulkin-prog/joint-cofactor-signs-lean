module

public import JointCofactors.Price

/-! # Half-open translated cells in the signed product law -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

/-- A version with slack at the lower endpoint, used below to include
every convention at the ends of the cells. -/
theorem local_half_open (H : swInput) : ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    ∀ a : (ZMod d)ˣ, ∀ x y δ : ℝ, 3*theta B/4≤x → x≤y → y≤4 → y-x≤δ →
    |cell (primes B) rate (ell B) (residue d) a x y| ≤ allowance B δ d := by
  filter_upwards [levels H,scales,eventually_ge_atTop (40+4^250)] with B hb hs hC
  intro d hd hd' a x y δ hx hxy hy hl
  obtain ⟨hB,hL,hD,hη⟩ := hs
  have hu := site_uniform hB hL
  have hp : 0<B := by linarith
  have h₀ : 0<cutoff B := by unfold cutoff;positivity
  have ht : cutoff B ≤ theta B/4 := by linarith
  have h' : 2*budget B ≤ cutoff B := by
    unfold budget cutoff
    field_simp
    linarith
  have hp' : 0<log (B^1000) := by linarith
  have he := hb (by linarith) d hd hd'
  apply le_trans _ (allowance_price hB hC hp' d δ)
  exact iteration hu (by linarith) ht h' (by positivity) (fun _ hh => (small_rate hB hh).2)
    (by positivity) (by unfold density;positivity) he 250 a (by push_cast;linarith) hxy hy hl

end
end JointCofactors
end
