module

public import JointCofactors.Band

/-! # A simultaneous signed kernel input for all reduced classes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem band_scalar (hB : 2≤B) (hx : x≤4) (h : √B≤x*B)
    (d : ℕ) (hs : |A-(d.totient:ℝ)⁻¹*(x*B-√B)|≤1/B^104*(2+x*B-√B)) :
    |A/(4*B)-density d*max (x-cutoff B) 0|≤1/B^100 := by
  have hp : 0<B := by linarith
  have ht : cutoff B ≤ x := (div_le_iff₀ hp).mpr h
  rw [max_eq_left (sub_nonneg.mpr ht)]
  have he : A/(4*B)-density d*(x-cutoff B) =
      (A-(d.totient:ℝ)⁻¹*(x*B-√B))/(4*B) := by
    unfold density cutoff
    simp only [div_eq_mul_inv]
    linear_combination (4:ℝ)⁻¹ * (d.totient:ℝ)⁻¹ * x * (mul_inv_cancel₀ hp.ne')
  rw [he,abs_div,abs_of_pos (by positivity : 0<4*B),div_le_iff₀ (by positivity)]
  apply hs.trans
  rw [one_div,inv_mul_le_iff₀ (by positivity),←mul_assoc,one_div,←div_eq_mul_inv]
  have ht' : 2≤ B^4 := hB.trans (le_self_pow₀ (by linarith) (by decide))
  have hr : B^104/B^100 = B^4 := by field_simp
  rw [hr]
  nlinarith [sqrt_nonneg B]

theorem levels (H : swInput) :
    ∀ᶠ B : ℝ in atTop, log (B^1000) ≤ √B →
    ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    balanced (large (primes B) (ell B) (cutoff B)) rate (ell B)
      (residue d) (cutoff B) (density d) (1/B^100) := by
  filter_upwards [sw_range H,eventually_ge_atTop 2] with B hw hB
  intro hL d hd hd' a x hx
  have hp : 0<B := by linarith
  have hb := band_identity (by linarith) hL hx hd hd' a
  have hr : |segment (primeIn (a:ZMod d)) (exp (√B)) (exp (x*B))/(4*B)
      - density d * max (x-cutoff B) 0| ≤ 1/B^100 →
      |(∑ p ∈ large (primes B) (ell B) (cutoff B),ell B p*rate p*
        (if ell B p≤x ∧ residue d p=a then 1 else 0))-density d*max (x-cutoff B) 0| ≤ 1/B^100 :=
      fun he => by rwa [hb]
  suffices hh : |segment (primeIn (a:ZMod d)) (exp (√B)) (exp (x*B))/(4*B)
      - density d * max (x-cutoff B) 0| ≤ 1/B^100 by
    convert hr hh using 1
    congr 4
    funext p
    split_ifs <;> rfl
  rcases le_total (√B) (x*B) with h|h
  · have he := abel_error (primeIn (a:ZMod d)) (exp_pos _) (exp_le_exp.mpr h)
      (fun t ht => hw d hd hd' a t ht.1)
    rw [log_exp,log_exp] at he
    exact band_scalar hB hx h d he
  · have he := Nat.floor_mono (exp_le_exp.mpr h)
    have ht : x≤cutoff B := (le_div_iff₀ hp).mpr h
    rw [segment,Ioc_eq_empty_of_le he,max_eq_right (sub_nonpos.mpr ht)]
    simp only [sum_empty,zero_div,mul_zero,sub_zero,abs_zero]
    positivity

end
end JointCofactors
end
