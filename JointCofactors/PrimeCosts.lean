module

public import JointCofactors.BasisData
public import JointCofactors.UnsignedPrime
public import JointCofactors.Local
public import JointCofactors.Channel

/-! # Prime costs below the mesh size -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem decay_range (hB : 1≤B) : 1/B≤decay B ∧ decay B≤1 := by
  have hp : 0<B := by linarith
  have h₁ := rpow_le_rpow_of_exponent_le hB (by norm_num : (1:ℝ)/40≤1)
  rw [rpow_one] at h₁
  exact ⟨one_div_le_one_div_of_le (by positivity) h₁,
    div_le_self zero_le_one (one_le_rpow hB (by norm_num))⟩

theorem low_cost (hB : 1≤B) (hL : 10≤log (B^1000)) (hd : budget B ≤ theta B) :
    cdf (primes B) rate (ell B) 1 (theta B) ≤ 9*decay B := by
  apply (lower_tail (site_uniform hB hL) hd).trans_eq
  have hp : 0<B := by linarith
  rw [theta,one_div,inv_rpow (by positivity),←rpow_mul hp.le,decay,one_div]
  norm_num

theorem site_rates (hB : 2≤B) : admissible (primes B) (fun p => 4*rate p) := by
  intro p hp
  have hB' : 1≤B := by linarith
  have h : 1≤(p:ℝ) := hB'.trans ((le_power hB').trans ((mem_primes hB').mp hp).2.1.le)
  dsimp only [rate]
  rw [←mul_div_assoc,div_le_iff₀ (by linarith)]
  constructor <;> first | positivity | linarith

theorem collision_cost (hB : 64≤B) (hL : 10≤log (B^1000)) :
    8*(∑ p ∈ primes B,(rate p)^2) ≤ 1/B^80 := by
  have hp : 0<B := by linarith
  have hB' : 1≤B := by linarith
  have h₀ := log_prime_sum (one_le_exp (by positivity : 0≤4*B))
  rw [log_exp] at h₀
  have he : (∑ p ∈ primes B, rate p) ≤ 8*B := by
    apply le_trans _ (h₀.trans (by linarith))
    apply le_trans (b:=∑ p ∈ primes B,primeWeight p)
    · apply sum_le_sum
      intro p h
      have ht := (mem_primes hB').mp h
      have hlog := log_le_log (by positivity) ht.2.1.le
      have h' : 0<(p:ℝ) := Nat.cast_pos.mpr ht.1.pos
      unfold rate primeWeight
      field_simp
      linarith
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hs : (∑ p ∈ primes B,(rate p)^2) ≤ 1/B^1000*(∑ p ∈ primes B,rate p) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    rw [sq]
    exact mul_le_mul_of_nonneg_right (small_rate hB' h).2 (small_rate hB' h).1
  apply (mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by norm_num : (0:ℝ)≤8)).trans
  field_simp
  norm_num
  exact hB.trans (le_self_pow₀ hB' (by decide : (919:ℕ)≠0))

end
end JointCofactors
end
