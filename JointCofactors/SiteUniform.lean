module

public import JointCofactors.BasisData
public import JointCofactors.Primes

/-! # Uniform discrepancy from effective Mertens estimates -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem le_power (hB : 1≤B) : B ≤ B^1000 :=
  le_self_pow₀ hB (by decide)

theorem primes_mono (h : X≤Y) : ⌊X⌋₊.primesLE ⊆ ⌊Y⌋₊.primesLE := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.floor_mono h),h₂⟩

theorem site_uniform (hB : 1 ≤ B) (hL : 10≤log (B^1000)) :
    uniform (primes B) rate (ell B) (budget B) := by
  have h : 0<B := by linarith
  have he := hB.trans (le_power hB)
  have h₀ : 0 < B^1000 := by positivity
  have hl : 0 < log (B^1000) := by linarith
  refine ⟨fun p hp => ⟨(small_rate hB hp).1,(small_rate hB hp).2.trans
      ((div_le_self (by norm_num) he))⟩,
    fun p _ => div_nonneg (log_natCast_nonneg _) h.le,by unfold budget;positivity,
    1/B^1000,by positivity,fun p hp => (small_rate hB hp).2,?_⟩
  intro x hx hx'
  have hε : 8*(1/B^1000) ≤ log (B^1000)/B := calc
    _ ≤ 8*(1/B) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h (le_power hB))
      (by norm_num)
    _ ≤ _ := by rw [←mul_div_assoc,mul_one];gcongr;linarith
  rw [prime_cdf hB hx']
  have hg : 1≤exp (x*B) := one_le_exp (mul_nonneg hx h.le)
  have hu := mertens_effective hg
  rw [log_exp] at hu
  have hv := mertens_effective he
  have hb : |(∑ p ∈ ⌊exp (x*B)⌋₊.primesLE \ ⌊B^1000⌋₊.primesLE,primeWeight p)/(4*B)-x/4|
      ≤ log (B^1000)/B := by
    rcases le_total (B^1000) (exp (x*B)) with ht|ht
    · rw [sum_sdiff_eq_sub (primes_mono ht),abs_le]
      rw [mul_comm x B] at hu ⊢
      constructor <;> field_simp <;> linarith [hu.1,hu.2,hv.1,hv.2,
        log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    · rw [sdiff_eq_empty_iff_subset.mpr (primes_mono ht),sum_empty,zero_div,zero_sub,abs_neg,
        abs_of_nonneg (by positivity),div_le_div_iff₀ (by norm_num) h]
      have hm := log_le_log (exp_pos _) ht
      rw [log_exp] at hm
      linarith
  apply (add_le_add hb hε).trans
  unfold budget
  exact le_of_eq (by ring)

end
end JointCofactors
end
