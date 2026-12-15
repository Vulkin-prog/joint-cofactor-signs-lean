module

public import JointCofactors.BasisData
public import JointCofactors.Narrow
public import JointCofactors.Iteration

/-! # The exclusive prime set and its logarithmic distribution -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem mem_primes (hB : 1 ≤ B) :
    p ∈ primes B ↔ p.Prime ∧ B^1000 < (p : ℝ) ∧ ell B p ≤ 4 := by
  have h : 0<B := by linarith
  simp only [primes,Finset.mem_sdiff,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le,
    Nat.le_floor_iff (show 0≤B^1000 by positivity)]
  by_cases hp : p.Prime
  · have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    simp [hp,ell,div_le_iff₀ h,log_le_iff_le_exp ht,and_comm]
  · simp [hp]

theorem small_rate (hB : 1≤B) (hp : p∈primes B) :
    0≤rate p ∧ rate p ≤ 1/B^1000 := by
  have h := ((mem_primes hB).mp hp).2.1
  have ht : 0<B := by linarith
  exact ⟨by unfold rate;positivity,one_div_le_one_div_of_le (by positivity) (by linarith)⟩

theorem truncated (hB : 1≤B) (hx : x≤4) :
    (primes B).filter (fun p => ell B p ≤ x) =
      ⌊exp (x*B)⌋₊.primesLE \ ⌊B^1000⌋₊.primesLE := by
  have h : 0<B := by linarith
  ext p
  simp only [mem_filter,mem_primes hB,Finset.mem_sdiff,Nat.mem_primesLE,
    Nat.le_floor_iff (exp_pos _).le,Nat.le_floor_iff (show 0≤B^1000 by positivity)]
  by_cases hp : p.Prime
  · have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have hh : ell B p ≤ x ↔ (p:ℝ)≤exp (x*B) := by
      rw [ell,div_le_iff₀ h,log_le_iff_le_exp ht]
    simp only [hp,true_and,and_true,not_le]
    grind
  · simp [hp]

theorem prime_cdf (hB : 1≤B) (hx : x≤4) :
    weight (primes B) rate (ell B) x =
      (∑ p ∈ ⌊exp (x*B)⌋₊.primesLE \ ⌊B^1000⌋₊.primesLE,primeWeight p)/(4*B) := by
  rw [←truncated hB hx,sum_filter,sum_div]
  apply sum_congr rfl
  intro p _
  unfold primeWeight rate
  split <;> simp [ell];ring

end
end JointCofactors
end
