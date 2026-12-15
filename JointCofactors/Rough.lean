module

public import JointCofactors.BasisData

/-! # Rough observations with arbitrary moving cutoffs and twists -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

open scoped ComplexConjugate
variable {a b c m u v j k n i d : ℕ} {χ G H : ℕ → ℂ} {Y Z : ℝ}

theorem liou_mul (m n : ℕ) : liou (m*n)=liou m*liou n := by
  simp only [liou,ArithmeticFunction.liouville_apply_mul,Int.cast_mul]

theorem liou_square (hn : 0<n) : liou n * liou n = 1 := by
  rw [liou,ArithmeticFunction.liouville_apply hn.ne']
  push_cast
  rw [←mul_pow]
  norm_num

theorem liou_real (n : ℕ) : conj (liou n)=liou n := by simp [liou]

theorem rough_fixed (hk : 0<k) (hn : 0<n) (hy : (k:ℝ)≤Y) :
    rough Y (k*n)=rough Y n := by
  have h : k.primeFactorsList.filter (fun p : ℕ => decide (Y < (p:ℝ))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have ht : p≤k := Nat.le_of_dvd hk ((Nat.mem_primeFactorsList hk.ne').mp hp).2
    simp [(Nat.cast_le.mpr ht).trans hy]
  unfold rough
  rw [((Nat.perm_primeFactorsList_mul hk.ne' hn.ne').filter _).prod_eq,
    List.filter_append,h,List.nil_append]

/-- The fixed divisibility condition survives every multiplier prime to it. -/
theorem first_mul (hχ : unitary χ) (hk : 0<k) (hn : 0<n) (hy : (k:ℝ)≤Y)
    (hd : d.Coprime k) (i : ℕ) (G : ℕ → ℂ) :
    first d i χ G Y (k*n)=liou k^i*χ k*first d i χ G Y n := by
  simp only [first,hd.dvd_mul_left,liou_mul,hχ.1 _ _ hk hn,mul_pow,rough_fixed hk hn hy]
  split <;> ring

theorem second_mul (hχ : unitary χ) (hk : 0<k) (hn : 0<n) (hz : (k:ℝ)≤Z)
    (j : ℕ) (H : ℕ → ℂ) :
    second j χ H Z (k*n)=liou k^j*conj (χ k)*second j χ H Z n := by
  simp only [second,liou_mul,hχ.1 _ _ hk hn,mul_pow,rough_fixed hk hn hz,map_mul]
  ring

end
end JointCofactors
end
