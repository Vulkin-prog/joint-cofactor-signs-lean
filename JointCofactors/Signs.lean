module

public import JointCofactors.MaskCost
public import JointCofactors.Word

/-! # Sign inversion and a quotient character on two cofactor labels -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


open scoped ComplexConjugate

theorem sign_selector (s t : ℝ) (hs : |s|=1) (ht : |t|=1) :
    (if s=t then (1:ℂ) else 0) = (1+(s:ℂ)*t)/2 := by
  rcases eq_or_eq_neg_of_abs_eq hs with h|h <;>
    rcases eq_or_eq_neg_of_abs_eq ht with g|g <;> norm_num [h,g]

/-- Test all four pairs with a common complex weight by three moments. -/
theorem four_signs {α : Type} (W : Finset α) (A : α → ℂ) (s t : α → ℝ)
    (hs : ∀ w ∈ W, |s w|=1) (ht : ∀ w ∈ W, |t w|=1)
    (u v : ℝ) (hu : |u|=1) (hv : |v|=1) :
    4*(∑ w∈W,A w*((if s w=u ∧ t w=v then (1:ℂ) else 0)-1/4)) =
      (u:ℂ)*(∑ w∈W,A w*s w)+(v:ℂ)*(∑ w∈W,A w*t w)+
      (u:ℂ)*v*(∑ w∈W,A w*s w*t w) := by
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  have h : (if s w=u ∧ t w=v then (1:ℂ) else 0) =
      (if s w=u then (1:ℂ) else 0)*(if t w=v then (1:ℂ) else 0) := by
    split_ifs <;> simp_all
  rw [h,sign_selector _ _ (hs w hw) hu,sign_selector _ _ (ht w hw) hv]
  ring

/-- Exact absorption of the two prime-label characters. -/
theorem quotient {χ : ℕ → ℂ} (hχ : unitary χ) {w t q m : ℕ}
    (hw : 0<w) (ht : 0<t) (hq : 0<q) (hm : 0<m) :
    χ t*conj (χ m)=χ (w*t)*conj (χ (q*m))*χ q*conj (χ w) := by
  rw [hχ.1 _ _ hw ht,hχ.1 _ _ hq hm,map_mul]
  symm
  calc
    _ = conj (χ w)*χ w*(conj (χ q)*χ q)*(χ t*conj (χ m)) := by ring
    _ = _ := by rw [hχ.2 _ hw,hχ.2 _ hq,one_mul,one_mul]

end
end JointCofactors
end
