module

public import JointCofactors.BasisData
public import JointCofactors.Kernel

/-! # A contraction on translated partial cells -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ}

theorem short_piece (hu : uniform P r z D) (hη : 2*D≤η) (ht : η≤4)
    (hK : 0≤K) (h : ∀ p ∈ P,z p≤η →
      |cell P r z w (a/w p) (x-z p) (y-z p)|≤K) :
    |∑ p ∈ P with ¬η<z p,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p)| ≤ η*K := by
  have h₀ : weight P r z η ≤ η := by
    obtain ⟨ε,hε,_,hb⟩ := hu.2.2.2
    have he := hb η (by linarith [hu.2.2.1]) ht
    linarith [hu.2.2.1,le_abs_self (weight P r z η-η/4)]
  have hs : (∑ p ∈ P with ¬η<z p,z p*r p)=weight P r z η := by
    simp [weight,sum_filter,not_lt]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hs.trans_le h₀) hK)
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,h'⟩ := mem_filter.mp hp
  have hv := mul_nonneg (hu.2.1 p hp) (hu.1 p hp).1
  rw [abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (h p hp (not_lt.mp h')) hv

theorem long_piece (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 0≤η)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (hx : 2*t≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ) (a : G) :
    |∑ p ∈ large P z η,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p)| ≤
      2*E+c*(36*D^((1:ℝ)/2)/t^((1:ℝ)/4)*δ) := by
  have hh := difference hu ht (show t≤x-η by linarith) (sub_le_sub_right hxy η)
    (by linarith : y-η≤4)
  have hd := hu.2.2.1
  have hp := hd.trans_le ht
  rw [sub_sub_sub_cancel_right] at hh
  have hn := hh.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have he := prime_kernel hu.1 hu.2.1 hb a hxy hy
  have hv := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_mul,abs_of_nonneg hc] at hv
  linarith [mul_le_mul_of_nonneg_left hn hc]

/-- The short translated cells appear with a contracting total coefficient. -/
theorem amplitude (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 2*D≤η)
    (hε : 0≤ε) (he : ∀ p ∈ P,r p≤ε)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (hx : 2*t≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ)
    (hK : 0≤K) (h : ∀ p ∈ P,z p≤η →
      |cell P r z w (a/w p) (x-z p) (y-z p)|≤K) :
    |markedCell P r z w a x y| ≤ price D t δ ε E c + η*K := by
  have hd := hu.2.2.1
  have h₁ := mark_cell hu.1 hu.2.1 he hε (by linarith : 0≤y) hy w a x
  rw [←sum_filter_add_sum_filter_not P (fun p => η<z p)] at h₁
  have h₂ := long_piece hu ht hη (by linarith) hc hb hx hxy hy hl a
  have h₃ := short_piece hu hη' (by linarith) hK h
  unfold large at h₂
  unfold price
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end
end JointCofactors
end
