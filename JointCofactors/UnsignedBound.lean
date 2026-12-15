module

public import JointCofactors.Unsigned
public import JointCofactors.Iteration

/-! # Positive log cells in arbitrary groups -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {G : Type} [CommGroup G] {P Q : Finset ℕ} {r z : ℕ → ℝ}
  {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ}

theorem unsigned_long (hu : uniform P r z D) (hc : 0≤c)
    (hb : balanced Q r z w η c E)
    (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ) (a : G) :
    (∑ p ∈ Q,z p*r p*unsignedCell P r z w (a/w p) (x-z p) (y-z p)) ≤
      2*E+c*δ := by
  rw [unsigned_shift]
  conv_rhs => rw [←one_mul (2*E+c*δ),←atom_total P r,sum_mul]
  apply sum_le_sum
  intro S hS
  apply mul_le_mul_of_nonneg_left _ (atom_nn hu.1 hS)
  have hm := balanced_cell hb (a/label w S) (sub_le_sub_right hxy (loc z S))
    (by linarith [loc_nn hu.2.1 hS] : y-loc z S ≤4)
  have ht : max (y-loc z S-η) 0 - max (x-loc z S-η) 0 ≤ δ := by
    rw [sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith [le_max_left (x-loc z S-η) 0,le_max_right (x-loc z S-η) 0]
  linarith [(le_abs_self _).trans hm,mul_le_mul_of_nonneg_left ht hc]

theorem unsigned_short (hu : uniform P r z D) (hη : 2*D≤η) (ht : η≤4)
    (hK : 0≤K) (h : ∀ p ∈ P,z p≤η →
      unsignedCell P r z w (a/w p) (x-z p) (y-z p)≤K) :
    (∑ p ∈ P with ¬η<z p,z p*r p*unsignedCell P r z w (a/w p) (x-z p) (y-z p)) ≤ η*K := by
  have h₀ : weight P r z η ≤ η := by
    obtain ⟨ε,hε,_,hb⟩ := hu.2.2.2
    have he := hb η (by linarith [hu.2.2.1]) ht
    linarith [hu.2.2.1,le_abs_self (weight P r z η-η/4)]
  have hs : (∑ p ∈ P with ¬η<z p,z p*r p)=weight P r z η := by
    simp [weight,sum_filter,not_lt]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hs.trans_le h₀) hK)
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,h'⟩ := mem_filter.mp hp
  exact mul_le_mul_of_nonneg_left (h p hp (not_lt.mp h')) (mul_nonneg (hu.2.1 p hp) (hu.1 p hp).1)

/-- An upper bound for a positive cell requires no cancellation input. -/
theorem unsigned_iteration (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 2*D≤η)
    (hε : 0≤ε) (he : ∀ p ∈ P,r p≤ε) (hE : 0≤E)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (n : ℕ) (a : G) (hx : 2*t+n*η≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ) :
    unsignedCell P r z w a x y ≤ (8*ε+2*E+c*δ)/t + (η/t)^n := by
  have hd := hu.2.2.1
  have hp := hd.trans_le ht
  have ha : 0 < η := by linarith
  have hl' : 0 ≤ δ := by linarith
  let A := 8*ε+2*E+c*δ
  have hA : 0 ≤ A := by unfold A; positivity
  induction n generalizing a x y with
  | zero =>
    simpa only [pow_zero] using (unsigned_range hu.1 z w a x y).2.trans
      (le_add_of_nonneg_left (div_nonneg hA hp.le))
  | succ n ih =>
    push_cast at hx
    have h₂ : 2*t ≤ x := by linarith [show 0 ≤ ((n:ℝ)+1)*η by positivity]
    let H := (η/t)^n
    have hH : 0 ≤ H := by unfold H;positivity
    have hK : 0 ≤ A/t + H := by positivity
    have hsmall : ∀ p ∈ P,z p≤η →
        unsignedCell P r z w (a/w p) (x-z p) (y-z p)≤A/t+H := by
      intro p h₁ h₃
      apply ih
      · linarith
      · linarith
      · linarith [hu.2.1 p h₁]
      · linarith
    have h₁ := unsigned_mark hu.1 hu.2.1 he hε (by linarith : 0≤y) hy w a x
    rw [←sum_filter_add_sum_filter_not P (fun p => η<z p)] at h₁
    have h₃ := unsigned_short hu hη' (by linarith) hK hsmall
    have h₄ := unsigned_long hu hc hb hxy hy hl a
    unfold large at h₄
    apply le_of_mul_le_mul_right _ (show 0<x by linarith)
    rw [pow_succ,mul_comm _ x]
    apply le_trans (b:=(A+η*(A/t+H))) (by dsimp [A] at *;linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity))
    change A+η*(A/t+H) ≤ (A/t+H*(η/t))*(2*t)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hη hA,mul_nonneg hH (mul_nonneg ha.le hp.le)]

end
end JointCofactors
end
