module

public import JointCofactors.Positive

/-! # Cancellation in the cumulative signed law -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


variable {P : Finset ℕ} {r z : ℕ → ℝ} {s x D : ℝ}

theorem signed_hinge (hu : uniform P r z D) (hs : |s|=1) (hx : D ≤ x) (ht : x≤4) :
    s*hinge P r z (-1) x ≤ 27*D^((1:ℝ)/2)*x^((3:ℝ)/4) := by
  have hd := hu.2.2.1
  have hp := hd.trans_le hx
  let F (u : ℝ) := s*hinge P r z (-1) u + 18*D*u^((1:ℝ)/4)
  let G (u : ℝ) := s*cdf P r z (-1) u + 18*D*(1*(1/4)*u^((1:ℝ)/4-1))
  have hc : ContinuousOn F (Set.Icc D x) := by
    have hw := smooth_hinge P r z (-1)
    unfold F
    fun_prop (disch := intros;norm_num)
  have hg (u : ℝ) (h : u ∈ Set.Ico D x) : HasDerivWithinAt F (G u) (Set.Ici u) u := by
    have hv := hd.trans_le h.1
    exact ((derivative P r z (-1) u).const_mul s).add
      ((((hasDerivAt_id' u).rpow_const (Or.inl hv.ne')).const_mul (18*D)).hasDerivWithinAt)
  have he (u : ℝ) (h : u ∈ Set.Ico D x) : (u+0)*G u ≤ 3/4*F u := by
    have hv := hd.trans_le h.1
    have hr := renewal hu (s:=-1) (by norm_num) hv.le (h.2.le.trans ht)
    have hl := mul_le_mul_of_nonneg_left (lower_tail hu h.1) hd.le
    have hi {a : ℝ} : s*a ≤ |a| :=
      (le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul])
    have hj := (hi.trans hr).trans hl
    dsimp [F,G]
    rw [add_zero,Real.rpow_sub_one hv.ne']
    field_simp
    linarith
  have h₀ : F D/D^((3:ℝ)/4) ≤ 27*D^((1:ℝ)/2) := by
    rw [div_le_iff₀ (by positivity),mul_assoc,←rpow_add hd]
    have he' : D^((1:ℝ)/2+3/4)=D*D^((1:ℝ)/4) := by
      rw [show (1:ℝ)/2+3/4=1+1/4 by norm_num,rpow_add hd,rpow_one]
    rw [he']
    have h₁ : s*hinge P r z (-1) D ≤ D*(9*D^((1:ℝ)/4)) := by
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul]
      exact (hinge_bound hu.1 hu.2.1 (by norm_num) hd.le).trans
        (mul_le_mul_of_nonneg_left (lower_tail hu le_rfl) hd.le)
    dsimp [F];linarith
  have hq := power_bound hx (show 0<D+0 by linarith) hc hg he
  simp only [add_zero] at hq
  have hh := (div_le_iff₀ (by positivity : 0 < x^((3:ℝ)/4))).mp (hq.trans h₀)
  exact (le_add_of_nonneg_right (by positivity : 0≤18*D*x^((1:ℝ)/4))).trans hh

theorem cdf_drop (hu : uniform P r z D) (hx : D ≤ x) (ht : x≤4) :
    x*|cdf P r z (-1) x| ≤ 36*D^((1:ℝ)/2)*x^((3:ℝ)/4) := by
  have hd := hu.2.2.1
  have hp := hd.trans_le hx
  have hr := renewal hu (s:=-1) (by norm_num) hp.le ht
  have h₁ := signed_hinge hu (s:=1) (by norm_num) hx ht
  have h₂ := signed_hinge hu (s:=-1) (by norm_num) hx ht
  have h₃ : D*x^((1:ℝ)/4) ≤ D^((1:ℝ)/2)*x^((3:ℝ)/4) := by
    have hh := Real.rpow_le_rpow hd.le hx (by norm_num : (0:ℝ) ≤ 1/2)
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D^((1:ℝ)/2))
    rw [←rpow_add hd,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one] at hm
    apply (mul_le_mul_of_nonneg_right hm (by positivity : 0≤x^((1:ℝ)/4))).trans_eq
    rw [mul_assoc,←rpow_add hp];norm_num
  have he := hr.trans (mul_le_mul_of_nonneg_left (lower_tail hu hx) hd.le)
  rw [show x*|cdf P r z (-1) x|=|x*cdf P r z (-1) x| by rw [abs_mul,abs_of_pos hp],abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
    show 0 ≤ D^((1:ℝ)/2)*x^((3:ℝ)/4) by positivity]

/-- Signed prefix cancellation with no regularity assumption on the jump mesh. -/
theorem cancellation (hu : uniform P r z D) (hx : D ≤ x) (ht : x≤4) :
    |cdf P r z (-1) x| ≤ 36*D^((1:ℝ)/2)/x^((1:ℝ)/4) := by
  have hp := hu.2.2.1.trans_le hx
  apply le_of_mul_le_mul_left _ hp
  apply (cdf_drop hu hx ht).trans_eq
  rw [show (3:ℝ)/4=1-1/4 by norm_num,rpow_sub hp, rpow_one]
  ring

end
end JointCofactors
end
