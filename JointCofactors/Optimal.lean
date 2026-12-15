module

public import JointCofactors.BasisData
public import JointCofactors.Rows

/-! # Optimality and conversion to total variation of sign pairs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {k : ℕ} {α : Type} {D N : ℝ}

theorem allSigns_probe (e b : Fin k → Bool) :
    probe (allSigns e) b = walk (reflect (allSigns b) e) := by
  unfold probe walk
  apply sum_congr rfl
  intro j _
  simpa only [allSigns,bit_abs,mul_one,mul_comm] using reflected (allSigns b) e j

theorem allSigns_bound (k : ℕ) : signBound univ (@allSigns k) (walkMass k) := by
  intro b f hf
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_of_eq
  apply Fintype.sum_equiv (reflect_twice (allSigns b)).toPerm
  intro e
  rw [abs_mul,hf e (mem_univ _),one_mul,allSigns_probe]
  rfl

/-- For tests by real signs, the complete sign matrix attains the
alphabet constant. This is sharpness for the matrix inequality. -/
theorem exact_factor (hk : 0<k) :
    ∃ (v : (Fin k → Bool) → Fin k → ℝ) (D : ℝ), 0<D ∧ signBound univ v D ∧
      (∑ e,∑ i,|v e i|) = (k:ℝ) / displacement k * D := by
  have hp := walk_positive hk
  have hm : 0 < walkMass k := by
    rw [displacement,lt_div_iff₀ (by positivity),zero_mul] at hp
    exact hp
  refine ⟨allSigns,walkMass k,hm,allSigns_bound k,?_⟩
  simp only [allSigns,bit_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Fintype.card_fun,Fintype.card_bool,displacement]
  push_cast
  field_simp

/-- Sum four separate errors and divide by twice the actual population.
The matrix rows can use either of the two prime labels. -/
theorem variation (W : Finset α) (v : Fin 4 → α → Fin k → ℝ) (hk : 0<k)
    (hd : ∀ s, signBound W (v s) D) (hN : 0<N) :
    (∑ s,∑ w ∈ W,∑ j,|v s w j|)/(2*N) ≤ 2*(k / displacement k)*D/N := by
  have h : (∑ s,∑ w ∈ W,∑ j,|v s w j|) ≤ ∑ _ : Fin 4,(k / displacement k)*D :=
    sum_le_sum fun s _ => disclosure W (v s) hk (hd s)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  field_simp
  exact h.trans_eq (by ring)

end
end JointCofactors
end
