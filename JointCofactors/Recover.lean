module

public import JointCofactors.Optimal
public import Mathlib.Data.Nat.ModEq

/-! # Full observation on a finite dyad -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section


variable {V w q a b : ℕ}

theorem label_le (h : V<w*q) (ha : V<a) (hb : b≤2*V)
    (hwa : w∣a) (hqa : q∣a-1) (hwb : w∣b) (hqb : q∣b-1) : b≤a := by
  by_contra! hh
  have hc : w.Coprime q :=
    Nat.Coprime.of_dvd hwa hqa ((Nat.coprime_self_sub_left (by omega : 1≤a)).mpr
      (Nat.coprime_one_left _)).symm
  have hd : q∣b-a := by
    rw [show b-a=(b-1)-(a-1) by omega]
    exact Nat.dvd_sub hqb hqa
  have he := Nat.le_of_dvd (show 0<b-a by omega)
    (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hwb hwa) hd)
  omega

/-- Exact reconstruction from two labels. No primality, or independent
coprimality hypothesis, is necessary. -/
theorem identify (h : V<w*q) (ha : a∈Ioc V (2*V)) (hb : b∈Ioc V (2*V))
    (hwa : w∣a) (hqa : q∣a-1) (hwb : w∣b) (hqb : q∣b-1) : a=b :=
  le_antisymm (label_le h (mem_Ioc.mp hb).1 (mem_Ioc.mp ha).2 hwb hqb hwa hqa)
    (label_le h (mem_Ioc.mp ha).1 (mem_Ioc.mp hb).2 hwa hqa hwb hqb)

/-- For any nonempty observed cell that fixes the sign pair, its
conditional variation against the uniform law is three quarters. -/
theorem point_distance (s : Fin 4) :
    ((∑ t : Fin 4, |(if s=t then (1:ℝ) else 0)-1/4|)/2)=3/4 := by
  fin_cases s <;> norm_num [Fin.sum_univ_succ]

/-- Exact labels have variation three quarters for any prior on the
dyad, once the two moduli cover its length at each sampled point. -/
theorem exact_labels (V : ℕ) (E : Finset ℕ) (w q : ℕ → ℕ) (s : ℕ → Fin 4)
    (prior : ℕ → ℝ) (hprior : ∑ a∈E,prior a=1)
    (he : ∀ a∈E, a∈Ioc V (2*V) ∧ V<w a*q a ∧ w a∣a ∧ q a∣a-1) :
    ∃ decode : ℕ → ℕ → Fin 4, (∀ a∈E,decode (w a) (q a)=s a) ∧
      (∑ a∈E, prior a * ((∑ t : Fin 4, |(if decode (w a) (q a)=t then (1:ℝ) else 0)-1/4|)/2)) = 3/4 := by
  let decode (u v : ℕ) := if h : ∃ a∈E,w a=u ∧ q a=v then s h.choose else 0
  refine ⟨decode,?_,by simp only [point_distance,←sum_mul,hprior,one_mul]⟩
  intro a ha
  have hx : ∃ b∈E,w b=w a ∧ q b=q a := ⟨a,ha,rfl,rfl⟩
  rw [show decode (w a) (q a) = s hx.choose by simp [decode,hx]]
  obtain ⟨hb,h₁,h₂⟩ := hx.choose_spec
  obtain ⟨h₃,_,h₄,h₅⟩ := he _ hb
  rw [h₁] at h₄
  rw [h₂] at h₅
  obtain ⟨h₆,h₇,h₈,h₉⟩ := he a ha
  exact congrArg s (identify h₇ h₃ h₆ h₄ h₅ h₈ h₉)

end
end JointCofactors
end
