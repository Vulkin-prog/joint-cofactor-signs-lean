module

public import JointCofactors.BasisData
public import JointCofactors.Model

/-! # The real sign average for exactly k disclosed values -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {k : ℕ} {α : Type} {D N : ℝ}

theorem bit_abs (b : Bool) : |bit b|=1 := by cases b <;> norm_num [bit]

theorem orient_abs (x : ℝ) : |orient x|=1 := by unfold orient;split <;> simp

theorem aligned (x : ℝ) : orient x*x=|x| := by
  unfold orient
  split
  next h => rw [one_mul,abs_of_nonneg h]
  next h => rw [neg_one_mul,abs_of_neg (not_le.mp h)]

theorem exchangeable (i j : Fin k) : influence i = influence j := by
  let s := Equiv.swap i j
  let e := s.arrowCongr (Equiv.refl Bool)
  apply Fintype.sum_equiv e
  intro u
  have hw : walk (e u)=walk u := s.symm.sum_comp (fun i => bit (u i))
  have he : e u j=u i := by simp [e,s]
  rw [hw,he]

theorem total_influence (j : Fin k) : (k:ℝ)*influence j=walkMass k := by
  have h : (k:ℝ)*influence j=∑ i : Fin k,influence i := by
    simp_rw [fun i => exchangeable i j]
    simp
  rw [h]
  unfold influence
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←mul_sum]
  exact aligned (walk e)

theorem split_walk (f : (Fin (k+1) → Bool) → ℝ) :
    ∑ e,f e = ∑ e : Fin k → Bool,
      (f (Fin.cons true e)+f (Fin.cons false e)) := by
  rw [←(Fin.consEquiv (n:=k) fun _ => Bool).sum_comp f,Fintype.sum_prod_type,
    Fintype.sum_bool,sum_add_distrib]
  rfl

theorem walk_cons (e : Fin k → Bool) (b : Bool) :
    walk (Fin.cons b e : Fin (k+1) → Bool)=bit b+walk e := by
  rw [walk,Fin.sum_univ_succ]
  simp [walk]

end
end JointCofactors
end
