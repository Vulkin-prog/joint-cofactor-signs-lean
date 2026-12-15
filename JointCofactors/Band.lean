module

public import JointCofactors.Progression

/-! # Identifying the progression sum exactly, including both edges -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

theorem band_set (hB : 1≤B) (hL : log (B^1000) ≤ √B) (hx : x≤4)
    (hd : 0<d) (hd' : (d:ℝ)≤B) (a : (ZMod d)ˣ) :
    (large (primes B) (ell B) (cutoff B)).filter (fun p => ell B p ≤ x ∧ residue d p = a)
      = (Ioc ⌊exp (√B)⌋₊ ⌊exp (x*B)⌋₊).filter (fun p : ℕ => p.Prime ∧ (p:ZMod d)=a) := by
  have h : 0<B := by linarith
  have hm : B^1000 ≤ exp (√B) := (log_le_iff_le_exp (by positivity)).mp hL
  ext p
  rw [mem_filter,large,mem_filter,mem_primes hB,mem_filter,mem_Ioc,
    Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le]
  by_cases hp : p.Prime
  · have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
    have hw (ht : B^1000 < (p:ℝ)) : residue d p=a ↔ (p:ZMod d)=a := by
      have hl : d < p := by exact_mod_cast (hd'.trans (le_power hB)).trans_lt ht
      exact ⟨fun he => by rw [←residue_cast hd hp hl,he],
        fun he => Units.ext ((residue_cast hd hp hl).trans he)⟩
    have h₁ : cutoff B < ell B p ↔ exp (√B)<(p:ℝ) := by
      rw [cutoff,ell,div_lt_div_iff_of_pos_right h,lt_log_iff_exp_lt hp']
    have h₂ : ell B p≤x ↔ (p:ℝ)≤exp (x*B) := by rw [ell,div_le_iff₀ h,log_le_iff_le_exp hp']
    constructor
    · rintro ⟨⟨⟨_,ht,_⟩,hz⟩,hx',he⟩
      exact ⟨⟨h₁.mp hz,h₂.mp hx'⟩,hp,(hw ht).mp he⟩
    · rintro ⟨⟨hz,hx'⟩,_,he⟩
      exact ⟨⟨⟨hp,hm.trans_lt hz,(h₂.mpr hx').trans hx⟩,h₁.mpr hz⟩,h₂.mpr hx',
        (hw (hm.trans_lt hz)).mpr he⟩
  · simp [hp]

theorem band_identity (hB : 1≤B) (hL : log (B^1000) ≤ √B) (hx : x≤4)
    (hd : 0<d) (hd' : (d:ℝ)≤B) (a : (ZMod d)ˣ) :
    (∑ p ∈ large (primes B) (ell B) (cutoff B),ell B p*rate p*
      (if ell B p≤x ∧ residue d p=a then 1 else 0)) =
      segment (primeIn (a:ZMod d)) (exp (√B)) (exp (x*B))/(4*B) := by
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,band_set hB hL hx hd hd' a,segment,sum_div,sum_filter]
  apply sum_congr rfl
  intro p _
  unfold primeIn rate ell
  split <;> ring

end
end JointCofactors
end
