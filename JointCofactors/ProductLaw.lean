module

public import JointCofactors.BasisData
public import JointCofactors.AllCells

/-! # The signed estimate with the actual Liouville function -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

open ArithmeticFunction

theorem liouville_product (S : Finset ℕ) (hs : ∀ p ∈ S,p.Prime) :
    (ArithmeticFunction.liouville (product S):ℝ) = (-1:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [product,liouville_apply_one]
  | @insert p S hp ih =>
    have h := hs p (mem_insert_self _ _)
    have e : product (insert p S)=p*product S := prod_insert hp
    rw [e,liouville_apply_mul,liouville_apply h.ne_zero,cardFactors_apply_prime h,
      Int.cast_mul,ih (fun q hq => hs q (mem_insert_of_mem hq)),card_insert_of_notMem hp,pow_succ]
    push_cast
    ring

theorem label_product (S : Finset ℕ) (hd : 0<d) (hs : ∀ p ∈ S,p.Prime ∧ d<p) :
    ↑(label (residue d) S) = (product S:ZMod d) := by
  change Units.coeHom _ (∏ p ∈ S,residue d p)=_
  rw [map_prod,product,Nat.cast_prod]
  exact prod_congr rfl fun p hp => residue_cast hd (hs p hp).1 (hs p hp).2

theorem exclusive_eq (hB : 1≤B) (hd : 0<d) (hd' : (d:ℝ)≤B)
    (a : (ZMod d)ˣ) (J : Set ℝ) : exclusive B a J = signedMass B a J := by
  apply sum_congr rfl
  intro S hS
  have h (p) (hp : p∈S) := (mem_primes hB).mp (mem_powerset.mp hS hp)
  have hs (p) (hp : p∈S) : p.Prime ∧ d<p :=
    ⟨(h p hp).1,by exact_mod_cast (hd'.trans (le_power hB)).trans_lt (h p hp).2.1⟩
  have hw : (product S:ZMod d)=(a:ZMod d) ↔ label (residue d) S=a := by
    rw [←label_product S hd hs]
    exact ⟨Units.ext,fun h => by rw [h]⟩
  have hl : Real.log (product S)/B = loc (ell B) S := by
    rw [product,Nat.cast_prod,log_prod (fun p hp => Nat.cast_ne_zero.mpr (hs p hp).1.ne_zero),sum_div]
    rfl
  rw [liouville_product S (fun p hp => (hs p hp).1)]
  have ha : atom (primes B) rate 1 S * (-1:ℝ)^S.card=atom (primes B) rate (-1) S := by
    simp only [atom,one_mul,prod_mul_distrib,prod_const]
    ring
  rw [ha]
  simp only [hl,hw]

/-- All arithmetic beyond elementary Mertens is isolated in the single
progression input. An optional kernel-checked build removes this premise. -/
theorem signed_local (H : swInput) : signedLocal := by
  filter_upwards [all_cells H,eventually_ge_atTop 1] with B hb hB
  intro d hd hd' a δ hδ J hJ hJ' hw
  rw [exclusive_eq hB hd hd']
  exact hb d hd hd' a δ hδ J hJ hJ' hw

end
end JointCofactors
end
