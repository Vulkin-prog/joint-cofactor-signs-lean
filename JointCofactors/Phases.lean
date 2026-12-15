module

public import JointCofactors.Anchors

/-! # Why exactly one sign survives amplification -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
@[expose] public section

open scoped ComplexConjugate
variable {a b c m u v j k n i d : ℕ} {χ G H : ℕ → ℂ} {Y Z : ℝ}

theorem liou_unit (hn : 0<n) (j : ℕ) : liou n^j * liou n^j = 1 := by
  rw [←mul_pow,liou_square hn,one_pow]

theorem remove_common (hχ : unitary χ) (hc : 0<c) (hu : 0<u) (hv : 0<v)
    (hz : (c:ℝ)≤Z) (H : ℕ → ℂ) (j : ℕ) :
    conj (second j χ H Z (c*u)) * second j χ H Z (c*v) =
    conj (second j χ H Z u) * second j χ H Z v := by
  rw [second_mul hχ hc hu hz,second_mul hχ hc hv hz]
  simp only [map_mul,map_pow,liou_real,starRingEnd_self_apply]
  calc
    _ = (liou c^j*liou c^j)*(conj (χ c)*χ c)*
      (conj (second j χ H Z u)*second j χ H Z v) := by ring
    _ = _ := by rw [liou_unit hc,hχ.2 _ hc,one_mul,one_mul]

/-- Moving the pair of labels past the common divisor and the opposite
anchor. No relation between the two exclusive parts is needed. -/
theorem scaled_phase (hχ : unitary χ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) (ha' : (a:ℝ)≤Z) (hb' : (b:ℝ)≤Z) (hc' : (c:ℝ)≤Z)
    (H : ℕ → ℂ) (i j : ℕ) :
    conj (liou a^i*χ a*second j χ H Z (c*u)) *
      (liou b^i*χ b*second j χ H Z (c*v)) =
      liou (a*b)^(i+j) * conj (second j χ H Z (b*u)) * second j χ H Z (a*v) := by
  rw [map_mul]
  calc
    _ = (conj (liou a^i*χ a)*(liou b^i*χ b)) *
        (conj (second j χ H Z (c*u)) * second j χ H Z (c*v)) := by ring
    _ = _ := by
      rw [remove_common hχ hc hu hv hc',second_mul hχ hb hu hb',
        second_mul hχ ha hv ha',pow_add,liou_mul,mul_pow,mul_pow]
      simp only [map_mul,map_pow,liou_real,starRingEnd_self_apply]
      symm
      calc
        _ = (liou a^j*liou a^j)*(liou b^j*liou b^j)*
            ((liou a^i*conj (χ a)*(liou b^i*χ b))*
              (conj (second j χ H Z u)*second j χ H Z v)) := by ring
        _ = _ := by rw [liou_unit ha,liou_unit hb,one_mul,one_mul]

/-- For all exponents the remaining factor is the parity of the two
coefficients to the sum of the exponents. All twists on the anchors cancel. -/
theorem paired_phase (hχ : unitary χ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) (ha' : (a:ℝ)≤Z) (hb' : (b:ℝ)≤Z) (hc' : (c:ℝ)≤Z)
    (he : a*m+1=c*u) (he' : b*m+1=c*v) (H : ℕ → ℂ) (i j : ℕ) :
    conj (liou a^i*χ a*second j χ H Z (a*m+1)) *
      (liou b^i*χ b*second j χ H Z (b*m+1)) =
      liou (a*b)^(i+j) * conj (second j χ H Z (b*u)) * second j χ H Z (a*v) := by
  rw [he,he']
  exact scaled_phase hχ ha hb hc hu hv ha' hb' hc' H i j

/-- Two signs admit an exact obstruction with the Liouville twist. -/
theorem even_obstruction (hn : 0<n) :
    liou n * liou (n+1) * (liou n * conj (liou (n+1))) = 1 := by
  rw [liou_real,mul_mul_mul_comm,liou_square hn,liou_square (by omega),one_mul]

end
end JointCofactors
end
