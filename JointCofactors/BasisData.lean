module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.LinearCombination

/-!
# Disclosing cofactor signs and cancelling a signed product law

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace JointCofactors
@[expose] public section
variable {α β γ ι Ω G : Type} [CommGroup G]

/-- Inclusion probabilities on a finite set. -/
def admissible (P : Finset ℕ) (r : ℕ → ℝ) := ∀ p ∈ P,0 ≤ r p ∧ r p ≤ 1

/-- Independent site probability multiplied by the sign to the size of the set. -/
def atom (P : Finset ℕ) (r : ℕ → ℝ) (s : ℝ) (S : Finset ℕ) :=
  (∏ p ∈ S,s*r p) * ∏ p ∈ P \ S,(1-r p)

/-- Additive log coordinate of the retained product. -/
def loc (z : ℕ → ℝ) (S : Finset ℕ) := ∑ p ∈ S,z p

/-- The signed distribution function includes the upper endpoint. -/
def cdf (P : Finset ℕ) (r z : ℕ → ℝ) (s x : ℝ) :=
  ∑ S ∈ P.powerset,atom P r s S * if loc z S ≤ x then 1 else 0

/-- Continuous primitive, with a corner at each atom. -/
def hinge (P : Finset ℕ) (r z : ℕ → ℝ) (s x : ℝ) :=
  ∑ S ∈ P.powerset,atom P r s S * max (x-loc z S) 0

/-- The cumulative size-biased intensity, including the endpoint. -/
def weight (P : Finset ℕ) (r z : ℕ → ℝ) (x : ℝ) :=
  ∑ p ∈ P,z p*r p*(if z p ≤ x then 1 else 0)

/-- A single error budget for the discrepancy and the largest atom. -/
def uniform (P : Finset ℕ) (r z : ℕ → ℝ) (D : ℝ) :=
  admissible P r ∧ (∀ p ∈ P,0 ≤ z p) ∧ 0<D ∧
  ∃ ε : ℝ,0≤ε ∧ (∀ p ∈ P,r p ≤ ε) ∧ ∀ x : ℝ,0 ≤ x → x ≤ 4 →
    |weight P r z x - x/4| + 8*ε ≤ D

/-- Product of the group labels carried by selected primes. -/
def label (w : ℕ → G) (S : Finset ℕ) := ∏ p ∈ S,w p

/-- Indicator of a half-open logarithmic cell with a group label. -/
def test (a b : G) (x y t : ℝ) : ℝ := if x<t ∧ t≤y ∧ b=a then 1 else 0

/-- Signed probability of the partial cell. -/
def cell (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :=
  ∑ S ∈ P.powerset,atom P r (-1) S*test a (label w S) x y (loc z S)

/-- The same cell with the log of the full product inserted. -/
def markedCell (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :=
  ∑ S ∈ P.powerset,atom P r (-1) S*(loc z S*test a (label w S) x y (loc z S))

/-- Continuous primitive of the cell mass as the upper endpoint varies. -/
def cellHinge (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :=
  ∑ S ∈ P.powerset, (if x<loc z S ∧ label w S=a then atom P r (-1) S else 0)*max (y-loc z S) 0

/-- Single-atom mass on a logarithmic interval with a group label. -/
def primeCell (Q : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :=
  ∑ p ∈ Q,z p*r p*test a (w p) x y (z p)

/-- Weighted large-jump discrepancy. At negative x the main term is zero. -/
def balanced (Q : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (η c E : ℝ) :=
  ∀ a : G,∀ x : ℝ,x≤4 →
    |(∑ p ∈ Q,z p*r p*(if z p≤x ∧ w p=a then 1 else 0)) - c*max (x-η) 0| ≤ E

/-- Jumps at which only the prime distribution in the group is used. -/
def large (P : Finset ℕ) (z : ℕ → ℝ) (η : ℝ) := P.filter fun p => η<z p

/-- Error per insertion, prior to division by the cell location. -/
def price (D t δ ε E c : ℝ) :=
  8*ε+2*E+c*(36*D^((1:ℝ)/2)/t^((1:ℝ)/4)*δ)

/-- The logarithmic prime weight. -/
def primeWeight (p : ℕ) := log p / p

/-- A telescoping majorant for the contribution of higher powers. -/
def potential (n : ℕ) := (log n+2)/(n:ℝ)

/-- The independent comparison includes a prime in each exclusive
product with probability one quarter of its site probability. -/
def rate (p : ℕ) : ℝ := 1/(4*(p:ℝ))

/-- Rescaled logarithm of an integer. -/
def ell (B : ℝ) (p : ℕ) : ℝ := log p/B

/-- Prime support of the independent law. -/
def primes (B : ℝ) := ⌊exp (4*B)⌋₊.primesLE \ ⌊B^1000⌋₊.primesLE

/-- Discrepancy allowed for the full support of the prime law. -/
def budget (B : ℝ) := 2*log (B^1000)/B

/-- Arithmetic partial sum on the closed range from zero to the floor of a real number. -/
def partialSum (f : ℕ → ℝ) (X : ℝ) := ∑ p ∈ Icc 0 ⌊X⌋₊,f p

/-- Reciprocal-weighted sum on a half-open interval. -/
def segment (f : ℕ → ℝ) (X Y : ℝ) := ∑ p ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊,(p:ℝ)⁻¹*f p

/-- A unit label on primes above the modulus. The fallback is immaterial. -/
def residue (d p : ℕ) : (ZMod d)ˣ :=
  if h : IsUnit (p:ZMod d) then h.unit else 1

/-- Logarithmic weight of a prime in one residue class. -/
def primeIn {d : ℕ} (a : ZMod d) (p : ℕ) : ℝ :=
  if p.Prime ∧ (p:ZMod d)=a then log p else 0

/-- Classical Siegel–Walfisz at just the two exponents used below.
The optional external build supplies a proof of this proposition. -/
def swInput : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d] (a : ZMod d),
    IsUnit a → (d:ℝ) ≤ (log X)^2 →
    |partialSum (primeIn a) X-X/(d.totient:ℝ)| ≤ K*X/(log X)^210

/-- Large-mark threshold in the logarithmic variable. -/
def cutoff (B : ℝ) := √B/B

/-- Main coefficient of a single reduced residue class. -/
def density (d : ℕ) := 1/(4*(d.totient:ℝ))

/-- The lower endpoint in Appendix B. -/
def theta (B : ℝ) := 1/B^((1:ℝ)/10)

/-- Ratio of maximum log scale to the logarithm of the small prime cutoff. -/
def R (B : ℝ) := B/log (B^1000)

/-- Use an explicit fixed multiple. Uniformity includes singletons. -/
def localConstant : ℝ := 9*2^((1:ℝ)/2)*4^((5:ℝ)/4)

/-- Uniform bound including an absolute remainder. -/
def allowance (B δ : ℝ) (d : ℕ) :=
  localConstant * (δ/d.totient) / (R B)^((1:ℝ)/2) / (theta B)^((5:ℝ)/4) + 1/B^80

/-- The mass with sign, at an arbitrary interval of logarithmic sizes. -/
def signedMass (B : ℝ) {d : ℕ} (a : (ZMod d)ˣ) (J : Set ℝ) :=
  ∑ S ∈ (primes B).powerset,atom (primes B) rate (-1) S *
    (if loc (ell B) S ∈ J ∧ label (residue d) S=a then (1:ℝ) else 0)

/-- The integer represented by a set of distinct primes. -/
def product (S : Finset ℕ) := ∏ p ∈ S,p

/-- Signed mass of the exclusive prime product using Mathlib's Liouville function. -/
def exclusive (B : ℝ) {d : ℕ} (a : (ZMod d)ˣ) (J : Set ℝ) :=
  ∑ S ∈ (primes B).powerset,atom (primes B) rate 1 S *
    (ArithmeticFunction.liouville (product S):ℝ) *
    (if Real.log (product S)/B ∈ J ∧ (product S:ZMod d)=(a:ZMod d) then (1:ℝ) else 0)

/-- The uniform estimate requested in Appendix B, allowing arbitrary widths
and the larger upper endpoint 4. -/
def signedLocal : Prop :=
  ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B → ∀ a : (ZMod d)ˣ,
  ∀ δ : ℝ, 0≤δ → ∀ J : Set ℝ, J.OrdConnected → J ⊆ Set.Icc (theta B) 4 →
    (∀ x ∈ J,∀ y ∈ J,y-x≤δ) → |exclusive B a J| ≤ allowance B δ d

/-- Positive probability of a half-open cell. -/
def unsignedCell (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :=
  ∑ S ∈ P.powerset,atom P r 1 S*test a (label w S) x y (loc z S)

/-- Independent product expectation over all subsets. -/
def mean (P : Finset ℕ) (r : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ S ∈ P.powerset,atom P r 1 S*f S

/-- Signed evaluation of a log and residue test. -/
def draw (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (F : ℝ → G → ℝ) :=
  ∑ S ∈ P.powerset,atom P r (-1) S * F (loc z S) (label w S)

/-- Translate both input coordinates by one marked product. -/
def move (x : ℝ) (a : G) (F : ℝ → G → ℝ) := fun y b => F (x+y) (a*b)

/-- Conditional signed test after a single fair decision. -/
def toss (x : ℝ) (a : G) (F : ℝ → G → ℝ) :=
  fun y b => (F y b - move x a F y b)/2

/-- The true positive quadratic form of the signed channel. Each prime
hits the site at rate 4r, then is retained by a fair independent split. -/
def observed (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (F : ℝ → G → ℝ) :=
  mean P (fun p => 4*r p) fun S => (draw S (fun _ => 1/2) z w F)^2

/-- The common product has the same law as each exclusive. Its sign
vanishes on squaring the conditional mean. -/
def independent (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (F : ℝ → G → ℝ) :=
  mean P r fun C => (draw P r z w (move (loc z C) (label w C) F))^2

/-- The inverse image of the step values under the log and residue map. -/
def grid (I : Finset ι) (a : ι → G) (x y h : ι → ℝ) (t : ℝ) (u : G) :=
  ∑ i ∈ I,h i*test (a i) u (x i) (y i) t

/-- An arbitrary disjoint family suffices. Endpoints of different cells
need not form a regular subdivision. -/
def layout (I : Finset ι) (a : ι → G) (x y : ι → ℝ) (δ : ℝ) :=
  (∀ i ∈ I, 1/2≤x i ∧ y i≤4 ∧ y i-x i≤δ) ∧
  ∀ t u, (∑ i ∈ I,test (a i) u (x i) (y i) t) ≤ 1

/-- Positive cell control only well away from the origin. -/
def positiveBound (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (δ U : ℝ) :=
  ∀ a : G, ∀ x y : ℝ, 1/4≤x → x≤y → y≤4 → y-x≤δ → unsignedCell P r z w a x y ≤ U

/-- Signed evaluation up to and including the exclusive threshold. -/
def low (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (θ : ℝ) (F : ℝ → G → ℝ) :=
  draw P r z w (fun t u => if t≤θ then F t u else 0)

/-- Signed evaluation above the exclusive threshold. -/
def high (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (θ : ℝ) (F : ℝ → G → ℝ) :=
  draw P r z w (fun t u => if θ<t then F t u else 0)

/-- A local signed estimate on all partial cells of bounded length. -/
def signedBound (P : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (θ δ H : ℝ) :=
  ∀ a : G, ∀ x y : ℝ, θ≤x → x≤y → y≤4 → y-x≤δ → |cell P r z w a x y| ≤ H

/-- Polynomial decay of the squared norm. -/
def decay (B : ℝ) := 1/B^((1:ℝ)/40)

/-- Explicit coefficient for the squared operator bound. -/
def channelConstant := 181 + 8*(localConstant+1)^2

/-- A bound on the squared norm, written for the adjoint applied to any real
step function. The reference mass per cell is the bandwidth divided by the
number of units. There is no restriction on the residue-constant modes. -/
def channelEstimate : Prop :=
  ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
  ∀ (ι : Type) (I : Finset ι) (a : ι → (ZMod d)ˣ) (x y : ι → ℝ) (δ : ℝ),
  1/B^3 ≤ δ/d.totient → I.card*(δ/d.totient) ≤ 4 → layout I a x y δ →
  ∀ h : ι → ℝ,
    observed (primes B) rate (ell B) (residue d) (grid I a x y h) ≤
      channelConstant * (δ/d.totient) * decay B * (∑ i ∈ I,(h i)^2)

/-- Prime factors above the cutoff, repeated with multiplicity. -/
def rough (Y : ℝ) (n : ℕ) :=
  (n.primeFactorsList.filter (fun p : ℕ => decide (Y < (p:ℝ)))).prod

/-- Complex value of the Liouville function, taken to be zero at zero. -/
def liou (n : ℕ) : ℂ := ArithmeticFunction.liouville n

/-- Multiplicativity and modulus one on the positive integers. -/
def unitary (χ : ℕ → ℂ) :=
  (∀ a b : ℕ,0<a → 0<b → χ (a*b)=χ a*χ b) ∧ ∀ n : ℕ,0<n → conj (χ n)*χ n=1

/-- Label at the divisible site. -/
def first (d i : ℕ) (χ G : ℕ → ℂ) (Y : ℝ) (n : ℕ) :=
  if d ∣ n then liou n^i*χ n*G (rough Y n) else 0

/-- Label at the next integer, with conjugate twist. -/
def second (j : ℕ) (χ H : ℕ → ℂ) (Z : ℝ) (n : ℕ) :=
  liou n^j*conj (χ n)*H (rough Z n)

/-- Numerical phase in the forward or reverse orientation. -/
def stepFactor (ζ : ι → ℂ) (e : ι × Bool) :=
  if e.2 then ζ e.1 else conj (ζ e.1)

/-- Multiplier of a path, counting all repetitions. -/
def phase (ζ : ι → ℂ) (l : List (ι × Bool)) := (l.map (stepFactor ζ)).prod

/-- Contribution at a state including all vertex restrictions. -/
def word (l : List (ι × Bool)) (F : ι × Bool → Ω → ℂ) (V : Ω → ℂ) (x : Ω) :=
  V x * (l.map (fun e => F e x)).prod

/-- Numerical marking of the edge function. -/
def marked (ζ : ι → ℂ) (F : ι × Bool → Ω → ℂ) (e : ι × Bool) (x : Ω) :=
  stepFactor ζ e * F e x

/-- A product over either band, with multiplicity. -/
def polynomialMask (s t : ℂ) (l : List ℂ) := (l.map (fun x => s+t*x)).prod

/-- Difference of two bounded masks divided by two. -/
def oddPart (s : ℂ) (l : List ℂ) :=
  (polynomialMask s (2/3) l-polynomialMask s (-2/3) l)/2

/-- A fair binary digit represented by a real sign. -/
def bit (b : Bool) : ℝ := if b then 1 else -1

/-- The sign with a positive choice at zero. -/
def orient (x : ℝ) : ℝ := if 0≤x then 1 else -1

/-- Sum of a specified sequence of signs. -/
def walk {k : ℕ} (e : Fin k → Bool) := ∑ j,bit (e j)

/-- Sum of absolute displacements over the whole sign cube. -/
def walkMass (k : ℕ) := ∑ e : Fin k → Bool, |walk e|

/-- Correlation with the majority mark, summed over the sign cube. -/
def influence {k : ℕ} (j : Fin k) := ∑ e : Fin k → Bool,orient (walk e)*bit (e j)

/-- Expected displacement of the simple symmetric walk after k steps. -/
def displacement (k : ℕ) := walkMass k / 2^k

/-- Flip each coordinate with a negative row entry. -/
def reflect (v : Fin k → ℝ) (e : Fin k → Bool) (i : Fin k) :=
  if 0≤v i then e i else !(e i)

/-- Majority sign after the coordinate changes. -/
def rowMark (v : Fin k → ℝ) (e : Fin k → Bool) :=
  orient (walk (reflect v e))

/-- Evaluation of a row against a sign vector. -/
def probe (v : Fin k → ℝ) (e : Fin k → Bool) := ∑ j,bit (e j)*v j

/-- Real sign tests. Complex tests of modulus at most one in the source
supply this hypothesis by restriction. -/
def signBound (W : Finset α) (v : α → Fin k → ℝ) (D : ℝ) :=
  ∀ e : Fin k → Bool, ∀ f : α → ℝ, (∀ w ∈ W, |f w|=1) →
    |∑ w ∈ W,f w*probe (v w) e|≤D

/-- A row of the complete matrix of real signs. -/
def allSigns {k : ℕ} (e : Fin k → Bool) (j : Fin k) := bit (e j)

/-- Finite stochastic reporting rule. -/
def reports (W : Finset α) (M : Finset β) (m : α → β → ℝ) :=
  (∀ w∈W,∀ b∈M,0≤m w b) ∧ (∀ w∈W,∑ b∈M,m w b=1)

/-- The mass-weighted score in one message. -/
def reported (W : Finset α) (m : α → β → ℝ) (v : α → ℝ) (b : β) :=
  ∑ w∈W,m w b*v w

/-- The positive score is reported separately from all other scores. -/
def oneBit (v : α → ℝ) (w : α) (b : Bool) : ℝ :=
  if decide (0<v w)=b then 1 else 0

end
end JointCofactors
end
