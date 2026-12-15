module

public import JointCofactors

/-! # Proofs of the advertised statements -/

open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace JointCofactors
@[expose] public section
variable {α β γ ι Ω G : Type} [CommGroup G]

/-- Second moment scale for expected absolute displacement, with the optimal uniform lower factor. -/
theorem Results.walk_lower  (k : ℕ) : (k:ℝ)/2 ≤ (displacement k)^2 :=
  JointCofactors.walk_lower k

/-- The optimal factor for the real sign test is bounded by the
square root of twice the alphabet size. Equality occurs for two letters. -/
theorem Results.factor_bound {k : ℕ} (hk : 0<k) : (k:ℝ)/displacement k ≤ √(2*k:ℝ) :=
  JointCofactors.factor_bound hk

/-- All coordinates contribute equally to the absolute displacement. -/
theorem Results.total_influence {k : ℕ} (j : Fin k) : (k:ℝ)*influence j=walkMass k :=
  JointCofactors.total_influence j

/-- A sign mark for each row gives an exact first moment identity. -/
theorem Results.row_exact {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    (∑ e : Fin k → Bool,rowMark v e*probe v e) = influence i*(∑ j,|v j|) :=
  JointCofactors.row_exact v i

/-- A bound for all rectangular sign tests controls the total absolute cell error. -/
theorem Results.matrix_mass {k : ℕ} {D : ℝ} (W : Finset α) (v : α → Fin k → ℝ) (hd : signBound W v D) (i : Fin k) :
    influence i*(∑ w ∈ W,∑ j,|v w j|) ≤ 2^k*D :=
  JointCofactors.matrix_mass W v hd i

/-- The exact finite alphabet factor in the row argument of Theorem 1.2. -/
theorem Results.disclosure {k : ℕ} {D : ℝ} (W : Finset α) (v : α → Fin k → ℝ) (hk : 0<k) (hd : signBound W v D) :
    (∑ w ∈ W,∑ j,|v w j|) ≤ k / displacement k * D :=
  JointCofactors.disclosure W v hk hd

/-- The complete sign matrix has real sign-test norm at most its walk mass. -/
theorem Results.allSigns_bound  (k : ℕ) : signBound univ (@allSigns k) (walkMass k) :=
  JointCofactors.allSigns_bound k

/-- For tests by real signs, the complete sign matrix attains the
alphabet constant. This is sharpness for the matrix inequality. -/
theorem Results.exact_factor {k : ℕ} (hk : 0<k) :
    ∃ (v : (Fin k → Bool) → Fin k → ℝ) (D : ℝ), 0<D ∧ signBound univ v D ∧
      (∑ e,∑ i,|v e i|) = (k:ℝ) / displacement k * D :=
  JointCofactors.exact_factor hk

/-- Sum four separate errors and divide by twice the actual population.
The matrix rows can use either of the two prime labels. -/
theorem Results.variation {k : ℕ} {D N : ℝ} (W : Finset α) (v : Fin 4 → α → Fin k → ℝ) (hk : 0<k)
    (hd : ∀ s, signBound W (v s) D) (hN : 0<N) :
    (∑ s,∑ w ∈ W,∑ j,|v s w j|)/(2*N) ≤ 2*(k / displacement k)*D/N :=
  JointCofactors.variation W v hk hd hN

/-- Exact reconstruction from two labels. No primality, or independent
coprimality hypothesis, is necessary. -/
theorem Results.identify {V w q a b : ℕ} (h : V<w*q) (ha : a∈Ioc V (2*V)) (hb : b∈Ioc V (2*V))
    (hwa : w∣a) (hqa : q∣a-1) (hwb : w∣b) (hqb : q∣b-1) : a=b :=
  JointCofactors.identify h ha hb hwa hqa hwb hqb

/-- For any nonempty observed cell that fixes the sign pair, its
conditional variation against the uniform law is three quarters. -/
theorem Results.point_distance  (s : Fin 4) :
    ((∑ t : Fin 4, |(if s=t then (1:ℝ) else 0)-1/4|)/2)=3/4 :=
  JointCofactors.point_distance s

/-- Exact labels have variation three quarters for any prior on the
dyad, once the two moduli cover its length at each sampled point. -/
theorem Results.exact_labels  (V : ℕ) (E : Finset ℕ) (w q : ℕ → ℕ) (s : ℕ → Fin 4)
    (prior : ℕ → ℝ) (hprior : ∑ a∈E,prior a=1)
    (he : ∀ a∈E, a∈Ioc V (2*V) ∧ V<w a*q a ∧ w a∣a ∧ q a∣a-1) :
    ∃ decode : ℕ → ℕ → Fin 4, (∀ a∈E,decode (w a) (q a)=s a) ∧
      (∑ a∈E, prior a * ((∑ t : Fin 4, |(if decode (w a) (q a)=t then (1:ℝ) else 0)-1/4|)/2)) = 3/4 :=
  JointCofactors.exact_labels V E w q s prior hprior he

/-- The phase product of a fixed numerical word has norm one. -/
theorem Results.unit_phase {ζ : ι → ℂ} (h : ∀ i,‖ζ i‖=1) (l : List (ι × Bool)) :
    ‖phase ζ l‖ = 1 :=
  JointCofactors.unit_phase h l

/-- A pointwise factorization for a fixed word of any length. Vertex
weights or restrictions may be arbitrary functions of the state. -/
theorem Results.word_phase  (ζ : ι → ℂ) (l : List (ι × Bool))
    (F : ι × Bool → Ω → ℂ) (V : Ω → ℂ) (x : Ω) :
    word l (marked ζ F) V x = phase ζ l * word l F V x :=
  JointCofactors.word_phase ζ l F V x

/-- A single word has exactly the same cost under a finite signed law,
including a difference of two probability laws. -/
theorem Results.marked_law {ζ : ι → ℂ} (h : ∀ i,‖ζ i‖=1) (l : List (ι × Bool))
    (F : ι × Bool → Ω → ℂ) (V : Ω → ℂ) (X : Finset Ω) (P : Ω → ℂ) :
    ‖∑ x∈X,P x * word l (marked ζ F) V x‖ = ‖∑ x∈X,P x*word l F V x‖ :=
  JointCofactors.marked_law h l F V X P

/-- Recover a directed form from the two Hermitian forms on any
choice of test vectors. -/
theorem Results.directed  (z u : ℂ) :
    z=((z+u)-Complex.I*(Complex.I*z+conj Complex.I*u))/2 :=
  JointCofactors.directed z u

/-- The two Hermitian bounds control the directed form with no enlargement. -/
theorem Results.directed_bound  (z u : ℂ) {D : ℝ} (h₁ : ‖z+u‖≤D)
    (h₂ : ‖Complex.I*z+conj Complex.I*u‖≤D) : ‖z‖≤D :=
  JointCofactors.directed_bound z u h₁ h₂

/-- Test all four pairs with a common complex weight by three moments. -/
theorem Results.four_signs  {α : Type} (W : Finset α) (A : α → ℂ) (s t : α → ℝ)
    (hs : ∀ w ∈ W, |s w|=1) (ht : ∀ w ∈ W, |t w|=1)
    (u v : ℝ) (hu : |u|=1) (hv : |v|=1) :
    4*(∑ w∈W,A w*((if s w=u ∧ t w=v then (1:ℂ) else 0)-1/4)) =
      (u:ℂ)*(∑ w∈W,A w*s w)+(v:ℂ)*(∑ w∈W,A w*t w)+
      (u:ℂ)*v*(∑ w∈W,A w*s w*t w) :=
  JointCofactors.four_signs W A s t hs ht u v hu hv

/-- Exact absorption of the two prime-label characters. -/
theorem Results.quotient  {χ : ℕ → ℂ} (hχ : unitary χ) {w t q m : ℕ}
    (hw : 0<w) (ht : 0<t) (hq : 0<q) (hm : 0<m) :
    χ t*conj (χ m)=χ (w*t)*conj (χ (q*m))*χ q*conj (χ w) :=
  JointCofactors.quotient hχ hw ht hq hm

/-- Eight bounded masks with total coefficient norm at most 27/4
extract the two marked sums when the combined degree is at most three.
Repeated entries count with their multiplicities. -/
theorem Results.mixed_extraction  (l r : List ℂ) (hd : l.length+r.length≤3) :
    l.sum*r.sum = 9/2*oddPart (1/3) l*oddPart (1/3) r -
      9/4*oddPart (-1/3) l*oddPart (-1/3) r :=
  JointCofactors.mixed_extraction l r hd

/-- Each affine mask is bounded on any list of bounded marks. -/
theorem Results.mask_bounded  (s t : ℂ) (l : List ℂ) (hs : ‖s‖+‖t‖≤1)
    (hl : ∀ x∈l, ‖x‖≤1) : ‖polynomialMask s t l‖≤1 :=
  JointCofactors.mask_bounded s t l hs hl

/-- One affine mask contributes at most eight twenty-sevenths to the two cubic constraints combined. -/
theorem Results.mask_cubic  (s t u v : ℂ) (hs : ‖s‖+‖t‖≤1) (hu : ‖u‖+‖v‖≤1) :
    ‖t*v*(s+u)‖ ≤ 8/27 :=
  JointCofactors.mask_cubic s t u v hs hu

/-- Any common interpolation using affine masks bounded on the unit
disc must reproduce the third-degree profiles in both orders. These
two constraints alone imply the lower bound. -/
theorem Results.mask_minimum  {ι : Type} (I : Finset ι) (c s t u v : ι → ℂ)
    (hs : ∀ i∈I, ‖s i‖+‖t i‖≤1) (hu : ∀ i∈I, ‖u i‖+‖v i‖≤1)
    (hx : ∑ i∈I,c i*t i*v i*s i=1) (hy : ∑ i∈I,c i*t i*v i*u i=1) :
    27/4 ≤ ∑ i∈I,‖c i‖ :=
  JointCofactors.mask_minimum I c s t u v hs hu hx hy

/-- Twice the smaller mass of the positive and negative scores is lost
in each message. This quantifies the possible equality cases of the
one-bit principle in Theorem 6.2. -/
theorem Results.loss {W : Finset α} {M : Finset β} {m : α → β → ℝ} (hm : reports W M m) (v : α → ℝ) :
    (∑ w∈W, |v w|) - (∑ b∈M, |reported W m v b|) =
      2 * ∑ b∈M,min (reported W m (fun w => max (v w) 0) b)
        (reported W m (fun w => max (-v w) 0) b) :=
  JointCofactors.loss hm v

/-- The message retaining just the score sign preserves the full absolute sum. -/
theorem Results.one_bit  (W : Finset α) (v : α → ℝ) :
    ∑ b : Bool,|reported W (oneBit v) v b| = ∑ w∈W, |v w| :=
  JointCofactors.one_bit W v

/-- A rank-one approximation of the joint discrepancy matrix passes
through every stochastic disclosure with no growth of the absolute
error. Multiplication by one half recovers the total variation scale. -/
theorem Results.rank_one {W : Finset α} {M : Finset β} {m : α → β → ℝ} (hm : reports W M m) (K : Finset γ) (D : γ → α → ℝ)
    (v : α → ℝ) (f : γ → ℝ) :
    |(∑ j∈K,∑ b∈M,|reported W m (D j) b|) -
      (∑ b∈M, |reported W m v b|)*(∑ j∈K,|f j|)| ≤
        ∑ j∈K,∑ w∈W,|D j w-v w*f j| :=
  JointCofactors.rank_one hm K D v f

/-- Explicit stability estimate for sign disclosure. -/
theorem Results.one_bit_approximation  (W : Finset α) (K : Finset γ) (D : γ → α → ℝ)
    (v : α → ℝ) (f : γ → ℝ) :
    |(∑ j∈K,∑ b : Bool,|reported W (oneBit v) (D j) b|) -
      (∑ w∈W,|v w|)*(∑ j∈K,|f j|)| ≤
        ∑ j∈K,∑ w∈W,|D j w-v w*f j| :=
  JointCofactors.one_bit_approximation W K D v f

/-- A fixed multiplier below a cutoff preserves every prime factor above it. -/
theorem Results.rough_fixed {k n : ℕ} {Y : ℝ} (hk : 0<k) (hn : 0<n) (hy : (k:ℝ)≤Y) :
    rough Y (k*n)=rough Y n :=
  JointCofactors.rough_fixed hk hn hy

/-- The fixed divisibility condition survives every multiplier prime to it. -/
theorem Results.first_mul {k n d : ℕ} {χ : ℕ → ℂ} {Y : ℝ} (hχ : unitary χ) (hk : 0<k) (hn : 0<n) (hy : (k:ℝ)≤Y)
    (hd : d.Coprime k) (i : ℕ) (G : ℕ → ℂ) :
    first d i χ G Y (k*n)=liou k^i*χ k*first d i χ G Y n :=
  JointCofactors.first_mul hχ hk hn hy hd i G

/-- Covariance of the full second observation for a small multiplier. -/
theorem Results.second_mul {k n : ℕ} {χ : ℕ → ℂ} {Z : ℝ} (hχ : unitary χ) (hk : 0<k) (hn : 0<n) (hz : (k:ℝ)≤Z)
    (j : ℕ) (H : ℕ → ℂ) :
    second j χ H Z (k*n)=liou k^j*conj (χ k)*second j χ H Z n :=
  JointCofactors.second_mul hχ hk hn hz j H

/-- Forward substitution for an ordered off-diagonal term. -/
theorem Results.anchor_forward {a b c m u v k : ℕ} (hc : 0<c) (h : a=b+k*c) (hu : a*m+1=c*u) (hv : b*m+1=c*v) :
    b*u+k=a*v :=
  JointCofactors.anchor_forward hc h hu hv

/-- Given the two endpoints, the common index is unique and positive.
Coprimality of the larger coefficient with the lag suffices. -/
theorem Results.anchor_inverse {a b c u v k : ℕ} (ha : 0<a) (hc : 1<c) (hu : 0<u)
    (h : a=b+k*c) (hk : a.Coprime k) (he : b*u+k=a*v) :
    ∃! m : ℕ, 0<m ∧ a*m+1=c*u ∧ b*m+1=c*v :=
  JointCofactors.anchor_inverse ha hc hu h hk he

/-- With shift d the amplified lag is the original lag times d. -/
theorem Results.scaled_forward {a b c m u v k d : ℕ} (hc : 0<c) (h : a=b+k*c) (hu : a*m+d=c*u) (hv : b*m+d=c*v) :
    b*u+k*d=a*v :=
  JointCofactors.scaled_forward hc h hu hv

/-- The inverse only requires the selected denominator to exceed the shift. -/
theorem Results.scaled_inverse {a b c u v k d : ℕ} (ha : 0<a) (hc : d<c) (hu : 0<u)
    (h : a=b+k*c) (hk : a.Coprime k) (he : b*u+k*d=a*v) :
    ∃! m : ℕ, 0<m ∧ a*m+d=c*u ∧ b*m+d=c*v :=
  JointCofactors.scaled_inverse ha hc hu h hk he

/-- If every normalized divisor weight lowers a real correlation by at
least δ per site, the sum of the centered cross moments is quadratic
in the number of weights. Disjoint prime bands have only linear total
second moment in the limit at fixed bands. -/
theorem Results.band_transfer  {α ι : Type} (W : Finset α) (I : Finset ι)
    (F : α → ℝ) (D : ι → α → ℝ) {δ : ℝ} (hd : 0≤δ)
    (hw : W.Nonempty) (hf : ∀ w∈W, |F w|≤1)
    (h : ∀ i∈I,δ*W.card ≤ (∑ w∈W,F w) - (∑ w∈W,F w*D i w)) :
    δ^2*W.card*I.card^2 ≤ ∑ i∈I,∑ j∈I,∑ w∈W,(1-D i w)*(1-D j w) :=
  JointCofactors.band_transfer W I F D hd hw hf h

/-- The common denominator contributes no phase in a paired term. -/
theorem Results.remove_common {c u v : ℕ} {χ : ℕ → ℂ} {Z : ℝ} (hχ : unitary χ) (hc : 0<c) (hu : 0<u) (hv : 0<v)
    (hz : (c:ℝ)≤Z) (H : ℕ → ℂ) (j : ℕ) :
    conj (second j χ H Z (c*u)) * second j χ H Z (c*v) =
    conj (second j χ H Z u) * second j χ H Z v :=
  JointCofactors.remove_common hχ hc hu hv hz H j

/-- Moving the pair of labels past the common divisor and the opposite
anchor. No relation between the two exclusive parts is needed. -/
theorem Results.scaled_phase {a b c u v : ℕ} {χ : ℕ → ℂ} {Z : ℝ} (hχ : unitary χ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) (ha' : (a:ℝ)≤Z) (hb' : (b:ℝ)≤Z) (hc' : (c:ℝ)≤Z)
    (H : ℕ → ℂ) (i j : ℕ) :
    conj (liou a^i*χ a*second j χ H Z (c*u)) *
      (liou b^i*χ b*second j χ H Z (c*v)) =
      liou (a*b)^(i+j) * conj (second j χ H Z (b*u)) * second j χ H Z (a*v) :=
  JointCofactors.scaled_phase hχ ha hb hc hu hv ha' hb' hc' H i j

/-- For all exponents the remaining factor is the parity of the two
coefficients to the sum of the exponents. All twists on the anchors cancel. -/
theorem Results.paired_phase {a b c m u v : ℕ} {χ : ℕ → ℂ} {Z : ℝ} (hχ : unitary χ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) (ha' : (a:ℝ)≤Z) (hb' : (b:ℝ)≤Z) (hc' : (c:ℝ)≤Z)
    (he : a*m+1=c*u) (he' : b*m+1=c*v) (H : ℕ → ℂ) (i j : ℕ) :
    conj (liou a^i*χ a*second j χ H Z (a*m+1)) *
      (liou b^i*χ b*second j χ H Z (b*m+1)) =
      liou (a*b)^(i+j) * conj (second j χ H Z (b*u)) * second j χ H Z (a*v) :=
  JointCofactors.paired_phase hχ ha hb hc hu hv ha' hb' hc' he he' H i j

/-- Two signs admit an exact obstruction with the Liouville twist. -/
theorem Results.even_obstruction {n : ℕ} (hn : 0<n) :
    liou n * liou (n+1) * (liou n * conj (liou (n+1))) = 1 :=
  JointCofactors.even_obstruction hn

/-- Total unsigned law has mass one. -/
theorem Results.atom_total  (P : Finset ℕ) (r : ℕ → ℝ) :
    ∑ S ∈ P.powerset,atom P r 1 S=1 :=
  JointCofactors.atom_total P r

/-- Each signed atom has the modulus of its positive counterpart. -/
theorem Results.atom_abs {P S : Finset ℕ} {r : ℕ → ℝ} {s : ℝ} (hr : admissible P r) (hs : |s|=1) (h : S ∈ P.powerset) :
    |atom P r s S|=atom P r 1 S :=
  JointCofactors.atom_abs hr hs h

/-- The error of adding an independent jump instead of marking a present
factor is an exact diagonal sum. The added jump may repeat a prime. -/
theorem Results.insertion {P : Finset ℕ}  {f : Finset ℕ → ℝ} {g : ℕ → Finset ℕ → ℝ} (r z : ℕ → ℝ) (s : ℝ)
    (hg : ∀ p ∈ P,∀ S ∈ P.powerset,p ∉ S → f (insert p S)=g p S) :
    (∑ S ∈ P.powerset, atom P r s S * (loc z S*f S)) -
      s*(∑ S ∈ P.powerset, atom P r s S*(∑ p ∈ P,z p*r p*g p S)) =
      ∑ S ∈ P.powerset, atom P r s S*(∑ p ∈ S,z p*r p*(f S-s*g p S)) :=
  JointCofactors.insertion r z s hg

/-- Retaining the unsigned prefix on the right is important near zero. -/
theorem Results.repeat_bound {P : Finset ℕ} {r z : ℕ → ℝ} {s x ε : ℝ} {f : Finset ℕ → ℝ} {g : ℕ → Finset ℕ → ℝ} (hr : admissible P r) (hs : |s|=1) (hz : ∀ p ∈ P,0 ≤ z p)
    (he : ∀ p ∈ P,r p ≤ ε) (hε : 0≤ε)
    (hg : ∀ p ∈ P,∀ S ∈ P.powerset,p ∉ S → f (insert p S)=g p S)
    (hf : ∀ S ∈ P.powerset, |f S| ≤ if loc z S ≤ x then 1 else 0)
    (hb : ∀ p ∈ P,∀ S ∈ P.powerset, |g p S| ≤ if loc z S ≤ x then 1 else 0) :
    |(∑ S ∈ P.powerset, atom P r s S*(loc z S*f S)) -
      s*(∑ S ∈ P.powerset, atom P r s S*(∑ p ∈ P,z p*r p*g p S))| ≤
        2*ε*x*cdf P r z 1 x :=
  JointCofactors.repeat_bound hr hs hz he hε hg hf hb

/-- Uniform renewal inequality with the positive lower tail as the error multiplier. -/
theorem Results.renewal {P : Finset ℕ} {r z : ℕ → ℝ} {s x D : ℝ} (hu : uniform P r z D) (hs : |s|=1) (_hx : 0 ≤ x) (hx' : x ≤ 4) :
    |x*cdf P r z s x-(1+s/4)*hinge P r z s x| ≤ D*cdf P r z 1 x :=
  JointCofactors.renewal hu hs _hx hx'

/-- The cumulative mass is the right derivative of its continuous primitive. -/
theorem Results.derivative  (P : Finset ℕ) (r z : ℕ → ℝ) (s x : ℝ) :
    HasDerivWithinAt (hinge P r z s) (cdf P r z s x) (Set.Ici x) x :=
  JointCofactors.derivative P r z s x

/-- A comparison with the power five quarters bounds the positive primitive. -/
theorem Results.positive_hinge {P : Finset ℕ} {r z : ℕ → ℝ} {x D : ℝ} (hu : uniform P r z D) (hx : 0 ≤ x) (ht : x ≤ 4) :
    hinge P r z 1 x ≤ (x+D)^((5:ℝ)/4) :=
  JointCofactors.positive_hinge hu hx ht

/-- The positive lower tail has fourth-root decay. -/
theorem Results.lower_tail {P : Finset ℕ} {r z : ℕ → ℝ} {x D : ℝ} (hu : uniform P r z D) (hx : D ≤ x) :
    cdf P r z 1 x ≤ 9*x^((1:ℝ)/4) :=
  JointCofactors.lower_tail hu hx

/-- A signed comparison with the power three quarters. -/
theorem Results.signed_hinge {P : Finset ℕ} {r z : ℕ → ℝ} {s x D : ℝ} (hu : uniform P r z D) (hs : |s|=1) (hx : D ≤ x) (ht : x≤4) :
    s*hinge P r z (-1) x ≤ 27*D^((1:ℝ)/2)*x^((3:ℝ)/4) :=
  JointCofactors.signed_hinge hu hs hx ht

/-- The signed cumulative distribution gains the square root of the prime discrepancy. -/
theorem Results.cancellation {P : Finset ℕ} {r z : ℕ → ℝ} {x D : ℝ} (hu : uniform P r z D) (hx : D ≤ x) (ht : x≤4) :
    |cdf P r z (-1) x| ≤ 36*D^((1:ℝ)/2)/x^((1:ℝ)/4) :=
  JointCofactors.cancellation hu hx ht

/-- Uniform control of marked prefixes removes the logarithm. -/
theorem Results.unweight_cell {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {a : G} {x y M : ℝ} (hx : 0<x) (hy : x≤y)
    (hm : ∀ t : ℝ,x≤t → t≤y → |markedCell P r z w a x t| ≤ M) :
    |cell P r z w a x y| ≤ M/x :=
  JointCofactors.unweight_cell hx hy hm

/-- Translate the interval by a prime, or integrate first with respect to the prime. -/
theorem Results.translates  (P Q : Finset ℕ) (r z : ℕ → ℝ) (w : ℕ → G) (a : G) (x y : ℝ) :
    ∑ p ∈ Q,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p) =
      ∑ S ∈ P.powerset,atom P r (-1) S*primeCell Q r z w (a/label w S)
        (x-loc z S) (y-loc z S) :=
  JointCofactors.translates P Q r z w a x y

/-- One marked jump, with an explicit adjustment for the possibility of coincidence. -/
theorem Results.mark_cell {P : Finset ℕ} {r z : ℕ → ℝ} {y ε : ℝ} (hr : admissible P r) (hz : ∀ p ∈ P,0≤z p)
    (he : ∀ p ∈ P,r p ≤ ε) (hε : 0≤ε) (hy : 0≤y) (ht : y≤4) (w : ℕ → G) (a : G) (x : ℝ) :
    |markedCell P r z w a x y +
        ∑ p ∈ P,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p)| ≤ 8*ε :=
  JointCofactors.mark_cell hr hz he hε hy ht w a x

/-- An averaged translated sum is a difference of signed primitives, up to twice the residue error. -/
theorem Results.prime_kernel {P Q : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {x y η E c : ℝ} (hr : admissible P r) (hz : ∀ p ∈ P,0 ≤ z p)
    (hb : balanced Q r z w η c E) (a : G) (hxy : x≤y) (hy : y≤4) :
    |(∑ p ∈ Q,z p*r p*cell P r z w (a/w p) (x-z p) (y-z p)) -
      c*(hinge P r z (-1) (y-η)-hinge P r z (-1) (x-η))| ≤ 2*E :=
  JointCofactors.prime_kernel hr hz hb a hxy hy

/-- A bound proportional to the actual length of a cell. -/
theorem Results.difference {P : Finset ℕ} {r z : ℕ → ℝ} {x y D t : ℝ} (hu : uniform P r z D) (ht : D≤t) (hx : t≤x) (hxy : x≤y) (hy : y≤4) :
    |hinge P r z (-1) y-hinge P r z (-1) x| ≤
        36*D^((1:ℝ)/2)/t^((1:ℝ)/4)*(y-x) :=
  JointCofactors.difference hu ht hx hxy hy

/-- The short translated cells appear with a contracting total coefficient. -/
theorem Results.amplitude {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {a : G} {x y D t η δ ε E c K : ℝ} (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 2*D≤η)
    (hε : 0≤ε) (he : ∀ p ∈ P,r p≤ε)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (hx : 2*t≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ)
    (hK : 0≤K) (h : ∀ p ∈ P,z p≤η →
      |cell P r z w (a/w p) (x-z p) (y-z p)|≤K) :
    |markedCell P r z w a x y| ≤ price D t δ ε E c + η*K :=
  JointCofactors.amplitude hu ht hη hη' hε he hc hb hx hxy hy hl hK h

/-- The error from small marks decays geometrically, even for partial cells
and arbitrary finite or infinite commutative groups. -/
theorem Results.iteration {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {x y D t η δ ε E c : ℝ} (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 2*D≤η)
    (hε : 0≤ε) (he : ∀ p ∈ P,r p≤ε) (hE : 0≤E)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (n : ℕ) (a : G) (hx : 2*t+n*η≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ) :
    |cell P r z w a x y| ≤ price D t δ ε E c/t + (η/t)^n :=
  JointCofactors.iteration hu ht hη hη' hε he hE hc hb n a hx hxy hy hl

/-- Effective Mertens bounds with unit leading coefficient. -/
theorem Results.mertens_effective {x : ℝ} (hx : 1≤x) :
    log x - (3+log 2) ≤ ∑ p ∈ ⌊x⌋₊.primesLE,primeWeight p ∧
    (∑ p ∈ ⌊x⌋₊.primesLE,primeWeight p) ≤ log x+log 4 :=
  JointCofactors.mertens_effective hx

/-- Effective Mertens controls the discrepancy on the rescaled support. -/
theorem Results.site_uniform {B : ℝ} (hB : 1 ≤ B) (hL : 10≤log (B^1000)) :
    uniform (primes B) rate (ell B) (budget B) :=
  JointCofactors.site_uniform hB hL

/-- The exact reciprocal-weighted partial summation identity. -/
theorem Results.abel {X Y : ℝ} (f : ℕ → ℝ) (h : 0<X) (h' : X≤Y) :
    segment f X Y = Y⁻¹*partialSum f Y - X⁻¹*partialSum f X +
      ∫ t in Set.Ioc X Y,(t^2)⁻¹*partialSum f t :=
  JointCofactors.abel f h h'

/-- A simultaneous relative error on a band gives an explicit segment error. -/
theorem Results.abel_error {X Y E c : ℝ} (f : ℕ → ℝ) (h : 0<X) (h' : X≤Y)
    (ha : ∀ t ∈ Set.Icc X Y, |partialSum f t-t*c|≤E*t) :
    |segment f X Y - c*(log Y-log X)| ≤ E*(2+log Y-log X) :=
  JointCofactors.abel_error f h h' ha

/-- The estimate is simultaneous over all levels up to the parameter and
all real endpoints starting at the exponential of its square root. -/
theorem Results.sw_range  (H : swInput) :
    ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B → ∀ a : (ZMod d)ˣ,
    ∀ X : ℝ,exp (√B) ≤ X →
    |partialSum (primeIn (a:ZMod d)) X - X*(d.totient:ℝ)⁻¹| ≤ 1/B^104 * X :=
  JointCofactors.sw_range H

/-- The sum on the large jumps equals a progression segment with exact edges. -/
theorem Results.band_identity {B x : ℝ} {d : ℕ} (hB : 1≤B) (hL : log (B^1000) ≤ √B) (hx : x≤4)
    (hd : 0<d) (hd' : (d:ℝ)≤B) (a : (ZMod d)ˣ) :
    (∑ p ∈ large (primes B) (ell B) (cutoff B),ell B p*rate p*
      (if ell B p≤x ∧ residue d p=a then 1 else 0)) =
      segment (primeIn (a:ZMod d)) (exp (√B)) (exp (x*B))/(4*B) :=
  JointCofactors.band_identity hB hL hx hd hd' a

/-- A single progression estimate supplies the group hypothesis for all small moduli. -/
theorem Results.levels  (H : swInput) :
    ∀ᶠ B : ℝ in atTop, log (B^1000) ≤ √B →
    ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    balanced (large (primes B) (ell B) (cutoff B)) rate (ell B)
      (residue d) (cutoff B) (density d) (1/B^100) :=
  JointCofactors.levels H

/-- Eventually admissible parameter choices for the translated induction. -/
theorem Results.scales  :
    ∀ᶠ B : ℝ in atTop, 1≤B ∧ 10≤log (B^1000) ∧ 4*log (B^1000)≤√B ∧
    1000*cutoff B≤theta B :=
  JointCofactors.scales

/-- The geometric remainder has exponent minus one hundred. -/
theorem Results.geometric {B : ℝ} (h : 0<B) :
    (cutoff B / (theta B/4))^250 = 4^250/B^100 :=
  JointCofactors.geometric h

/-- Repetition and progression errors are small enough for the target absolute remainder. -/
theorem Results.negligible {B : ℝ} (hB : 1≤B) (hC : 40+4^250 ≤ B) :
    (8*(1/B^1000)+2*(1/B^100))/(theta B/4) + (cutoff B/(theta B/4))^250 ≤ 1/B^80 :=
  JointCofactors.negligible hB hC

/-- A version with slack at the lower endpoint, used below to include
every convention at the ends of the cells. -/
theorem Results.local_half_open  (H : swInput) : ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    ∀ a : (ZMod d)ˣ, ∀ x y δ : ℝ, 3*theta B/4≤x → x≤y → y≤4 → y-x≤δ →
    |cell (primes B) rate (ell B) (residue d) a x y| ≤ allowance B δ d :=
  JointCofactors.local_half_open H

/-- Half-open cells approximate all interval conventions on a finite support. -/
theorem Results.finite_interval  {ι : Type} (F : Finset ι) (f : ι → ℝ)
    (J : Set ℝ) (hJ : J.OrdConnected) (h : ∃ i ∈ F, f i ∈ J) :
    ∃ x ∈ J, ∃ y ∈ J, x≤y ∧ ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∀ i ∈ F, (f i ∈ J ↔ x-u < f i ∧ f i ≤ y) :=
  JointCofactors.finite_interval F f J hJ h

/-- All interval conventions and arbitrary bandwidths, not only the cells
of the median mesh. No implicit constant or threshold depends on the modulus. -/
theorem Results.all_cells  (H : swInput) : ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    ∀ a : (ZMod d)ˣ, ∀ δ : ℝ, 0≤δ → ∀ J : Set ℝ, J.OrdConnected →
    J ⊆ Set.Icc (theta B) 4 → (∀ x ∈ J,∀ y ∈ J,y-x≤δ) →
    |signedMass B a J|≤allowance B δ d :=
  JointCofactors.all_cells H

/-- The Liouville sign of every prime subset counts its cardinality. -/
theorem Results.liouville_product  (S : Finset ℕ) (hs : ∀ p ∈ S,p.Prime) :
    (ArithmeticFunction.liouville (product S):ℝ) = (-1:ℝ)^S.card :=
  JointCofactors.liouville_product S hs

/-- Exact identification of the log and residue coordinates of each product. -/
theorem Results.exclusive_eq {B : ℝ} {d : ℕ} (hB : 1≤B) (hd : 0<d) (hd' : (d:ℝ)≤B)
    (a : (ZMod d)ˣ) (J : Set ℝ) : exclusive B a J = signedMass B a J :=
  JointCofactors.exclusive_eq hB hd hd' a J

/-- All arithmetic beyond elementary Mertens is isolated in the single
progression input. An optional kernel-checked build removes this premise. -/
theorem Results.signed_local  (H : swInput) : signedLocal :=
  JointCofactors.signed_local H

/-- An upper bound for a positive cell requires no cancellation input. -/
theorem Results.unsigned_iteration {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {x y D t η δ ε E c : ℝ} (hu : uniform P r z D) (ht : D≤t) (hη : η≤t) (hη' : 2*D≤η)
    (hε : 0≤ε) (he : ∀ p ∈ P,r p≤ε) (hE : 0≤E)
    (hc : 0≤c) (hb : balanced (large P z η) r z w η c E)
    (n : ℕ) (a : G) (hx : 2*t+n*η≤x) (hxy : x≤y) (hy : y≤4) (hl : y-x≤δ) :
    unsignedCell P r z w a x y ≤ (8*ε+2*E+c*δ)/t + (η/t)^n :=
  JointCofactors.unsigned_iteration hu ht hη hη' hε he hE hc hb n a hx hxy hy hl

/-- Uniform arithmetic upper bound away from zero. -/
theorem Results.unsigned_prime  (H : swInput) : ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, 0<d → (d:ℝ)≤B →
    ∀ a : (ZMod d)ˣ, ∀ x y δ : ℝ, 1/4≤x → x≤y → y≤4 → y-x≤δ →
    unsignedCell (primes B) rate (ell B) (residue d) a x y ≤ 4*(δ/d.totient) + 1/B^80 :=
  JointCofactors.unsigned_prime H

/-- Exact update of the fair-split form by one prime. -/
theorem Results.observed_insert {P : Finset ℕ} {p : ℕ} (hp : p∉P) (r z : ℕ → ℝ) (w : ℕ → G) (F : ℝ → G → ℝ) :
    observed (insert p P) r z w F =
      (1-4*r p)*observed P r z w F + 4*r p*observed P r z w (toss (z p) (w p) F) :=
  JointCofactors.observed_insert hp r z w F

/-- An elementary quadratic comparison at one prime. -/
theorem Results.jump_cost {M : ℝ} {u v b t : ℝ} (ht : 0≤t) (ht' : t≤1)
    (hu : |u|≤M) (hv : |v|≤M) (hb : |b|≤M) :
    (1-4*t)*u^2+4*t*((u-v)/2)^2 ≤
    (1-t)*((1-t)*u-t*v)^2 + t*((1-t)*v-t*b)^2 + 8*t^2*M^2 :=
  JointCofactors.jump_cost ht ht' hu hv hb

/-- The price of replacing common and exclusive products by independent
draws is at most eight times the sum of squared exclusive intensities. -/
theorem Results.comparison {P : Finset ℕ} {r : ℕ → ℝ}  {F : ℝ → G → ℝ} {M : ℝ} (hr : admissible P (fun p => 4*r p)) (z : ℕ → ℝ) (w : ℕ → G)
    (h : ∀ x a, |F x a|≤M) :
    observed P r z w F ≤ independent P r z w F + 8*(∑ p ∈ P,(r p)^2)*M^2 :=
  JointCofactors.comparison hr z w h

/-- A product reaching an output cell has at least one large coordinate. -/
theorem Results.paired_cell {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G}  {U δ : ℝ} (hr : admissible P r) (hz : ∀ p∈P,0≤z p) (hu : 0≤U)
    (hb : positiveBound P r z w δ U) (a : G) {x y : ℝ} (hx : 1/2≤x) (hy : y≤4)
    (hxy : y-x≤δ) :
    mean P r (fun C => mean P r fun S =>
      test a (label w C*label w S) x y (loc z C+loc z S)) ≤ 2*U :=
  JointCofactors.paired_cell hr hz hu hb a hx hy hxy

/-- Unsigned small exclusives contribute at most a fourth-root tail times the cell mass. -/
theorem Results.low_mass {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G}  {U δ : ℝ} {I : Finset ι} {a : ι → G} {x y : ι → ℝ} (hr : admissible P r) (hz : ∀ p∈P,0≤z p) (hu : 0≤U)
    (hb : positiveBound P r z w δ U) (hl : layout I a x y δ) (h : ι → ℝ) (θ : ℝ) :
    mean P r (fun C => (low P r z w θ (move (loc z C) (label w C) (grid I a x y h)))^2)
      ≤ cdf P r z 1 θ * (2*U*(∑ i ∈ I,(h i)^2)) :=
  JointCofactors.low_mass hr hz hu hb hl h θ

/-- The partial cells control all large exclusive terms for a fixed common product. -/
theorem Results.high_point {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G} {H θ δ : ℝ} {I : Finset ι} {a : ι → G} {x y : ι → ℝ} (hs : signedBound P r z w θ δ H) (hH : 0≤H)
    (hl : layout I a x y δ) (h : ι → ℝ) {t : ℝ} (ht : 0≤t) (b : G) :
    (high P r z w θ (move t b (grid I a x y h)))^2 ≤
      I.card*H^2*(∑ i ∈ I,(h i)^2) :=
  JointCofactors.high_point hs hH hl h ht b

/-- The full quadratic estimate for the fair split. The low contribution
uses only an unsigned bound at fixed distance from the origin. The
remaining cells require signed bounds on translated partial intervals. -/
theorem Results.channel {P : Finset ℕ} {r z : ℕ → ℝ} {w : ℕ → G}  {H U θ δ : ℝ} {I : Finset ι} {a : ι → G} {x y : ι → ℝ} (hr : admissible P (fun p => 4*r p)) (hz : ∀ p∈P,0≤z p)
    (hu : 0≤U) (hb : positiveBound P r z w δ U) (hH : 0≤H)
    (hs : signedBound P r z w θ δ H) (hl : layout I a x y δ) (h : ι → ℝ) :
    observed P r z w (grid I a x y h) ≤
      (4*cdf P r z 1 θ*U + 2*I.card*H^2 + 8*(∑ p ∈ P,(r p)^2)) * ∑ i ∈ I,(h i)^2 :=
  JointCofactors.channel hr hz hu hb hH hs hl h

/-- A bound for the sum of squares of exclusive rates. -/
theorem Results.collision_cost {B : ℝ} (hB : 64≤B) (hL : 10≤log (B^1000)) :
    8*(∑ p ∈ primes B,(rate p)^2) ≤ 1/B^80 :=
  JointCofactors.collision_cost hB hL

/-- Converting the signed mass estimate to the scale of a reference cell. -/
theorem Results.mesh_allowance {B δ : ℝ} {d : ℕ} (hB : 1≤B) (hL : 0<log (B^1000)) (ht : log (B^1000) ≤ √B)
    (hμ : 1/B^3 ≤ δ/d.totient) :
    allowance B δ d ≤ (localConstant+1)*(δ/d.totient)*decay B :=
  JointCofactors.mesh_allowance hB hL ht hμ

/-- The full operator conclusion in Appendix B. The optional build removes
the prime-progression premise. -/
theorem Results.signed_operator  (H : swInput) : channelEstimate :=
  JointCofactors.signed_operator H

end
end JointCofactors
end
