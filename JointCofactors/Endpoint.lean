module

public import JointCofactors.BasisData
public import JointCofactors.Local

/-! # Removing every endpoint convention by finite support -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointCofactors
public section

variable {B L X Y x y δ A t E c : ℝ} {p d : ℕ}

/-- Any interval meeting a finite support can be represented on that
support by a slightly enlarged half-open cell. -/
theorem finite_interval {ι : Type} (F : Finset ι) (f : ι → ℝ)
    (J : Set ℝ) (hJ : J.OrdConnected) (h : ∃ i ∈ F, f i ∈ J) :
    ∃ x ∈ J, ∃ y ∈ J, x≤y ∧ ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∀ i ∈ F, (f i ∈ J ↔ x-u < f i ∧ f i ≤ y) := by
  let T := F.filter fun i => f i ∈ J
  have ht : T.Nonempty := by
    obtain ⟨i,hi,hj⟩ := h
    exact ⟨i,mem_filter.mpr ⟨hi,hj⟩⟩
  obtain ⟨m,hm,h₁⟩ := exists_min_image T f ht
  obtain ⟨n,hn,h₂⟩ := exists_max_image T f ht
  have hm' := (mem_filter.mp hm).2
  have hn' := (mem_filter.mp hn).2
  refine ⟨f m,hm',f n,hn',h₁ n hn,(eventually_all_finset F).mpr ?_⟩
  intro i hi
  by_cases hmi : f m≤f i
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0<u := hu
    exact ⟨fun hh => ⟨by linarith,h₂ i (mem_filter.mpr ⟨hi,hh⟩)⟩,
      fun hh => hJ.out hm' hn' ⟨hmi,hh.2⟩⟩
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0<f m-f i by linarith) : Set.Iio (f m-f i) ∈ 𝓝 (0:ℝ))] with u hu
    have ht' : u < f m-f i := hu
    exact ⟨fun hh => (hmi (h₁ i (mem_filter.mpr ⟨hi,hh⟩))).elim, fun hh => by linarith [hh.1]⟩

theorem cell_agrees (J : Set ℝ) (a : (ZMod d)ˣ)
    (h : ∀ S ∈ (primes B).powerset, loc (ell B) S ∈ J ↔ x < loc (ell B) S ∧ loc (ell B) S≤y) :
    signedMass B a J = cell (primes B) rate (ell B) (residue d) a x y := by
  apply sum_congr rfl
  intro S hS
  simp only [test,h S hS,and_assoc]
  split_ifs <;> rfl

end
end JointCofactors
end
