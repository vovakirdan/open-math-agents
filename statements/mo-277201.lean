import Mathlib

/-!
# Space-time Poincaré inequality for a solution of a parabolic equation

Source: https://mathoverflow.net/questions/277201
Credit: @vovakirdan

We use the classical interpretation of "smooth enough": continuous time derivative
and continuous spatial derivatives up to order two. The bounded measurable
coefficients and the nondivergence-form equation are interpreted almost everywhere.
-/

namespace OMA.S_mo_277201

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def spatialPartial {n : ℕ} (i : Fin n) (u : Space n × ℝ → ℝ)
    (z : Space n × ℝ) : ℝ :=
  fderiv ℝ (fun x => u (x, z.2)) z.1 (EuclideanSpace.single i 1)

noncomputable def timePartial {n : ℕ} (u : Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ :=
  deriv (fun s => u (z.1, s)) z.2

def ClassicalSolutionRegularity {n : ℕ} (u : Space n × ℝ → ℝ) : Prop :=
  Continuous u ∧
  (∀ t, ContDiff ℝ 2 (fun x => u (x, t))) ∧
  (∀ x, Differentiable ℝ (fun t => u (x, t))) ∧
  Continuous (timePartial u) ∧
  (∀ i, Continuous (spatialPartial i u)) ∧
  (∀ i j, Continuous (spatialPartial i (spatialPartial j u)))

def cylinder (n : ℕ) (R : ℝ) : Set (Space n × ℝ) :=
  Metric.ball 0 R ×ˢ Set.Ioc (-(R ^ 2)) 0

theorem main : ∀ (n : ℕ), 0 < n → ∀ R lo hi : ℝ,
    0 < R → 0 < lo → lo ≤ hi →
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Fin n → Fin n → Space n × ℝ → ℝ) (u : Space n × ℝ → ℝ),
      (∀ i j, MemLp (A i j) ∞ volume) →
      (∀ᵐ z ∂volume, ∀ v : Space n,
        lo * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A i j z * v i * v j) →
      (∀ᵐ z ∂volume, ∀ v : Space n,
        (∑ i, ∑ j, A i j z * v i * v j) ≤ hi * ‖v‖ ^ 2) →
      ClassicalSolutionRegularity u →
      (∀ᵐ z ∂volume,
        timePartial u z = ∑ i, ∑ j, A i j z * spatialPartial i (spatialPartial j u) z) →
      let Q := cylinder n R
      let mean := (∫ z in Q, u z) / (volume Q).toReal
      (∫ z in Q, |u z - mean| ^ 2) ≤ C * ∫ z in Q, ∑ i, (spatialPartial i u z) ^ 2 := by
  sorry

end OMA.S_mo_277201
