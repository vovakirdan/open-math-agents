import Mathlib

/-!
# Finite local images of an ℓ-adic representation of the rational absolute Galois group

Source: https://mathoverflow.net/questions/368474
Credit: @vovakirdan

The question asks whether an infinite global image can occur. We state that every
representation satisfying the assumptions has finite image. For each rational prime
p, an embedding of the global algebraic closure into an algebraic closure of ℚ_p
specifies the restriction map up to conjugacy. The local image is described by
commutativity with that embedding. This includes p = ℓ.
-/

namespace OMA.S_mo_368474

abbrev GaloisQ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

abbrev LinearGroup (ℓ n : ℕ) [Fact ℓ.Prime] := Matrix.GeneralLinearGroup (Fin n) (Padic ℓ)

def Invariant {ℓ n : ℕ} [Fact ℓ.Prime] (ρ : GaloisQ →* LinearGroup ℓ n)
    (W : Submodule (Padic ℓ) (Fin n → Padic ℓ)) : Prop :=
  ∀ g : GaloisQ, ∀ v ∈ W, (ρ g).val.mulVec v ∈ W

def Semisimple {ℓ n : ℕ} [Fact ℓ.Prime] (ρ : GaloisQ →* LinearGroup ℓ n) : Prop :=
  ∀ W, Invariant ρ W → ∃ U, Invariant ρ U ∧ IsCompl W U

/-- An automorphism is local at the specified embedding when some local Galois
automorphism restricts to it on the global algebraic closure. -/
def LocalAt (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p)) : Set GaloisQ :=
  {g | ∃ σ : AlgebraicClosure (Padic p) ≃ₐ[Padic p] AlgebraicClosure (Padic p),
    ∀ x, σ (ι x) = ι (g x)}

theorem main : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (ρ : GaloisQ →* LinearGroup ℓ n),
    Continuous ρ → Semisimple ρ →
    (∀ (p : ℕ) [Fact p.Prime]
      (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p)),
      (ρ '' LocalAt p ι).Finite) →
    (Set.range ρ).Finite := by
  sorry

end OMA.S_mo_368474
