import Mathlib

/-!
# Detecting countably generated modules and bounded complexes by closed derived fibers

Source: https://mathoverflow.net/questions/403570
Credit: @vovakirdan

We use a bounded-above cochain complex of free modules to compute derived
tensor products. Its ordinary tensor with each residue field represents the
derived fiber. A complex with bounded cohomology represents a bounded object
of the derived category, by truncation. For the module question its only
cohomology is the given module, in degree zero.
-/

namespace OMA.S_mo_403570

open CategoryTheory AlgebraicGeometry

universe v

noncomputable abbrev AffineSpace (n : ℕ) := Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))

def CountablyGenerated (R : Type) [CommRing R] (M : ModuleCat.{v} R) : Prop :=
  ∃ S : Set M, S.Countable ∧ Submodule.span R S = ⊤

def FreeBoundedAbove {R : Type} [CommRing R] (P : CochainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  (∀ i, Module.Free R (P.X i)) ∧ ∃ N : ℤ, ∀ i, N < i → Subsingleton (P.X i)

def ClosedFibersVanish {R : Type} [CommRing R] (P : CochainComplex (ModuleCat.{v} R) ℤ) :
    Prop :=
  ∀ m : Ideal R, m.IsMaximal → ∀ i : ℤ,
    LinearMap.range ((P.d (i-1) i).hom.lTensor (R ⧸ m)) =
      LinearMap.ker ((P.d i (i+1)).hom.lTensor (R ⧸ m))

def ModuleQuestion (R : Type) [CommRing R] : Prop :=
  ∀ (M : ModuleCat.{v} R), CountablyGenerated R M →
    ∀ P : CochainComplex (ModuleCat.{v} R) ℤ,
      FreeBoundedAbove P → Nonempty (P.homology 0 ≅ M) →
      (∀ i : ℤ, i ≠ 0 → Subsingleton (P.homology i)) →
      ClosedFibersVanish P → Subsingleton M

def BoundedComplexQuestion (R : Type) [CommRing R] : Prop :=
  ∀ P : CochainComplex (ModuleCat.{v} R) ℤ,
    FreeBoundedAbove P →
    (∃ l u : ℤ, ∀ i, i < l ∨ u < i → Subsingleton (P.homology i)) →
    (∀ i, CountablyGenerated R (P.homology i)) →
    ClosedFibersVanish P → ∀ i, Subsingleton (P.homology i)

theorem main : ∀ n : ℕ, ∀ U : (AffineSpace n).Opens, IsAffineOpen U →
    ModuleQuestion.{v} Γ(AffineSpace n, U) ∧ BoundedComplexQuestion.{v} Γ(AffineSpace n, U) := by
  sorry

end OMA.S_mo_403570
