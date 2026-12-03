import OMAStatements.S_mo_368474
import Mathlib

namespace OMA.R_mo_368474_R1

open OMA.S_mo_368474

/-- The arithmetic input: decomposition groups, taken over all embeddings, have
dense union in the Krull topology. Finite-quotient Chebotarev gives this. -/
def H1 : Prop :=
  Dense {g : GaloisQ | ∃ (p : ℕ) (hp : Fact p.Prime),
    letI : Fact p.Prime := hp
    ∃ ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p), g ∈ LocalAt p ι}

/-- The analytic input: the identity is isolated among the torsion elements
in each ℓ-adic general linear group. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), ∃ U : Set (LinearGroup ℓ n),
    IsOpen U ∧ 1 ∈ U ∧ ∀ x ∈ U, IsOfFinOrder x → x = 1

theorem local_pow {p : ℕ} [Fact p.Prime]
    {ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p)}
    {g : GaloisQ} (hg : g ∈ LocalAt p ι) (k : ℕ) : g ^ k ∈ LocalAt p ι := by
  obtain ⟨σ, hσ⟩ := hg
  refine ⟨σ ^ k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    intro x
    simp only [pow_succ, AlgEquiv.mul_apply, hσ, ih]

theorem local_torsion {ℓ n p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {ρ : GaloisQ →* LinearGroup ℓ n}
    {ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p)}
    (hf : (ρ '' LocalAt p ι).Finite) {g : GaloisQ} (hg : g ∈ LocalAt p ι) :
    IsOfFinOrder (ρ g) := by
  apply finite_powers.mp
  apply hf.subset
  rintro _ ⟨k, rfl⟩
  exact ⟨g ^ k, local_pow hg k, map_pow ρ g k⟩

theorem compact_absolute (K : Type*) [Field K] [CharZero K] :
    CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := by infer_instance

theorem main : H1 → H2 → type_of% @OMA.S_mo_368474.main := by
  intro density neighborhood ℓ hℓ n ρ hρ _ hfinite
  obtain ⟨U, hopen, hone, htors⟩ := neighborhood ℓ n
  let D := {g : GaloisQ | ∃ (p : ℕ) (hp : Fact p.Prime),
    letI : Fact p.Prime := hp
    ∃ ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p), g ∈ LocalAt p ι}
  have hd : Dense D := density
  have openV : IsOpen (ρ ⁻¹' U) := hopen.preimage hρ
  have closedK : IsClosed (ρ.ker : Set GaloisQ) := isClosed_eq hρ continuous_const
  have hsub : (ρ ⁻¹' U) ∩ D ⊆ (ρ.ker : Set GaloisQ) := by
    rintro g ⟨hg, p, hp, hplace⟩
    let _ : Fact p.Prime := hp
    obtain ⟨ι, hi⟩ := hplace
    exact htors (ρ g) hg (local_torsion (hfinite p ι) hi)
  have hVK := (hd.open_subset_closure_inter openV).trans (closure_minimal hsub closedK)
  have oneV : (1 : GaloisQ) ∈ ρ ⁻¹' U := by
    change ρ 1 ∈ U
    simpa using hone
  have hK : IsOpen (ρ.ker : Set GaloisQ) :=
    ρ.ker.isOpen_of_mem_nhds (Filter.mem_of_superset (openV.mem_nhds oneV) hVK)
  let _ : CompactSpace GaloisQ := by convert! compact_absolute ℚ
  let _ : Finite (GaloisQ ⧸ ρ.ker) := ρ.ker.quotient_finite_of_isOpen hK
  let _ : Finite ρ.range := Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange ρ).surjective
  rw [← MonoidHom.coe_range]
  exact Set.finite_coe_iff.mp inferInstance
end OMA.R_mo_368474_R1
