import OMAReductions.R_oeis_a046932_R1
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Multiplicative-order certificates for the generalized trinomial period

Credit: @vovakirdan.
A root in any commutative binary algebra can witness a missing prime power in
the order. Different prime factors may use different roots. For the analytic
range the natural algebra is the finite field with q^r elements. The cutoff
is suggested by Katz's character-sum bound (JAMS 2 (1989), 197–200) as applied
to a field-generating affine line in the Frobenius kernel.

Below the cutoff there are finitely many m for each fixed k. The finite steps
collect the complete small-k finite range for a separate, explicit certificate.
-/

namespace OMA.R_oeis_a046932_R1_H2_R2

open Polynomial OMA.S_oeis_a046932

lemma root_power {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    {n t : ℕ} (x : K) (hx : x^n+x+1 = 0)
    (ht : (X^n+X+1 : (ZMod 2)[X]) ∣ X^t+1) : x^t = 1 := by
  obtain ⟨g,hg⟩ := ht
  have ev := congrArg (Polynomial.aeval x) hg
  simp only [map_add,map_one,map_mul,map_pow,aeval_X,hx,zero_mul] at ev
  have htwo : (2 : K) = 0 := by
    simpa only [map_ofNat,map_zero] using
      congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
  linear_combination ev - htwo

lemma lower_from_witnesses {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    {n D : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ∣ D → ∃ x : K,
      x^n+x+1=0 ∧ x^D=1 ∧ x^(D/p)≠1) : D ∣ a n := by
  let S := {t : ℕ | 0 < t ∧ (X^n+X+1 : (ZMod 2)[X]) ∣ X^t+1}
  change D ∣ sInf S
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  set t := sInf S
  have ht : t ∈ S := Nat.sInf_mem h
  by_contra hn
  let g := D.gcd t
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgt : g ∣ t := Nat.gcd_dvd_right _ _
  have hmul : D / g * g = D := Nat.div_mul_cancel hgd
  have hne : D / g ≠ 1 := by
    intro he
    rw [he,one_mul] at hmul
    exact hn (hmul ▸ hgt)
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd hne
  have hsplit : D = p*(b*g) := by rw [← mul_assoc,← hb,hmul]
  have hpg : g ∣ D/p := by
    refine ⟨b, ?_⟩
    rw [hsplit,Nat.mul_div_cancel_left _ hp.pos,mul_comm]
  obtain ⟨x,hx,hxD,hxp⟩ := hw p hp ⟨b*g,hsplit⟩
  have hxg : orderOf x ∣ g := Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr hxD)
    (orderOf_dvd_iff_pow_eq_one.mpr (root_power x hx ht.2))
  exact hxp (orderOf_dvd_iff_pow_eq_one.mp (hxg.trans hpg))

/-- The large-field regime, where the character-sum estimate beats the field size. -/
def H1 : Prop := ∀ k m : ℕ, 2 ≤ k → 1 ≤ m → (a k - 1)^2 < 2^m →
    let N := (2^(k*m)-1)/(2^m-1)
    let D := (2^(a k*m)-1)/(2^m-1)
    ∀ p : ℕ, p.Prime → p ∣ D → ∃ x : GaloisField 2 (m*a k),
      x^N+x+1=0 ∧ x^D=1 ∧ x^(D/p)≠1

/-- Fields below the cutoff for k at least six, omitting the four certified fields at k = 6. -/
def H2 : Prop := ∀ k m : ℕ, 6 ≤ k → 1 ≤ m → (k = 6 → 5 ≤ m) → 2^m ≤ (a k - 1)^2 →
    let N := (2^(k*m)-1)/(2^m-1)
    let D := (2^(a k*m)-1)/(2^m-1)
    ∀ p : ℕ, p.Prime → p ∣ D → ∃ x : GaloisField 2 (m*a k),
      x^N+x+1=0 ∧ x^D=1 ∧ x^(D/p)≠1

/-- The finite small-field certificate for k = 2, 3, 4 and 5. -/
def H3 : Prop := ∀ k m : ℕ, 2 ≤ k → k ≤ 5 → 1 ≤ m → 2^m ≤ (a k-1)^2 →
    (2^(a k*m)-1)/(2^m-1) ∣ a ((2^(k*m)-1)/(2^m-1))

/-- The first four certified fields for k = 6. -/
def H4 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
    (2^(a 6*m)-1)/(2^m-1) ∣ a ((2^(6*m)-1)/(2^m-1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a046932_R1.H2 := by
  intro large small finite six k m hk hm
  by_cases h : (a k - 1)^2 < 2^m
  · exact lower_from_witnesses (large k m hk hm h)
  · by_cases h₅ : k ≤ 5
    · exact finite k m hk h₅ hm (by omega)
    · by_cases he : k = 6
      · subst k
        by_cases short : m ≤ 4
        · exact six m hm short
        · exact lower_from_witnesses (small 6 m (by decide) hm (by omega) (by omega))
      · exact lower_from_witnesses (small k m (by omega) hm (by omega) (by omega))

end OMA.R_oeis_a046932_R1_H2_R2
