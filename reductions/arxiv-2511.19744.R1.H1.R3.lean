import OMAReductions.R_arxiv_2511_19744_R1
import Mathlib.NumberTheory.Bernoulli

/-!
# Toda primes and a scaled Bernoulli denominator

Source: Stephen McKean, *Toda primes*, arXiv:2511.19744, Definition 1.1 and §5.1.
Credit: @vovakirdan

For every positive n, the reduced denominator of 4n times B_(4n) is squarefree.
Its prime divisors are exactly the Toda primes of n. The von Staudt–Clausen sum
writes this rational as an integer minus a sum of fractions 4n/p. The individual
denominators are distinct primes or one. Isolating a single term rules out
cancellation of its prime against the remaining terms.

For a positive multiple of 55, the two open arithmetic claims below ask if that
denominator can be one or a prime. Squarefreeness makes these the only two
ways it can have fewer than two distinct prime divisors.
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R3

open Finset OMA.S_arxiv_2511_19744

lemma scaled_denominator {n : ℕ} (hn : 0 < n) :
    Squarefree (((4 * n : ℕ) : ℚ) * bernoulli (4 * n)).den ∧
    ∀ p : ℕ, (p.Prime ∧ p ∣ (((4 * n : ℕ) : ℚ) * bernoulli (4 * n)).den) ↔ IsTodaPrime n p := by
  let m := 4 * n
  let S := (range (m + 2)).filter (fun p : ℕ => p.Prime ∧ (p - 1) ∣ m)
  have heq : 2 * (2 * n) = m := by dsimp [m]; omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen (2 * n)
  rw [heq] at hz
  change (z : ℚ) = bernoulli m + ∑ p ∈ S, (1 : ℚ) / p at hz
  let F (p : ℕ) : ℚ := (m : ℚ) / p
  have hscale : (m : ℚ) * bernoulli m = ((m : ℤ) * z : ℤ) - ∑ p ∈ S, F p := by
    push_cast
    rw [hz, mul_add, Finset.mul_sum]
    simp [F, div_eq_mul_inv]
  have hden : ((m : ℚ) * bernoulli m).den ∣ ∏ p ∈ S, (F p).den := by
    rw [hscale, sub_eq_add_neg, Rat.intCast_add_den, Rat.neg_den]
    exact Rat.den_sum_dvd_prod_den S F
  have hS {p : ℕ} (h : p ∈ S) : p.Prime ∧ (p - 1) ∣ m := (mem_filter.mp h).2
  have hF {p : ℕ} (h : p ∈ S) : (F p).den ∣ p := by
    have := Rat.mul_den_dvd (m : ℚ) ((1 : ℚ) / p)
    simpa [F, div_eq_mul_inv, (hS h).1.ne_zero] using this
  have hfree : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (hS hp).1.squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS hp).1 (hS hq).1).mpr hpq)
  refine ⟨hfree.squarefree_of_dvd (hden.trans (Finset.prod_dvd_prod_of_dvd _ _ fun _ h => hF h)), ?_⟩
  intro p
  constructor
  · rintro ⟨hp, hpd⟩
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 (hpd.trans hden)
    have he := (Nat.prime_dvd_prime_iff_eq hp (hS hq).1).mp (hpq.trans (hF hq))
    subst q
    have hnm : ¬ p ∣ m := by
      rintro ⟨t, ht⟩
      have hFp : F p = t := by simp [F, ht, Nat.cast_mul, (hS hq).1.ne_zero]
      rw [hFp] at hpq
      simp [hp.not_dvd_one] at hpq
    have hodd := hp.odd_of_ne_two (by rintro rfl; exact hnm (by dsimp [m]; omega))
    exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of hp hodd (hS hq).2
      fun h => hnm (h.trans (by dsimp [m]; exact dvd_mul_left _ _))
  · rintro ⟨hp, _, hpm, hcop⟩
    have hm : 0 < m := by dsimp [m]; omega
    have hp2 := hp.two_le
    have hpos : 0 < p - 1 := by omega
    have hpm' : p - 1 ∣ m := hpm
    have hpS : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by
      have := Nat.le_of_dvd hm hpm'; omega), hp, hpm'⟩
    have hnondvd : ¬ p ∣ m := by
      intro h
      rw [← Nat.div_mul_cancel hpm'] at h
      rcases hp.dvd_mul.mp h with h | h
      · exact (hp.coprime_iff_not_dvd.mp hcop) h
      · have := Nat.le_of_dvd hpos h
        omega
    have hFp : (F p).den = p := by
      have h := Rat.den_div_eq_of_coprime (a := (m : ℤ)) (b := (p : ℤ))
        (by exact_mod_cast hp.pos) (by simpa using (hp.coprime_iff_not_dvd.mpr hnondvd).symm)
      apply Int.ofNat_inj.mp
      simpa only [F, Int.cast_natCast] using h
    let T := S.erase p
    have hD : F p = ((m : ℤ) * z : ℤ) - (m : ℚ) * bernoulli m - ∑ q ∈ T, F q := by
      have hx := Finset.sum_erase_add S F hpS
      change ∑ q ∈ T, F q + F p = ∑ q ∈ S, F q at hx
      linarith only [hx, hscale]
    have hdvd := Rat.sub_den_dvd (((m : ℤ) * z : ℤ) - (m : ℚ) * bernoulli m) (∑ q ∈ T, F q)
    rw [← hD, hFp, sub_eq_add_neg, Rat.intCast_add_den, Rat.neg_den] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨hp, h⟩
    · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 (h.trans (Rat.den_sum_dvd_prod_den T F))
      obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
      exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hp (hS hqS).1).mp
        (hpq.trans (hF hqS))).symm)

/-- The scaled Bernoulli number is nonintegral on every positive multiple of 55. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 55 ∣ n →
  1 < (((4 * n : ℕ) : ℚ) * bernoulli (4 * n)).den

/-- Its denominator is never a prime (denominator one would also meet this condition). -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 55 ∣ n →
  ¬ (((4 * n : ℕ) : ℚ) * bernoulli (4 * n)).den.Prime

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H1 := by
  intro h₁ h₂ n hn h55
  let d := (((4 * n : ℕ) : ℚ) * bernoulli (4 * n)).den
  obtain ⟨hs, hT⟩ := scaled_denominator hn
  have hd : 1 < d := h₁ n hn h55
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  by_contra hnone
  have he : d.primeFactors = {p} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hm, ?_⟩
    intro q hq
    by_contra hne
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
    exact hnone ⟨q, p, hne, (hT q).mp ⟨hprime, hdvd⟩, (hT p).mp ⟨hp, hpd⟩⟩
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  change ∏ i ∈ d.primeFactors, i = d at hprod
  rw [he, Finset.prod_singleton] at hprod
  have hdprime : d.Prime := hprod ▸ hp
  exact h₂ n hn h55 hdprime

end OMA.R_arxiv_2511_19744_R1_H1_R3
