import OMAReductions.R_mse_4887134_R2

-- Reduction mse-4887134.R2.H1.R1 of step mse-4887134.R2.H1
-- Credit: @vovakirdan

namespace OMA.R_mse_4887134_R2_H1_R1

-- A semiprime would divide a smaller Mersenne number with one common exponent.
def H1 : Prop :=
  ∀ k p q : ℕ, 1 ≤ k → (3 * 2 ^ k + 1).Coprime (11 * 19 * 37 * 61 * 181) →
    p.Prime → q.Prime → p ≠ q → p * q = 3 * 2 ^ k + 1 →
    let d := Nat.gcd (p - 1) (q - 1)
    k + 2 ≤ d → ¬ p * q ∣ 2 ^ d - 1

-- With at least three factors, test either base using the cofactor of a prime.
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let N := 3 * 2 ^ k + 1
    N.Coprime (11 * 19 * 37 * 61 * 181) → Squarefree N → 3 ≤ N.primeFactors.card →
      ∃ p ∈ N.primeFactors,
        let d := Nat.gcd (N / p - 1) (p - 1)
        ¬ (2 ^ d ≡ 1 [MOD p] ∧ 3 ^ (2*d) ≡ 1 [MOD p])

set_option maxRecDepth 8192 in
lemma passes_sieve (k : ℕ)
    (test : ∀ p : ℕ, p.Prime → p ∣ 3 * 2 ^ k + 1 →
      2 ^ Nat.gcd (3 * 2 ^ k) (p-1) ≡ 1 [MOD p]) :
    (3 * 2 ^ k + 1).Coprime (11 * 19 * 37 * 61 * 181) := by
  have gbound : (3 * 2 ^ k).gcd 180 ∣ 12 := by
    have hc : (2 ^ k).Coprime 45 := (by decide : Nat.Coprime 2 45).pow_left k
    have h := Nat.gcd_mul_left_dvd_mul_gcd 180 3 (2 ^ k)
    rw [show 180 = 45 * 4 by decide, Nat.gcd_mul_right_right_of_gcd_eq_one hc] at h
    exact h.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have exclude (p : ℕ) (hp : p.Prime) (hd : p-1 ∣ 180) (bad : ¬ 2^12 ≡ 1 [MOD p]) :
      Nat.Coprime (3*2^k+1) p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hn
    obtain ⟨b,hb⟩ := (Nat.dvd_gcd (Nat.gcd_dvd_left (3*2^k) (p-1))
      ((Nat.gcd_dvd_right _ _).trans hd)).trans gbound
    have ht := (test p hp hn).pow b
    apply bad
    simpa [hb, pow_mul] using ht
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨exclude 11 (by decide) (by decide) (by decide),
      exclude 19 (by decide) (by decide) (by decide)⟩,
      exclude 37 (by decide) (by decide) (by decide)⟩,
      exclude 61 (by decide) (by decide) (by decide)⟩,
      exclude 181 (by decide) (by decide) (by decide)⟩

lemma cofactor_gcd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y-1).gcd (x-1) = (y-1).gcd (x-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  rw [show (a+1)*(b+1)-1 = a*(b+1)+b by rw [Nat.add_mul, one_mul]; omega]
  simp

lemma base_three {k p d : ℕ} (hp : p ∣ 3*2^k+1) (hd : 2^d ≡ 1 [MOD p]) :
    3^(2*d) ≡ 1 [MOD p] := by
  apply OMA.R_mse_4887134_R2.cast_power.mpr
  have ht := OMA.R_mse_4887134_R2.cast_power.mp hd
  simp only [Nat.cast_ofNat] at ht ⊢
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  push_cast at hzero
  have hneg : (3 : ZMod p) * 2^k = -1 := by linear_combination hzero
  have hsq : ((3 : ZMod p) * 2^k) ^ (2*d) = 1 := by
    rw [hneg, pow_mul]
    norm_num
  have hone : ((2 : ZMod p)^k)^(2*d) = 1 := by
    rw [← pow_mul, show k*(2*d)=d*(2*k) by ring, pow_mul, ht, one_pow]
  simpa only [mul_pow, hone, mul_one] using hsq

theorem main : H1 → H2 → OMA.R_mse_4887134_R2.H1 := by
  intro h₁ h₂ k hk hsf ht
  let N := 3*2^k+1
  change Nat.Prime N
  have hN : 1 < N := by dsimp [N]; have := Nat.two_pow_pos k; omega
  have hsieve := passes_sieve k ht
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  change ∏ p ∈ N.primeFactors, p = N at hprod
  have test (p : ℕ) (hp : p ∈ N.primeFactors) :
      2 ^ (Nat.gcd (N / p - 1) (p-1)) ≡ 1 [MOD p] := by
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have heq : p*(N/p) = N := Nat.mul_div_cancel' hdiv
    have hy : 0 < N/p := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hprime.pos
    have hg := cofactor_gcd hprime.pos hy
    rw [heq] at hg
    rw [← hg]
    exact ht p hprime hdiv
  by_cases hcard : 3 ≤ N.primeFactors.card
  · obtain ⟨p,hp,hbad⟩ := h₂ k hk hsieve hsf hcard
    exact False.elim (hbad ⟨test p hp, base_three (Nat.mem_primeFactors.mp hp).2.1 (test p hp)⟩)
  have hc : N.primeFactors.card ≠ 0 := by
    intro he
    rw [Finset.card_eq_zero.mp he] at hprod
    simp at hprod
    omega
  by_cases hc1 : N.primeFactors.card = 1
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc1
    have hprime := Nat.prime_of_mem_primeFactors (show p ∈ N.primeFactors by simp [hp])
    simp [hp] at hprod
    exact hprod ▸ hprime
  have hc2 : N.primeFactors.card = 2 := by omega
  obtain ⟨p,q,hpq,hs⟩ := Finset.card_eq_two.mp hc2
  have hp : p ∈ N.primeFactors := by simp [hs]
  have hq : q ∈ N.primeFactors := by simp [hs]
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have hmul : p*q = N := by simpa [hs,hpq] using hprod
  let d := Nat.gcd (p-1) (q-1)
  have htp := test p hp
  have htq := test q hq
  rw [← hmul, Nat.mul_div_cancel_left _ pp.pos, Nat.gcd_comm] at htp
  rw [← hmul, Nat.mul_div_cancel _ qp.pos] at htq
  have hdiv : p*q ∣ 2^d-1 := (Nat.coprime_primes pp qp |>.2 hpq).mul_dvd_of_dvd_of_dvd
    htp.symm.dvd' htq.symm.dvd'
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by have := pp.two_le; omega)
  have hlt : 1 < 2^d := one_lt_pow₀ (by decide) hdpos.ne'
  have hpow := Nat.le_of_dvd (show 0 < 2^d-1 by omega) hdiv
  rw [hmul] at hpow
  have hlarge : k+2 ≤ d := by
    by_contra! h
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ k+1 by omega)
    rw [pow_succ] at hb
    dsimp [N] at hpow
    omega
  exact False.elim (h₁ k p q hk hsieve pp qp hpq hmul hlarge hdiv)

end OMA.R_mse_4887134_R2_H1_R1
