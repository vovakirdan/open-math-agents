import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R3

-- Reduction Erdos1107.erdos_1107.variants.two.R3.H2.R1 of step Erdos1107.erdos_1107.variants.two.R3.H2
-- Credit: @vovakirdan

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1

open Filter

-- Large squarefree kernels, with logarithmically varying prime index.
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, Squarefree m → m % 8 = 7 →
    ∀ k ≤ Nat.log 2 (m ^ 3),
      let q := Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k
      ¬ q ∣ m → ∃ x y z : ℕ, q ^ 3 * x ^ 2 + y ^ 2 + z ^ 2 = m

-- The complementary range, in which the square multiplier dominates its kernel.
def H2 : Prop :=
  ∀ᶠ s : ℕ in atTop, Odd s → ∀ m < s, Squarefree m → m % 8 = 7 →
    ∀ k ≤ Nat.log 2 (s ^ 2 * m),
      let q := Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k
      ¬ q ∣ s ^ 2 * m →
        ∃ x y z : ℕ, q ^ 3 * x ^ 2 + y ^ 2 + z ^ 2 = s ^ 2 * m

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R3.H2 := by
  intro h₁ h₂
  obtain ⟨A, hA⟩ := eventually_atTop.1 h₁
  obtain ⟨B, hB⟩ := eventually_atTop.1 h₂
  filter_upwards [eventually_gt_atTop (max A B ^ 3)] with n hn
  intro hn8 k hk hprime
  obtain ⟨m, s, rfl, hm⟩ := Nat.sq_mul_squarefree n
  have hsodd : Odd s := by
    rw [Nat.odd_iff]
    by_contra he
    have hs2 : 2 ∣ s := by omega
    have hn2 : 2 ∣ s ^ 2 * m :=
      dvd_mul_of_dvd_left (hs2.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have := Nat.odd_iff.mp hsodd
    have hlt : s % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [Nat.pow_mod]
    interval_cases v : s % 8 <;> omega
  rw [Nat.mul_mod, hs8, one_mul, Nat.mod_mod] at hn8
  by_cases h : s ≤ m
  · have hsize : s ^ 2 * m ≤ m ^ 3 := by
      simpa [pow_succ] using Nat.mul_le_mul_right m (Nat.pow_le_pow_left h 2)
    have hgrowth : A ≤ m := by
      by_contra! hsmall
      have := Nat.pow_le_pow_left (hsmall.le.trans (le_max_left A B)) 3
      omega
    obtain ⟨x, y, z, hxyz⟩ := hA m hgrowth hm hn8 k
      (hk.trans (Nat.log_mono_right hsize)) (fun hd => hprime (dvd_mul_of_dvd_right hd _))
    exact ⟨s * x, s * y, s * z, by rw [← hxyz]; ring⟩
  · have hlt : m < s := by omega
    have hsize : s ^ 2 * m ≤ s ^ 3 := by
      rw [show s ^ 3 = s ^ 2 * s by ring]
      exact Nat.mul_le_mul_left (s ^ 2) hlt.le
    have hgrowth : B ≤ s := by
      by_contra! hsmall
      have := Nat.pow_le_pow_left (hsmall.le.trans (le_max_right A B)) 3
      omega
    exact hB s hgrowth hsodd m hlt hm hn8 k hk hprime

end OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1
