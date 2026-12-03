import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1

namespace QuadrupletWheel

theorem prime_of_sieved {n b : ℕ} (hn : 2 ≤ n) (hb : n ≤ b)
    (htwo : ¬ 2 ∣ n) (hthree : ¬ 3 ∣ n) (hfive : ¬ 5 ∣ n)
    (hs : ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ b → ¬ q ∣ n) : n.Prime := by
  by_contra hc
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd n
  have hq7 : 7 ≤ q := by
    by_contra! h
    have small : ∀ p : Fin 7, p.val.Prime → p.val = 2 ∨ p.val = 3 ∨ p.val = 5 := by
      decide +kernel
    rcases small ⟨q, h⟩ hq with h2 | h3 | h5
    · exact htwo (h2 ▸ hd)
    · exact hthree (h3 ▸ hd)
    · exact hfive (h5 ▸ hd)
  exact hs q hq hq7 ((Nat.minFac_sq_le_self (by omega) hc).trans hb) hd

end QuadrupletWheel

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H1 := by
  intro sieve
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hs⟩ := sieve N
  have prime (r : ℕ) (hr : r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19) : (30 * k + r).Prime := by
    apply QuadrupletWheel.prime_of_sieved (b := 30 * k + 19)
    all_goals try (rcases hr with rfl | rfl | rfl | rfl <;> omega)
    intro q hq hq7 hsq
    obtain ⟨h11, h13, h17, h19⟩ := hs q hq hq7 hsq
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨30 * k + 11, ?_, by omega⟩
  exact ⟨prime 11 (by decide), prime 13 (by decide), prime 17 (by decide), prime 19 (by decide)⟩
