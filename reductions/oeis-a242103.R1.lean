import OMAStatements.S_oeis_a242103

-- Reduction oeis-a242103.R1 of A242103: Numbers m such that m^2 - 1 is the product of three distinct Fibonacci numbers > 1.
-- Credit: @vovakirdan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242103_R1

open OMA.S_oeis_a242103

-- Three Fibonacci factors, none equal to F_5.
def H1 : Prop :=
  ∀ i j k : ℕ, 3 ≤ i → i < j → j < k → 28 < k →
    i ≠ 5 → j ≠ 5 → k ≠ 5 →
    ∀ m : ℕ, m ^ 2 = Nat.fib i * Nat.fib j * Nat.fib k + 1 →
      m ∉ ({9, 14, 121, 329, 659, 4523, 7307, 212533} : Finset ℕ) →
        ∃ n : ℕ, m = lucas n

-- For a factor F_5 = 5, Catalan's identity excludes the balanced even-gap region.
-- The remaining pairs have odd difference, or a gap too wide for that estimate.
def H2 : Prop :=
  ∀ i j : ℕ, 3 ≤ i → i < j → 28 < j → i ≠ 5 → j ≠ 5 →
    (∀ d : ℕ, j = i + 2 * d → 2 * lucas (i + d) ≤ 5 * Nat.fib d ^ 2 + 6) →
    ∀ m : ℕ, m ^ 2 = 5 * Nat.fib i * Nat.fib j + 1 →
      m ∉ ({9, 14, 121, 329, 659, 4523, 7307, 212533} : Finset ℕ) →
        ∃ n : ℕ, m = lucas n

lemma lucas_fib (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [lucas, Nat.fib_add_two]
    change lucas (n + 1) + lucas n + (Nat.fib n + Nat.fib (n+1)) = 2 * Nat.fib ((n + 1) + 2)
    have h := @Nat.fib_add_two (n+1)
    omega

lemma lucas_cassini (n : ℕ) :
    (lucas n : ℤ)^2 - 5 * Int.fib n ^ 2 = 4 * (-1 : ℤ)^n := by
  have hl := lucas_fib n
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (n : ℤ)
  have hr := Int.fib_add_two ((n : ℤ)-1)
  have he : (n : ℤ)-1+2 = n+1 := by omega
  have he' : (n : ℤ)-1+1 = n := by omega
  rw [he, he'] at hr
  have hl' : (lucas n : ℤ) + Int.fib n = 2 * Int.fib ((n : ℤ)+1) := by
    rw [← Nat.cast_add_one, Int.fib_natCast, Int.fib_natCast]
    exact_mod_cast hl
  simp only [Int.natAbs_natCast] at hc
  rw [← hc]
  rw [show Int.fib ((n : ℤ)-1) = Int.fib ((n:ℤ)+1) - Int.fib n by omega]
  rw [show (lucas n : ℤ) = 2 * Int.fib ((n : ℤ)+1) - Int.fib n by omega]
  ring

lemma balanced (m i d : ℕ)
    (hs : m^2 = 5 * Nat.fib i * Nat.fib (i+2*d) + 1)
    (hgap : 5 * Nat.fib d ^ 2 + 6 < 2 * lucas (i+d)) : m = lucas (i+d) := by
  have hcat := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (i : ℤ) (d : ℤ)
  simp only [Int.natAbs_natCast] at hcat
  have hcas := lucas_cassini (i+d)
  push_cast at hcas
  have he : (m : ℤ)^2 = 5 * Int.fib i * Int.fib ((i : ℤ) + 2 * d) + 1 := by
    rw [show (i : ℤ) + 2 * d = ((i + 2 * d : ℕ) : ℤ) by push_cast; ring, Int.fib_natCast, Int.fib_natCast]
    exact_mod_cast hs
  have hg : 5 * Int.fib d ^ 2 + 6 < 2 * (lucas (i+d) : ℤ) := by
    rw [Int.fib_natCast]
    exact_mod_cast hgap
  have hnear : -(5 * Int.fib d ^ 2 + 5) ≤ (m : ℤ)^2 - (lucas (i+d) : ℤ)^2 ∧
        (m : ℤ)^2 - (lucas (i+d) : ℤ)^2 ≤ 5 * Int.fib d ^ 2 + 5 := by
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] at hcat
    all_goals rcases neg_one_pow_eq_or ℤ (i+d) with h' | h'
    all_goals rw [h'] at hcas
    all_goals constructor <;> nlinarith [sq_nonneg (Int.fib (d:ℤ))]
  rcases lt_trichotomy m (lucas (i+d)) with h | h | h
  · have hh : (m : ℤ) + 1 ≤ (lucas (i+d) : ℤ) := by omega
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (m:ℤ)+1) hh]
  · exact h
  · have hh : (lucas (i+d) : ℤ) + 1 ≤ (m : ℤ) := by omega
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (lucas (i+d):ℤ)+1) hh]

-- Exhaust the ordered triples with largest index at most 28, the largest
-- index needed for the eight exceptions in the sequence entry.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
lemma finiteCases :
    ∀ k j i : Fin 29, i < j → j < k → 3 ≤ i.val →
      let T := Nat.fib i.val * Nat.fib j.val * Nat.fib k.val + 1
      Nat.sqrt T ^ 2 = T →
        Nat.sqrt T ∈ ([9, 14, 121, 329, 659, 4523, 7307, 212533] : List ℕ) ++
          [7, 11, 29, 76, 199, 521, 1364, 3571, 9349, 24476, 64079, 167761, 439204] := by
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
lemma finiteLucas : ∀ m ∈ ([7, 11, 29, 76, 199, 521, 1364, 3571, 9349,
    24476, 64079, 167761, 439204] : List ℕ), ∃ k : Fin 28, m = lucas k := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242103.main := by
  intro h₁ h₂ m hm hExc
  obtain ⟨hmpos, i, j, k, fi, fij, fjk, hprod⟩ := hm
  have hi : 3 ≤ i := by
    by_contra! h
    have := Nat.fib_mono (show i ≤ 2 by omega)
    simp at this
    omega
  have hij : i < j := by
    by_contra! h
    exact (not_lt_of_ge (Nat.fib_mono h)) fij
  have hjk : j < k := by
    by_contra! h
    exact (not_lt_of_ge (Nat.fib_mono h)) fjk
  have hs : m ^ 2 = Nat.fib i * Nat.fib j * Nat.fib k + 1 := by
    have : 0 < m ^ 2 := by positivity
    omega
  by_cases hk : k ≤ 28
  · have ht := finiteCases ⟨k, by omega⟩ ⟨j, by omega⟩ ⟨i, by omega⟩ hij hjk hi
    dsimp only at ht
    rw [← hs, Nat.sqrt_eq'] at ht
    rcases List.mem_append.mp (ht rfl) with he | hl
    · exfalso
      apply hExc
      simpa using he
    · obtain ⟨l, hl⟩ := finiteLucas m hl
      exact ⟨l, hl⟩
  have hlarge : 28 < k := by omega
  have withFive (u : ℕ) (hu : 3 ≤ u) (huk : u < k) (hu5 : u ≠ 5)
      (hs' : m ^ 2 = 5 * Nat.fib u * Nat.fib k + 1) : ∃ n : ℕ, m = lucas n := by
    by_cases h : ∃ d : ℕ, k = u + 2 * d ∧ 5 * Nat.fib d ^ 2 + 6 < 2 * lucas (u + d)
    · obtain ⟨d, hd, hg⟩ := h
      rw [hd] at hs'
      exact ⟨u+d, balanced m u d hs' hg⟩
    · exact h₂ u k hu huk hlarge hu5 (by omega)
        (fun d hd => le_of_not_gt (fun hg => h ⟨d, hd, hg⟩)) m hs' hExc
  have h5 : Nat.fib 5 = 5 := by decide +kernel
  by_cases hi5 : i = 5
  · subst i
    exact withFive j (by omega) hjk (by omega) (by simpa [h5] using hs)
  by_cases hj5 : j = 5
  · subst j
    exact withFive i hi (by omega) hi5 (by simpa [h5, mul_comm, mul_assoc, mul_left_comm] using hs)
  exact h₁ i j k hi hij hjk hlarge hi5 hj5 (by omega) m hs hExc

end OMA.R_oeis_a242103_R1
