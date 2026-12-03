import OMAReductions.R_mo_507228_R1
import Mathlib

-- Credit: @vovakirdan
-- Rescaling three consecutive factors by constants whose product is one gives
-- affine families. The remaining cases lie in 196 of 4641 residue classes
-- and avoid two additional infinite families of divisors.
namespace OMA.R_mo_507228_R1_H2_R1

open OMA.S_mo_507228

private lemma triple {n : ℕ} (r x y z : ℕ) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hs : x+y+z = n) (hp : x*y*z = r*(r+1)*(r+2)) : sumWithProduct 3 n := by
  refine ⟨r, hr, ![x,y,z], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp_all
  · simpa [Fin.sum_univ_succ, Nat.add_assoc] using hs
  · simpa [Fin.prod_univ_succ, Nat.mul_assoc] using hp

private lemma cubic_family {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hd : 2*m^3+1 ∣ n) : sumWithProduct 3 n := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 0 < t := by by_contra! h; simp [show t = 0 by omega] at hn
  let r := m^2*t-1
  have hm2 : 2 ≤ m^2 := by nlinarith
  have hmt : 2 ≤ m^2*t := le_trans hm2 (Nat.le_mul_of_pos_right _ ht)
  have hr : 0 < r := by dsimp [r]; omega
  have hrt : r+1 = m^2*t := by dsimp [r]; omega
  apply triple r (m*r) t (m*(r+2)) hr (by positivity) ht (by positivity)
  · calc
      m*r + t + m*(r+2) = 2*m*(r+1)+t := by ring
      _ = (2*m^3+1)*t := by rw [hrt]; ring
  · calc
      m*r*t*(m*(r+2)) = r*(m^2*t)*(r+2) := by ring
      _ = r*(r+1)*(r+2) := by rw [← hrt]

private lemma odd_cubic_family {n m : ℕ} (hn : 5 < n) (hnodd : Odd n) (hm : Odd m)
    (hd : m^3+4 ∣ n) : sumWithProduct 3 n := by
  obtain ⟨t,rfl⟩ := hd
  have htodd : Odd t := (Nat.odd_mul.mp hnodd).2
  have hmp : Odd (m^2) := hm.pow
  obtain ⟨s,hs⟩ := hmp.mul htodd
  have hmt : m^2*t = 2*s+1 := by omega
  have ht : 0 < t := by obtain ⟨j,hj⟩ := htodd; omega
  have hmpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  have hspos : 0 < s := by
    by_contra! h
    have hu : m^2*t = 1 := by omega
    have hm1 := Nat.le_mul_of_pos_right (m^2) ht
    have htbound := Nat.le_mul_of_pos_left t (pow_pos hmpos 2)
    have ht1 : t = 1 := by omega
    have hmb : m ≤ m^2 := by simpa using Nat.pow_le_pow_right hmpos (by decide : 1 ≤ 2)
    have hme : m=1 := by omega
    simp [hme,ht1] at hn
  apply triple (2*s) (m*s) (4*t) (m*(s+1)) (by positivity) (by positivity) (by positivity) (by positivity)
  · calc
      m*s + 4*t + m*(s+1) = m*(2*s+1)+4*t := by ring
      _ = (m^3+4)*t := by rw [← hmt]; ring
  · calc
      m*s*(4*t)*(m*(s+1)) = (2*s)*(m^2*t)*(2*s+2) := by ring
      _ = (2*s)*(2*s+1)*(2*s+2) := by rw [hmt]

private lemma cover3 {n : ℕ} (hn : 40 ≤ n)
    (h : n % 3 ∈ ([0] : List ℕ)) : sumWithProduct 3 n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  let t := (n - 3) / 3
  have ht : 0 < t := by dsimp [t]; omega
  have hsum : n = 3*t+3 := by dsimp [t]; omega
  apply triple t t (t+1) (t+2)
  all_goals first | positivity | omega

private lemma cover7 {n : ℕ} (hn : 40 ≤ n)
    (h : n % 7 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ)) : sumWithProduct 3 n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · let t := (n - 8) / 7
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 7*t+8 := by dsimp [t]; omega
    apply triple (2*t+1) (2*t+1) (t+1) (4*t+6)
    all_goals first | positivity | omega | ring
  · let t := (n - 2) / 7
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 7*t+2 := by dsimp [t]; omega
    apply triple (2*t) (4*t) (2*t+1) (t+1)
    all_goals first | positivity | omega | ring
  · let t := (n - 3) / 7
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 7*t+3 := by dsimp [t]; omega
    apply triple (2*t) (2*t) (4*t+2) (t+1)
    all_goals first | positivity | omega | ring
  · let t := (n - 4) / 7
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 7*t+4 := by dsimp [t]; omega
    apply triple (2*t) t (4*t+2) (2*t+2)
    all_goals first | positivity | omega | ring
  · let t := (n - 5) / 7
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 7*t+5 := by dsimp [t]; omega
    apply triple (2*t) t (2*t+1) (4*t+4)
    all_goals first | positivity | omega | ring
  · let t := (n - 6) / 7
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 7*t+6 := by dsimp [t]; omega
    apply triple (2*t+1) (4*t+2) (t+1) (2*t+3)
    all_goals first | positivity | omega | ring

private lemma cover13 {n : ℕ} (hn : 40 ≤ n)
    (h : n % 13 ∈ ([2, 5, 6, 7, 8, 11] : List ℕ)) : sumWithProduct 3 n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · let t := (n - 15) / 13
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 13*t+15 := by dsimp [t]; omega
    apply triple (3*t+2) (3*t+2) (t+1) (9*t+12)
    all_goals first | positivity | omega | ring
  · let t := (n - 5) / 13
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 13*t+5 := by dsimp [t]; omega
    apply triple (3*t) t (9*t+3) (3*t+2)
    all_goals first | positivity | omega | ring
  · let t := (n - 6) / 13
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 13*t+6 := by dsimp [t]; omega
    apply triple (3*t+1) (9*t+3) (3*t+2) (t+1)
    all_goals first | positivity | omega | ring
  · let t := (n - 7) / 13
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 13*t+7 := by dsimp [t]; omega
    apply triple (3*t) t (3*t+1) (9*t+6)
    all_goals first | positivity | omega | ring
  · let t := (n - 8) / 13
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 13*t+8 := by dsimp [t]; omega
    apply triple (3*t+1) (3*t+1) (9*t+6) (t+1)
    all_goals first | positivity | omega | ring
  · let t := (n - 11) / 13
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 13*t+11 := by dsimp [t]; omega
    apply triple (3*t+2) (9*t+6) (t+1) (3*t+4)
    all_goals first | positivity | omega | ring

private lemma cover17 {n : ℕ} (hn : 40 ≤ n)
    (h : n % 17 ∈ ([0, 6, 11] : List ℕ)) : sumWithProduct 3 n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · let t := (n - 17) / 17
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 17*t+17 := by dsimp [t]; omega
    apply triple (4*t+3) (8*t+6) (t+1) (8*t+10)
    all_goals first | positivity | omega | ring
  · let t := (n - 6) / 17
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 17*t+6 := by dsimp [t]; omega
    apply triple (4*t) t (8*t+2) (8*t+4)
    all_goals first | positivity | omega | ring
  · let t := (n - 11) / 17
    have ht : 0 < t := by dsimp [t]; omega
    have hsum : n = 17*t+11 := by dsimp [t]; omega
    apply triple (4*t+2) (8*t+4) (8*t+6) (t+1)
    all_goals first | positivity | omega | ring

def H1 : Prop := ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n % 21 = 7 →
    n % 13 ∉ ([2, 5, 6, 7, 8, 11] : List ℕ) →
    n % 17 ∉ ([0, 6, 11] : List ℕ) →
    (∀ m : ℕ, 2 ≤ m → ¬ (2*m^3+1) ∣ n) →
    (Odd n → ∀ m : ℕ, Odd m → ¬ (m^3+4) ∣ n) → sumWithProduct 3 n

def H2 : Prop := ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n % 21 = 14 →
    n % 13 ∉ ([2, 5, 6, 7, 8, 11] : List ℕ) →
    n % 17 ∉ ([0, 6, 11] : List ℕ) →
    (∀ m : ℕ, 2 ≤ m → ¬ (2*m^3+1) ∣ n) →
    (Odd n → ∀ m : ℕ, Odd m → ¬ (m^3+4) ∣ n) → sumWithProduct 3 n

theorem main : H1 → H2 → OMA.R_mo_507228_R1.H2 := by
  rintro ⟨M, hM⟩ ⟨N, hN⟩
  refine ⟨max 40 (max M N), by omega, ?_⟩
  intro n hn
  by_cases hcube : ∃ m : ℕ, 2 ≤ m ∧ 2*m^3+1 ∣ n
  · obtain ⟨m,hm,hd⟩ := hcube
    exact cubic_family (by omega) hm hd
  push Not at hcube
  by_cases hodd : Odd n ∧ ∃ m : ℕ, Odd m ∧ m^3+4 ∣ n
  · obtain ⟨hno,m,hm,hd⟩ := hodd
    exact odd_cubic_family (by omega) hno hm hd
  push Not at hodd
  by_cases h13 : n % 13 ∈ ([2, 5, 6, 7, 8, 11] : List ℕ)
  · exact cover13 (by omega) h13
  by_cases h17 : n % 17 ∈ ([0, 6, 11] : List ℕ)
  · exact cover17 (by omega) h17
  by_cases h3 : n % 3 = 0
  · exact cover3 (by omega) (by simp [h3])
  by_cases h7 : n % 7 = 0
  · have hh : n % 21 = 7 ∨ n % 21 = 14 := by omega
    exact hh.elim (fun h => hM n (by omega) h h13 h17 hcube hodd) (fun h => hN n (by omega) h h13 h17 hcube hodd)
  · apply cover7 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end OMA.R_mo_507228_R1_H2_R1
