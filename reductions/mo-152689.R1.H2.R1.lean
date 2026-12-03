import OMAReductions.R_mo_152689_R1

/-!
# Square means on short consecutive windows

Credit: @vovakirdan.
Source: https://mathoverflow.net/questions/152689 (variant 2).

The question is whether a fixed set of window lengths forces constancy.
The parent step asks for eleven successive terms supported on two values when
the sums of three consecutive terms tend to infinity.

Split that step into oscillating sequences and monotone tails. If a monotone
tail has no such block, it must rise at least twice per ten steps. The
two-term square-mean identity forces every rise from a value at least j^4
to reach at least (j+1)^4. Consequently the tail at index 10j is at least
(2j)^4. Tests on windows of lengths two and three also exclude every
nonconstant square of a quadratic polynomial by giving incompatible
identities for its discriminant. These two obstructions are proved below.
-/

namespace OMA.R_mo_152689_R1_H2_R1

lemma bounded_root {x y d : ℤ} (h : y^2 - x^2 = d) (hd : d ≠ 0) : x.natAbs ≤ d.natAbs := by
  have hf : (y-x)*(y+x) = d := by linarith only [h]
  have h₁ := Int.natAbs_le_of_dvd_ne_zero (show y-x ∣ d from ⟨y+x, hf.symm⟩) hd
  have h₂ := Int.natAbs_le_of_dvd_ne_zero (show y+x ∣ d from ⟨y-x, by rw [← hf, mul_comm]⟩) hd
  omega

lemma bounded_quadratic {a b c : ℤ} {D : ℕ}
    (h : ∀ n : ℕ, (a * (n:ℤ)^2 + b*n + c).natAbs ≤ D) : a = 0 ∧ b = 0 := by
  have hc := h 0
  simp at hc
  have vanish (n : ℕ) (hn : 2*D < n) : a*(n:ℤ)+b = 0 := by
    have H := h n
    by_contra hnz
    have hpos : (n : ℤ) ≠ 0 := by omega
    have hd := Int.natAbs_le_of_dvd_ne_zero
      (show (n:ℤ) ∣ a*(n:ℤ)^2+b*n+c-c from ⟨a*n+b, by ring⟩)
      (show a*(n:ℤ)^2+b*n+c-c ≠ 0 by
        rw [show a*(n:ℤ)^2+b*n+c-c = n*(a*n+b) by ring]
        exact mul_ne_zero hpos hnz)
    omega
  have h₁ := vanish (2*D+1) (by omega)
  have h₂ := vanish (2*D+2) (by omega)
  push_cast at h₁ h₂
  have ha : a = 0 := by linarith only [h₁, h₂]
  exact ⟨ha, by simpa [ha] using h₁⟩

theorem quadratic_rigidity (a b c : ℤ)
    (pairs : ∀ n : ℕ, ∃ t : ℤ, (a*(n:ℤ)^2 + b*(n:ℤ) + c)^2 + (a*((n:ℤ)+1)^2 + b*((n:ℤ)+1) + c)^2 = 2*t^2)
    (triples : ∀ n : ℕ, ∃ t : ℤ,
      (a*(n:ℤ)^2 + b*(n:ℤ) + c)^2 + (a*((n:ℤ)+1)^2 + b*((n:ℤ)+1) + c)^2 + (a*((n:ℤ)+2)^2 + b*((n:ℤ)+2) + c)^2 = 3*t^2) :
    a = 0 ∧ b = 0 := by
  have pair_disc : b^2 - 4*a*c = 2*a^2 := by
    by_contra h
    let d := b^2 - 4*a*c - 2*a^2
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    have hb (n : ℕ) : ((2*a)*(n:ℤ)^2 + (2*a+2*b)*n + (2*a+b+2*c)).natAbs ≤ d.natAbs := by
      obtain ⟨t, ht⟩ := pairs n
      apply bounded_root (y := 2*t) _ hd
      dsimp [d]
      linear_combination -2 * ht
    obtain ⟨ha, hb'⟩ := bounded_quadratic hb
    have ha' : a = 0 := by omega
    have hb'' : b = 0 := by omega
    simp [ha',hb''] at h
  have triple_disc : b^2 - 4*a*c = 5*a^2 := by
    by_contra h
    let d := 6*(b^2 - 4*a*c - 5*a^2)
    have hd : d ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr h)
    have hb (n : ℕ) : ((3*a)*(n:ℤ)^2 + (6*a+3*b)*n + (9*a+3*b+3*c)).natAbs ≤ d.natAbs := by
      obtain ⟨t, ht⟩ := triples n
      apply bounded_root (y := 3*t) _ hd
      dsimp [d]
      linear_combination -3 * ht
    obtain ⟨ha, hb'⟩ := bounded_quadratic hb
    have ha' : a = 0 := by omega
    have hb'' : b = 0 := by omega
    simp [ha',hb''] at h
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  exact ⟨ha, by rw [ha] at pair_disc; nlinarith⟩


lemma jump {j x y t : ℤ} (_hj : 0 ≤ j) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hlt : x^2 < y^2) (hlo : j^4 ≤ x^2) (hp : x^2 + y^2 = 2*t^2) :
    (j+1)^4 ≤ y^2 := by
  have hxy : x < y := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hy h]
  have hjx : j^2 ≤ x := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self hx h]
  have ht := abs_nonneg t
  have he := sq_abs t
  have hbig : x+y < 2*|t| := by
    by_contra! h
    have hu := mul_self_le_mul_self (show 0 ≤ 2*|t| by omega) h
    nlinarith [sq_pos_of_pos (show 0 < y-x by omega)]
  have heq : (y-x)^2 = (2*|t|-(x+y)) * (2*|t|+(x+y)) := by nlinarith
  have hinc : 4*x < (y-x)^2 := by
    rw [heq]
    calc
      4*x < 2*|t|+(x+y) := by omega
      _ ≤ _ := le_mul_of_one_le_left (by omega) (by omega)
  have hdiff : 2*j < y-x := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (show 0 ≤ y-x by omega) h]
  have hy' : (j+1)^2 ≤ y := by nlinarith
  nlinarith [mul_self_le_mul_self (sq_nonneg (j+1)) hy']

lemma quartic_growth {a : ℕ → ℤ} (hm : Monotone a)
    (single : ∀ n, ∃ t : ℤ, a n = t^2)
    (pair : ∀ n, ∃ t : ℤ, a n + a (n+1) = 2*t^2)
    (bad : ¬ ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, a (s+i) = x ∨ a (s+i) = y) :
    ∀ j : ℕ, (2*(j:ℤ))^4 ≤ a (10*j) := by
  have inc (s L : ℕ) (hl : a s < a (s+L)) :
      ∃ t, s ≤ t ∧ t < s+L ∧ a t < a (t+1) := by
    induction L with
    | zero => simp at hl
    | succ L ih =>
      by_cases h : a s < a (s+L)
      · obtain ⟨t, h₁, h₂, h₃⟩ := ih h
        exact ⟨t, h₁, by omega, h₃⟩
      · exact ⟨s+L, by omega, by omega, (le_of_not_gt h).trans_lt hl⟩
  have root (n : ℕ) : ∃ t : ℤ, 0 ≤ t ∧ a n = t^2 := by
    obtain ⟨t, ht⟩ := single n
    exact ⟨|t|, abs_nonneg _, (sq_abs t).symm ▸ ht⟩
  have raise {u v : ℕ} (huv : u ≤ v) (hlt : a u < a v) {j : ℤ} (hj : 0 ≤ j)
      (hbound : j^4 ≤ a u) : (j+1)^4 ≤ a v := by
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le huv
    obtain ⟨t, h₁, h₂, h₃⟩ := inc u L hlt
    obtain ⟨x, hx, ex⟩ := root t
    obtain ⟨y, hy, ey⟩ := root (t+1)
    obtain ⟨m, em⟩ := pair t
    have hl := hbound.trans (hm h₁)
    rw [ex,ey] at h₃ em
    rw [ex] at hl
    have step := jump hj hx hy h₃ hl em
    rw [← ey] at step
    exact step.trans (hm h₂)
  intro j
  induction j with
  | zero =>
    obtain ⟨t, ht⟩ := single 0
    simpa [ht] using sq_nonneg t
  | succ j ih =>
    let s := 10*j
    have mid : ∃ i < 11, a (s+i) ≠ a s ∧ a (s+i) ≠ a (s+10) := by
      by_contra! h
      exact bad ⟨s, a s, a (s+10), fun i hi => or_iff_not_imp_left.mpr (h i hi)⟩
    obtain ⟨i, hi, h₁, h₂⟩ := mid
    have h₃ := raise (show s ≤ s+i by omega) ((hm (Nat.le_add_right s i)).lt_of_ne h₁.symm)
      (by positivity) ih
    have his : s+i ≤ s+10 := by omega
    have h₄ := raise his ((hm his).lt_of_ne h₂) (by positivity) h₃
    change (2*(↑j+1:ℤ))^4 ≤ a (10*(j+1))
    have hend : s+10 = 10*(j+1) := by dsimp [s]; omega
    rw [← hend]
    convert h₄ using 1
    ring


/-- Sequences with strict descents arbitrarily far along their escaping tail. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n+i) = k*m^2) →
    (∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n + a (n+1) + a (n+2)) →
    (∀ N : ℕ, ∃ n ≥ N, a (n+1) < a n) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, a (s+i) = x ∨ a (s+i) = y

/-- Monotone sequences with the forced quartic lower bound, excluding the polynomial-square case. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ → ℤ, Monotone a →
    (∀ j : ℕ, (2*(j:ℤ))^4 ≤ a (10*j)) →
    (∀ A B C : ℤ, ∃ n : ℕ, a n ≠ (A*(n:ℤ)^2+B*n+C)^2) →
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n+i) = k*m^2) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, a (s+i) = x ∨ a (s+i) = y

theorem main : H1 → H2 → OMA.R_mo_152689_R1.H2 := by
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  let K := max 3 (max K₁ K₂)
  refine ⟨K, ?_⟩
  intro a means escape
  have K₁le : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have K₂le : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have K₃le : 3 ≤ K := le_max_left _ _
  by_cases desc : ∀ N : ℕ, ∃ n ≥ N, a (n+1) < a n
  · exact h₁ a (fun n k hk hk' => means n k hk (hk'.trans K₁le)) escape desc
  push Not at desc
  obtain ⟨N,hN⟩ := desc
  let b (i : ℕ) := a (N+i)
  have mono : Monotone b := monotone_nat_of_le_succ (fun i => hN (N+i) (by omega))
  have tests (n k : ℕ) (hk : 1 ≤ k) (hle : k ≤ K) :
      ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n+i) = k*m^2 := by
    simpa [b,Nat.add_assoc] using means (N+n) k hk hle
  suffices goal : ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, b (s+i) = x ∨ b (s+i) = y by
    obtain ⟨s,x,y,hs⟩ := goal
    exact ⟨N+s,x,y,fun i hi => by simpa [b,Nat.add_assoc] using hs i hi⟩
  by_contra bad
  have single (n : ℕ) : ∃ t : ℤ, b n = t^2 := by
    simpa [Finset.sum_range_succ] using tests n 1 (by decide) (by omega)
  have pair (n : ℕ) : ∃ t : ℤ, b n + b (n+1) = 2*t^2 := by
    simpa [Finset.sum_range_succ] using tests n 2 (by decide) (by omega)
  apply bad
  apply h₂ b mono (quartic_growth mono single pair bad) _ (fun n k hk hle => tests n k hk (hle.trans K₂le))
  intro A B C
  by_contra! hpoly
  have ep (n : ℕ) := pair n
  simp only [hpoly, Nat.cast_add, Nat.cast_one] at ep
  have et (n : ℕ) := tests n 3 (by decide) K₃le
  simp [Finset.sum_range_succ,hpoly] at et
  obtain ⟨hA,hB⟩ := quadratic_rigidity A B C ep et
  exact bad ⟨0,C^2,C^2,fun i _ => Or.inl (by simp [hpoly,hA,hB])⟩

end OMA.R_mo_152689_R1_H2_R1
