import OMAReductions.R_mo_322491_R1

-- Reduction mo-322491.R1.H2.R1 of step mo-322491.R1.H2
-- Credit: @vovakirdan

namespace OMA.R_mo_322491_R1_H2_R1

open Filter Topology Finset OMA.S_mo_322491

-- Unweighted signed discrepancy on the short gaps. The fourth-root factor
-- asks for a growth bound of order q(2n)^(3/4) on the partial sums.
def H1 : Prop :=
  let P (k : ℕ) := q (2*k)
  let g (k : ℕ) := q (2*k+1)-P k
  ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
    |∑ k ∈ range (n+1), if (g k)^2 ≤ P k then (if Even k then -1 else 1)*g k else 0| *
      (Real.sqrt (Real.sqrt (P n)⁻¹))^3 ≤ C

-- Unsigned large-gap mass. Theorem 1 of Heath-Brown, The Differences
-- Between Consecutive Primes V, gives a stronger exponent 3/5 + epsilon
-- even when all consecutive prime gaps are included.
def H2 : Prop :=
  let P (k : ℕ) := q (2*k)
  let g (k : ℕ) := q (2*k+1)-P k
  ∃ D : ℝ, 0≤D ∧ ∀ n : ℕ,
    (∑ k ∈ range (n+1), if P k < (g k)^2 then g k else 0) *
      (Real.sqrt (Real.sqrt (P n)⁻¹))^3 ≤ D

lemma quartic_abel (a t : ℕ → ℝ) (ht : ∀ k, 0≤t k) (hm : Antitone t)
    (hz : Tendsto t atTop (𝓝 0)) {C : ℝ} (hC : 0≤C)
    (hb : ∀ k, |∑ j ∈ range (k+1), a j| * t k ^ 3 ≤ C) :
    ∃ s : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ range n, a j*t j^4) atTop (𝓝 s) := by
  let A (k : ℕ) := ∑ j ∈ range (k+1),a j
  change ∀ k, |A k| * t k^3 ≤ C at hb
  have AA (k : ℕ) : A (k+1)=A k+a (k+1) := by simp [A,sum_range_succ]
  let e (k : ℕ) := A k *(t k ^4 - t (k+1)^4)
  have he (k : ℕ) : ‖e k‖ ≤ (4*C)*(t k-t (k+1)) := by
    have hm' := hm (Nat.le_succ k)
    have hdiff : 0≤t k-t (k+1) := by linarith
    have hv : 0≤t k ^4-t (k+1)^4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (ht _) hm' 4)
    simp only [e,Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
    let u:=t k
    let v:=t (k+1)
    have huv : v≤u := hm'
    have h₁ : v*u^2 ≤ u*u^2 := mul_le_mul_of_nonneg_right huv (sq_nonneg _)
    have h₂ : v^2*u ≤ u^2*u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ht _) huv 2) (ht _)
    have h₃ : v^3 ≤ u^3 := pow_le_pow_left₀ (ht _) huv 3
    have hf : u^3+v*u^2+v^2*u+v^3 ≤ 4*u^3 := by nlinarith
    calc
      |A k| *(u^4-v^4) = (|A k| *(u^3+v*u^2+v^2*u+v^3))*(u-v) := by ring
      _ ≤ (|A k| *(4*u^3))*(u-v) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) hdiff
      _ ≤ (4*C)*(u-v) := mul_le_mul_of_nonneg_right (by nlinarith only [hb k]) hdiff
  have htel : Summable (fun k : ℕ => t k-t (k+1)) := by
    apply summable_of_sum_range_le (fun k => sub_nonneg.mpr (hm (Nat.le_succ k))) (c:=t 0)
    intro n
    rw [sum_range_sub']
    linarith [ht n]
  have hsum : Summable e := Summable.of_norm_bounded (htel.mul_left (4*C)) he
  have hbd (k : ℕ) : ‖A k*t k^4‖ ≤ C*t k := by
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (ht _) 4)]
    calc
      |A k| *t k^4=(|A k| *t k^3)*t k := by ring
      _≤_ := mul_le_mul_of_nonneg_right (hb k) (ht _)
  have hzero : Tendsto (fun k => A k*t k^4) atTop (𝓝 0) := by
    apply squeeze_zero_norm hbd
    simpa using hz.const_mul C
  have summation (n : ℕ) :
      (∑ j ∈ range (n+1),a j*t j^4) = A n*t n^4 + ∑ j ∈ range n,e j := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [sum_range_succ,ih,sum_range_succ,AA]
      dsimp [e]
      ring
  refine ⟨∑' k,e k,(tendsto_add_atTop_iff_nat 1).1 ?_⟩
  simpa only [summation,zero_add] using hzero.add hsum.hasSum.tendsto_sum_nat

theorem main : H1 → H2 → OMA.R_mo_322491_R1.H2 := by
  let P (k : ℕ) := q (2*k)
  let g (k : ℕ) := q (2*k+1)-P k
  let sign (k : ℕ) := if Even k then (-1:ℝ) else 1
  let t (k : ℕ) := Real.sqrt (Real.sqrt (P k)⁻¹)
  let a (k : ℕ) := if (g k)^2 ≤ P k then sign k*g k else 0
  let b (k : ℕ) := if P k < (g k)^2 then g k else 0
  intro hshort hlong
  obtain ⟨C,hC,hb⟩:=hshort
  obtain ⟨D,hD,hd⟩:=hlong
  change ∀ n, (∑ k ∈ range (n+1), b k) * t n ^3 ≤ D at hd
  change ∀ n, |∑ k ∈ range (n+1), a k| * t n ^3 ≤ C at hb
  have Ppos (k : ℕ) : 0 < P k := by
    dsimp only [P,q]
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2*k)).pos
  have hmono : Monotone P := by
    intro i j h
    dsimp only [P,q]
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show 2*i≤2*j by omega)
  have hg (k : ℕ) : 0≤g k := sub_nonneg.mpr (by
    dsimp only [P,q]
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (2*k))).le)
  have hnat : Tendsto P atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro k
    dsimp only [P,q]
    exact_mod_cast (show k≤2*k by omega).trans
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hnat))
    simpa [t,Function.comp_def] using hh
  have htmono : Antitone t := by
    intro i j hij
    apply Real.sqrt_le_sqrt
    apply Real.sqrt_le_sqrt
    exact inv_anti₀ (Ppos i) (hmono hij)
  have ht4 (k : ℕ) : t k^4 = (P k)⁻¹ := by
    dsimp [t]
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (inv_nonneg.mpr (Ppos k).le)]
  have hsabs (k : ℕ) : |sign k| = 1 := by dsimp [sign]; split <;> norm_num
  have bpos (k : ℕ) : 0 ≤ b k := by dsimp [b]; split <;> first | exact hg _ | rfl
  have hfull (n : ℕ) :
      |∑ k ∈ range (n+1), sign k * g k| * t n ^3 ≤ C+D := by
    have split_sum : (∑ k ∈ range (n+1), sign k*g k) =
        (∑ k ∈ range (n+1), a k) + ∑ k ∈ range (n+1), sign k*b k := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : (g k)^2 ≤ P k
      · simp [a,b,h,not_lt.mpr h]
      · simp [a,b,h,lt_of_not_ge h]
    have hlong_bound : |∑ k ∈ range (n+1), sign k*b k| ≤ ∑ k ∈ range (n+1), b k := by
      calc
        _ ≤ ∑ k ∈ range (n+1), |sign k*b k| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := sum_congr rfl (fun k _ => by rw [abs_mul,hsabs,one_mul,abs_of_nonneg (bpos k)])
    have hab := abs_add_le (∑ k ∈ range (n+1),a k) (∑ k ∈ range (n+1),sign k*b k)
    rw [split_sum]
    calc
      _ ≤ (|∑ k ∈ range (n+1),a k| + ∑ k ∈ range (n+1),b k) * t n ^3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Real.sqrt_nonneg _) _)
      _ ≤ C+D := by rw [add_mul]; exact add_le_add (hb n) (hd n)
  obtain ⟨v,hv⟩ := quartic_abel (fun k => sign k*g k) t (fun k => Real.sqrt_nonneg _)
    htmono ht0 (add_nonneg hC hD) hfull
  refine ⟨v,?_⟩
  change Tendsto (fun n => ∑ k ∈ range n, sign k*(g k / P k)) atTop _
  simpa only [ht4,div_eq_mul_inv,mul_assoc] using hv

end OMA.R_mo_322491_R1_H2_R1
