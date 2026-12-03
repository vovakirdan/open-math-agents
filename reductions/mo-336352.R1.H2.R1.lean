import OMAReductions.R_mo_336352_R1
import Mathlib

/-!
For any prime p = 5 mod 12, the equation has a solution with b=1 whenever
p divides n²+1. The exceptional integers therefore avoid a square root of -1
modulo every such prime. The sum of reciprocals of these primes diverges by the
Dirichlet L-series pole and dominated convergence. The Chinese remainder
theorem then gives periodic covers of the exceptional set of arbitrarily
small density. A second factorization gives solutions with c=1.
Credit: @vovakirdan
-/
namespace OMA.R_mo_336352_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.vonMangoldt Finset Filter
open scoped Topology

private lemma scaled_log_bound {x t : ℝ} (hx : 0 < x) :
    t * (Real.log x / x ^ (1+t)) ≤ 1 / x := by
  rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx]
  have h := Real.add_one_le_exp (Real.log x*t)
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hx (Real.exp_pos _)) hx]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : Real.log x*t ≤ Real.exp (Real.log x*t)) hx.le]

private lemma reciprocal_divergence {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) := by
  intro hsum
  let t (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos (j) : 0 < t j := by dsimp [t]; positivity
  have htone (j) : t j ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    have hj : 0 ≤ (j:ℝ) := by positivity
    linarith
  let F (j n : ℕ) := t j * (residueClass a n / (n : ℝ) ^ (1+t j))
  let B (n : ℕ) := (if n.Prime ∧ (n : ZMod q)=a then (n : ℝ)⁻¹ else 0) +
    (if n.Prime then 0 else residueClass a n)/(n : ℝ)
  have hB : Summable B := hsum.add (summable_residueClass_non_primes_div a)
  have hlim (n : ℕ) : Tendsto (fun j => F j n) atTop (𝓝 0) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, residueClass_apply_zero]
    · have hnx : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hp := (tendsto_const_nhds (x := (n : ℝ))).rpow (tendsto_const_nhds (x := (1:ℝ)) |>.add ht) (Or.inl hnx)
      have hd := tendsto_const_nhds (x := residueClass a n) |>.div hp (by simpa using hnx)
      simpa [F] using ht.mul hd
  have hdom (j n) : ‖F j n‖ ≤ B n := by
    have hnon := residueClass_nonneg a n
    have h0 : 0 ≤ F j n := mul_nonneg (htpos j).le (div_nonneg hnon (Real.rpow_nonneg (by positivity) _))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    by_cases hn : n = 0
    · subst n; simp [F,B]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    by_cases hp : n.Prime
    · by_cases he : (n : ZMod q) = a
      · simpa [F,B,residueClass,he,hp,vonMangoldt_apply_prime hp,one_div] using
          scaled_log_bound (t := t j) hn'
      · simp [F,B,residueClass,hp,he]
    · simp only [B,hp,false_and,if_false,zero_add]
      have hd : (n : ℝ) ≤ (n : ℝ)^(1+t j) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn : (1:ℝ) ≤ n)
          (by have := htpos j; linarith : (1:ℝ) ≤ 1+t j)
      calc
        F j n ≤ 1 * (residueClass a n / (n : ℝ)^(1+t j)) :=
          mul_le_mul_of_nonneg_right (htone j) (div_nonneg hnon (Real.rpow_nonneg hn'.le _))
        _ ≤ _ := by simpa using div_le_div_of_nonneg_left hnon hn' hd
  have hzero : Tendsto (fun j => ∑' n, F j n) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hB hlim (Eventually.of_forall hdom)
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hlo (j) : (q.totient : ℝ)⁻¹ - t j*C ≤ ∑' n, F j n := by
    have h := hC (x := 1+t j) (show 1+t j ∈ Set.Ioc 1 2 by
      exact ⟨by have := htpos j; linarith, by have := htone j; linarith⟩)
    rw [show 1+t j-1=t j by ring] at h
    have H := mul_le_mul_of_nonneg_left h (htpos j).le
    rw [show t j*((q.totient : ℝ)⁻¹ / t j-C)=(q.totient : ℝ)⁻¹-t j*C by
      rw [mul_sub]; congr 1; field_simp [(htpos j).ne', (show (q.totient : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')]] at H
    simpa only [F,tsum_mul_left] using H
  have hcontra := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := (q.totient:ℝ)⁻¹)).sub (ht.mul_const C)) hzero hlo
  simp only [zero_mul,sub_zero] at hcontra
  have hq : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  exact (inv_pos.mpr (by exact_mod_cast hq : 0 < (q.totient:ℝ))).not_ge hcontra

private lemma squeeze_product (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    (1+∑ p ∈ s, (p:ℝ)⁻¹) * (∏ p ∈ s, (1-(p:ℝ)⁻¹)) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpos : 0 < p := hs p (mem_insert_self _ _)
    have hpos' : ∀ q ∈ s, 0 < q := fun q h => hs q (mem_insert_of_mem h)
    have hfac : ∀ q ∈ s, 0 ≤ 1-(q:ℝ)⁻¹ := by
      intro q hq
      have hh : (1:ℝ) ≤ q := by exact_mod_cast hpos' q hq
      have := inv_anti₀ (by norm_num : (0:ℝ)<1) hh
      apply sub_nonneg.mpr
      simpa using this
    have hb := Finset.prod_nonneg hfac
    have hc : 0 ≤ ∑ q ∈ s, (q:ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have hh : 0 ≤ (p:ℝ)⁻¹ := by positivity
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    refine le_trans ?_ (ih hpos')
    calc
      _ = ((1 + ∑ q ∈ s, (q:ℝ)⁻¹) - (p:ℝ)⁻¹*((p:ℝ)⁻¹ + ∑ q ∈ s, (q:ℝ)⁻¹)) *
          (∏ q ∈ s, (1-(q:ℝ)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hh (add_nonneg hh hc))) hb

private lemma finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ (p : ZMod 12)=5) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : Finset (ZMod M),
      (B.card : ℝ) / M = ∏ p ∈ s, (1-(p:ℝ)⁻¹) ∧
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → (p : ZMod 12)=5 → ¬ p ∣ n^2+1) → (n : ZMod M) ∈ B := by
  classical
  have prime (i : s) : Fact i.val.Prime := ⟨(hs _ i.property).1⟩
  have nonzero (i : s) : NeZero i.val := ⟨(prime i).out.ne_zero⟩
  have rt (i : s) : ∃ z : ZMod i.val, (-1 : ZMod i.val) = z*z := by
    apply (ZMod.exists_sq_eq_neg_one_iff).mpr
    have h := congrArg ZMod.val (hs i.val i.property).2
    have hm : i.val%12=5 := by simpa [ZMod.val_natCast,ZMod.val_ofNat] using h
    omega
  choose r hr using rt
  let M := ∏ i : s, i.val
  have hM : 0 < M := Finset.prod_pos fun i _ => (prime i).out.pos
  let e := ZMod.prodEquivPi (fun i : s => i.val) (by
    intro i j h
    exact (Nat.coprime_primes (prime i).out (prime j).out).mpr (fun he => h (Subtype.ext he)))
  let A := Fintype.piFinset (fun i : s => (Finset.univ : Finset (ZMod i.val)).erase (r i))
  refine ⟨M,hM,A.map e.symm.toEquiv.toEmbedding,?_,?_⟩
  · have hc : A.card = ∏ i : s, (i.val-1) := by
      simp [A,Fintype.card_piFinset,Finset.card_erase_of_mem,ZMod.card]
    rw [Finset.card_map, hc]
    simp only [M, Nat.cast_prod, ← Finset.prod_div_distrib]
    rw [← Finset.prod_coe_sort s]
    apply Finset.prod_congr rfl
    intro i _
    have hi := (prime i).out.pos
    rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one, sub_div, div_self (by positivity), one_div]
  · intro n hn
    apply Finset.mem_map.mpr
    refine ⟨e (n : ZMod M), ?_, e.symm_apply_apply _⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rw [map_natCast]
    change (n : ZMod i.val) ≠ r i
    intro h
    apply hn i.val (prime i).out (hs _ i.property).2
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h, pow_two, ← hr i, neg_add_cancel]

private lemma thin_obstruction (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : Finset (ZMod M), (B.card : ℝ)/M < ε ∧
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → (p : ZMod 12)=5 → ¬ p ∣ n^2+1) → (n : ZMod M) ∈ B := by
  let w (n : ℕ) := if n.Prime ∧ (n : ZMod 12)=5 then (n:ℝ)⁻¹ else 0
  have hw (n) : 0 ≤ w n := by dsimp [w]; split <;> positivity
  have hu : IsUnit (5 : ZMod 12) := by
    exact (ZMod.isUnit_iff_coprime 5 12).mpr (by decide)
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hw).mp (reciprocal_divergence 5 hu)
  obtain ⟨k,hk⟩ := (Filter.tendsto_atTop_atTop.mp ht) (1/ε)
  let s := (Finset.range k).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 12)=5)
  have hsum : 1/ε ≤ ∑ p ∈ s, (p:ℝ)⁻¹ := by simpa [s,w,Finset.sum_filter] using hk k le_rfl
  have hs : ∀ p ∈ s, p.Prime ∧ (p : ZMod 12)=5 := fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨M,hM,B,hB,hcover⟩ := finite_sieve s hs
  refine ⟨M,hM,B,?_,hcover⟩
  rw [hB]
  have hp := squeeze_product s (fun p h => (hs p h).1.pos)
  have hs0 : 0 ≤ ∑ p ∈ s, (p:ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have he : 1 ≤ (∑ p ∈ s, (p:ℝ)⁻¹)*ε := (div_le_iff₀ hε).mp hsum
  by_contra! h
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + ∑ p ∈ s, (p:ℝ)⁻¹ by linarith)
  nlinarith

private lemma residue_count (M n : ℕ) (hn : M ≤ n) (B : Finset (ZMod M)) :
    ((Finset.range n).filter (fun k : ℕ => (k : ZMod M) ∈ B)).card * M ≤ 2*n*B.card := by
  let F (k : ℕ) := (k/M,(k : ZMod M))
  have hc : ((Finset.range n).filter (fun k : ℕ => (k : ZMod M) ∈ B)).card ≤
      ((Finset.range (n/M+1)) ×ˢ B).card := by
    apply Finset.card_le_card_of_injOn F
    · intro k hk
      obtain ⟨hb,hk'⟩ := Finset.mem_filter.mp hk
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hb).le)),hk'⟩
    · intro i _ j _ he
      have hq : i/M = j/M := congrArg Prod.fst he
      have hr : i%M = j%M := by
        simpa [F,ZMod.val_natCast] using congrArg (fun z : ℕ × ZMod M => z.2.val) he
      have hi := Nat.mod_add_div i M
      have hj := Nat.mod_add_div j M
      simpa [hq,hr,hj] using hi.symm
  simp only [Finset.card_product, Finset.card_range] at hc
  have hdiv := Nat.div_mul_le_self n M
  calc
    _ ≤ ((n/M+1)*B.card)*M := Nat.mul_le_mul_right _ hc
    _ = ((n/M)*M+M)*B.card := by ring
    _ ≤ 2*n*B.card := Nat.mul_le_mul_right _ (by omega)

private lemma repr_first {n p : ℕ} (hm : p%3=2) (hd : p ∣ n^2+1) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (n:ℤ)^2 = c * (4*a*b-a-b) - b := by
  obtain ⟨c,hc⟩ := hd
  have hcpos : 0 < c := by by_contra! h; simp [show c=0 by omega] at hc
  have hp : (p:ℤ) = 3*(p/3 : ℕ)+2 := by exact_mod_cast (show p = 3*(p/3)+2 by omega)
  have he : (n:ℤ)^2+1 = (p:ℤ)*c := by exact_mod_cast hc
  rw [hp] at he
  refine ⟨(p/3 : ℕ)+1,1,c,by positivity,by norm_num,by exact_mod_cast hcpos,?_⟩
  nlinarith only [he]

private lemma repr_third {n q : ℕ} (hm : q%4=3) (hd : q ∣ 2*n^2+1) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (n:ℤ)^2 = c * (4*a*b-a-b) - b := by
  obtain ⟨d,hd⟩ := hd
  have hodd : Odd (q*d) := hd ▸ (show Odd (2*n^2+1) from ⟨n^2, rfl⟩)
  obtain ⟨v,hv⟩ := (Nat.odd_mul.mp hodd).2
  have hq : (q:ℤ) = 4*(q/4 : ℕ)+3 := by exact_mod_cast (show q = 4*(q/4)+3 by omega)
  have he : 2*(n:ℤ)^2+1 = (q:ℤ)*d := by exact_mod_cast hd
  have hv' : (d:ℤ)=2*(v:ℤ)+1 := by exact_mod_cast hv
  rw [hq,hv'] at he
  refine ⟨(v:ℤ)+1,(q/4 : ℕ)+1,1,by positivity,by positivity,by norm_num,?_⟩
  nlinarith only [he]

/-- The natural numbers failing to have a representation have natural density zero. -/
lemma counterexamples_have_density_zero :
    Tendsto (fun N : ℕ => (({n : ℕ | n < N ∧ ¬ ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (n:ℤ)^2 = c * (4*a*b-a-b) - b}.ncard : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  classical
  let E (n : ℕ) := ¬ ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (n:ℤ)^2 = c * (4*a*b-a-b) - b
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M,hM,B,hfrac,hcover⟩ := thin_obstruction (ε/2) (by linarith)
  refine ⟨M, fun n hn => ?_⟩
  let A := (Finset.range n).filter E
  have hA : {k : ℕ | k<n ∧ E k} = (A : Set ℕ) := by ext k; simp [A]
  change dist ((({k : ℕ | k<n ∧ E k}.ncard : ℕ):ℝ)/(n:ℝ)) 0 < ε
  rw [hA, Set.ncard_coe_finset, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hsub : A ⊆ (Finset.range n).filter (fun k : ℕ => (k : ZMod M) ∈ B) := by
    intro k hk
    obtain ⟨hkn,hbad⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkn, hcover k ?_⟩
    intro p _ hmod hdiv
    have h5 : p%12=5 := by simpa [ZMod.val_natCast,ZMod.val_ofNat] using congrArg ZMod.val hmod
    exact hbad (repr_first (by omega) hdiv)
  have hbc : (A.card : ℝ)*M ≤ 2*(n:ℝ)*(B.card:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right M (Finset.card_le_card hsub)).trans (residue_count M n hn B)
  have hmpos : 0 < (M:ℝ) := by exact_mod_cast hM
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le hM hn)
  have hlt := (div_lt_iff₀ hmpos).mp hfrac
  apply (div_lt_iff₀ hnpos).mpr
  apply (mul_lt_mul_iff_left₀ hmpos).mp
  nlinarith [mul_lt_mul_of_pos_left hlt hnpos]

/-- The remaining case in which n²+1 is prime. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 6 ∣ n → (n^2+1).Prime →
  (∀ q : ℕ, q ∣ 2*n^2+1 → q%4 ≠ 3) →
  ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (n:ℤ)^2 = c * (4*a*b-a-b) - b

/-- The remaining case in which n²+1 is composite and both divisor constructions fail. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 6 ∣ n → ¬ (n^2+1).Prime →
  (∀ p : ℕ, p ∣ n^2+1 → p%3 ≠ 2) → (∀ q : ℕ, q ∣ 2*n^2+1 → q%4 ≠ 3) →
  ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (n:ℤ)^2 = c * (4*a*b-a-b) - b

theorem main : H1 → H2 → OMA.R_mo_336352_R1.H2 := by
  intro prime_case composite_case n hn h6
  by_cases h3 : ∃ q : ℕ, q ∣ 2*n^2+1 ∧ q%4=3
  · obtain ⟨q,hd,hm⟩ := h3
    exact repr_third hm hd
  push Not at h3
  by_cases hp : (n^2+1).Prime
  · exact prime_case n hn h6 hp h3
  by_cases h1 : ∃ p : ℕ, p ∣ n^2+1 ∧ p%3=2
  · obtain ⟨p,hd,hm⟩ := h1
    exact repr_first hm hd
  push Not at h1
  exact composite_case n hn h6 hp h1 h3

end OMA.R_mo_336352_R1_H2_R1
