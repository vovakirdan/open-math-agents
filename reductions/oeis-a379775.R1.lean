import OMAStatements.S_oeis_a379775
import Mathlib

/-!
# First-candidate opportunities in the adaptive prime-factor sequence A379775

Credit: @vovakirdan.
The first candidate after a(n) is 2*a(n)-1. If an unused prime q divides that
number, the next chosen prime is at most q. An indefinitely missing q cannot
have infinitely many such opportunities because all next terms are distinct.
The two inputs separate the first opportunity from recurrence after a missed
opportunity. Conversely a permutation has arbitrarily late opportunities by
Dirichlet's theorem in the reduced class (q+1)/2 mod q.

The finite minima defining the recursion are legitimate: if m=2x-2 and A is
the product of used odd primes, Euler modulo (m+1)*A produces a candidate
(m+1)*(1+A*t), t>0. A prime of the latter factor is new. The first seven terms
are certified directly to remove all prime moduli through 17. Strong
induction removes any remaining q for which (q+1)/2 is itself prime, since
a prime first candidate must either already occur or be selected next.
-/

/- Existence and least-choice properties for the prime sequence A379775. -/

namespace A379775Choice

open OMA.S_oeis_a379775 Finset

/-- Some candidate always has a prime divisor outside any fixed finite exclusion set. -/
theorem exists_fresh_factor (S : Finset ℕ) {x : ℕ} (hx : 2 ≤ x) :
    ∃ k q : ℕ, q.Prime ∧ q ∣ 2^k * (2*x-2) + 1 ∧ q ∉ S := by
  classical
  let m := 2*x-2
  let T := S.filter Odd
  let A := ∏ p ∈ T, p
  let M := (m+1)*A
  have hm : 0 < m := by dsimp [m]; omega
  have hem : Even m := ⟨x-1, by dsimp [m]; omega⟩
  have hA : Odd A := Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide)
    (fun p hp => (mem_filter.mp hp).2)
  have hM : Odd M := (hem.add_odd (by decide : Odd 1)).mul hA
  have hAp : 0 < A := by have := hA.pos; omega
  have hMp : 0 < M := Nat.mul_pos (by omega) hAp
  let k := M.totient
  have hk : 0 < k := Nat.totient_pos.mpr hMp
  have hpow : 1 < 2^k := one_lt_pow₀ (by decide) hk.ne'
  have hc : M ∣ 2^k-1 := (Nat.modEq_iff_dvd' hpow.le).mp
    (Nat.ModEq.pow_totient hM.coprime_two_left).symm
  obtain ⟨t, ht⟩ := hc
  have htpos : 0 < t := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at ht
    omega
  have hprodpos := Nat.mul_pos (Nat.mul_pos hm hAp) htpos
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show m*A*t+1 ≠ 1 by omega)
  have h2 : (2:ℕ) ^ k = 1 + M*t := by omega
  have fac : 2^k * m + 1 = (m+1)*(m*A*t+1) := by
    rw [h2]
    dsimp [M]
    ring
  refine ⟨k,q,hq,?_,?_⟩
  · change q ∣ 2^k*m+1
    rw [fac]
    exact dvd_mul_of_dvd_right hd _
  · intro hmem
    have qne : q ≠ 2 := by
      rintro rfl
      have hm2 := even_iff_two_dvd.mp hem
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm2 A) t)).mp hd)
    have hqA : q ∣ A := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨hmem,hq.odd_of_ne_two qne⟩)
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqA m) t)).mp hd)

theorem next_prime_fresh (S : Finset ℕ) {x : ℕ} (hx : 2 ≤ x) :
    (OMA.S_oeis_a379775.next S x).Prime ∧ OMA.S_oeis_a379775.next S x ∉ S := by
  let factors (k : ℕ) : Set ℕ := {q | q.Prime ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S}
  let firstIndex := sInf {k : ℕ | (factors k).Nonempty}
  have hm : (factors firstIndex).Nonempty :=
    Nat.sInf_mem (s:={k : ℕ | (factors k).Nonempty}) (exists_fresh_factor S hx)
  have h := Nat.sInf_mem hm
  exact ⟨h.1,h.2.2⟩

private theorem next_of_dvd_zero (S : Finset ℕ) {x q : ℕ} (hx : 2 ≤ x) (hq : q.Prime)
    (hd : q ∣ 2*x-1) (hf : q ∉ S) :
    OMA.S_oeis_a379775.next S x ∣ 2*x-1 ∧ OMA.S_oeis_a379775.next S x ≤ q := by
  let factors (k : ℕ) : Set ℕ := {q | q.Prime ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S}
  let firstIndex := sInf {k : ℕ | (factors k).Nonempty}
  have e : 2^0*(2*x-2)+1 = 2*x-1 := by simp; omega
  have hq0 : q ∈ factors 0 := ⟨hq,e.symm ▸ hd,hf⟩
  have h0 : firstIndex = 0 := Nat.eq_zero_of_le_zero
    (Nat.sInf_le (s:={k : ℕ | (factors k).Nonempty}) (m:=0) ⟨q,hq0⟩)
  change sInf (factors (firstIndex)) ∣ 2*x-1 ∧ sInf (factors (firstIndex)) ≤ q
  rw [h0]
  have h := Nat.sInf_mem (show (factors 0).Nonempty from ⟨q,hq0⟩)
  exact ⟨e ▸ h.2.1, Nat.sInf_le hq0⟩

theorem next_le_of_dvd_zero (S : Finset ℕ) {x q : ℕ} (hx : 2 ≤ x) (hq : q.Prime)
    (hd : q ∣ 2*x-1) (hf : q ∉ S) : OMA.S_oeis_a379775.next S x ≤ q :=
  (next_of_dvd_zero S hx hq hd hf).2

theorem next_dvd_of_dvd_zero (S : Finset ℕ) {x q : ℕ} (hx : 2 ≤ x) (hq : q.Prime)
    (hd : q ∣ 2*x-1) (hf : q ∉ S) : OMA.S_oeis_a379775.next S x ∣ 2*x-1 :=
  (next_of_dvd_zero S hx hq hd hf).1

end A379775Choice


/- Prefixes, primality, injectivity, and the first-candidate selection rule for A379775. -/
namespace A379775Sequence

open OMA.S_oeis_a379775

private theorem first : a 1 = 2 := rfl

private theorem rec_succ (k : ℕ) :
    a (k+2) = next (terms k).toFinset (a (k+1)) := by simp [a, terms]

private theorem terms_succ (k : ℕ) : terms (k+1) = terms k ++ [a (k+2)] := by
  rw [rec_succ]
  rfl

/-- The list indexed by k contains exactly the terms at positions 1 through k+1. -/
theorem mem_terms {p k : ℕ} : p ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧ a i = p := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨1, le_rfl, le_rfl, first⟩
    · rintro ⟨i,hi,hi',he⟩
      obtain rfl : i = 1 := by omega
      exact he.symm.trans first
  | succ k ih =>
    rw [terms_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i,hi,hi',he⟩ | he)
      · exact ⟨i, hi, by omega, he⟩
      · exact ⟨k+2, by omega, le_rfl, he.symm⟩
    · rintro ⟨i,hi,hi',he⟩
      by_cases hj : i = k+2
      · subst i; exact Or.inr he.symm
      · exact Or.inl ⟨i, hi, by omega, he⟩

theorem prime_succ (k : ℕ) : (a (k+1)).Prime := by
  induction k with
  | zero => exact Nat.prime_two
  | succ k ih =>
    rw [rec_succ]
    exact (A379775Choice.next_prime_fresh _ ih.two_le).1

theorem prime {i : ℕ} (hi : 1 ≤ i) : (a i).Prime := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
  exact prime_succ k

private theorem fresh (k : ℕ) : a (k+2) ∉ terms k := by
  simpa only [rec_succ, List.mem_toFinset] using
    (A379775Choice.next_prime_fresh (terms k).toFinset (prime_succ k).two_le).2

theorem injOn : Set.InjOn a (Set.Ici 1) := by
  have different {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    intro he
    exact fresh k (mem_terms.mpr ⟨i, hi, by omega, he⟩)
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (different hi hij he).elim
  · exact hij
  · exact (different hj hij he.symm).elim

/-- At a positive index, an as-yet unused prime divisor of 2a(n)-1 makes
that first candidate succeed. Its selected prime is no greater than the divisor. -/
theorem first_candidate {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hd : q ∣ 2*a n-1) (unused : ∀ i, 1 ≤ i → i ≤ n → a i ≠ q) :
    a (n+1) ∣ 2*a n-1 ∧ a (n+1) ≤ q := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have hf : q ∉ (terms k).toFinset := by
    rw [List.mem_toFinset]
    rintro hh
    obtain ⟨i,hi,hle,he⟩ := mem_terms.mp hh
    exact unused i hi hle he
  rw [rec_succ]
  exact ⟨A379775Choice.next_dvd_of_dvd_zero _ (prime_succ k).two_le hq hd hf,
    A379775Choice.next_le_of_dvd_zero _ (prime_succ k).two_le hq hd hf⟩

end A379775Sequence

/- Certified first seven entries of A379775, including the first time the
initial candidate contains no unused prime factor. -/

namespace OMA.A379775Seed

open OMA.S_oeis_a379775


/-- Bounded checks of earlier candidate exponents and smaller divisors suffice
to evaluate the two minima in the original definition. -/
private theorem next_cert (S : Finset ℕ) (x k p : ℕ)
    (hp : p.Prime ∧ p ∣ (2^k * (2*x-2) + 1) ∧ p ∉ S)
    (he : ∀ j ∈ Finset.range k, ∀ b ∈ (2^j * (2*x-2) + 1).divisors, b.Prime → b ∈ S)
    (hd : ∀ b ∈ Finset.range p, ¬ (b.Prime ∧ b ∣ (2^k * (2*x-2) + 1) ∧ b ∉ S)) :
    OMA.S_oeis_a379775.next S x = p := by
  let E := {j : ℕ | ∃ b : ℕ, b.Prime ∧ b ∣ (2^j * (2*x-2) + 1) ∧ b ∉ S}
  have hmin : IsLeast E k := by
    refine ⟨⟨p,hp⟩, ?_⟩
    rintro j ⟨b,hb,hbj,hbS⟩
    by_contra! h
    exact hbS (he j (Finset.mem_range.mpr h) b
      (Nat.mem_divisors.mpr ⟨hbj, Nat.succ_ne_zero _⟩) hb)
  change sInf {b : ℕ | b.Prime ∧ b ∣ (2^(sInf E) * (2*x-2) + 1) ∧ b ∉ S} = p
  rw [hmin.csInf_eq]
  apply IsLeast.csInf_eq
  refine ⟨hp, ?_⟩
  intro b hb
  by_contra! h
  exact hd b (Finset.mem_range.mpr h) hb

private theorem next_terms {i : ℕ} {L : List ℕ} (hL : terms i = L) (k p : ℕ)
    (hp : p.Prime ∧ p ∣ (2^k * (2*L.getLastD 0-2) + 1) ∧ p ∉ L.toFinset)
    (he : ∀ j ∈ Finset.range k, ∀ b ∈ (2^j * (2*L.getLastD 0-2) + 1).divisors,
      b.Prime → b ∈ L.toFinset)
    (hd : ∀ b ∈ Finset.range p, ¬ (b.Prime ∧ b ∣ (2^k * (2*L.getLastD 0-2) + 1) ∧ b ∉ L.toFinset)) :
    terms (i+1) = L ++ [p] := by
  rw [terms, hL, next_cert _ _ k p hp he hd]

private theorem initial : terms 0 = [2] := rfl
private theorem step1 : terms 1 = [2,3] := next_terms initial 0 3 (by decide) (by decide) (by decide)
private theorem step2 : terms 2 = [2,3,5] := next_terms step1 0 5 (by decide) (by decide) (by decide)
private theorem step3 : terms 3 = [2,3,5,17] := next_terms step2 1 17 (by decide) (by decide) (by decide)
private theorem step4 : terms 4 = [2,3,5,17,11] := next_terms step3 0 11 (by decide) (by decide) (by decide)
private theorem step5 : terms 5 = [2,3,5,17,11,7] := next_terms step4 0 7 (by decide) (by decide) (by decide)
theorem first_seven_terms : terms 6 = [2,3,5,17,11,7,13] :=
  next_terms step5 0 13 (by decide) (by decide) (by decide)

theorem first_seven_values : [a 1,a 2,a 3,a 4,a 5,a 6,a 7] = [2,3,5,17,11,7,13] := by
  change [(terms 0).getLastD 0, (terms 1).getLastD 0, (terms 2).getLastD 0,
    (terms 3).getLastD 0, (terms 4).getLastD 0, (terms 5).getLastD 0,
    (terms 6).getLastD 0] = _
  rw [initial, step1, step2, step3, step4, step5, first_seven_terms]
  rfl

theorem small_primes_occur {q : ℕ} (hq : q.Prime) (hle : q ≤ 17) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 7 ∧ a n = q := by
  have hmem : q ∈ [2,3,5,17,11,7,13] := by
    interval_cases q <;> norm_num at *
  rw [← first_seven_values] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  all_goals first
    | exact ⟨1,by decide,by decide,h.symm⟩
    | exact ⟨2,by decide,by decide,h.symm⟩
    | exact ⟨3,by decide,by decide,h.symm⟩
    | exact ⟨4,by decide,by decide,h.symm⟩
    | exact ⟨5,by decide,by decide,h.symm⟩
    | exact ⟨6,by decide,by decide,h.symm⟩
    | exact ⟨7,by decide,by decide,h.symm⟩

end OMA.A379775Seed

/- Any sequence covering the primes must offer each odd prime infinitely
often as a divisor of twice a term minus one. -/

namespace OMA.A379775Dirichlet

theorem unbounded_hits_of_surjOn {a : ℕ → ℕ}
    (ha : Set.SurjOn a (Set.Ici 1) {p | p.Prime}) {q : ℕ} (hq : q.Prime)
    (hodd : Odd q) (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 0 < n ∧ q ∣ 2 * a n - 1 := by
  let r := (q+1)/2
  obtain ⟨k, hk⟩ := hodd
  have hr : 2*r = q+1 := by dsimp [r]; omega
  have hqr : r.Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr _).symm
    intro hdvd
    have := Nat.le_of_dvd (show 0 < r by omega) hdvd
    have := hq.two_le
    omega
  let limit := (Finset.range (M+1)).sup a
  obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq limit hq.ne_zero hqr
  obtain ⟨n, hn, hnval⟩ := ha (show p ∈ {x : ℕ | x.Prime} from hp)
  refine ⟨n, ?_, hn, ?_⟩
  · by_contra! hle
    have hmem : n ∈ Finset.range (M+1) := Finset.mem_range.mpr (by omega)
    have hbound : a n ≤ limit := Finset.le_sup hmem
    omega
  · rw [hnval]
    have h := hmod.mul_left 2
    rw [hr] at h
    have h1 : q+1 ≡ 1 [MOD q] := (Nat.modulus_modEq_zero (n := q)).add_right 1
    exact (h.trans h1).symm.dvd'

theorem unbounded_hits_of_bijOn {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Ici 1) {p | p.Prime}) {q : ℕ} (hq : q.Prime)
    (hodd : Odd q) (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 0 < n ∧ q ∣ 2 * a n - 1 :=
  unbounded_hits_of_surjOn ha.surjOn hq hodd M

end OMA.A379775Dirichlet


/- First opportunities and recurrence after a missed opportunity for A379775. -/

namespace OMA.R_oeis_a379775_R1
open OMA.S_oeis_a379775

/-- Above the seed, a prime with nonprime half-successor is a divisor of a first candidate. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 17 < q → ¬ ((q+1)/2).Prime →
  ∃ n : ℕ, 1 ≤ n ∧ q ∣ 2*a n-1

/-- If the sequence has not selected q even after a first-candidate hit, another hit occurs. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 17 < q → ¬ ((q+1)/2).Prime → ∀ n : ℕ, 1 ≤ n →
  q ∣ 2*a n-1 → (∀ i : ℕ, 1 ≤ i → i ≤ n+1 → a i ≠ q) →
  ∃ m : ℕ, n < m ∧ q ∣ 2*a m-1

/-- A prime first candidate must either already have occurred, or be selected next. -/
theorem prime_successor_occurs {i : ℕ} (hi : 1 ≤ i) (hp : (2*a i-1).Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = 2*a i-1 := by
  by_contra! h
  have hd := (A379775Sequence.first_candidate hi hp (dvd_refl _)
    (fun j hj _ => h j hj)).1
  rcases (Nat.dvd_prime hp).1 hd with h1 | hnext
  · exact (A379775Sequence.prime (i:=i+1) (by omega)).ne_one h1
  · exact h (i+1) (by omega) hnext

theorem assemble (seed : ∀ q : ℕ, q.Prime → q ≤ 17 → ∃ n : ℕ, 1 ≤ n ∧ a n=q)
    (first : H1) (again : H2) : type_of% @OMA.S_oeis_a379775.main := by
  classical
  refine ⟨fun i hi => A379775Sequence.prime hi, A379775Sequence.injOn, ?_⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    change Nat.Prime q at hq
    change ∃ j : ℕ, 1 ≤ j ∧ a j = q
    by_cases small : q ≤ 17
    · exact seed q hq small
    by_cases pred : ((q+1)/2).Prime
    · obtain ⟨i,hi,he⟩ := ih ((q+1)/2) (by omega) pred
      have odd := hq.odd_of_ne_two (by omega)
      obtain ⟨k,hk⟩ := odd
      have step : 2*a i-1=q := by rw [he]; omega
      simpa only [step] using prime_successor_occurs hi (step.symm ▸ hq)
    by_contra absent
    have unused (i : ℕ) (hi : 1 ≤ i) : a i ≠ q := fun eq => absent ⟨i,hi,eq⟩
    let hits : Set ℕ := {n | 1 ≤ n ∧ q ∣ 2*a n-1}
    obtain ⟨n,hn,hd⟩ := first q hq (by omega) pred
    have nonempty : hits.Nonempty := ⟨n,hn,hd⟩
    have sub : (fun n => a (n+1)) '' hits ⊆ Set.Iic q := by
      rintro _ ⟨i,⟨hi,hdiv⟩,rfl⟩
      exact (A379775Sequence.first_candidate hi hq hdiv (fun j hj _ => unused j hj)).2
    have inj : Set.InjOn (fun n => a (n+1)) hits := by
      intro i _ j _ eq
      have e : i+1=j+1 := A379775Sequence.injOn (by simp) (by simp) eq
      omega
    have fin : hits.Finite := ((Set.finite_Iic q).subset sub).of_finite_image inj
    let last := fin.toFinset.max' (by simpa using nonempty)
    have hlast : last ∈ hits := fin.mem_toFinset.mp (Finset.max'_mem _ _)
    obtain ⟨m,hm,hit⟩ := again q hq (by omega) pred last hlast.1 hlast.2 (fun j hj _ => unused j hj)
    have hmem : m ∈ hits := ⟨hlast.1.trans hm.le,hit⟩
    exact (not_lt_of_ge (Finset.le_max' _ m (fin.mem_toFinset.mpr hmem))) hm

/-- Under surjectivity, Dirichlet supplies a prime in the needed progression
beyond all earlier outputs. Its index is therefore a later hit. -/
theorem conditions_of_permutation (ok : type_of% @OMA.S_oeis_a379775.main) : H1 ∧ H2 := by
  constructor
  · intro q hq h17 _
    obtain ⟨n,hn,_,hd⟩ := OMA.A379775Dirichlet.unbounded_hits_of_bijOn ok hq
      (hq.odd_of_ne_two (by omega)) 0
    exact ⟨n,hn,hd⟩
  · intro q hq h17 _ n _ _ _
    obtain ⟨m,hm,_,hd⟩ := OMA.A379775Dirichlet.unbounded_hits_of_bijOn ok hq
      (hq.odd_of_ne_two (by omega)) n
    exact ⟨m,hm,hd⟩

end OMA.R_oeis_a379775_R1



namespace OMA.R_oeis_a379775_R1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379775.main := by
  apply assemble
  intro q hq h17
  obtain ⟨i,hi,_,h⟩ := OMA.A379775Seed.small_primes_occur hq h17
  exact ⟨i,hi,h⟩

end OMA.R_oeis_a379775_R1
