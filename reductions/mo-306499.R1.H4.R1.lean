import OMAReductions.R_mo_306499_R1

-- Credit: @vovakirdan
-- If the primitive exponents on the tail alternate between two values, then the
-- orbit repeats. Beyond a large base, two steps give a single power recurrence.
-- The largest prime dividing either exponent bounds the valuation of its constant.
namespace OMA.R_mo_306499_R1_H4_R1

open Finset


private lemma product_pos (g : ℕ) : 0 < (g.divisors.prod id) :=
  Finset.prod_pos fun _ h => Nat.pos_of_mem_divisors h

private lemma prod_formula {a g : ℕ} (hga : g < a) (ha : 1 < a) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) =
      (g.divisors.prod id) * a ^ (g.properDivisors.sum id) := by
  have dis : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx him
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp him
    have hg := Nat.divisor_le hx
    have hpow : a ^ 1 ≤ a ^ e := Nat.pow_le_pow_right (by omega) (Nat.pos_of_mem_properDivisors he)
    simp only [pow_one] at hpow
    omega
  rw [Finset.prod_union dis, Finset.prod_image (Nat.pow_right_injective ha).injOn]
  exact congrArg ((g.divisors.prod id) * ·) (Finset.prod_pow_eq_pow_sum g.properDivisors id a)

private lemma peel_prime (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    ∃ v r, n = p^v*r ∧ 0 < r ∧ ¬ p ∣ r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k,hk⟩ := h
      have hkpos : 0 < k := by by_contra! hz; simp [show k = 0 by omega] at hk; omega
      have hkp : k < n := by
        rw [hk]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos
      obtain ⟨v,r,he,hr,hp'⟩ := ih k hkp hkpos
      exact ⟨v+1,r,by rw [hk, he,pow_succ]; ring,hr,hp'⟩
    · exact ⟨0,n,by simp,hn,h⟩

private lemma product_square (n : ℕ) : ((n.divisors.prod id))^2 = n^n.divisors.card := by
  have hd : (∏ d ∈ n.divisors, n/d) = (n.divisors.prod id) := Nat.prod_div_divisors n id
  calc
    _ = (n.divisors.prod id) * (∏ d ∈ n.divisors, n/d) := by rw [hd,pow_two]
    _ = ∏ d ∈ n.divisors, d*(n/d) := (Finset.prod_mul_distrib).symm
    _ = ∏ _d ∈ n.divisors, n := by
      exact Finset.prod_congr rfl (fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp

private lemma triangular_bound {p : ℕ} (hp : 3 ≤ p) (v : ℕ) :
    p*v*(v+1) ≤ 2*p^v := by
  cases v with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp; omega
    | succ k ih =>
      have h : k+3 ≤ (k+1)*p := by
        have := Nat.mul_le_mul_left (k+1) hp
        omega
      calc
        _ = (p*(k+2))*(k+3) := by ring
        _ ≤ (p*(k+2))*((k+1)*p) := Nat.mul_le_mul_left _ h
        _ = (p*(k+1)*(k+2))*p := by ring
        _ ≤ (2*p^(k+1))*p := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ p (k+1)]; ring

private lemma valuation_bound {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n) :
    p * ((n.divisors.prod id)).factorization p ≤ n := by
  obtain ⟨v,r,h,hr,hpr⟩ := peel_prime p hp n hn
  have hcop := (hp.coprime_iff_not_dvd.mpr hpr).pow_left v
  have hv : n.factorization p = v := by
    rw [h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr.ne']
    simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpr]
  have hcard : n.divisors.card = (v+1)*r.divisors.card := by
    rw [h, hcop.card_divisors_mul, Nat.divisors_prime_pow hp]; simp
  have he := congrArg (fun t : ℕ => t.factorization p) (product_square n)
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hv, hcard] at he
  have hh : 2*(p*((n.divisors.prod id)).factorization p) ≤ 2*n := calc
    _ = p*(2*((n.divisors.prod id)).factorization p) := by ring
    _ = (p*v*(v+1))*r.divisors.card := by rw [he]; ring
    _ ≤ (2*p^v)*r := Nat.mul_le_mul (triangular_bound hp3 v) (Nat.card_divisors_le_self r)
    _ = _ := by rw [h]; ring
  omega

private lemma sum_bound {P : ℕ} (hP : 0 < P) (n : ℕ) (hn : 0 < n)
    (mall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P) :
    (∑ d ∈ n.divisors, d) ≤ P*n ∧ (1 < P → (∑ d ∈ n.divisors, d) < P*n) := by
  induction P generalizing n with
  | zero => omega
  | succ P ih =>
    by_cases hz : P = 0
    · subst P
      have hn1 : n = 1 := by
        by_contra h
        obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd h
        exact (mall q hq hqn).not_gt hq.one_lt
      simp [hn1]
    have hpositive : 0 < P := by omega
    suffices h : (∑ d ∈ n.divisors, d) < (P+1)*n by exact ⟨h.le, fun _ => h⟩
    by_cases hf : (P+1).Prime ∧ P+1 ∣ n
    · obtain ⟨hp,_⟩ := hf
      obtain ⟨v,r,he,hr,hnd⟩ := peel_prime (P+1) hp n hn
      have hcop := (hp.coprime_iff_not_dvd.mpr hnd).pow_left v
      have hrp : ∀ q : ℕ, q.Prime → q ∣ r → q ≤ P := by
        intro q hq hd
        have hqn : q ∣ n := he ▸ dvd_mul_of_dvd_right hd _
        have := mall q hq hqn
        by_contra! hz
        exact hnd (by simpa [show q = P+1 by omega] using hd)
      have hrle := (ih hpositive r hr hrp).1
      have hgeom : P * (∑ d ∈ ((P+1)^v).divisors, d) < (P+1) * (P+1)^v := by
        rw [Nat.sum_divisors_prime_pow hp]
        clear he hcop
        induction v with
        | zero => simp
        | succ v ih =>
          rw [Finset.sum_range_succ, Nat.mul_add, pow_succ (P+1) v]
          nlinarith [ih]
      calc
        _ = (∑ d ∈ ((P+1)^v).divisors, d) * ∑ d ∈ r.divisors, d := by rw [he, hcop.sum_divisors_mul]
        _ ≤ (∑ d ∈ ((P+1)^v).divisors, d) * (P*r) := Nat.mul_le_mul_left _ hrle
        _ = (P * (∑ d ∈ ((P+1)^v).divisors, d))*r := by ring
        _ < ((P+1)*(P+1)^v)*r := Nat.mul_lt_mul_of_pos_right hgeom hr
        _ = _ := by rw [he]; ring
    · have hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P := by
        intro q hq hd
        have := mall q hq hd
        by_contra! h
        exact hf (by simpa [show P+1=q by omega] using And.intro hq hd)
      exact lt_of_le_of_lt (ih hpositive n hn hsmall).1 (by rw [Nat.add_mul, one_mul]; omega)

private lemma prime_in_product {p m : ℕ} (h : p.Prime) (hm : 0 < m) (hd : p ∣ m) :
    0 < ((m.divisors.prod id)).factorization p := by
  have hd' : p ∣ (m.divisors.prod id) := Finset.dvd_prod_of_mem id (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)
  have he := (Nat.factorization_le_iff_dvd h.ne_zero (product_pos m).ne').mpr hd' p
  have hh : 1 ≤ ((m.divisors.prod id)).factorization p := by simpa [h.factorization_self] using he
  omega

private lemma alternating_bound {g h : ℕ} (hh : 0 < h) (hle : h ≤ g)
    (hs : g*h ≤ (g.properDivisors.sum id) * (h.properDivisors.sum id)) :
    ∃ p, 0 < ((h.divisors.prod id) ^ h * (g.divisors.prod id) ^ (h.properDivisors.sum id)).factorization p ∧
      ((h.divisors.prod id) ^ h * (g.divisors.prod id) ^ (h.properDivisors.sum id)).factorization p < g*h := by
  have hg : 0 < g := by omega
  have hp0 : 0 < g*h := Nat.mul_pos hg hh
  have hsg : 0 < (g.properDivisors.sum id) ∧ 0 < (h.properDivisors.sum id) :=
    ⟨Nat.pos_of_mul_pos_right (lt_of_lt_of_le hp0 hs), Nat.pos_of_mul_pos_left (lt_of_lt_of_le hp0 hs)⟩
  have hg2 : 1 < g := by
    by_contra! hsmall
    have := hsg.1
    simp [show g=1 by omega, id] at this
  have hgh : 1 < g*h := lt_of_lt_of_le hg2 (Nat.le_mul_of_pos_right _ hh)
  let p := (g*h).primeFactors.max' (Nat.nonempty_primeFactors.mpr hgh)
  have hp' := Nat.mem_primeFactors.mp (Finset.max'_mem (g*h).primeFactors (Nat.nonempty_primeFactors.mpr hgh))
  have hp : p.Prime := hp'.1
  have mall {m : ℕ} (hd : m ∣ g*h) (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : q ≤ p :=
    Finset.le_max' _ q (Nat.mem_primeFactors.mpr ⟨hq,hqm.trans hd,hp0.ne'⟩)
  have hgall := mall (dvd_mul_right g h)
  have hhall := mall (dvd_mul_left h g)
  have hp3 : 3 ≤ p := by
    by_contra! hl
    have fac {m : ℕ} (hm : 0 < m) (mle : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) : (m.properDivisors.sum id) < m := by
      have hh' := (sum_bound (by decide : 0 < 2) m hm
        (fun q hq hd => le_trans (mle q hq hd) (by omega))).2 (by decide)
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hh'
      change m.properDivisors.sum id + m < 2*m at hh'
      omega
    exact (Nat.not_lt_of_ge hs) (Nat.mul_lt_mul_of_lt_of_le (fac hg hgall) (fac hh hhall).le (by omega))
  let a := ((g.divisors.prod id)).factorization p
  let b := ((h.divisors.prod id)).factorization p
  have he : ((h.divisors.prod id) ^ h * (g.divisors.prod id) ^ (h.properDivisors.sum id)).factorization p =
      h*b + (h.properDivisors.sum id)*a := by
    simp only [a, b, Nat.factorization_mul (pow_ne_zero _ (product_pos h).ne')
      (pow_ne_zero _ (product_pos g).ne'), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
  refine ⟨p,?_,?_⟩ <;> rw [he]
  · rcases hp.dvd_mul.mp hp'.2.1 with hpg | hph
    · have ha : 0 < a := prime_in_product hp hg hpg
      exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (Nat.mul_pos hsg.2 ha)
    · have hb : 0 < b := prime_in_product hp hh hph
      exact add_pos_of_pos_of_nonneg (Nat.mul_pos hh hb) (Nat.zero_le _)
  · have hb : p*b ≤ g := (valuation_bound hp hp3 hh).trans hle
    have ha : p*a ≤ g := valuation_bound hp hp3 hg
    have hall := (sum_bound hp.pos h hh hhall).2 hp.one_lt
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hall
    change (h.properDivisors.sum id) + h < p*h at hall
    have hlt : p*(h*b+(h.properDivisors.sum id)*a) < p*(g*h) := calc
      _ = h*(p*b)+(h.properDivisors.sum id)*(p*a) := by ring
      _ ≤ h*g+(h.properDivisors.sum id)*g := Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha)
      _ = ((h.properDivisors.sum id)+h)*g := by ring
      _ < (p*h)*g := Nat.mul_lt_mul_of_pos_right hall hg
      _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt

private lemma impossible_ratio {g s : ℕ} (hg : g ≠ 0) (hs : s ≠ 0) (hdiv : ¬ g ∣ s)
    (z : ℕ → ℕ) (hz : ∀ k, 0 < z k) (rec : ∀ k, g * z (k + 1) = s * z k) : False := by
  have hn : ¬ ∀ p, g.factorization p ≤ s.factorization p := by
    intro h
    exact hdiv ((Nat.factorization_le_iff_dvd hg hs).mp h)
  obtain ⟨p,h⟩ := not_forall.mp hn
  apply not_strictAnti_of_wellFoundedLT (fun k => (z k).factorization p)
  apply strictAnti_nat_of_succ_lt
  intro k
  have he := congrArg (fun x : ℕ => x.factorization p) (rec k)
  simp only [Nat.factorization_mul hg (hz _).ne', Nat.factorization_mul hs (hz _).ne',
    Finsupp.add_apply] at he
  omega

private lemma no_growing_recurrence {C g s : ℕ} (hC : 0 < C) (hg : 0 < g) (hs : g ≤ s)
    (bound : ∃ p, 0 < C.factorization p ∧ C.factorization p < g)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (rec : ∀ i, u (i+1) ^ g = C * u i ^ s) : False := by
  obtain ⟨p,hc,hcg⟩ := bound
  let c := C.factorization p
  let x (i : ℕ) := (u i).factorization p
  have hx (i) : g * x (i+1) = c + s * x i := by
    have h := congrArg (fun t : ℕ => t.factorization p) (rec i)
    simpa [x, c, Nat.factorization_mul hC.ne' (pow_ne_zero _ (hu i).ne'),
      Nat.factorization_pow] using h
  by_cases hd : g ∣ s
  · have hd1 : g ∣ c + s * x 0 := (hx 0) ▸ dvd_mul_right _ _
    have hd2 : g ∣ s * x 0 := dvd_mul_of_dvd_left hd _
    have h3 : g ∣ c := (Nat.dvd_add_iff_left hd2).mpr hd1
    exact (Nat.not_le_of_lt hcg) (Nat.le_of_dvd hc h3)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hs
    let z (i : ℕ) := r * x i + c
    apply impossible_ratio (by omega : g ≠ 0) (by omega : s ≠ 0) hd z
    · intro i
      exact add_pos_of_nonneg_of_pos (Nat.zero_le _) hc
    · intro i
      dsimp [z]
      calc
        g * (r * x (i + 1) + c) = r * (g * x (i + 1)) + g * c := by ring
        _ = s * (r * x i + c) := by rw [hx, hr]; ring

private lemma alternating_orbit (f : ℕ → ℕ)
    (hf : ∀ a g : ℕ, (∀ b j : ℕ, b^j = a → j=1) →
      f (a^g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a^e), x)
    (n K g h : ℕ) (hh : 0 < h) (hle : h ≤ g)
    (H : ∀ i : ℕ, ∃ a b : ℕ, (∀ x j : ℕ, x^j = a → j=1) ∧ (∀ x j : ℕ, x^j = b → j=1) ∧
        f^[K+2*i] n = a^g ∧ f^[K+2*i+1] n = b^h) :
    ∃ k p : ℕ, 0 < p ∧ f^[k+p] n = f^[k] n := by
  by_contra hrepeat
  have norep {i j : ℕ} (hij : i < j) (he : f^[i] n = f^[j] n) : False := by
    refine hrepeat ⟨i, j-i, by omega, ?_⟩
    simpa [show i + (j-i) = j by omega] using he.symm
  have hinj : Function.Injective (fun i => f^[i] n) := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (norep hij he).elim
    · exact hij
    · exact (norep hij he.symm).elim
  choose a b hpa hpb ha hb using H
  have haI : Function.Injective a := by
    intro i j he
    have H := hinj (show f^[K+2*i] n = f^[K+2*j] n by rw [ha,ha,he])
    omega
  have hbI : Function.Injective b := by
    intro i j he
    have H := hinj (show f^[K+2*i+1] n = f^[K+2*j+1] n by rw [hb,hb,he])
    omega
  let C := (h.divisors.prod id) ^ h * (g.divisors.prod id) ^ (h.properDivisors.sum id)
  obtain ⟨T,hta⟩ := Filter.tendsto_atTop_atTop.mp haI.nat_tendsto_atTop (max (max g C) 1+1)
  obtain ⟨U,htb⟩ := Filter.tendsto_atTop_atTop.mp hbI.nat_tendsto_atTop (max h 1+1)
  let t (i : ℕ) := max T U + i
  let u (i : ℕ) := a (t i)
  let v (i : ℕ) := b (t i)
  have hlarge (i) : g < u i ∧ C < u i ∧ 1 < u i ∧ h < v i ∧ 1 < v i := by
    have h1 := hta (t i) (by dsimp [t]; omega)
    have h2 := htb (t i) (by dsimp [t]; omega)
    dsimp [u,v]; omega
  have step₁ (i) : v i ^ h = (g.divisors.prod id) * u i ^ (g.properDivisors.sum id) := by
    change b (t i) ^ h = _
    rw [← hb, Function.iterate_succ_apply', ha, hf _ _ (hpa _), prod_formula (hlarge i).1 (hlarge i).2.2.1]
  have step₂ (i) : u (i+1) ^ g = (h.divisors.prod id) * v i ^ (h.properDivisors.sum id) := by
    change a (t (i+1)) ^ g = _
    rw [← ha, show K+2*t (i+1) = (K+2*t i+1)+1 by dsimp [t]; omega,
      Function.iterate_succ_apply', hb, hf _ _ (hpb _), prod_formula (hlarge i).2.2.2.1 (hlarge i).2.2.2.2]
  have hstep (i) : u (i+1) ^ (g*h) = C * u i ^ ((g.properDivisors.sum id) * (h.properDivisors.sum id)) := by
    calc
      _ = (u (i+1) ^ g) ^ h := pow_mul _ _ _
      _ = ((h.divisors.prod id) * v i ^ (h.properDivisors.sum id))^h := by rw [step₂]
      _ = (h.divisors.prod id) ^ h * (v i ^ h) ^ (h.properDivisors.sum id) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm ((h.properDivisors.sum id)) h, pow_mul]
      _ = _ := by rw [step₁, mul_pow, pow_mul, ← Nat.mul_assoc]
  have hg : 0 < g := by omega
  by_cases hs : (g.properDivisors.sum id) * (h.properDivisors.sum id) < g*h
  · apply not_strictAnti_of_wellFoundedLT u
    apply strictAnti_nat_of_succ_lt
    intro i
    have hpos : 0 < u i := by have := hlarge i; omega
    have hlt : u (i+1)^(g*h) < u i^(g*h) := calc
      _ = C * u i^((g.properDivisors.sum id)*(h.properDivisors.sum id)) := hstep i
      _ < u i * u i^((g.properDivisors.sum id)*(h.properDivisors.sum id)) :=
        Nat.mul_lt_mul_of_pos_right (hlarge i).2.1 (pow_pos hpos _)
      _ = u i^((g.properDivisors.sum id)*(h.properDivisors.sum id)+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ u i^(g*h) := Nat.pow_le_pow_right hpos hs
    by_contra! hle'
    exact hlt.not_ge (Nat.pow_le_pow_left hle' _)
  · apply no_growing_recurrence (C := C) (g := g*h) (s := (g.properDivisors.sum id)*(h.properDivisors.sum id))
      (Nat.mul_pos (pow_pos (product_pos h) _) (pow_pos (product_pos g) _))
      (Nat.mul_pos hg hh) (by omega) (alternating_bound hh hle (by omega)) u _ hstep
    intro i
    have := hlarge i
    omega

/-- Bounded primitive exponents, with arbitrarily late exponents at least 18,
and no eventual alternation between two fixed positive exponents. -/
def H1 : Prop :=
  let primitive (a : ℕ) := ∀ b j : ℕ, b^j = a → j=1
  ∀ f : ℕ → ℕ,
    (∀ a g, primitive a →
      f (a^g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a^e), x) →
    ∀ n : ℕ, 1 < n →
    (∀ K g : ℕ, ∃ k ≥ K, ∀ a : ℕ, primitive a → f^[k] n ≠ a^g) →
    (∀ K : ℕ, ∃ k ≥ K, ∀ a g : ℕ, primitive a → f^[k] n = a^g → 18 ≤ g) →
    (∃ B K : ℕ, ∀ k ≥ K, ∃ a g : ℕ, g ≤ B ∧ primitive a ∧ f^[k] n = a^g) →
    (¬ ∃ K g h : ℕ, 0 < h ∧ h ≤ g ∧ ∀ i : ℕ, ∃ a b : ℕ,
      primitive a ∧ primitive b ∧ f^[K+2*i] n = a^g ∧ f^[K+2*i+1] n = b^h) →
    ∃ k p : ℕ, 0 < p ∧ f^[k+p] n = f^[k] n

/-- No single bound on the primitive exponents works for all terms of a tail. -/
def H2 : Prop :=
  let primitive (a : ℕ) := ∀ b j : ℕ, b^j = a → j=1
  ∀ f : ℕ → ℕ,
    (∀ a g, primitive a →
      f (a^g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a^e), x) →
    ∀ n : ℕ, 1 < n →
    (∀ K g : ℕ, ∃ k ≥ K, ∀ a : ℕ, primitive a → f^[k] n ≠ a^g) →
    (∀ K : ℕ, ∃ k ≥ K, ∀ a g : ℕ, primitive a → f^[k] n = a^g → 18 ≤ g) →
    (¬ ∃ B K : ℕ, ∀ k ≥ K, ∃ a g : ℕ, g ≤ B ∧ primitive a ∧ f^[k] n = a^g) →
    ∃ k p : ℕ, 0 < p ∧ f^[k+p] n = f^[k] n

theorem main : H1 → H2 → OMA.R_mo_306499_R1.H4 := by
  intro bounded_case unbounded_case f hf n hn hvar hhigh
  let primitive (a : ℕ) := ∀ b j : ℕ, b^j = a → j=1
  by_cases hperiod : ∃ K g h : ℕ, 0 < h ∧ h ≤ g ∧ ∀ i : ℕ, ∃ a b : ℕ,
      primitive a ∧ primitive b ∧ f^[K+2*i] n = a^g ∧ f^[K+2*i+1] n = b^h
  · obtain ⟨K,g,h,hh,hle,H⟩ := hperiod
    exact alternating_orbit f hf n K g h hh hle H
  by_cases bound : ∃ B K : ℕ, ∀ k ≥ K, ∃ a g : ℕ, g ≤ B ∧ primitive a ∧ f^[k] n = a^g
  · exact bounded_case f hf n hn hvar hhigh bound hperiod
  · exact unbounded_case f hf n hn hvar hhigh bound

end OMA.R_mo_306499_R1_H4_R1
