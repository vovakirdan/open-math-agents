import OMAReductions.R_oeis_a006093_R3

-- Reduction oeis-a006093.R3.H2.R1 of step oeis-a006093.R3.H2
-- Credit: @vovakirdan

namespace OMA.R_oeis_a006093_R3_H2_R1

open Finset

-- For a tail of length three the shift is replaced by a positive square
-- divisor of the gap product, and the full condition becomes one cubic.
def H1 : Prop :=
  ∀ i s a : ℕ, 0 < i → i < s →
    let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
    let g (k : ℕ) := p k - p i
    0 < a → p i ≤ a+1 → a ≠ p i →
    g s * g (s+1) * g (s+2) = a^2 * (2*a+g s+g (s+1)+g (s+2)) →
      a=p i+1 ∧ i=4 ∧ s=8

-- Longer tails: for each choice of prime indices only the square divisors
-- a² of an explicit, shift-independent integer need be searched.
def H2 : Prop :=
  ∀ i s t a : ℕ, 0 < i → i < s → s+3 ≤ t →
    let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
    let g (k : ℕ) := p k-p i
    let B := Icc s t
    0 < a → p i ≤ a+1 → a ≠ p i → a^2 ∣ ∏ j ∈ B, g j →
    (∏ j ∈ B, (a+g j)) ≠ a*(∑ j ∈ B, ∏ l ∈ B.erase j, (a+g l))

lemma erase_sum_insert {R : Type*} [CommRing R] (f : ℕ → R)
    (S : Finset ℕ) (x : ℕ) (hx : x ∉ S) :
    (∑ j ∈ insert x S, ∏ l ∈ (insert x S).erase j, f l) =
      (∏ j ∈ S, f j) + f x * (∑ j ∈ S, ∏ l ∈ S.erase j, f l) := by
  rw [sum_insert hx, erase_insert hx, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [erase_insert_of_ne (by rintro rfl; exact hx hj), prod_insert]
  exact fun H => hx (mem_of_mem_erase H)

lemma product_linear {R : Type*} [CommRing R] (f : ℕ → R) (a : R)
    (ha : a^2=0) (S : Finset ℕ) :
    (∏ j ∈ S, (f j-a)) = (∏ j ∈ S, f j) - a*(∑ j ∈ S, ∏ l ∈ S.erase j, f l) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx, prod_insert hx, erase_sum_insert f S x hx, ih]
    linear_combination (∑ j ∈ S, ∏ l ∈ S.erase j, f l) * ha

lemma square_gap_div (S : Finset ℕ) (a : ℕ) (g : ℕ → ℕ)
    (he : (∏ j ∈ S, (a+g j)) = a*(∑ j ∈ S, ∏ l ∈ S.erase j, (a+g l))) :
    a^2 ∣ (∏ j ∈ S, g j) := by
  have hn : (a : ZMod (a^2))^2 = 0 := by
    rw [← Nat.cast_pow]
    simp
  have h := product_linear (fun j => (a : ZMod (a^2))+(g j : ZMod (a^2))) a hn S
  have he' := congrArg (fun z : ℕ => (z : ZMod (a^2))) he
  push_cast at he'
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  simpa only [add_sub_cancel_left, he', sub_self] using h

theorem main : H1 → H2 → OMA.R_oeis_a006093_R3.H2 := by
  intro h₁ h₂ d i s t hd hd0 hi his hst
  let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
  let a := ((p i : ℤ)+d).toNat
  let b (k : ℕ) := ((p k : ℤ)+d).toNat
  let g (k : ℕ) := p k - p i
  let B := Icc s t
  change 0 < (∑ k ∈ B,b k) - B.card^2*a →
    4*b s*((∑ k ∈ B,b k)-B.card^2*a) ≤ B.card*(p t-p s)^2 →
    (∏ k ∈ B,b k) = a*(∑ k ∈ B, ∏ l ∈ B.erase k,b l) → _
  intro _ _ he
  have prime (k : ℕ) : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hb (k : ℕ) : (b k:ℤ)=(p k:ℤ)+d := by
    have := (prime k).two_le
    exact Int.toNat_of_nonneg (by omega)
  have hc : (a:ℤ)=(p i:ℤ)+d := hb i
  have hm : Monotone p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone.comp
    (fun _ _ h => Nat.sub_le_sub_right h 1)
  have ht (k : ℕ) (hk : k ∈ B) : b k=a+g k := by
    have hks : s ≤ k := (mem_Icc.mp hk).1
    have hdif := hm (his.le.trans hks)
    dsimp [g]
    have := hb k
    omega
  have heq : (∏ j ∈ B, (a+g j)) = a*(∑ j ∈ B, ∏ l ∈ B.erase j, (a+g l)) := by
    calc
      _ = ∏ j ∈ B,b j := prod_congr rfl fun j hj => (ht j hj).symm
      _ = _ := he
      _ = _ := by
        congr 1
        exact sum_congr rfl fun j _ => prod_congr rfl fun l hl => ht l (mem_of_mem_erase hl)
  have hpos : 0 < a := by have := (prime i).two_le; omega
  have hlo : p i ≤ a+1 := by omega
  have hne : a ≠ p i := by omega
  by_cases hh : t = s+2
  · have hset : B={s,s+1,s+2} := by
      ext k
      simp only [B,mem_Icc,mem_insert,mem_singleton]
      omega
    rw [hset] at heq
    have hn1 : s ≠ s+1 := by omega
    have hn2 : s ≠ s+2 := by omega
    have hn3 : s+1 ≠ s+2 := by omega
    have e₁ : ({s,s+1,s+2}:Finset ℕ).erase s = {s+1,s+2} := by
      ext k; simp <;> omega
    have e₂ : ({s,s+1,s+2}:Finset ℕ).erase (s+1) = {s,s+2} := by
      ext k; simp <;> omega
    have e₃ : ({s,s+1,s+2}:Finset ℕ).erase (s+2) = {s,s+1} := by
      ext k; simp <;> omega
    simp [e₁,e₂,e₃] at heq
    have cubic : g s * g (s+1) * g (s+2) = a^2*(2*a+g s+g (s+1)+g (s+2)) := by
      nlinarith only [heq]
    obtain ⟨ha,hi',hs'⟩ := h₁ i s a hi his hpos hlo hne cubic
    change a=p i+1 at ha
    exact ⟨by omega,hi',hs',by omega⟩
  · exact False.elim (h₂ i s t a hi his (by omega) hpos hlo hne (square_gap_div B a g heq) heq)

end OMA.R_oeis_a006093_R3_H2_R1
