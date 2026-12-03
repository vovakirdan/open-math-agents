import OMAReductions.R_OeisA153330_conjecture2_R1

/-!
# Reduction of the difference-three stopping-time conjecture

Credit: @vovakirdan.
The first-hit shift uses the least-hit argument in the merged conjecture2.R2
reduction by @LordMike. Earlier team notes identified the affine identities
on 4j+1 and 8j+4. The even phase below eliminates every remaining input
congruent to 2 modulo 4 by decreasing the exponent of 2 in n+2; the numeric
input itself is allowed to grow. The only exclusions used as hypotheses are
the two oriented first-hit comparisons between m and 6m±1.
-/

/- The first hitting time of 1 after one Collatz step. -/
namespace CollatzShift

open OeisA153330

/-- Least-hit characterization from the proofs of `steps_spec` and `steps_of` in
@LordMike's merged reduction `OeisA153330.conjecture2.R2`. -/
private theorem steps_iff {x k : ℕ} (hx : x ≠ 0) :
    collatzSteps x = some k ↔
      collatzStep^[k] x = 1 ∧ ∀ j < k, collatzStep^[j] x ≠ 1 := by
  constructor
  · intro h
    unfold collatzSteps at h
    split_ifs at h with h0 hex
    obtain rfl := Option.some.inj h
    exact ⟨Nat.sInf_mem hex, fun j hj hj1 => Nat.notMem_of_lt_sInf hj hj1⟩
  · rintro ⟨h1,h2⟩
    have hex : ∃ j, collatzStep^[j] x = 1 := ⟨k,h1⟩
    rw [collatzSteps, if_neg hx, if_pos hex]
    congr 1
    apply le_antisymm (Nat.sInf_le (show k ∈ {j : ℕ | collatzStep^[j] x = 1} from h1))
    by_contra hlt
    exact h2 _ (not_le.1 hlt) (Nat.sInf_mem hex)

/-- A positive nonterminal point takes exactly one step to its successor.
The Option equality also propagates nontermination in both directions. -/
theorem steps_next {x : ℕ} (hx : 0 < x) (h1 : x ≠ 1) :
    collatzSteps x = (collatzSteps (collatzStep x)).map Nat.succ := by
  have hn : collatzStep x ≠ 0 := by
    unfold collatzStep
    split <;> omega
  cases hnext : collatzSteps (collatzStep x) with
  | some k =>
    obtain ⟨hh,hmin⟩ := (steps_iff hn).1 hnext
    apply (steps_iff hx.ne').2
    refine ⟨hh, ?_⟩
    intro j hj
    cases j with
    | zero => exact h1
    | succ i => exact hmin i (by omega)
  | none =>
    cases hcur : collatzSteps x with
    | none => rfl
    | some k =>
      obtain ⟨hh,hmin⟩ := (steps_iff hx.ne').1 hcur
      cases k with
      | zero => exact (h1 hh).elim
      | succ i =>
        have hi : collatzSteps (collatzStep x) = some i :=
          (steps_iff hn).2 ⟨hh, fun j hj => hmin (j+1) (by omega)⟩
        simp [hnext] at hi

end CollatzShift


open OeisA153330

namespace CollatzLifts

/-- Shift the stopping-time clock past a three-step segment with no earlier visit to one. -/
theorem three {u v w z : ℕ} (u2 : 1 < u) (v2 : 1 < v) (w2 : 1 < w)
    (hu : collatzStep u = v) (hv : collatzStep v = w) (hw : collatzStep w = z) :
    collatzSteps u = (collatzSteps z).map (fun i => i + 3) := by
  rw [CollatzShift.steps_next (by omega : 0 < u) (by omega), hu,
    CollatzShift.steps_next (by omega : 0 < v) (by omega), hv,
    CollatzShift.steps_next (by omega : 0 < w) (by omega), hw]
  cases collatzSteps z <;> rfl

theorem same_shift {n m k : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (l : collatzSteps n = (collatzSteps m).map (fun i => i+k))
    (r : collatzSteps (n+1) = (collatzSteps (m+1)).map (fun i => i+k)) :
    a n = a m := by
  simp only [a,if_neg hn,if_neg hm,l,r]
  cases collatzSteps m <;> cases collatzSteps (m+1) <;> simp

theorem compressed (j : ℕ) (hj : 0 < j) : a (4*j+1) = a (3*j+1) := by
  apply same_shift (k:=3) (by omega) (by omega)
  · apply three (v:=12*j+4) (w:=6*j+2)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  · apply three (v:=2*j+1) (w:=6*j+4)
    all_goals first | omega | (unfold collatzStep; split <;> omega)

theorem merged_not_three {n : ℕ} (hn : n ≠ 0)
    (hs : collatzSteps n = collatzSteps (n+1)) : a n ≠ some 3 := by
  simp only [a, if_neg hn, hs]
  cases collatzSteps (n+1) <;> simp

theorem even_merge (j : ℕ) (hj : 0 < j) : a (8*j+4) ≠ some 3 := by
  apply merged_not_three (by omega)
  have l : collatzSteps (8*j+4) = (collatzSteps (6*j+4)).map (fun i => i+3) := by
    apply three (v:=4*j+2) (w:=2*j+1)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  have r : collatzSteps (8*j+4+1) = (collatzSteps (6*j+4)).map (fun i => i+3) := by
    apply three (v:=24*j+16) (w:=12*j+8)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  exact l.trans r.symm

end CollatzLifts


/- Two ordinary Collatz steps send the adjacent pair at 4j+2 to the one at
6j+4. The exponent of two in n+2 decreases on this move. The stopping-time
argument uses the first-hit characterization attributed in `CollatzShift`. -/
namespace CollatzEven

open OeisA153330

private theorem two {x y z : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hxy : collatzStep x = y) (hyz : collatzStep y = z) :
    collatzSteps x = (collatzSteps z).map (fun k => k + 2) := by
  rw [CollatzShift.steps_next (show 0 < x by omega) (by omega), hxy,
    CollatzShift.steps_next (show 0 < y by omega) (by omega), hyz]
  cases collatzSteps z <;> rfl

theorem shifted (j : ℕ) (hj : 0 < j) : a (4*j+2) = a (6*j+4) := by
  apply CollatzLifts.same_shift (k := 2) (by omega) (by omega)
  · apply two (y := 2*j+1)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  · apply two (y := 12*j+10)
    all_goals first | omega | (unfold collatzStep; split <;> omega)

/-- The factor 2 lost from n+2 cannot be replaced by the multiplier 3. -/
private theorem valuation_drop (j : ℕ) :
    (6*j+4+2).factorization 2 < (4*j+2+2).factorization 2 := by
  rw [show 6*j+4+2 = 3*(2*j+2) by omega,
    show 4*j+2+2 = 2*(2*j+2) by omega,
    Nat.factorization_mul (by decide : 3 ≠ 0) (by omega : 2*j+2 ≠ 0),
    Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : 2*j+2 ≠ 0)]
  simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]

theorem even_tail (h8 : ∀ n : ℕ, 6 ≤ n → n % 8 = 0 → a n ≠ some 3) :
    ∀ n : ℕ, 6 ≤ n → n % 2 = 0 → a n ≠ some 3 := by
  intro n hn he
  generalize ht : (n+2).factorization 2 = t
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    by_cases h0 : n % 8 = 0
    · exact h8 n hn h0
    by_cases h4 : n % 8 = 4
    · have h := CollatzLifts.even_merge (n/8) (by omega)
      rwa [show 8*(n/8)+4 = n by omega] at h
    let j := n/4
    have hn' : 4*j+2 = n := by dsimp [j]; omega
    have hj : 0 < j := by omega
    rw [← hn', shifted j hj]
    apply ih ((6*j+4+2).factorization 2)
    all_goals first | exact rfl | omega | simpa only [← ht, ← hn'] using valuation_drop j

end CollatzEven

/- The two remaining congruence classes reduce to comparisons of the times for m and 6m±1. -/
namespace CollatzResidual
open OeisA153330

theorem two {x y z : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hxy : collatzStep x = y) (hyz : collatzStep y = z) :
    collatzSteps x = (collatzSteps z).map (fun i => i+2) := by
  rw [CollatzShift.steps_next (by omega : 0 < x) (by omega), hxy,
      CollatzShift.steps_next (by omega : 0 < y) (by omega), hyz]
  cases collatzSteps z <;> rfl

theorem exclude {n x y k : ℕ} (hn : 0 < n)
    (hx : collatzSteps n = (collatzSteps x).map (fun i => i+k))
    (hy : collatzSteps (n+1) = (collatzSteps y).map (fun i => i+k))
    (hf : ∀ t, collatzSteps x = some t → collatzSteps y ≠ some (t+3)) :
    a n ≠ some 3 := by
  simp only [a,if_neg (by omega : n≠0),hx,hy]
  cases ex : collatzSteps x with
  | none => cases collatzSteps y <;> simp
  | some t =>
    have h := hf t ex
    cases ey : collatzSteps y with
    | none => simp
    | some s =>
      rw [ey] at h
      have hneq : s ≠ t+3 := fun e => h (congrArg some e)
      simp
      omega

theorem odd_residue
    (h : ∀ m k : ℕ, 2 ≤ m → collatzSteps (6*m-1) = some k → collatzSteps m ≠ some (k+3))
    {n : ℕ} (hn : 6 ≤ n) (hr : n%4=3) : a n ≠ some 3 := by
  let m := (n+1)/4
  have hm : 2 ≤ m := by dsimp [m]; omega
  have en : n = 4*m-1 := by dsimp [m]; omega
  apply exclude (x:=6*m-1) (y:=m) (k:=2) (by omega)
  · apply two (y:=12*m-2)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  · apply two (y:=2*m)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  · exact fun t => h m t hm

theorem zero_residue
    (h : ∀ m k : ℕ, 1 ≤ m → collatzSteps m = some k → collatzSteps (6*m+1) ≠ some (k+3))
    {n : ℕ} (hn : 6 ≤ n) (hr : n%8=0) : a n ≠ some 3 := by
  let m := n/8
  have hm : 1 ≤ m := by dsimp [m]; omega
  have en : n = 8*m := by dsimp [m]; omega
  apply exclude (x:=m) (y:=6*m+1) (k:=3) (by omega)
  · apply CollatzLifts.three (v:=4*m) (w:=2*m)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  · apply CollatzLifts.three (v:=24*m+4) (w:=12*m+2)
    all_goals first | omega | (unfold collatzStep; split <;> omega)
  · exact fun t => h m t hm

end CollatzResidual


/- Classify the difference 3 from two exclusions on pairs of the form (m,6m±1). -/
namespace OMA.R_OeisA153330_conjecture2_R1_H4_R1
open OeisA153330

/-- After two steps at indices 3 mod 4, the smaller input m must not take
three steps longer than 6m-1. -/
def H1 : Prop := ∀ m k : ℕ, 2 ≤ m → collatzSteps (6*m-1) = some k →
  collatzSteps m ≠ some (k+3)

/-- After three steps at indices divisible by 8, the larger input 6m+1
must not take three steps longer than m. -/
def H2 : Prop := ∀ m k : ℕ, 1 ≤ m → collatzSteps m = some k →
  collatzSteps (6*m+1) ≠ some (k+3)

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture2_R1.H4 := by
  intro hneg hpos
  have heven := CollatzEven.even_tail (fun _ hn hr => CollatzResidual.zero_residue hpos hn hr)
  have reduced (n : ℕ) : a n = some 3 → n=4 ∨ n=5 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      by_cases small : n ≤ 5
      · interval_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl |
          simp [a_0,a_1,a_2,a_3] at h
      have hn : 6 ≤ n := by omega
      by_cases he : n%2=0
      · exact False.elim (heven n hn he h)
      by_cases ho : n%4=3
      · exact False.elim (CollatzResidual.odd_residue hneg hn ho h)
      let j := n/4
      have hj : 0 < j := by dsimp [j]; omega
      have hn' : 4*j+1 = n := by dsimp [j]; omega
      have hsm := (CollatzLifts.compressed j hj).symm.trans (hn' ▸ h)
      have := ih (3*j+1) (by omega) hsm
      omega
  have h5 : a 5 = some 3 := (CollatzLifts.compressed 1 (by decide)).trans a_4
  change indices 3 = {4,5}
  ext n
  change (0 < n ∧ a n = some 3) ↔ _
  constructor
  · intro hn
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using reduced n hn.2
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨by decide,a_4⟩
    · exact ⟨by decide,h5⟩

end OMA.R_OeisA153330_conjecture2_R1_H4_R1

