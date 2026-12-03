import OMAStatements.S_oeis_a238695
import Mathlib

/-!
# Finite-product certificates for OEIS A238695

Credit: @vovakirdan.
The first hypothesis asks a finite rational enclosure to exclude every
real root of a given nonzero rational polynomial. The second tests block
frequencies on finite rational partial products alone, taking each finite
decimal horizon before the truncation index. At an irrational limit the
block count is eventually constant for every fixed horizon. The two
limiting processes need not have the same rate.
-/

/- A direct two-sided enclosure for any limit of the A238695 partial products. -/
namespace A238695Enclosure
open Filter
open scoped Topology

theorem enclose (c : ℝ)
    (hc : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))) atTop (𝓝 c))
    (N : ℕ) (hN : 2 ≤ N) :
    let p : ℝ := ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ))
    p ≤ c ∧ c ≤ p * (1 + 2 / (N.factorial : ℝ)) := by
  let P (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))
  let U (n : ℕ) : ℝ := P n * (1 + 2 / (n.factorial : ℝ))
  have pos (n : ℕ) : 0 < P n := Finset.prod_pos fun i _ => by positivity
  have step (n : ℕ) : P (n+1) = P n * (1 + 1 / (n.factorial:ℝ)) := Finset.prod_range_succ ..
  have mon : Monotone P := monotone_nat_of_le_succ fun n => by
    rw [step]; nlinarith [mul_nonneg (pos n).le (show 0 ≤ 1/(n.factorial:ℝ) by positivity)]
  have cap (n : ℕ) : P n ≤ U n := by
    dsimp only [U]; nlinarith [mul_nonneg (pos n).le (show 0 ≤ 2/(n.factorial:ℝ) by positivity)]
  have descending (n : ℕ) (hn : 2 ≤ n) : U (n+1) ≤ U n := by
    dsimp only [U]
    rw [step, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pos n).le
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hf : (2:ℝ) ≤ n.factorial := by exact_mod_cast (Nat.factorial_le hn : 2 ≤ n.factorial)
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hfp : (0:ℝ) < n.factorial := by positivity
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hf), sq_nonneg (n.factorial:ℝ)]
  change P N ≤ c ∧ c ≤ U N
  change Tendsto P atTop (𝓝 c) at hc
  constructor
  · apply ge_of_tendsto hc
    filter_upwards [eventually_ge_atTop N] with n hn using mon hn
  · apply le_of_tendsto hc
    filter_upwards [eventually_ge_atTop N] with n hn
    apply (cap n).trans
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (descending k (hN.trans hk)).trans ih

end A238695Enclosure

/- Digit and block stability under approximation of an irrational real. -/
namespace A238695Digits

open OMA.S_oeis_a238695 Filter
open scoped Topology

theorem digit_eventually (u : ℕ → ℝ) {c : ℝ} (hu : Tendsto u atTop (𝓝 c))
    (hc : Irrational c) (i : ℕ) :
    ∀ᶠ j in atTop, digit (u j) i = digit c i := by
  let scale : ℕ := 10^(i+1)
  have hs : scale ≠ 0 := by positivity
  have irr : Irrational (c * (scale:ℝ)) := irrational_mul_natCast_iff.mpr ⟨hs,hc⟩
  let z := ⌊c * (scale:ℝ)⌋
  have lo : (z:ℝ) < c * (scale:ℝ) :=
    (Int.floor_le _).lt_of_ne (fun h => irr.ne_int _ h.symm)
  have hi : c * (scale:ℝ) < (z:ℝ)+1 := Int.lt_floor_add_one _
  have ht : Tendsto (fun j => u j * (scale:ℝ)) atTop (𝓝 (c*(scale:ℝ))) := hu.mul_const _
  filter_upwards [ht.eventually_const_lt lo,ht.eventually_lt_const hi] with j h₁ h₂
  have eq := Int.floor_eq_iff.mpr ⟨h₁.le,h₂⟩
  have hscale : (scale:ℝ) = 10^(i+1) := by simp [scale]
  change (⌊u j * 10^(i+1)⌋ % 10).toNat = (⌊c * 10^(i+1)⌋ % 10).toNat
  rw [← hscale,eq]

theorem blockCount_eventually (u : ℕ → ℝ) {c : ℝ} (hu : Tendsto u atTop (𝓝 c))
    (hc : Irrational c) {k : ℕ} (w : Fin k → ℕ) (N : ℕ) :
    ∀ᶠ j in atTop, ((Finset.range N).filter (fun i => ∀ a : Fin k, digit (u j) (i+a.val) = w a)).card = ((Finset.range N).filter (fun i => ∀ a : Fin k, digit c (i+a.val) = w a)).card := by
  have allgood : ∀ᶠ j in atTop, ∀ t ∈ Finset.range (N+k), digit (u j) t = digit c t :=
    (eventually_all_finset _).mpr (fun t _ => digit_eventually u hu hc t)
  filter_upwards [allgood] with j hj
  apply congrArg Finset.card (Finset.filter_congr ?_)
  intro i hi
  refine forall_congr' fun a => ?_
  have hi' := Finset.mem_range.mp hi
  have ha := a.isLt
  rw [hj (i+a.val) (Finset.mem_range.mpr (by omega))]

/-- At each fixed N, a frequently valid estimate for approximants is
an estimate for the actual frequency, and conversely. No convergence rate is needed. -/
theorem normal_iff_cofinal (u : ℕ → ℝ) {c : ℝ} (hu : Tendsto u atTop (𝓝 c))
    (hc : Irrational c) :
    NormalBase10 c ↔
      ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → ℕ, (∀ a, w a < 10) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
          |(((Finset.range N).filter (fun i => ∀ a : Fin k, digit (u j) (i+a.val) = w a)).card : ℝ) / N - 1 / 10^k| < ε := by
  have iffN {k : ℕ} (w : Fin k → ℕ) (N : ℕ) (ε : ℝ) :
      (∃ᶠ j : ℕ in atTop, |(((Finset.range N).filter (fun i => ∀ a : Fin k, digit (u j) (i+a.val) = w a)).card : ℝ)/N - 1/10^k| < ε) ↔
      |(((Finset.range N).filter (fun i => ∀ a : Fin k, digit c (i+a.val) = w a)).card : ℝ)/N - 1/10^k| < ε := by
    refine (frequently_congr (?_ : ∀ᶠ j : ℕ in atTop, _ ↔
      |(((Finset.range N).filter (fun i => ∀ a : Fin k, digit c (i+a.val) = w a)).card : ℝ)/N - 1/10^k| < ε)).trans frequently_const
    filter_upwards [blockCount_eventually u hu hc w N] with j hj
    rw [hj]
  constructor
  · intro hn k hk w hw ε he
    have H := Metric.tendsto_nhds.mp (hn k hk w hw) ε he
    exact H.mono fun N hN => (iffN w N ε).mpr (by simpa [Real.dist_eq] using hN)
  · intro h k hk w hw
    apply Metric.tendsto_nhds.mpr
    intro ε he
    apply (h k hk w hw ε he).mono
    intro N hN
    simpa [Real.dist_eq] using (iffN w N ε).mp hN

end A238695Digits


open Filter Polynomial OMA.S_oeis_a238695
open scoped Topology BigOperators

namespace OMA.R_oeis_a238695_R1

/-- Some finite enclosure from the partial products avoids all real roots of
each prescribed nonzero rational polynomial. -/
def H1 : Prop :=
  ∀ F : Polynomial ℚ, F ≠ 0 → ∃ N : ℕ, 2 ≤ N ∧
    let P : ℝ := ∏ k ∈ Finset.range N, (1+1/(k.factorial:ℝ))
    ∀ x ∈ F.aroots ℝ, x < P ∨ P*(1+2/(N.factorial:ℝ)) < x

/-- Test cofinally many rational partial products at each sufficiently long
fixed block horizon. The horizon is chosen before the truncation index. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → ℕ, (∀ a, w a < 10) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
      let P : ℝ := ∏ i ∈ Finset.range j, (1+1/(i.factorial:ℝ))
      |(((Finset.range N).filter (fun i => ∀ a : Fin k, digit P (i+a.val) = w a)).card : ℝ) / N
        - 1 / 10^k| < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238695.main := by
  intro sep freq c hc
  have tr : Transcendental ℚ c := transcendental_iff.mpr (by
    intro F hzero
    by_contra hn
    obtain ⟨N,hnN,avoids⟩ := sep F hn
    have root : c ∈ F.aroots ℝ := Polynomial.mem_aroots.mpr ⟨hn,hzero⟩
    obtain ⟨hl,hu⟩ := A238695Enclosure.enclose c hc N hnN
    exact (avoids c root).elim (not_lt_of_ge hl) (not_lt_of_ge hu))
  exact ⟨tr.irrational,tr,(A238695Digits.normal_iff_cofinal _ hc tr.irrational).mpr freq⟩

end OMA.R_oeis_a238695_R1

