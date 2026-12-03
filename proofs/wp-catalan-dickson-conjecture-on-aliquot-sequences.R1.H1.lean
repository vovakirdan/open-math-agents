import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

namespace AliquotReturn

theorem bounded_repeats (a : ℕ → ℕ) {B : ℕ} (h : ∀ t, a t ≤ B) :
    ∃ k m : ℕ, 0 < m ∧ a (k + m) = a k := by
  let f (t : ℕ) : Fin (B + 1) := ⟨a t, Nat.lt_succ_of_le (h t)⟩
  obtain ⟨i, j, hne, hval⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : a i = a j := congrArg Fin.val hval
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j-i, by omega, by simpa [Nat.add_sub_of_le hlt.le] using heq.symm⟩
  · exact ⟨j, i-j, by omega, by simpa [Nat.add_sub_of_le hgt.le] using heq⟩

theorem small_stops : ∀ i : Fin 6, aliquot^[3] i.val = 0 := by decide +kernel

theorem prime_stops {p : ℕ} (hp : p.Prime) : aliquot^[2] p = 0 := by
  have herase : ({1, p} : Finset ℕ).erase p = {1} := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have := hp.ne_one
    aesop
  have hone : aliquot p = 1 := by simp [aliquot, hp.divisors, herase]
  rw [Function.iterate_succ_apply, hone]
  decide +kernel

end AliquotReturn

theorem OMA.solution : OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1.H1 := by
  intro bounded n
  by_cases h : ∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime
  · obtain ⟨B, hB⟩ := bounded n h
    exact AliquotReturn.bounded_repeats (fun t => aliquot^[t] n) hB
  · push Not at h
    obtain ⟨t, h⟩ := h
    have hits : ∃ k : ℕ, aliquot^[k] n = 0 := by
      by_cases hl : aliquot^[t] n < 6
      · exact ⟨3+t, by rw [Function.iterate_add_apply]; exact AliquotReturn.small_stops ⟨_, hl⟩⟩
      · exact ⟨2+t, by rw [Function.iterate_add_apply]; exact AliquotReturn.prime_stops (h (by omega))⟩
    obtain ⟨k, hk⟩ := hits
    refine ⟨k, 1, by decide, ?_⟩
    rw [Function.iterate_succ_apply', hk]
    decide +kernel
