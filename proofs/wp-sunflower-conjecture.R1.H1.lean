import OMAReductions.R_wp_sunflower_conjecture_R1

namespace SunflowerSupport

theorem restore {α β : Type*} (e : α ↪ β) (s : Finset β)
    (hs : ∀ b ∈ s, b ∈ Set.range e) :
    (s.preimage e e.injective.injOn).map e = s := by
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact Finset.mem_preimage.mp ha
  · intro hb
    obtain ⟨a, rfl⟩ := hs b hb
    exact (Finset.mem_map' e).mpr (Finset.mem_preimage.mpr hb)

end SunflowerSupport

theorem OMA.solution : OMA.R_wp_sunflower_conjecture_R1.H1 := by
  classical
  intro small r hr
  obtain ⟨C, hC⟩ := small r hr
  refine ⟨max C r, ?_⟩
  intro k n F hF hbig
  by_cases hk0 : k = 0
  · subst k
    have hsub : F ⊆ {∅} := by
      intro A hA
      simp [Finset.card_eq_zero.mp (hF A hA)]
    have := Finset.card_le_card hsub
    simp at this hbig
    omega
  by_cases hk1 : k = 1
  · subst k
    simp only [pow_one] at hbig
    obtain ⟨G, hG, hGr⟩ := Finset.exists_subset_card_eq ((le_max_right C r).trans hbig.le)
    refine ⟨G, hG, hGr, ∅, ?_⟩
    intro A hA B hB hne
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hF A (hG hA))
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hF B (hG hB))
    have hab : a ≠ b := fun he => hne (he ▸ rfl)
    simp [hab]
  let U := F.biUnion id
  have hU : 1 ≤ U.card := by
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hbig)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hF A hA]; omega)
    exact Finset.card_pos.mpr ⟨a, Finset.mem_biUnion.mpr ⟨A, hA, ha⟩⟩
  let e : Fin U.card ↪ Fin n := (U.orderEmbOfFin rfl).toEmbedding
  let E : Finset (Fin U.card) ↪ Finset (Fin n) := ⟨Finset.map e, Finset.map_injective e⟩
  let F' := F.preimage E E.injective.injOn
  have surj (A : Finset (Fin n)) (hA : A ∈ F) : ∃ X, E X = A := by
    refine ⟨A.preimage e e.injective.injOn, SunflowerSupport.restore e A ?_⟩
    intro b hb
    change b ∈ Set.range (U.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hb⟩
  have restore : F'.map E = F := SunflowerSupport.restore E F surj
  have counts : F'.card = F.card := by rw [← restore, Finset.card_map]
  have uniform : ∀ X ∈ F', X.card = k := by
    intro X hX
    have h := hF (E X) (Finset.mem_preimage.mp hX)
    simpa [E] using h
  have full : F'.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    have hi : e i ∈ U := U.orderEmbOfFin_mem rfl i
    obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨X, rfl⟩ := surj A hA
    exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_preimage.mpr hA, (Finset.mem_map' e).mp hiA⟩
  have bound : C ^ k < F'.card := by
    rw [counts]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (le_max_left C r) k) hbig
  obtain ⟨G, hG, hGr, Y, core⟩ := hC k U.card (by omega) hU F' uniform full bound
  refine ⟨G.map E, ?_, by simpa using hGr, Y.map e, ?_⟩
  · intro A hA
    obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hA
    exact Finset.mem_preimage.mp (hG hX)
  · intro A hA B hB hne
    obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_map.mp hB
    change X.map e ∩ Z.map e = Y.map e
    rw [← Finset.map_inter, core X hX Z hZ (fun he => hne (congrArg E he))]
