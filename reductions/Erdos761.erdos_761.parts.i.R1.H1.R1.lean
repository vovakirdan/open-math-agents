import OMAReductions.R_Erdos761_erdos_761_parts_i_R1

-- Reduction Erdos761.erdos_761.parts.i.R1.H1.R1 of step Erdos761.erdos_761.parts.i.R1.H1
-- Credit: @vovakirdan

namespace OMA.R_Erdos761_erdos_761_parts_i_R1_H1_R1

open Erdos761

-- The bounded-clique form of Rödl's 1977 triangle-free subgraph theorem.
-- Vertices outside the chosen subgraph may be retained as isolated vertices.
def H1 : Prop :=
  ∀ w t : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree w → (m : ℕ∞) ≤ G.chromaticNumber →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.CliqueFree 3 ∧ (t : ℕ∞) ≤ H.chromaticNumber

-- Mohar and Wu's fractional dichromatic bound at t=136 supplies this
-- sector: 2 e 136² < 2¹⁷, so their lower bound exceeds 2.
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree 3 →
    (¬ ∃ a b : ℕ, 0<b ∧ a<136*b ∧ ∃ c : Fin n → Finset (Fin a),
      (∀ v, (c v).card=b) ∧ ∀ u v, H.Adj u v → Disjoint (c u) (c v)) →
    ∃ D : Digraph (Fin n), D.IsOrientation H ∧
      ∀ S : Set (Fin n), ¬ IsAcyclicOn D S ∨ ¬ IsAcyclicOn D Sᶜ

-- The remaining research case has a triangle-free graph, large ordinary
-- chromatic number, and an explicit fractional colouring of ratio < 136.
def H3 : Prop :=
  ∃ t : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.CliqueFree 3 → (t : ℕ∞) ≤ H.chromaticNumber →
    (∃ a b : ℕ, 0<b ∧ a<136*b ∧ ∃ c : Fin n → Finset (Fin a),
      (∀ v, (c v).card=b) ∧ ∀ u v, H.Adj u v → Disjoint (c u) (c v)) →
    ∃ D : Digraph (Fin n), D.IsOrientation H ∧
      ∀ S : Set (Fin n), ¬ IsAcyclicOn D S ∨ ¬ IsAcyclicOn D Sᶜ

lemma extend_orientation {n : ℕ} (H G : SimpleGraph (Fin n)) (hHG : H ≤ G)
    (D : Digraph (Fin n)) (hD : D.IsOrientation H) :
    ∃ E : Digraph (Fin n), E.IsOrientation G ∧ ∀ u v, D.Adj u v → E.Adj u v := by
  let E : Digraph (Fin n) := ⟨fun u v => D.Adj u v ∨ (G.Adj u v ∧ ¬H.Adj u v ∧ u<v)⟩
  refine ⟨E, ⟨?_,?_⟩, fun _ _ h => Or.inl h⟩
  · intro u v h
    rcases h with h | h
    · exact hHG (hD.1 _ _ h)
    · exact h.1
  · intro u v huv
    change (D.Adj u v ∨ (G.Adj u v ∧ ¬ H.Adj u v ∧ u<v)) ↔
      ¬ (D.Adj v u ∨ (G.Adj v u ∧ ¬ H.Adj v u ∧ v<u))
    by_cases h : H.Adj u v
    · simpa [h,h.symm] using hD.2 u v h
    · have h' : ¬ H.Adj v u := fun hRev => h hRev.symm
      have hd : ¬ D.Adj u v := fun e => h (hD.1 _ _ e)
      have hd' : ¬ D.Adj v u := fun e => h' (hD.1 _ _ e)
      simp [hd,hd',huv,huv.symm,h,h']
      have := huv.ne
      omega

lemma restrict_acyclic {V : Type} {D E : Digraph V} {S T : Set V}
    (hDE : ∀ u v, D.Adj u v → E.Adj u v) (hst : S ⊆ T)
    (h : IsAcyclicOn E T) : IsAcyclicOn D S := by
  intro v hv
  apply h v
  have lift (x y : V)
      (w : Relation.TransGen (fun u v : V => u ∈ S ∧ v ∈ S ∧ D.Adj u v) x y) :
      Relation.TransGen (fun u v : V => u ∈ T ∧ v ∈ T ∧ E.Adj u v) x y := by
    induction w with
    | single e => exact .single ⟨hst e.1,hst e.2.1,hDE _ _ e.2.2⟩
    | tail _ e ih => exact ih.tail ⟨hst e.1,hst e.2.1,hDE _ _ e.2.2⟩
  exact lift v v hv

lemma acyclic_empty {V : Type} (D : Digraph V) : IsAcyclicOn D ∅ := by
  intro v hv
  cases hv with
  | single e => exact e.1
  | tail _ e => exact e.1

lemma partition_obstruction {n : ℕ} (G : SimpleGraph (Fin n))
    (D E : Digraph (Fin n)) (hE : E.IsOrientation G)
    (hDE : ∀ u v, D.Adj u v → E.Adj u v)
    (hbad : ∀ S : Set (Fin n), ¬ IsAcyclicOn D S ∨ ¬ IsAcyclicOn D Sᶜ) :
    (3 : ℕ∞) ≤ dichromaticNumber G := by
  classical
  unfold dichromaticNumber
  apply le_iInf₂
  intro k hk
  by_cases hk3 : 3≤k
  · exact_mod_cast hk3
  obtain ⟨c,hc⟩:=hk E hE
  let S : Set (Fin n) := {v | (c v).val=0}
  have good (T : Set (Fin n)) (j : ℕ) (hj : ∀ v ∈ T, (c v).val=j) : IsAcyclicOn D T := by
    by_cases hT : T.Nonempty
    · obtain ⟨u,hu⟩:=hT
      apply restrict_acyclic hDE _ (hc (c u))
      exact fun v hv => Fin.ext ((hj v hv).trans (hj u hu).symm)
    · rw [Set.not_nonempty_iff_eq_empty.mp hT]
      exact acyclic_empty D
  have left : IsAcyclicOn D S := good S 0 (fun _ hv => hv)
  have right : IsAcyclicOn D Sᶜ := by
    apply good _ 1
    intro v hv
    change (c v).val ≠ 0 at hv
    have := (c v).isLt
    omega
  exact False.elim ((hbad S).elim (fun h => h left) (fun h => h right))

theorem main : H1 → H2 → H3 → OMA.R_Erdos761_erdos_761_parts_i_R1.H1 := by
  classical
  intro rodl hlarge horient w
  obtain ⟨t,ht⟩:=horient
  obtain ⟨m,hm⟩:=rodl w t
  refine ⟨m,?_⟩
  intro n G hcl hchi
  obtain ⟨H,hHG,hH,hχ⟩:=hm n G hcl hchi
  by_cases hf : ∃ a b : ℕ, 0<b ∧ a<136*b ∧ ∃ c : Fin n → Finset (Fin a),
      (∀ v, (c v).card=b) ∧ ∀ u v, H.Adj u v → Disjoint (c u) (c v)
  all_goals
    obtain ⟨D,hD,hbad⟩ := (by first | exact ht n H hH hχ hf | exact hlarge n H hH hf :
      ∃ D : Digraph (Fin n), D.IsOrientation H ∧
      ∀ S : Set (Fin n), ¬ IsAcyclicOn D S ∨ ¬ IsAcyclicOn D Sᶜ)
    obtain ⟨E,hE,hDE⟩:=extend_orientation H G hHG D hD
    exact partition_obstruction G D E hE hDE hbad

end OMA.R_Erdos761_erdos_761_parts_i_R1_H1_R1
