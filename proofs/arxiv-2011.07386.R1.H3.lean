import OMAReductions.R_arxiv_2011_07386_R1

/-!
# Nearby elements of bounded algebraic norm in ℤ[√2]

Fix a nonzero step d and the signed norms of z and z+d. They determine the
real coordinate and the norm of z times the conjugate of d, so that product
has at most two possible values, related by conjugation. Multiplication by
the conjugate of d is injective. The bounds on length and norm allow only
finitely many triples of a step and two signed norms.
-/

open Set OMA.S_arxiv_2011_07386

namespace OMA.ClosePairs

lemma norm_translate (z d : ℤ√2) :
    (z + d).norm = z.norm + 2 * (z * star d).re + d.norm := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul,
    Zsqrtd.re_star, Zsqrtd.im_star]
  ring

lemma finite_fiber (d : ℤ√2) (hd : d ≠ 0) (a b : ℤ) :
    {z : ℤ√2 | z.norm = a ∧ (z + d).norm = b}.Finite := by
  classical
  let : Zsqrtd.Nonsquare 2 := ⟨fun n h => by
    rcases le_or_gt n 1 with h' | h'
    · interval_cases n <;> contradiction
    · nlinarith⟩
  let : IsDomain (ℤ√2) := inferInstanceAs (IsDomain (ℤ√((2 : ℕ) : ℤ)))
  let F (z : ℤ√2) := z * star d
  let S := {z : ℤ√2 | z.norm = a ∧ (z + d).norm = b}
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · change S.Finite; simp [h]
  obtain ⟨hxa, hxb⟩ := hx
  have small : F '' S ⊆ {F x, star (F x)} := by
    rintro u ⟨z, ⟨hza, hzb⟩, rfl⟩
    have hz := norm_translate z d
    have hx := norm_translate x d
    have hreal : (F z).re = (F x).re := by
      change (z * star d).re = (x * star d).re
      rw [hza, hzb] at hz
      rw [hxa, hxb] at hx
      linarith only [hz, hx]
    have hnorm : (F z).norm = (F x).norm := by simp [F, Zsqrtd.norm_mul, hza, hxa]
    rw [Zsqrtd.norm_def, Zsqrtd.norm_def, hreal] at hnorm
    have hsq : (F z).im ^ 2 = (F x).im ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl (Zsqrtd.ext hreal h)
    · exact Or.inr (Zsqrtd.ext hreal h)
  have hinj : Function.Injective F := mul_left_injective₀ (star_ne_zero.mpr hd)
  exact (Set.toFinite {F x, star (F x)} |>.subset small).of_finite_image hinj.injOn

end OMA.ClosePairs

theorem OMA.solution : OMA.R_arxiv_2011_07386_R1.H3 := by
  classical
  intro H M
  let I (k : ℕ) := Set.Icc (-(k : ℤ)) (k : ℤ)
  let mk (p : ℤ × ℤ) : ℤ√2 := ⟨p.1, p.2⟩
  let D := (mk '' (I M ×ˢ I M)) \ {0}
  have hD : D.Finite := (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image mk).sdiff
  let T (d : ℤ√2) (a b : ℤ) := {z : ℤ√2 | z.norm = a ∧ (z+d).norm = b}
  have hf : (⋃ d ∈ D, ⋃ a ∈ I H, ⋃ b ∈ I H, T d a b).Finite :=
    hD.biUnion fun d hd => (Set.finite_Icc _ _).biUnion fun a _ =>
      (Set.finite_Icc _ _).biUnion fun b _ => OMA.ClosePairs.finite_fiber d hd.2 a b
  refine hf.subset ?_
  rintro z ⟨hz, w, hwz, hw, hdist⟩
  let d := w - z
  have hsq : d.re ^ 2 + d.im ^ 2 ≤ (M:ℤ)^2 := hdist
  have hcoord (x y : ℤ) (h : x^2 + y^2 ≤ (M:ℤ)^2) : x ∈ I M := by
    constructor <;> by_contra! h' <;> nlinarith [sq_nonneg y]
  have hmem : d ∈ D := by
    refine ⟨⟨(d.re, d.im), ⟨hcoord d.re d.im hsq, hcoord d.im d.re (by rwa [add_comm])⟩, rfl⟩, ?_⟩
    exact sub_ne_zero.mpr hwz
  have hnorm (x : ℤ) (h : x.natAbs ≤ H) : x ∈ I H := by constructor <;> omega
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨d, hmem, z.norm, hnorm _ hz, w.norm, hnorm _ hw, rfl, by simp [d]⟩
