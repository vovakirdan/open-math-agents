import OMAReductions.R_oeis_a136117_R1

-- Reduction oeis-a136117.R1.H2.R1 of step oeis-a136117.R1.H2
-- Credit: @vovakirdan

namespace OMA.R_oeis_a136117_R1_H2_R1

open OMA.S_oeis_a136117 renaming pentagonal → pent

-- Away from multiples of 3, only numbers missing the balanced norm window remain.
def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → ¬ 3 ∣ n →
    (∀ s e d : ℕ, s%3 = n%3 → 2*n+s = s^2+2*(e^2*d) →
      4*(e^2*d) ≤ s^2 → ∃ p ∈ d.primeFactors, p%3=2) →
    ∃ a b c : ℕ, n = pent a + pent b + pent c

-- At multiples of 3, either sign of the norm representation is admissible,
-- so replacing the factor 4 by 3 gives a larger guaranteed window.
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n → 3 ∣ n →
    (∀ s e d : ℕ, 3 ∣ s → 2*n+s = s^2+2*(e^2*d) →
      3*(e^2*d) ≤ s^2 → ∃ p ∈ d.primeFactors, p%3=2) →
    ∃ a b c : ℕ, n = pent a + pent b + pent c

lemma twice_pent (n : ℕ) : 2 * (pent n : ℤ) = 3 * (n : ℤ)^2 - n := by
  by_cases hn : n = 0
  · subst n; decide
  have hd : 2 ∣ n * (3 * n - 1) := by
    by_cases h : 2 ∣ n
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ 3*n-1) _
  have h := Nat.div_mul_cancel hd
  change 2 * ((n * (3*n-1) / 2 : ℕ) : ℤ) = _
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3*n), Nat.cast_ofNat, Nat.cast_one] at h'
  nlinarith

lemma coord_build (n s : ℕ) (u v : ℤ)
    (hs : 2 * (n : ℤ) + s = (s : ℤ)^2 + 2 * (u^2-u*v+v^2))
    (hmod : (s : ℤ) ≡ u+v [ZMOD 3])
    (hx : -(s:ℤ) ≤ 2*u-v) (hy : -(s:ℤ) ≤ 2*v-u) (hz : -(s:ℤ) ≤ -u-v) :
    ∃ a b c : ℕ, n= pent a + pent b + pent c := by
  let c := ((s:ℤ)-u-v)/3
  have he : 3*c = (s:ℤ) - u - v := by
    dsimp [c]
    change (s:ℤ) % 3 = (u+v) % 3 at hmod
    omega
  have hc : 0 ≤ c := by omega
  have ha : 0 ≤ c+u := by omega
  have hb : 0 ≤ c+v := by omega
  refine ⟨(c+u).toNat, (c+v).toNat, c.toNat, ?_⟩
  have h₁ := twice_pent (c+u).toNat
  have h₂ := twice_pent (c+v).toNat
  have h₃ := twice_pent c.toNat
  rw [Int.toNat_of_nonneg ha] at h₁
  rw [Int.toNat_of_nonneg hb] at h₂
  rw [Int.toNat_of_nonneg hc] at h₃
  have hs' : (s : ℤ) = 3*c+u+v := by omega
  rw [hs'] at hs
  zify
  nlinarith

lemma signed_bounds (s x y z : ℤ) (hs : 0 ≤ s)
    (hb : x^2+y^2+z^2 ≤ 2*s^2) :
    (-s ≤ x ∧ -s ≤ y ∧ -s ≤ z) ∨ (x ≤ s ∧ y ≤ s ∧ z ≤ s) := by
  have separate (a b c : ℤ) (ha : a < -s) (hh : a^2+b^2+c^2 ≤ 2*s^2) : b ≤ s := by
    by_contra! h
    have h₁ := mul_self_lt_mul_self hs (show s < -a by omega)
    have h₂ := mul_self_lt_mul_self hs h
    nlinarith [sq_nonneg c]
  by_cases h : -s ≤ x ∧ -s ≤ y ∧ -s ≤ z
  · exact Or.inl h
  · right
    have hor : x < -s ∨ y < -s ∨ z < -s := by omega
    rcases hor with h | h | h
    · exact ⟨by omega, separate x y z h hb, separate x z y h (by linarith)⟩
    · exact ⟨separate y x z h (by linarith), by omega, separate y z x h (by linarith)⟩
    · exact ⟨separate z x y h (by linarith), separate z y x h (by linarith), by omega⟩

lemma in_window (n s D : ℕ) (u v : ℤ)
    (hs : 2*n+s=s^2+2*D) (hm : s % 3 = n % 3)
    (hnorm : (D : ℤ) = u^2-u*v+v^2)
    (hsize : 4*D ≤ s^2 ∨ (s%3=0 ∧ 3*D ≤ s^2)) :
    ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  have hZ : 2*(n:ℤ)+s=(s:ℤ)^2+2*D := by exact_mod_cast hs
  have hN := congrArg (fun a : ℤ => (a : ZMod 3)) hnorm
  push_cast at hN
  have h₁ := congrArg (fun a : ℕ => (a : ZMod 3)) hs
  push_cast at h₁
  have hsn := (ZMod.natCast_eq_natCast_iff' s n 3).mpr hm
  rw [← hsn] at h₁
  have mod_rule : ∀ a b c d : ZMod 3, 2*c+c=c^2+2*d → d=a^2-a*b+b^2 →
      c=a+b ∨ c= -a-b := by decide +kernel
  have hsint : (s:ℤ) ≡ u+v [ZMOD 3] ∨ (s:ℤ) ≡ -u-v [ZMOD 3] := by
    rcases mod_rule u v s D h₁ hN with hp | hm'
    · left; apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp; push_cast; exact hp
    · right; apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp; push_cast; exact hm'
  have go (a b : ℤ) (hn : (D:ℤ)=a^2-a*b+b^2) (hcon : (s:ℤ) ≡ a+b [ZMOD 3])
      (hx : -(s:ℤ) ≤ 2*a-b) (hy : -(s:ℤ) ≤ 2*b-a) (hz : -(s:ℤ) ≤ -a-b) :=
    coord_build n s a b (by linarith) hcon hx hy hz
  have negnorm : (D:ℤ)=(-u)^2-(-u)*(-v)+(-v)^2 := by nlinarith
  rcases hsize with hw | ⟨hz3, hw⟩
  · have hW : 4*(D:ℤ) ≤ (s:ℤ)^2 := by exact_mod_cast hw
    have hbnd (a : ℤ) (h : a^2 ≤ 4*(D:ℤ)) : -(s:ℤ) ≤ a := by
      by_contra! hlt
      have := mul_self_lt_mul_self (show 0 ≤ (s:ℤ) by positivity) (show (s:ℤ) < -a by omega)
      nlinarith
    rcases hsint with hp | hn
    · exact go u v hnorm hp
        (hbnd _ (by nlinarith [sq_nonneg v]))
        (hbnd _ (by nlinarith [sq_nonneg u]))
        (hbnd _ (by nlinarith [sq_nonneg (u-v)]))
    · exact go (-u) (-v) negnorm (by simpa [sub_eq_add_neg] using hn)
        (hbnd _ (by nlinarith [sq_nonneg v]))
        (hbnd _ (by nlinarith [sq_nonneg u]))
        (hbnd _ (by nlinarith [sq_nonneg (u-v)]))
  · have hW : 3*(D:ℤ) ≤ (s:ℤ)^2 := by exact_mod_cast hw
    have hs3 : (s:ℤ)%3=0 := by exact_mod_cast hz3
    have both : (s:ℤ) ≡ u+v [ZMOD 3] ∧ (s:ℤ) ≡ -u+-v [ZMOD 3] := by
      change (s:ℤ)%3=(u+v)%3 ∧ (s:ℤ)%3=(-u+-v)%3
      rcases hsint with h | h <;> unfold Int.ModEq at h <;> omega
    rcases signed_bounds s (2*u-v) (2*v-u) (-u-v) (by positivity) (by nlinarith) with h | h
    · exact go u v hnorm both.1 h.1 h.2.1 h.2.2
    · exact go (-u) (-v) negnorm both.2 (by omega) (by omega) (by omega)
-- For a split prime, a collision in a square of side floor(sqrt(p))+1 gives
-- a positive Eisenstein norm divisible by p and strictly less than 3p.
-- Norms never equal 2 modulo 4, excluding the only extra multiple 2p.

lemma cube_root (p : ℕ) (hp : p.Prime) (hmod : p%3=1) :
    ∃ r : ZMod p, r^2+r+1=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hu : r^3=1 := by rw [← hr]; exact pow_orderOf_eq_one r
  have h₃ : (r:ZMod p)^3=1 := by simpa using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hu
  have hn : (r:ZMod p) ≠ 1 := by
    intro he
    have hu : r=1 := Units.ext (by simpa using he)
    simp [hu] at hr
  refine ⟨r, (mul_eq_zero.mp (show ((r:ZMod p)-1)*((r:ZMod p)^2+r+1)=0 by
    linear_combination h₃)).resolve_left (sub_ne_zero.mpr hn)⟩

lemma prime_eisenstein (p : ℕ) (hp : p.Prime) (hm : p%3=1) :
    ∃ u v : ℤ, (p:ℤ)=u^2-u*v+v^2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let M := p.sqrt
  obtain ⟨r,hr⟩ := cube_root p hp hm
  let f (z : Fin (M+1) × Fin (M+1)) : ZMod p := z.1.val + z.2.val*r
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (M+1) × Fin (M+1)) := by
    simpa [pow_two] using (Nat.sqrt_lt'.mp (Nat.lt_succ_self p.sqrt))
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let u := (a.1.val:ℤ)-b.1.val
  let v := (a.2.val:ℤ)-b.2.val
  let E := u^2-u*v+v^2
  have hx : (u:ZMod p) + (v:ZMod p)*r=0 := by
    dsimp [u,v]; push_cast
    dsimp [f] at he
    linear_combination he
  have hdiv : (p:ℤ) ∣ E := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd E p).mp
    dsimp [E]
    push_cast
    rw [show (u:ZMod p) = -(v:ZMod p)*r by linear_combination hx]
    linear_combination (v:ZMod p)^2 * hr
  have hu : -(M:ℤ) ≤ u ∧ u ≤ M := by
    have h₁:=a.1.isLt; have h₂:=b.1.isLt; dsimp [u]; omega
  have hv : -(M:ℤ) ≤ v ∧ v ≤ M := by
    have h₁:=a.2.isLt; have h₂:=b.2.isLt; dsimp [v]; omega
  have hnz : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    apply hab
    apply Prod.ext <;> apply Fin.ext <;> dsimp [u,v] at h <;> omega
  have hpos : 0<E := by
    rcases hnz with h|h
    · have hpos := sq_pos_of_ne_zero h
      dsimp [E]; nlinarith [sq_nonneg (2*v-u)]
    · have hpos := sq_pos_of_ne_zero h
      dsimp [E]; nlinarith [sq_nonneg (2*u-v)]
  have hs : M^2<p := by
    have h := Nat.sqrt_mul_sqrt_lt_succ' p
    have hn := (Nat.prime_iff.mp hp).not_isSquare
    by_contra! he
    exact hn ⟨M, by dsimp [M] at *; rw [←pow_two]; omega⟩
  have hmZ : (M:ℤ)^2<p := by exact_mod_cast hs
  have hib : E < 3*(p:ℤ) := by
    have h₁ := sq_le_sq' hu.1 hu.2
    have h₂ := sq_le_sq' hv.1 hv.2
    dsimp [E]
    nlinarith [sq_nonneg (u+v)]
  obtain ⟨c,hc⟩ := hdiv
  have hpp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have hco : 0<c := by
    by_contra! hz
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpp.le hz]
  have hci : c<3 := by
    by_contra! hz
    nlinarith [mul_le_mul_of_nonneg_left hz hpp.le]
  have oddp := hp.odd_of_ne_two (by omega)
  have parity : p%2=1 := Nat.odd_iff.mp oddp
  have h₂ : c ≠ 2 := by
    rintro rfl
    have hx : (E:ZMod 4) = (2:ZMod 4) := by
      apply (ZMod.intCast_eq_intCast_iff E 2 4).mpr
      change E%4 = 2%4
      omega
    have bad : ∀ a b : ZMod 4, a^2-a*b+b^2 ≠ 2 := by decide +kernel
    apply bad u v
    simpa [E] using hx
  have hc1 : c=1 := by omega
  exact ⟨u,v,by simpa [hc1,E] using hc.symm⟩

lemma eisenstein_mul (x y : ℕ) {u v a b : ℤ}
    (hx : (x:ℤ)=u^2-u*v+v^2) (hy : (y:ℤ)=a^2-a*b+b^2) :
    ∃ U V : ℤ, ((x*y:ℕ):ℤ)=U^2-U*V+V^2 := by
  refine ⟨u*a-v*b,u*b+v*a-v*b,?_⟩
  push_cast
  rw [hx,hy]
  ring

lemma norm_of_factors
    (pr : ∀ p : ℕ, p.Prime → p%3=1 → ∃ u v : ℤ, (p:ℤ)=u^2-u*v+v^2)
    (d : ℕ) :
    (∀ p ∈ d.primeFactors, p%3≠2) →
      ∃ u v : ℤ, (d:ℤ)=u^2-u*v+v^2 := by
  induction d using Nat.recOnMul with
  | zero => intro _; exact ⟨0,0,by norm_num⟩
  | one => intro _; exact ⟨1,0,by norm_num⟩
  | prime p hp =>
    intro h
    have hnot := h p (by simp [hp.primeFactors])
    by_cases hz : 3 ∣ p
    · have h3 := (Nat.dvd_prime hp).1 hz
      have : p=3 := by omega
      exact ⟨1,-1,by norm_num [this]⟩
    · exact pr p hp (by omega)
  | mul a b ha hb =>
    intro h
    by_cases h0 : a*b=0
    · exact ⟨0,0,by simp [h0]⟩
    obtain ⟨u,v,huv⟩ := ha fun p hp => h p (Nat.primeFactors_mono (dvd_mul_right a b) h0 hp)
    obtain ⟨x,y,hxy⟩ := hb fun p hp => h p (Nat.primeFactors_mono (dvd_mul_left b a) h0 hp)
    exact eisenstein_mul a b huv hxy
lemma one_part (L : List ℕ) (B k : ℕ)
    (h : (L.foldr (fun p t => (B <<< pent p) ||| t) 0).testBit k = true) :
    ∃ p ∈ L, pent p ≤ k ∧ B.testBit (k - pent p) = true := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q,hq,hh⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,hh⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
lemma finite_certificate :
    let L := List.range 260
    let pass (B : ℕ) := L.foldr (fun p t => (B <<< pent p) ||| t) 0
    let mask := (2^(100001-33367)-1 : ℕ) <<< 33367
    (pass (pass (pass 1)) &&& mask) = mask := by
  decide +kernel

lemma finite_case (n : ℕ) (hl : 33366 < n) (hu : n ≤ 100000) :
    ∃ a b c : ℕ, n= pent a + pent b + pent c := by
  let L := List.range 260
  let pass (B : ℕ) := L.foldr (fun p t => (B <<< pent p) ||| t) 0
  let mask : ℕ := (2^(100001-33367)-1 : ℕ) <<< 33367
  have hm : mask.testBit n = true := by
    simp [mask, Nat.testBit_shiftLeft, show 33367 ≤ n by omega,
      show n-33367 < 100001-33367 by omega]
  have h := congrArg (fun t => Nat.testBit t n) finite_certificate
  change (pass (pass (pass 1)) &&& mask).testBit n = mask.testBit n at h
  simp only [Nat.testBit_and, hm, Bool.and_true] at h
  obtain ⟨a,_,ha,h₂⟩ := one_part L _ _ h
  obtain ⟨b,_,hb,h₁⟩ := one_part L _ _ h₂
  obtain ⟨c,_,hc,h₀⟩ := one_part L _ _ h₁
  have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h₀
  exact ⟨a,b,c,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a136117_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases small : n ≤ 100000
  · exact finite_case n hn small
  by_cases available : ∃ s e d : ℕ, s%3=n%3 ∧ 2*n+s=s^2+2*(e^2*d) ∧
      (4*(e^2*d) ≤ s^2 ∨ (s%3=0 ∧ 3*(e^2*d) ≤ s^2)) ∧ ∀ p ∈ d.primeFactors, p%3≠2
  · obtain ⟨s,e,d,hm,hs,hw,hd⟩ := available
    obtain ⟨u,v,huv⟩ := norm_of_factors prime_eisenstein d hd
    apply in_window n s (e^2*d) ((e:ℤ)*u) ((e:ℤ)*v) hs hm _ hw
    push_cast
    rw [huv]
    ring
  · by_cases h3 : 3 ∣ n
    · apply h₂ n (by omega) h3
      intro s e d hs3 hs hw
      by_contra! h
      exact available ⟨s,e,d,by omega,hs,Or.inr ⟨by omega,hw⟩,h⟩
    · apply h₁ n (by omega) h3
      intro s e d hm hs hw
      by_contra! h
      exact available ⟨s,e,d,hm,hs,Or.inl hw,h⟩

end OMA.R_oeis_a136117_R1_H2_R1
