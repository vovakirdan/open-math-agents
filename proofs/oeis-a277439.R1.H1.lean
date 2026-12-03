import OMAReductions.R_oeis_a277439_R1

namespace OMA.A277439Aux
open Finset OMA.S_oeis_a277439

def V (p n : ℕ) : ℤ := padicValRat p (c n)

def VS (p n m : ℕ) : ℤ :=
  ∑ i ∈ Icc 1 (n-1), if (i+1) ∣ m then V p (m/(i+1)) else 0

def Band (p n : ℕ) : Prop := ∃ A : ℕ, 0<A ∧ (p-1)*A<n ∧ n<(p+1)*A

lemma c_pos {n : ℕ} (hn : 0<n) : 0<c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [c]
    apply div_pos (div_pos (by positivity) ?_) ?_
    all_goals
      apply prod_pos
      intro i hi
      obtain ⟨hl,hu⟩:=mem_Icc.mp hi
      split
      · rename_i hlt
        split
        · rename_i hd
          apply ih _ hlt
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
        · norm_num
      · norm_num

lemma val_prod (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (f : ℕ → ℚ)
    (hn : ∀ i ∈ S, 0<f i) :
    padicValRat p (∏ i ∈ S,f i) = ∑ i ∈ S, padicValRat p (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx,sum_insert hx,padicValRat.mul (hn _ (mem_insert_self ..)).ne'
      (prod_pos (fun i hi => hn i (mem_insert_of_mem hi))).ne',ih (fun i hi => hn i (mem_insert_of_mem hi))]

lemma val_rec (p n : ℕ) [Fact p.Prime] (hn : 2≤n) :
    V p n = (padicValNat p n : ℤ) - VS p n (n+1) - VS p n (n-1) := by
  let T (m i : ℕ) : ℚ := if m/(i+1)<n then (if i+1 ∣ m then c (m/(i+1)) else 1) else 1
  let S := Icc 1 (n-1)
  have he : c n = (n:ℚ)/(∏ i ∈ S,T (n+1) i)/(∏ i ∈ S,T (n-1) i) := by rw [c]; rfl
  have pos (m : ℕ) (hm : 0 < m) (i : ℕ) (_hi : i ∈ S) : 0 < T m i := by
    dsimp [T]
    split <;> try norm_num
    split <;> try norm_num
    exact c_pos (Nat.div_pos (Nat.le_of_dvd hm (by assumption)) (by omega))
  have hs (m : ℕ) (hm : 0 < m) (hmax : m≤n+1) :
      padicValRat p (∏ i ∈ S,T m i) = VS p n m := by
    rw [val_prod p _ _ (pos m hm)]
    apply sum_congr rfl
    intro i hi
    have hi0 := (mem_Icc.mp hi).1
    have hlt : m/(i+1)<n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
    dsimp [T]
    rw [if_pos hlt]
    split <;> simp [V]
  have h₁ := prod_pos (pos (n+1) (by omega))
  have h₂ := prod_pos (pos (n-1) (by omega))
  unfold V
  rw [he,padicValRat.div (div_pos (by positivity) h₁).ne' h₂.ne',
    padicValRat.div (by positivity) h₁.ne',padicValRat.of_nat,hs _ (by omega) (by omega),
    hs _ (by omega) (by omega)]

lemma band_lift {p n m k y : ℕ} (hk : 2≤k) (he : m=k*y)
    (hm₁ : n ≤ m+1) (hm₂ : m≤n+1) (h : Band p y) : Band p n := by
  obtain ⟨A,hA,hlo,hhi⟩:=h
  refine ⟨k*A,by positivity,?_,?_⟩
  · have hh := Nat.mul_le_mul_left k (show (p-1)*A+1 ≤ y by omega)
    rw [show (p-1)*(k*A)=k*((p-1)*A) by ring]
    rw [Nat.mul_add,mul_one] at hh
    omega
  · have hh := Nat.mul_le_mul_left k (show y+1 ≤ (p+1)*A by omega)
    rw [show (p+1)*(k*A)=k*((p+1)*A) by ring]
    rw [Nat.mul_add,mul_one] at hh
    omega

lemma outside (p n : ℕ) [Fact p.Prime] (hn : 0<n) (hout : ¬ Band p n) : V p n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      rw [V,c]; norm_num
    have hn2 : 2≤n := by omega
    rw [val_rec p n hn2]
    have hnd : ¬p∣n := by
      rintro ⟨q,rfl⟩
      apply hout
      have hp := (Fact.out : p.Prime).two_le
      have hq : 0<q := by by_contra! h; simp [show q=0 by omega] at hn
      refine ⟨q,hq,?_,by nlinarith⟩
      have hlarge := Nat.mul_le_mul_right q hp
      rw [Nat.sub_mul,one_mul]
      omega
    have hzero (m : ℕ) (hm : 0 < m) (hlo : n ≤ m+1) (hhi : m≤n+1) : VS p n m = 0 := by
      apply sum_eq_zero
      intro i hi
      have hk := (mem_Icc.mp hi).1
      split
      · rename_i hd
        have hquot : m/(i+1)<n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
        apply ih _ hquot (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega))
        exact fun h => hout (band_lift (by omega) (Nat.mul_div_cancel' hd).symm hlo hhi h)
      · rfl
    rw [padicValNat.eq_zero_of_not_dvd hnd,hzero _ (by omega) (by omega) (by omega),
      hzero _ (by omega) (by omega) (by omega)]
    simp

lemma center {p t k y : ℕ} (hp : Odd p) (h3 : 3 ≤ p) (hk : 2≤k)
    (hmax : k*y ≤ p^2) (hlo : p*t≤k*y+2) (hhi : k*y ≤ p*t+2)
    (hs : Band p y) : k ∣ t := by
  obtain ⟨A,hA,h₁,h₂⟩:=hs
  let B:=k*A
  have H₁ : k+(p-1)*B≤k*y := by
    have H := Nat.mul_le_mul_left k (show (p-1)*A+1 ≤ y by omega)
    dsimp [B]
    nlinarith only [H]
  have H₂ : k*y+k≤(p+1)*B := by
    have H := Nat.mul_le_mul_left k (show y+1≤(p+1)*A by omega)
    dsimp [B]
    nlinarith only [H]
  have hb : B ≤ p := by
    by_contra! h
    have H:=Nat.mul_le_mul_left (p-1) (show p+1≤B by omega)
    have hpp : p-1+1=p := by omega
    have he := congrArg (fun z : ℕ => z * (p+1)) hpp
    nlinarith only [he,H,H₁,hmax,hk]
  have gap : B+3 ≤ p+k := by
    have hn : ¬(B=p ∧ k=2) := by
      obtain ⟨j,hj⟩:=hp
      rintro ⟨h,rfl⟩
      dsimp [B] at h
      omega
    omega
  have hpp : p-1+1=p := by omega
  have H₃ : (p-1)*B+B = p*B := by rw [←add_one_mul, hpp]
  have e : B=t := by
    rcases lt_trichotomy B t with h|h|h
    · have hmul:=Nat.mul_le_mul_left p (show B+1 ≤ t by omega)
      nlinarith only [hmul,H₂,hlo,gap]
    · exact h
    · have hmul:=Nat.mul_le_mul_left p (show t+1≤B by omega)
      nlinarith only [hmul,H₁,hhi,H₃,gap]
  exact ⟨A,e.symm⟩

lemma divides_center {p t k m : ℕ} [Fact p.Prime] (hp : Odd p) (h3 : 3 ≤ p)
    (hk : 2≤k) (hm : 0 < m) (hmx : m ≤ p^2) (hlo : p*t ≤ m+2) (hhi : m ≤ p*t+2)
    (hkdiv : k ∣ m) (hv : V p (m/k) ≠ 0) : k ∣ t := by
  have H : Band p (m/k) := by
    by_contra hb
    exact hv (outside _ _ (Nat.div_pos (Nat.le_of_dvd hm hkdiv) (by omega)) hb)
  have he := Nat.mul_div_cancel' hkdiv
  apply center hp h3 hk (y:=m/k) <;> first | rwa [he] | exact H

lemma divides_gap {k m a e : ℕ} (hm : k∣m) (ha : k∣a)
    (he : m=a+e ∨ a= m+e) : k∣e := by
  rcases he with h|h
  · have := Nat.dvd_sub hm ha
    simpa [h] using this
  · have := Nat.dvd_sub ha hm
    simpa [h] using this

lemma sum_one_off {p t n m : ℕ} [Fact p.Prime] (hp : Odd p) (h3 : 3 ≤ p)
    (hm : 0 < m) (hmax : m ≤ p^2) (he : m=p*t+1 ∨ p*t= m+1) : VS p n m=0 := by
  apply sum_eq_zero
  intro i hi
  have hki := (mem_Icc.mp hi).1
  split
  · rename_i hdiv
    by_contra hv
    have H := divides_center (t:=t) hp h3 (by omega) hm hmax (by omega) (by omega) hdiv hv
    have hg := divides_gap hdiv (dvd_mul_of_dvd_right H p) he
    have := Nat.le_of_dvd (by decide : 0<1) hg
    omega
  · rfl

lemma val_multiple {p t : ℕ} [Fact p.Prime] (hp : Odd p) (h3 : 3 ≤ p)
    (ht : 0<t) (htp : t<p) : V p (p*t)=1 := by
  have hn : 2 ≤ p*t := by nlinarith
  have hbound : p*t+1 ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p (show t+1 ≤ p by omega)]
  rw [val_rec p _ hn, sum_one_off hp h3 (by omega) hbound (Or.inl rfl),
    sum_one_off (t:=t) hp h3 (by omega) (by omega) (Or.inr (by omega)),
    padicValNat.mul (by omega) (by omega),padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ht htp)]
  norm_num

def D (t : ℕ) : ℕ := ((Icc 1 (t-1)).filter (fun i => (i+1) ∣ t)).card

lemma sum_multiple {p n t : ℕ} [Fact p.Prime] (hp : Odd p) (h3 : 3 ≤ p)
    (ht : 0<t) (htp : t ≤ p) (htn : t≤n) : VS p n (p*t)=D t := by
  have hmax : p*t ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p htp]
  have hi {i : ℕ} (h : i ∈ Icc 1 (n-1)) :
      (if (i+1) ∣ (p*t) then V p ((p*t)/(i+1)) else 0) =
        (if (i+1) ∣ t then (1:ℤ) else 0) := by
    have hi0 := (mem_Icc.mp h).1
    by_cases hd : (i+1) ∣ t
    · rw [if_pos hd, if_pos (dvd_mul_of_dvd_right hd p), Nat.mul_div_assoc p hd]
      apply val_multiple hp h3 (Nat.div_pos (Nat.le_of_dvd ht hd) (by omega))
      exact (Nat.div_lt_self ht (by omega)).trans_le htp
    · rw [if_neg hd]
      split
      · rename_i hdiv
        by_contra hv
        exact hd (divides_center hp h3 (by omega) (by positivity) hmax
          (by omega) (by omega) hdiv hv)
      · rfl
  have hset : ((Icc 1 (n-1)).filter (fun i => i+1 ∣ t)) =
      ((Icc 1 (t-1)).filter (fun i => i+1 ∣ t)) := by
    ext i
    simp only [mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨h,_⟩,hd⟩
      exact ⟨⟨h,by have := Nat.le_of_dvd ht hd; omega⟩,hd⟩
    · rintro ⟨⟨h,hl⟩,hd⟩
      exact ⟨⟨h,by omega⟩,hd⟩
  unfold VS
  rw [sum_congr rfl (fun i h => hi h), ←sum_filter, sum_const, nsmul_eq_mul, mul_one, hset]
  rfl

lemma D_strict {t : ℕ} (ht : 1<t) (he : 2∣t) : D (t/2)<D t := by
  unfold D
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    simp only [mem_filter,mem_Icc] at *
    exact ⟨⟨hi.1.1,by omega⟩,hi.2.trans (Nat.div_dvd_of_dvd he)⟩
  · intro eq
    have hb : t-1 ∈ (Icc 1 (t-1)).filter (fun i => (i+1)∣t) := by
      simp [show t-1+1=t by omega]; omega
    rw [←eq] at hb
    have hh := (mem_Icc.mp (mem_filter.mp hb).1).2
    omega

lemma sum_two_off {p t n m : ℕ} [Fact p.Prime] (hp : Odd p) (h3 : 3 ≤ p)
    (hn : 2≤n) (hm : 0 < m) (hmax : m ≤ p^2) (he : m=p*t+2 ∨ p*t= m+2) :
    VS p n m=if 2∣t then V p (m/2) else 0 := by
  unfold VS
  rw [sum_eq_single 1]
  · have heq : 2∣m ↔ 2∣t := by
      constructor
      · intro H
        have hpt : 2∣p*t := by omega
        exact (Nat.prime_two.dvd_mul.mp hpt).resolve_left (by have := Nat.odd_iff.mp hp; omega)
      · intro H
        have hpt := dvd_mul_of_dvd_right H p
        omega
    simp [heq]
  · intro i hi hine
    have hi0 := (mem_Icc.mp hi).1
    split
    · rename_i hd
      by_contra hv
      have H := divides_center (t:=t) hp h3 (by omega) hm hmax (by omega) (by omega) hd hv
      have := Nat.le_of_dvd (by decide : 0<2) (divides_gap hd (dvd_mul_of_dvd_right H p) he)
      omega
    · rfl
  · intro h
    exact False.elim (h (mem_Icc.mpr ⟨by omega,by omega⟩))

lemma D_pos {t : ℕ} (ht : 1<t) : 0 < D t := by
  apply Finset.card_pos.mpr
  use t-1
  simp [show t-1+1=t by omega]; omega

lemma shift_val {p : ℕ} [Fact p.Prime] (hp : Odd p) (h3 : 3 ≤ p)
    (t : ℕ) (ht : 0<t) (x : ℕ) (hx : 2≤x) (hmax : x+1 ≤ p^2)
    (he : x=p*t+1 ∨ p*t=x+1) :
    -(D t : ℤ) ≤ V p x ∧ V p x ≤ (if t=1 then 0 else -1) := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hpt : 3 ≤ p*t := by nlinarith
    have htp : t ≤ p := Nat.le_of_mul_le_mul_left
      (show p*t ≤ p*p by rw [←pow_two]; omega) (by omega)
    have htx : t≤x := by rcases he with h|h <;> nlinarith [Nat.mul_le_mul_right t h3]
    have hnot : ¬p∣x := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0<1) (divides_gap hd (dvd_mul_right p t) he)
      omega
    obtain ⟨m,hm,hmx,hshift,rec⟩ :
        ∃ m : ℕ, 0 < m ∧ m ≤ p^2 ∧ (m=p*t+2 ∨ p*t=m+2) ∧
          V p x = -(D t : ℤ) - (if 2∣t then V p (m/2) else 0) := by
      rcases he with hplus | hminus
      · refine ⟨x+1,by omega,hmax,Or.inl (by omega),?_⟩
        rw [val_rec p x hx, padicValNat.eq_zero_of_not_dvd hnot, show x-1=p*t by omega,
          sum_multiple hp h3 ht htp htx,
          sum_two_off (t:=t) hp h3 hx (by omega) hmax (Or.inl (by omega))]
        omega
      · refine ⟨x-1,by omega,by omega,Or.inr (by omega),?_⟩
        rw [val_rec p x hx, padicValNat.eq_zero_of_not_dvd hnot, ←hminus,
          sum_multiple hp h3 ht htp htx,
          sum_two_off (t:=t) hp h3 hx (by omega) (by omega) (Or.inr (by omega))]
        omega
    by_cases hd : 2∣t
    · have h2 : 1<t := by omega
      have hhalf : 0<t/2 := by omega
      have hpt' : p*t = 2*(p*(t/2)) := by
        calc
          p*t=p*(2*(t/2)) := by rw [Nat.mul_div_cancel' hd]
          _=_ := by ring
      rw [hpt'] at hshift
      have hpt2 : 3 ≤ p*(t/2) := by nlinarith
      have hchild := ih (t/2) (by omega) hhalf (m/2) (by omega) (by omega)
        (show m/2=p*(t/2)+1 ∨ p*(t/2)=m/2+1 by omega)
      have hd' := D_strict h2 hd
      rw [if_pos hd] at rec
      rw [if_neg (by omega : t≠1)]
      split at hchild <;> omega
    · rw [if_neg hd,sub_zero] at rec
      by_cases h : t=1
      · subst t
        have hD : D 1=0 := by decide +kernel
        simp [rec,hD]
      · have := D_pos (show 1<t by omega)
        rw [if_neg h]
        omega

end OMA.A277439Aux

open OMA.A277439Aux OMA.S_oeis_a277439 in
theorem OMA.solution : OMA.R_oeis_a277439_R1.H1 := by
  intro n m p hn hm hnon pp hd hmax
  by_cases hsmall : p=2
  · subst p
    have h : n=3 := by omega
    subst n
    decide +kernel
  have h3 : 3 ≤ p := by have := pp.two_le; omega
  let : Fact p.Prime := ⟨pp⟩
  have hodd := pp.odd_of_ne_two hsmall
  obtain ⟨t, hmt⟩ := hd
  have ht : 1<t := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hz|ho
    · simp [hz] at hmt
      omega
    · simp [ho] at hmt
      exact hnon (hmt ▸ pp)
  have he : n=p*t+1 ∨ p*t=n+1 := by omega
  have hv := (shift_val hodd h3 t (by omega) n (by omega) hmax he).2
  rw [if_neg (by omega : t≠1)] at hv
  intro eq
  have hnot : ¬p∣n := by
    intro hp
    have := Nat.le_of_dvd (by decide : 0<1) (divides_gap hp (dvd_mul_right p t) he)
    omega
  rw [V,eq,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hnot] at hv
  norm_num at hv
