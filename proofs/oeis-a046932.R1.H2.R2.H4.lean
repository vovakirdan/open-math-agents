import OMAReductions.R_oeis_a046932_R1_H2_R2
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib

/-! Certified k = 6 order witnesses, 1 ≤ m ≤ 4. Credit: @vovakirdan. -/

namespace BartholdiBits

open Polynomial

def bitCoeff (n i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0

noncomputable def poly (n : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (n.log2+1), monomial i (bitCoeff n i)

theorem coeff_poly (n i : ℕ) : (poly n).coeff i = bitCoeff n i := by
  classical
  by_cases hi : i < n.log2+1
  · simp [poly, finsetSum_coeff, coeff_monomial, Finset.mem_range, hi]
  · have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : n.log2+1 ≤ i)))
    simp [poly, finsetSum_coeff, coeff_monomial, Finset.mem_range, hi, bitCoeff, hb]

@[simp] theorem poly_zero : poly 0 = 0 := by
  ext i
  simp [coeff_poly,bitCoeff]

@[simp] theorem poly_one : poly 1 = 1 := by
  ext i
  cases i with
  | zero => simp [coeff_poly,bitCoeff,coeff_one]
  | succ i =>
    have hb : (1:ℕ).testBit (i+1)=false := by
      apply Nat.testBit_lt_two_pow
      exact one_lt_pow₀ (by decide) (by omega)
    simp [coeff_poly,bitCoeff,hb,coeff_one]

theorem poly_injective : Function.Injective poly := by
  intro a b he
  apply Nat.eq_of_testBit_eq
  intro i
  have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff i) he
  simp only [coeff_poly,bitCoeff] at hc
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem poly_xor (a b : ℕ) : poly (a ^^^ b) = poly a + poly b := by
  ext i
  simp only [coeff_poly,coeff_add,bitCoeff,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide +kernel

theorem poly_double (a : ℕ) : poly (a <<< 1) = X * poly a := by
  ext i
  cases i with
  | zero => simp [coeff_poly,bitCoeff]
  | succ i => simp [coeff_poly,bitCoeff,coeff_X_mul,Nat.testBit_shiftLeft]

theorem poly_split (a : ℕ) :
    poly a = X * poly (a / 2) + (if a % 2 = 1 then 1 else 0) := by
  ext i
  cases i with
  | zero => by_cases h : a%2=1 <;> simp [h,coeff_poly,bitCoeff]
  | succ i =>
    by_cases h : a%2=1 <;> simp [h,coeff_poly,bitCoeff,coeff_X_mul,Nat.testBit_div_two,coeff_one]

theorem natDegree_poly_le (n : ℕ) : (poly n).natDegree ≤ n.log2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hb : n.testBit i = false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hi))
  simp [coeff_poly,bitCoeff,hb]

theorem natDegree_poly {n : ℕ} (hn : n ≠ 0) : (poly n).natDegree = n.log2 := by
  apply le_antisymm (natDegree_poly_le n) (le_natDegree_of_ne_zero ?_)
  simp [coeff_poly,bitCoeff,Nat.testBit_log2 hn]

noncomputable def mkBits (f n : ℕ) : AdjoinRoot (poly f) := AdjoinRoot.mk (poly f) (poly n)

@[simp] theorem mkBits_zero (f : ℕ) : mkBits f 0 = 0 := by simp [mkBits]
@[simp] theorem mkBits_one (f : ℕ) : mkBits f 1 = 1 := by simp [mkBits]

theorem mkBits_xor (f a b : ℕ) : mkBits f (a ^^^ b) = mkBits f a + mkBits f b := by
  simp [mkBits,poly_xor]

theorem mkBits_ne_one {f x : ℕ} (hf : 2 ≤ f) (hx : x < 2 ^ f.log2) (hne : x ≠ 1) :
    mkBits f x ≠ 1 := by
  intro he
  have hdiv : poly f ∣ poly x - 1 := AdjoinRoot.mk_eq_mk.mp (by simpa [mkBits] using he)
  have hn : poly x - 1 ≠ 0 := by
    intro hz
    exact hne (poly_injective (by simpa using sub_eq_zero.mp hz))
  have hle := Polynomial.natDegree_le_of_dvd hdiv hn
  have hdeg := Polynomial.natDegree_sub_le (poly x) 1
  have hdpos : 1 ≤ f.log2 := (Nat.le_log2 (by omega)).2 (by simpa using hf)
  have hxdeg : x.log2 < f.log2 := by
    by_cases h : x=0
    · simp [h]; omega
    · exact (Nat.log2_lt h).2 hx
  rw [natDegree_poly (by omega : f ≠ 0)] at hle
  simp only [natDegree_one] at hdeg
  have := natDegree_poly_le x
  omega

def xtime (f a : ℕ) : ℕ :=
  let v := a <<< 1
  if v.testBit f.log2 then v ^^^ f else v

theorem mkBits_xtime (f a : ℕ) :
    mkBits f (xtime f a) = AdjoinRoot.root (poly f) * mkBits f a := by
  dsimp only [xtime]
  split <;> simp [mkBits,poly_xor,poly_double]

theorem mkBits_split (f b : ℕ) :
    mkBits f b = AdjoinRoot.root (poly f) * mkBits f (b / 2) +
      (if b%2=1 then 1 else 0) := by
  unfold mkBits
  nth_rw 1 [poly_split b]
  by_cases h : b%2=1 <;> simp [h]

def mulLoop (f a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, b =>
    let v := xtime f (mulLoop f a fuel (b/2))
    if b%2=1 then v ^^^ a else v

def mulMod (f a b : ℕ) : ℕ := mulLoop f a (b.log2+1) b

theorem mkBits_mulLoop (f a fuel b : ℕ) (h : b < 2 ^ fuel) :
    mkBits f (mulLoop f a fuel b) = mkBits f a * mkBits f b := by
  induction fuel generalizing b with
  | zero =>
    have : b=0 := by simpa using h
    simp [this,mulLoop]
  | succ fuel ih =>
    have hd : b/2 < 2^fuel := by rw [pow_succ] at h; omega
    have hs := mkBits_split f b
    rw [mulLoop]
    by_cases he : b%2=1
    · simp only [he,if_true,mkBits_xor,mkBits_xtime,ih _ hd] at ⊢
      rw [hs,if_pos he]
      ring
    · simp only [he,if_false,mkBits_xtime,ih _ hd] at ⊢
      rw [hs,if_neg he]
      ring

theorem mkBits_mulMod (f a b : ℕ) :
    mkBits f (mulMod f a b) = mkBits f a * mkBits f b :=
  mkBits_mulLoop f a _ b Nat.lt_log2_self

def powLoop (f x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, e =>
    let h := powLoop f x fuel (e/2)
    let sq := mulMod f h h
    if e%2=1 then mulMod f sq x else sq

def powMod (f x e : ℕ) : ℕ := powLoop f x (e.log2+1) e

theorem mkBits_powLoop (f x fuel e : ℕ) (h : e < 2^fuel) :
    mkBits f (powLoop f x fuel e) = (mkBits f x)^e := by
  induction fuel generalizing e with
  | zero =>
    have : e=0 := by simpa using h
    simp [this,powLoop]
  | succ fuel ih =>
    have hd : e/2 < 2^fuel := by rw [pow_succ] at h; omega
    rw [powLoop]
    by_cases he : e%2=1
    · simp only [he,if_true,mkBits_mulMod,ih _ hd]
      conv_rhs => rw [show e=e/2+e/2+1 by omega, pow_succ, pow_add]
    · simp only [he,if_false,mkBits_mulMod,ih _ hd]
      conv_rhs => rw [show e=e/2+e/2 by omega, pow_add]

theorem mkBits_powMod (f x e : ℕ) :
    mkBits f (powMod f x e) = (mkBits f x)^e :=
  mkBits_powLoop f x _ e Nat.lt_log2_self

@[simp] theorem mkBits_two (f : ℕ) : mkBits f 2 = AdjoinRoot.root (poly f) := by
  have hp : poly 2 = X := calc
    poly 2 = X * poly 1 := poly_double 1
    _ = X := by simp
  simp [mkBits,hp]

@[simp] theorem mkBits_self (f : ℕ) : mkBits f f = 0 := by simp [mkBits]

theorem root_equation_of_bits {f x e : ℕ} (h : powMod f x e ^^^ x ^^^ 1 = 0) :
    (mkBits f x)^e + mkBits f x + 1 = 0 := by
  have hh := congrArg (mkBits f) h
  simpa only [mkBits_xor,mkBits_powMod,mkBits_one,mkBits_zero] using hh

theorem pow_eq_one_of_bits {f x e : ℕ} (h : powMod f x e = 1) :
    (mkBits f x)^e = 1 := by rw [← mkBits_powMod,h,mkBits_one]

theorem pow_ne_one_of_bits {f x e : ℕ} (hf : 2 ≤ f) (hlt : powMod f x e < 2 ^ f.log2)
    (h : powMod f x e ≠ 1) : (mkBits f x)^e ≠ 1 := by
  rw [← mkBits_powMod]
  exact mkBits_ne_one hf hlt h

theorem xtime_lt {f a : ℕ} (hf : 0 < f) (ha : a < 2 ^ f.log2) :
    xtime f a < 2 ^ f.log2 := by
  let v := a <<< 1
  have hv : v < 2 ^ (f.log2+1) := by
    simp only [v,Nat.shiftLeft_eq,pow_succ]
    omega
  change (if v.testBit f.log2 then v ^^^ f else v) < _
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h : i=f.log2
  · subst i
    cases hb : v.testBit f.log2 <;> simp [hb,Nat.testBit_log2 hf.ne']
  · have hpow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : f.log2+1 ≤ i)
    have hv0 := Nat.testBit_lt_two_pow (hv.trans_le hpow)
    have hf0 := Nat.testBit_lt_two_pow ((Nat.lt_log2_self (n:=f)).trans_le hpow)
    split <;> simp [hv0,hf0]

theorem mulLoop_lt {f a : ℕ} (hf : 0 < f) (ha : a < 2 ^ f.log2) (t b : ℕ) :
    mulLoop f a t b < 2 ^ f.log2 := by
  induction t generalizing b with
  | zero => simp [mulLoop]
  | succ t ih =>
    rw [mulLoop]
    have h := xtime_lt hf (ih (b/2))
    split
    · exact Nat.xor_lt_two_pow h ha
    · exact h

theorem mulMod_lt {f a : ℕ} (hf : 0 < f) (ha : a < 2 ^ f.log2) (b : ℕ) :
    mulMod f a b < 2 ^ f.log2 := mulLoop_lt hf ha _ b

theorem powLoop_lt {f x : ℕ} (hf : 2 ≤ f) (t e : ℕ) : powLoop f x t e < 2 ^ f.log2 := by
  induction t generalizing e with
  | zero =>
    have : 1 ≤ f.log2 := (Nat.le_log2 (by omega)).2 hf
    exact one_lt_pow₀ (by decide) (by omega)
  | succ t ih =>
    rw [powLoop]
    have h := mulMod_lt (by omega : 0 < f) (ih (e/2)) (powLoop f x t (e/2))
    split
    · exact mulMod_lt (by omega) h _
    · exact h

theorem powMod_lt {f : ℕ} (hf : 2 ≤ f) (x e : ℕ) :
    powMod f x e < 2 ^ f.log2 := powLoop_lt hf _ _

theorem pow_ne_one_of_remainder {f x e : ℕ} (hf : 2 ≤ f) (h : powMod f x e ≠ 1) :
    (mkBits f x)^e ≠ 1 := pow_ne_one_of_bits hf (powMod_lt hf x e) h

end BartholdiBits

namespace BartholdiPacked
open Polynomial
open BartholdiBits

def pack (n : ℕ) : ℕ := Nat.ofDigits 65536 (Nat.digits 2 n)
def unpack (n : ℕ) : ℕ := Nat.ofDigits 2 ((Nat.digits 65536 n).map (·%2))

noncomputable def digitPoly (b n : ℕ) : Polynomial ℕ :=
  Nat.ofDigits X (Nat.digits b n)

lemma eval_digits (b : ℕ) (L : List ℕ) :
    (Nat.ofDigits (X:Polynomial ℕ) L).eval b = Nat.ofDigits b L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih => simp [Nat.ofDigits,ih]

lemma coeff_digits_lt {b : ℕ} (hb : 1 < b) (L : List ℕ) (h : ∀ a ∈ L, a<b) (i : ℕ) :
    (Nat.ofDigits (X:Polynomial ℕ) L).coeff i < b := by
  induction L generalizing i with
  | nil => simp [Nat.ofDigits]; omega
  | cons d L ih =>
    cases i with
    | zero => simpa [Nat.ofDigits,coeff_X_mul_zero] using h d List.mem_cons_self
    | succ i =>
      simpa [Nat.ofDigits,coeff_X_mul] using ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) i

lemma base_coeff {b : ℕ} (hb : 1<b) (P : Polynomial ℕ) (hc : ∀ j, P.coeff j < b) (i : ℕ) :
    (P.eval b / b^i)%b = P.coeff i := by
  induction i generalizing P with
  | zero =>
    have he := congrArg (fun q : Polynomial ℕ => q.eval b) (X_mul_divX_add P)
    simp only [eval_add,eval_mul,eval_X,eval_C] at he
    rw [← he]
    simp [Nat.mod_eq_of_lt (hc 0)]
  | succ i ih =>
    have he := congrArg (fun q : Polynomial ℕ => q.eval b) (X_mul_divX_add P)
    simp only [eval_add,eval_mul,eval_X,eval_C] at he
    have hq : P.eval b / b = P.divX.eval b := by
      rw [← he, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (hc 0), add_zero]
    rw [pow_succ', ←Nat.div_div_eq_div_mul, hq]
    exact (ih P.divX (fun j => by simpa [coeff_divX] using hc (j+1))).trans coeff_divX

lemma coeff_digitPoly {b : ℕ} (hb : 1<b) (n i : ℕ) :
    (digitPoly b n).coeff i = (n/b^i)%b := by
  have hc := coeff_digits_lt hb (Nat.digits b n) (fun d hd => Nat.digits_lt_base hb hd)
  have he : (digitPoly b n).eval b = n := by simpa only [digitPoly,eval_digits] using Nat.ofDigits_digits b n
  have h := (base_coeff hb (digitPoly b n) hc i).symm
  rwa [he] at h

lemma map_binary (a : ℕ) :
    (digitPoly 2 a).map (Nat.castRingHom (ZMod 2)) = poly a := by
  ext i
  rw [coeff_map,coeff_digitPoly (by decide),coeff_poly]
  simp only [bitCoeff,Nat.testBit_eq_decide_div_mod_eq]
  have hb : (a/2^i)%2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : (a/2^i)%2 <;> simp

lemma digits_parity (L : List ℕ) :
    (Nat.ofDigits (X:Polynomial (ZMod 2)) (L.map (·%2))) =
      (Nat.ofDigits (X:Polynomial ℕ) L).map (Nat.castRingHom (ZMod 2)) := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    simp [Nat.ofDigits,ih,Polynomial.map_natCast]
    change C ((d%2 : ℕ) : ZMod 2) = C (d : ZMod 2)
    rw [ZMod.natCast_mod]

lemma poly_of_binary_digits (L : List ℕ) (h : ∀ d ∈ L, d<2) :
    poly (Nat.ofDigits (2:ℕ) L) = Nat.ofDigits (X:Polynomial (ZMod 2)) L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    let t := Nat.ofDigits (2:ℕ) L
    have hh := h d List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change poly (d+2*t) = _
    rw [poly_split (d+2*t)]
    have he : (d+2*t)/2=t := by omega
    rw [he,show poly t = _ from ht]
    interval_cases d <;> simp [Nat.ofDigits,t,add_comm]

lemma unpack_map (n : ℕ) :
    poly (unpack n) = (digitPoly 65536 n).map (Nat.castRingHom (ZMod 2)) := by
  unfold unpack digitPoly
  rw [poly_of_binary_digits, digits_parity]
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  exact Nat.mod_lt _ (by decide)


lemma binary_deg (a : ℕ) : (digitPoly 2 a).natDegree ≤ a.log2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_digitPoly (by decide),Nat.div_eq_of_lt]
  · decide
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hi)

lemma bounded_product {a b : ℕ} (ha : a.log2<2048) (hb : b.log2<2048) (i : ℕ) :
    ((digitPoly 2 a * digitPoly 2 b).coeff i) < 65536 := by
  by_cases hi : i ≤ 4094
  · rw [coeff_mul]
    have hbnd : (∑ z ∈ Finset.HasAntidiagonal.antidiagonal i,
          (digitPoly 2 a).coeff z.1 * (digitPoly 2 b).coeff z.2)
          ≤ ∑ _z ∈ Finset.HasAntidiagonal.antidiagonal i, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro z _
      rw [coeff_digitPoly (by decide),coeff_digitPoly (by decide)]
      have h₁ := Nat.mod_lt (a/2^z.1) (by decide : 0<2)
      have h₂ := Nat.mod_lt (b/2^z.2) (by decide : 0<2)
      exact (Nat.mul_le_mul (by omega : a/2^z.1%2 ≤ 1) (by omega : b/2^z.2%2 ≤ 1))
    simpa using hbnd.trans_lt (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt]
    · decide
    · have h : (digitPoly 2 a * digitPoly 2 b).natDegree ≤ (digitPoly 2 a).natDegree + (digitPoly 2 b).natDegree := natDegree_mul_le
      have h₁ := binary_deg a
      have h₂ := binary_deg b
      omega

lemma packed_product {a b : ℕ} (ha : a.log2<2048) (hb : b.log2<2048) :
    poly (unpack (pack a * pack b)) = poly a * poly b := by
  have he : (digitPoly 2 a * digitPoly 2 b).eval 65536 = pack a * pack b := by
    simp [digitPoly,pack,eval_digits]
  have hp : digitPoly 65536 (pack a * pack b) = digitPoly 2 a * digitPoly 2 b := by
    ext i
    rw [coeff_digitPoly (by decide),←he]
    exact base_coeff (by decide) _ (bounded_product ha hb) i
  rw [unpack_map,hp,Polynomial.map_mul,map_binary,map_binary]

lemma zero_modulus_product (a b : ℕ) :
    poly (mulMod 0 a b) = poly a * poly b := by
  have h := mkBits_mulMod 0 a b
  simp only [mkBits,←map_mul] at h
  have h' := AdjoinRoot.mk_eq_mk.mp h
  apply sub_eq_zero.mp
  simpa using h'

def rawMul (a b : ℕ) : ℕ :=
  if a.log2 < 2048 ∧ b.log2 < 2048 then unpack (pack a * pack b) else mulMod 0 a b

theorem poly_rawMul (a b : ℕ) : poly (rawMul a b) = poly a * poly b := by
  unfold rawMul
  split
  · rename_i h; exact packed_product h.1 h.2
  · exact zero_modulus_product _ _

end BartholdiPacked

namespace BartholdiPacked
open Polynomial
open BartholdiBits

lemma pack_digit (a i : ℕ) :
    (pack a / 65536^i)%65536 = (a/2^i)%2 := by
  have hc := coeff_digits_lt (by decide : 1<2) (Nat.digits 2 a)
    (fun d hd => Nat.digits_lt_base (by decide) hd)
  have he : (digitPoly 2 a).eval 65536 = pack a := by simp [digitPoly, pack, eval_digits]
  rw [←he,base_coeff (by decide) (digitPoly 2 a) (fun j => (hc j).trans (by decide)),coeff_digitPoly (by decide)]

lemma pack_bit (a j : ℕ) :
    (pack a).testBit j = (decide (j%16=0) && a.testBit (j/16)) := by
  let i := j/16
  let k := j%16
  have hk : k<16 := Nat.mod_lt _ (by decide)
  have hj : k+16*i=j := Nat.mod_add_div j 16
  have h := congrArg (fun z : ℕ => z.testBit k) (pack_digit a i)
  change ((pack a / (2^16)^i) % 2^16).testBit k = ((a/2^i)%2).testBit k at h
  rw [←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hj] at h
  simp only [hk,decide_true,Bool.true_and] at h
  have h₂ : (a/2^i)%2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hz : k=0
  · have hj0 : j%16=0 := hz
    simpa [hz,hj0,Nat.testBit_eq_decide_div_mod_eq,i] using h
  · have hlt : (a/2^i)%2 < 2^k := by
      have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hz
      omega
    have hj0 : j%16≠0 := hz
    simpa [hj,hj0,Nat.testBit_lt_two_pow hlt,hk] using h

lemma unpack_bit (c i : ℕ) : (unpack c).testBit i = c.testBit (16*i) := by
  have h := congrArg (fun q : Polynomial (ZMod 2) => q.coeff i) (unpack_map c)
  simp only [coeff_poly,Polynomial.coeff_map,coeff_digitPoly (by decide : 1<65536)
    ] at h
  change (if (unpack c).testBit i then (1:ZMod 2) else 0) =
    (((c / 65536^i)%65536:ℕ):ZMod 2) at h
  have hmod : 2 ∣ 65536 := by decide
  conv_rhs => rw [Nat.testBit_eq_decide_div_mod_eq]
  have hev : (c/2^(16*i))%2 = ((c/65536^i)%65536)%2 := by
    rw [Nat.mod_mod_of_dvd _ hmod,pow_mul]; rfl
  cases hbit : (unpack c).testBit i <;> simp only [hbit,Bool.false_eq_true,if_false,if_true] at h
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mp h.symm
    rw [hev]
    simp [Nat.mod_eq_zero_of_dvd hz]
  · have ho := (ZMod.natCast_eq_natCast_iff' _ 1 2).mp h.symm
    rw [hev,ho]
    decide

@[simp] theorem unpack_pack (a : ℕ) : unpack (pack a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [unpack_bit,pack_bit]

theorem pack_xor (a b : ℕ) : pack (a^^^b) = pack a ^^^ pack b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pack_bit,Nat.testBit_xor]
  by_cases h : i%16=0 <;> simp [h]

theorem pack_shiftRight (a k : ℕ) : pack (a >>> k) = pack a >>> (16*k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pack_bit,Nat.testBit_shiftRight]
  rw [show (16*k+i)%16=i%16 by omega, show (16*k+i)/16=k+i/16 by omega]

theorem pack_lt_pow {a n : ℕ} (ha : a<2^n) : pack a < 2^(16*n) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hb : a.testBit (i/16) = false :=
    Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [pack_bit,hb]

theorem lt_pow_of_pack_lt {a n : ℕ} (ha : pack a < 2^(16*n)) : a < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hb : (pack a).testBit (16*i) = false :=
    Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simpa [pack_bit] using hb

lemma pack_step (n : ℕ) : pack n = n%2 + 65536 * pack (n/2) := by
  by_cases hn : n=0
  · simp [hn,pack]
  · unfold pack
    rw [Nat.digits_def' (by decide : 1<2) (Nat.pos_of_ne_zero hn)]
    rfl

lemma mask_geom (k : ℕ) : 65535 * pack (2^k-1) + 1 = 65536^k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have hp : 0 < 2^k := Nat.two_pow_pos k
    rw [pack_step,show (2^(k+1)-1)/2 = 2^k-1 by rw [pow_succ]; omega,
      show (2^(k+1)-1)%2=1 by rw [pow_succ]; omega,pow_succ]
    omega

def stripe : ℕ := (65536^4096-1)/65535

lemma mask_div (k : ℕ) : (65536^k-1)/65535 = pack (2^k-1) := by
  have hh := mask_geom k
  omega

lemma stripe_packed : stripe = pack (2^4096-1) := mask_div 4096

lemma strip_mask {c : ℕ} (hc : c < 2^65536) :
    c &&& stripe = pack (unpack c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,stripe_packed,pack_bit,Nat.testBit_two_pow_sub_one,unpack_bit]
  by_cases hk : i%16=0
  · have he : 16*(i/16)=i := by omega
    by_cases h : i/16 < 4096
    · simp [hk,he,h]
    · have hbit := Nat.testBit_lt_two_pow
        (hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 65536 ≤ i)))
      simp [hk,he,h,hbit]
  · simp [hk]

def packedMul (a b : ℕ) : ℕ :=
  if a < 2^32768 ∧ b < 2^32768 then (a*b) &&& stripe
  else pack (mulMod 0 (unpack a) (unpack b))

lemma packedMul_pack (a b : ℕ) :
    packedMul (pack a) (pack b) = pack (rawMul a b) := by
  have small (z : ℕ) : z.log2<2048 ↔ z<2^2048 := by
    by_cases hz : z=0
    · simp [hz]
    · exact Nat.log2_lt hz
  have crit (z : ℕ) : pack z < 2^32768 ↔ z.log2<2048 :=
    ⟨fun h => (small z).2 (lt_pow_of_pack_lt (n:=2048) h),
      fun h => pack_lt_pow (n:=2048) ((small z).1 h)⟩
  unfold packedMul rawMul
  split
  · rename_i h
    rw [if_pos ⟨(crit a).1 h.1,(crit b).1 h.2⟩,strip_mask]
    calc
      pack a * pack b ≤ pack a * 2^32768 := Nat.mul_le_mul_left _ h.2.le
      _ < 2^32768 * 2^32768 := Nat.mul_lt_mul_of_pos_right h.1 (by positivity)
      _ = 2^65536 := by rw [←pow_add]
  · rename_i h
    rw [if_neg (fun hs => h ⟨(crit a).2 hs.1,(crit b).2 hs.2⟩),unpack_pack,unpack_pack]

end BartholdiPacked

namespace BartholdiPacked
open BartholdiBits

def bar (f mu d a b : ℕ) : ℕ :=
  let c := rawMul a b
  c ^^^ rawMul f (rawMul c mu >>> (2*d))

def packedBar (pf pmu d a b : ℕ) : ℕ :=
  let c := packedMul a b
  c ^^^ packedMul pf (packedMul c pmu >>> (16*(2*d)))

lemma mkBits_raw (f a b : ℕ) :
    mkBits f (rawMul a b) = mkBits f a * mkBits f b := by
  simp [mkBits,poly_rawMul]

lemma mkBits_bar (f mu d a b : ℕ) :
    mkBits f (bar f mu d a b) = mkBits f a * mkBits f b := by
  simp only [bar,mkBits_xor,mkBits_raw,mkBits_self,zero_mul,add_zero]

lemma packedBar_pack (f mu d a b : ℕ) :
    packedBar (pack f) (pack mu) d (pack a) (pack b) = pack (bar f mu d a b) := by
  simp only [packedBar,bar,packedMul_pack,←pack_shiftRight,←pack_xor]

def rawLoop (f mu d x s : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => s
  | w+1,e =>
    let h := rawLoop f mu d x s w (e/2)
    let square := bar f mu d h h
    if e%2=1 then bar f mu d square x else square

def packedLoop (pf pmu d px s : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => s
  | w+1,e =>
    let h := packedLoop pf pmu d px s w (e/2)
    let square := packedBar pf pmu d h h
    if e%2=1 then packedBar pf pmu d square px else square

lemma packedLoop_pack (f mu d x s w e : ℕ) :
    packedLoop (pack f) (pack mu) d (pack x) (pack s) w e =
      pack (rawLoop f mu d x s w e) := by
  induction w generalizing e with
  | zero => rfl
  | succ w ih =>
    rw [packedLoop,rawLoop,ih,packedBar_pack]
    split <;> simp only [packedBar_pack]

lemma mkBits_rawLoop (f mu d x s w e : ℕ) (he : e<2^w) :
    mkBits f (rawLoop f mu d x s w e) = (mkBits f s)^(2^w) * (mkBits f x)^e := by
  induction w generalizing e with
  | zero => have : e=0 := by simpa using he
            simp [rawLoop,this]
  | succ w ih =>
    have hhalf : e/2<2^w := by rw [pow_succ] at he; omega
    have htw : (2:ℕ)^(w+1)=2^w+2^w := by rw [pow_succ]; omega
    by_cases h : e%2=1
    · have hbits : mkBits f x ^ e =
          (mkBits f x ^ (e/2) * mkBits f x ^ (e/2))*mkBits f x := by
        conv_lhs => rw [show e=e/2+e/2+1 by omega, pow_succ, pow_add]
      rw [rawLoop,if_pos h,mkBits_bar,mkBits_bar,ih _ hhalf,htw,pow_add,hbits]
      ring
    · have hbits : mkBits f x ^ e = mkBits f x ^ (e/2) * mkBits f x ^ (e/2) := by
        conv_lhs => rw [show e=e/2+e/2 by omega, pow_add]
      rw [rawLoop,if_neg h,mkBits_bar,ih _ hhalf,htw,pow_add,hbits]
      ring

def power (f mu d x e : ℕ) : ℕ :=
  unpack (packedLoop (pack f) (pack mu) d (pack x) (pack 1) (e.log2+1) e)

theorem mkBits_power (f mu d x e : ℕ) : mkBits f (power f mu d x e) = (mkBits f x)^e := by
  simp only [power,packedLoop_pack,unpack_pack,mkBits_rawLoop _ _ _ _ _ _ _ Nat.lt_log2_self,
    mkBits_one,one_pow,one_mul]

end BartholdiPacked

/-! Lucas certificates for the prime factors in the period computation.
All modular powers are checked by the kernel using binary exponentiation. -/
namespace BartholdiPrimes

theorem binary_power {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

theorem certify (p a : ℕ) (factors : List ℕ)
    (hf : factors.prod = p - 1) (hprime : ∀ q ∈ factors, Nat.Prime q)
    (hone : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hrest : factors.all (fun q =>
      decide (npowBinRec ((p - 1) / q) (a : ZMod p) ≠ 1)) = true) : p.Prime := by
  apply lucas_primality p (a : ZMod p) (by rwa [binary_power] at hone)
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hqd
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).mp hdiv
  subst r
  simpa only [binary_power, decide_eq_true_eq] using List.all_eq_true.mp hrest q hr

theorem p_2 : Nat.Prime 2 := by norm_num

theorem p_3 : Nat.Prime 3 := by norm_num

theorem p_5 : Nat.Prime 5 := by norm_num

theorem p_7 : Nat.Prime 7 := by norm_num

theorem p_11 : Nat.Prime 11 := by norm_num

theorem p_13 : Nat.Prime 13 := by norm_num

theorem p_17 : Nat.Prime 17 := by norm_num

theorem p_19 : Nat.Prime 19 := by norm_num

theorem p_23 : Nat.Prime 23 := by norm_num

theorem p_29 : Nat.Prime 29 := by norm_num

theorem p_43 : Nat.Prime 43 := by norm_num

theorem p_73 : Nat.Prime 73 := by norm_num

theorem p_113 : Nat.Prime 113 := by norm_num

theorem p_127 : Nat.Prime 127 := by norm_num

theorem p_337 : Nat.Prime 337 := by norm_num

theorem p_1289 : Nat.Prime 1289 := by
  apply certify 1289 6 [2, 2, 2, 7, 23]
  · decide +kernel
  · simp [p_2, p_7, p_23]
  · decide +kernel
  · decide +kernel

theorem p_1429 : Nat.Prime 1429 := by
  apply certify 1429 6 [2, 2, 3, 7, 17]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_17]
  · decide +kernel
  · decide +kernel

theorem p_5419 : Nat.Prime 5419 := by
  apply certify 5419 3 [2, 3, 3, 7, 43]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_43]
  · decide +kernel
  · decide +kernel

theorem p_14449 : Nat.Prime 14449 := by
  apply certify 14449 22 [2, 2, 2, 2, 3, 7, 43]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_43]
  · decide +kernel
  · decide +kernel

theorem p_92737 : Nat.Prime 92737 := by
  apply certify 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_23]
  · decide +kernel
  · decide +kernel

theorem p_174763 : Nat.Prime 174763 := by
  apply certify 174763 17 [2, 3, 3, 7, 19, 73]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_19, p_73]
  · decide +kernel
  · decide +kernel

theorem p_649657 : Nat.Prime 649657 := by
  apply certify 649657 5 [2, 2, 2, 3, 3, 7, 1289]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_1289]
  · decide +kernel
  · decide +kernel

theorem p_699053 : Nat.Prime 699053 := by
  apply certify 699053 2 [2, 2, 174763]
  · decide +kernel
  · simp [p_2, p_174763]
  · decide +kernel
  · decide +kernel

theorem p_77158673929 : Nat.Prime 77158673929 := by
  apply certify 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_73, p_699053]
  · decide +kernel
  · decide +kernel

theorem p_31 : Nat.Prime 31 := by norm_num

theorem p_37 : Nat.Prime 37 := by norm_num

end BartholdiPrimes

namespace BartholdiPrimes

theorem p_59 : Nat.Prime 59 := by norm_num

theorem p_83 : Nat.Prime 83 := by norm_num

theorem p_101 : Nat.Prime 101 := by norm_num

theorem p_103 : Nat.Prime 103 := by norm_num

theorem p_109 : Nat.Prime 109 := by norm_num

theorem p_431 : Nat.Prime 431 := by norm_num

theorem p_673 : Nat.Prime 673 := by norm_num

theorem p_1031 : Nat.Prime 1031 := by
  apply certify 1031 14 [2, 5, 103]
  · decide +kernel
  · simp [p_2, p_5, p_103]
  · decide +kernel
  · decide +kernel

theorem p_1181 : Nat.Prime 1181 := by
  apply certify 1181 7 [2, 2, 5, 59]
  · decide +kernel
  · simp [p_2, p_5, p_59]
  · decide +kernel
  · decide +kernel

theorem p_2063 : Nat.Prime 2063 := by
  apply certify 2063 5 [2, 1031]
  · decide +kernel
  · simp [p_2, p_1031]
  · decide +kernel
  · decide +kernel

theorem p_2663 : Nat.Prime 2663 := by
  apply certify 2663 5 [2, 11, 11, 11]
  · decide +kernel
  · simp [p_2, p_11]
  · decide +kernel
  · decide +kernel

theorem p_3449 : Nat.Prime 3449 := by
  apply certify 3449 3 [2, 2, 2, 431]
  · decide +kernel
  · simp [p_2, p_431]
  · decide +kernel
  · decide +kernel

theorem p_4127 : Nat.Prime 4127 := by
  apply certify 4127 5 [2, 2063]
  · decide +kernel
  · simp [p_2, p_2063]
  · decide +kernel
  · decide +kernel

theorem p_9463 : Nat.Prime 9463 := by
  apply certify 9463 3 [2, 3, 19, 83]
  · decide +kernel
  · simp [p_2, p_3, p_19, p_83]
  · decide +kernel
  · decide +kernel

theorem p_37853 : Nat.Prime 37853 := by
  apply certify 37853 2 [2, 2, 9463]
  · decide +kernel
  · simp [p_2, p_9463]
  · decide +kernel
  · decide +kernel

theorem p_47111 : Nat.Prime 47111 := by
  apply certify 47111 7 [2, 5, 7, 673]
  · decide +kernel
  · simp [p_2, p_5, p_7, p_673]
  · decide +kernel
  · decide +kernel

theorem p_63913 : Nat.Prime 63913 := by
  apply certify 63913 13 [2, 2, 2, 3, 2663]
  · decide +kernel
  · simp [p_2, p_3, p_2663]
  · decide +kernel
  · decide +kernel

theorem p_75707 : Nat.Prime 75707 := by
  apply certify 75707 2 [2, 37853]
  · decide +kernel
  · simp [p_2, p_37853]
  · decide +kernel
  · decide +kernel

theorem p_262657 : Nat.Prime 262657 := by
  apply certify 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
  · decide +kernel
  · simp [p_2, p_3, p_19]
  · decide +kernel
  · decide +kernel

theorem p_376889 : Nat.Prime 376889 := by
  apply certify 376889 3 [2, 2, 2, 47111]
  · decide +kernel
  · simp [p_2, p_47111]
  · decide +kernel
  · decide +kernel

theorem p_1346341 : Nat.Prime 1346341 := by
  apply certify 1346341 2 [2, 2, 3, 5, 19, 1181]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_19, p_1181]
  · decide +kernel
  · decide +kernel

theorem p_1560007 : Nat.Prime 1560007 := by
  apply certify 1560007 6 [2, 3, 3, 3, 7, 4127]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_4127]
  · decide +kernel
  · decide +kernel

theorem p_751258279 : Nat.Prime 751258279 := by
  apply certify 751258279 7 [2, 3, 3, 31, 1346341]
  · decide +kernel
  · simp [p_2, p_3, p_31, p_1346341]
  · decide +kernel
  · decide +kernel

theorem p_40388473189 : Nat.Prime 40388473189 := by
  apply certify 40388473189 10 [2, 2, 3, 3, 7, 29, 73, 75707]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_29, p_73, p_75707]
  · decide +kernel
  · decide +kernel

theorem p_90150993481 : Nat.Prime 90150993481 := by
  apply certify 90150993481 7 [2, 2, 2, 3, 5, 751258279]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_751258279]
  · decide +kernel
  · decide +kernel

theorem p_118750098349 : Nat.Prime 118750098349 := by
  apply certify 118750098349 6 [2, 2, 3, 3, 7, 73, 101, 63913]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_73, p_101, p_63913]
  · decide +kernel
  · decide +kernel

theorem p_207617485544258392970753527 : Nat.Prime 207617485544258392970753527 := by
  apply certify 207617485544258392970753527 5 [2, 3, 3, 3, 7, 43, 109, 3449, 376889, 90150993481]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_43, p_109, p_3449, p_376889, p_90150993481]
  · decide +kernel
  · decide +kernel

end BartholdiPrimes

namespace BartholdiCertificate

open Polynomial OMA.S_oeis_a046932 BartholdiBits BartholdiPacked

lemma root_from_packed {f mu b n x : ℕ} (h : power f mu b x n ^^^ x ^^^ 1 = 0) :
    (mkBits f x)^n + mkBits f x + 1 = 0 := by
  have H := congrArg (mkBits f) h
  simpa only [mkBits_xor,mkBits_power,mkBits_one,mkBits_zero] using H

lemma one_from_packed {f mu b e x : ℕ} (h : power f mu b x e = 1) :
    (mkBits f x)^e = 1 := by rw [← mkBits_power f mu b x e, h, mkBits_one]

lemma ne_from_packed {f mu b e x : ℕ} (hf : 2 ≤ f)
    (h : power f mu b x e < 2 ^ f.log2 ∧ power f mu b x e ≠ 1) : (mkBits f x)^e ≠ 1 := by
  rw [← mkBits_power f mu b x e]
  exact mkBits_ne_one hf h.1 h.2

theorem certify_order {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (n d : ℕ) (ps : List ℕ) (hprod : ps.prod = d) (hprime : ∀ p ∈ ps, p.Prime)
    (hw : ∀ p ∈ ps, ∃ x : K, x^n+x+1=0 ∧ x^d=1 ∧ x^(d/p)≠1) : d ∣ a n := by
  apply OMA.R_oeis_a046932_R1_H2_R2.lower_from_witnesses (K := K)
  intro p hp hpd
  rw [← hprod] at hpd
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_prod_iff).mp hpd
  have heq := (Nat.prime_dvd_prime_iff_eq hp (hprime q hq)).mp hdiv
  subst q
  exact hw _ hq

lemma short_exact (n r : ℕ) (hr : 0 < r)
    (hd : (X^n+X+1 : (ZMod 2)[X]) ∣ X^r+1) (hl : r ∣ a n) : a n = r := by
  let S := {t : ℕ | 0 < t ∧ (X^n+X+1 : (ZMod 2)[X]) ∣ X^t+1}
  have hm : r ∈ S := ⟨hr,hd⟩
  have hpos := (Nat.sInf_mem (show S.Nonempty from ⟨r,hm⟩)).1
  exact le_antisymm (Nat.sInf_le hm) (Nat.le_of_dvd hpos hl)

end BartholdiCertificate

namespace BartholdiPacked
open BartholdiBits

def advance (f mu b x s w e : ℕ) :=
  unpack (packedLoop (pack f) (pack mu) b (pack x) (pack s) w e)

lemma advance_spec {f mu b x s w e t : ℕ} (he : e < 2^w)
    (ht : advance f mu b x s w e = t) :
    (mkBits f s)^(2^w) * (mkBits f x)^e = mkBits f t := by
  rw [← ht,advance,packedLoop_pack,unpack_pack,mkBits_rawLoop _ _ _ _ _ _ _ he]

lemma append_bits {f mu b x s w e t prior : ℕ} (hp : (mkBits f x)^prior = mkBits f s)
    (he : e < 2^w) (ht : advance f mu b x s w e = t) :
    (mkBits f x)^(prior*2^w+e) = mkBits f t := by
  rw [pow_add,pow_mul,hp,advance_spec he ht]

lemma times_exponents {f x s t u v : ℕ} (hu : (mkBits f x)^u = mkBits f s)
    (hv : (mkBits f s)^v = mkBits f t) : (mkBits f x)^(u*v) = mkBits f t := by
  rw [pow_mul,hu,hv]

lemma start_pow (f x : ℕ) : (mkBits f x)^0 = mkBits f 1 := by simp

lemma zero_from_xor {f a x : ℕ} (h : a ^^^ x ^^^ 1 = 0) :
    mkBits f a + mkBits f x + 1 = 0 := by
  simpa only [mkBits_xor,mkBits_one,mkBits_zero] using congrArg (mkBits f) h

end BartholdiPacked

namespace BartholdiCertificate
open BartholdiBits BartholdiPacked Polynomial OMA.S_oeis_a046932

namespace short_lower_6Data
abbrev fieldPoly : ℕ := 0x43
abbrev reciprocalPoly : ℕ := 0x43
abbrev r0 : ℕ := 0x2
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 6 r0 6 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 6 r0 63 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 6 r0 21; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 6 r0 9; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end short_lower_6Data

open short_lower_6Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma short_lower_6 : 63 ∣ a 6 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 6 63 [3, 3, 7] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7

lemma short_6 : a 6 = 63 := by
  apply short_exact 6 63 (by decide)
  · refine ⟨X^57+X^52+X^51+X^47+X^45+X^42+X^41+X^40+X^39+X^37+X^33+X^32+X^31+X^28+X^25+X^23+X^22+X^20+X^19+X^18+X^16+X^15+X^12+X^11+X^9+X^7+X^5+X^4+X^3+X^2+X+1, ?_⟩
    have htwo : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
        (show (2 : ZMod 2) = 0 by decide)
    linear_combination -(X^58+X^57+X^53+X^52+X^51+X^48+X^47+X^46+X^45+X^43+X^42+X^41+X^40+X^39+X^38+X^37+X^34+X^33+X^32+X^31+X^29+X^28+X^26+X^25+X^24+X^23+X^22+X^21+X^20+X^19+X^18+X^17+X^16+X^15+X^13+X^12+X^11+X^10+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X) * htwo
  · exact short_lower_6

namespace Row6_1
abbrev fieldPoly : ℕ := 0xa348fccd93aea5a7
abbrev reciprocalPoly : ℕ := 0xa9dd3f408be6c4aa
abbrev s1 : ℕ := 0x35f3c16c755be543
abbrev s2 : ℕ := 0x35f3c16c755be542
set_option maxRecDepth 32000 in
lemma block0 : (mkBits fieldPoly s1)^63 = mkBits fieldPoly s2 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=63)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
lemma root0 : (mkBits fieldPoly s1)^63 + mkBits fieldPoly s1 + 1 = 0 := by
  rw [block0]
  exact zero_from_xor (show s2 ^^^ s1 ^^^ 1 = 0 by decide)
abbrev s3 : ℕ := 0x1316af1192352af8
set_option maxRecDepth 32000 in
lemma block1 : (mkBits fieldPoly s1)^7 = mkBits fieldPoly s3 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
abbrev s4 : ℕ := 0x39da74dcf03bbe00
set_option maxRecDepth 32000 in
lemma block2 : (mkBits fieldPoly s3)^2175 = mkBits fieldPoly s4 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=2175)
    (start_pow fieldPoly s3) (by decide) (by decide +kernel)
abbrev s5 : ℕ := 0x2e50383ca3064562
set_option maxRecDepth 32000 in
lemma block3 : (mkBits fieldPoly s3)^2281422937 = mkBits fieldPoly s5 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=2175) (w:=20) (e:=770137)
    block2 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose4 : (mkBits fieldPoly s1)^15969960559 = mkBits fieldPoly s5 :=
  times_exponents (u:=7) (v:=2281422937) block1 block3
abbrev s6 : ℕ := 0x79435e89091aa8ca
set_option maxRecDepth 32000 in
lemma block5 : (mkBits fieldPoly s5)^889 = mkBits fieldPoly s6 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=889)
    (start_pow fieldPoly s5) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose6 : (mkBits fieldPoly s1)^14197294936951 = mkBits fieldPoly s6 :=
  times_exponents (u:=15969960559) (v:=889) compose4 block5
lemma cut649657 : (mkBits fieldPoly s1)^14197294936951 ≠ 1 := by
  rw [compose6]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s7 : ℕ := 0x2fad00fbe0b8245a
set_option maxRecDepth 32000 in
lemma block7 : (mkBits fieldPoly s5)^649657 = mkBits fieldPoly s7 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=649657)
    (start_pow fieldPoly s5) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose8 : (mkBits fieldPoly s1)^10374996666878263 = mkBits fieldPoly s7 :=
  times_exponents (u:=15969960559) (v:=649657) compose4 block7
abbrev s8 : ℕ := 0x52329dcc64a17ea0
set_option maxRecDepth 32000 in
lemma block9 : (mkBits fieldPoly s7)^7 = mkBits fieldPoly s8 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s7) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose10 : (mkBits fieldPoly s1)^72624976668147841 = mkBits fieldPoly s8 :=
  times_exponents (u:=10374996666878263) (v:=7) compose8 block9
lemma cut127 : (mkBits fieldPoly s1)^72624976668147841 ≠ 1 := by
  rw [compose10]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s9 : ℕ := 0x5fadc27d5c14ebe9
set_option maxRecDepth 32000 in
lemma block11 : (mkBits fieldPoly s7)^127 = mkBits fieldPoly s9 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=127)
    (start_pow fieldPoly s7) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose12 : (mkBits fieldPoly s1)^1317624576693539401 = mkBits fieldPoly s9 :=
  times_exponents (u:=10374996666878263) (v:=127) compose8 block11
lemma cut7 : (mkBits fieldPoly s1)^1317624576693539401 ≠ 1 := by
  rw [compose12]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s10 : ℕ := 0x4657a919fdc4dd69
set_option maxRecDepth 32000 in
lemma block13 : (mkBits fieldPoly s3)^550 = mkBits fieldPoly s10 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=550)
    (start_pow fieldPoly s3) (by decide) (by decide +kernel)
abbrev s11 : ℕ := 0x6eb98d61293e02c8
set_option maxRecDepth 32000 in
lemma block14 : (mkBits fieldPoly s3)^577545073 = mkBits fieldPoly s11 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=550) (w:=20) (e:=828273)
    block13 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose15 : (mkBits fieldPoly s1)^4042815511 = mkBits fieldPoly s11 :=
  times_exponents (u:=7) (v:=577545073) block1 block14
abbrev s12 : ℕ := 0x5661793f260b460
set_option maxRecDepth 32000 in
lemma block16 : (mkBits fieldPoly s11)^24601 = mkBits fieldPoly s12 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=24601)
    (start_pow fieldPoly s11) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose17 : (mkBits fieldPoly s1)^99457304386111 = mkBits fieldPoly s12 :=
  times_exponents (u:=4042815511) (v:=24601) compose15 block16
lemma cut92737 : (mkBits fieldPoly s1)^99457304386111 ≠ 1 := by
  rw [compose17]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s13 : ℕ := 0x47a79291c0160cbc
set_option maxRecDepth 32000 in
lemma block18 : (mkBits fieldPoly s11)^92737 = mkBits fieldPoly s13 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=92737)
    (start_pow fieldPoly s11) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose19 : (mkBits fieldPoly s1)^374918582043607 = mkBits fieldPoly s13 :=
  times_exponents (u:=4042815511) (v:=92737) compose15 block18
abbrev s14 : ℕ := 0x106384bf34a9223a
set_option maxRecDepth 32000 in
lemma block20 : (mkBits fieldPoly s13)^73 = mkBits fieldPoly s14 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=73)
    (start_pow fieldPoly s13) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose21 : (mkBits fieldPoly s1)^27369056489183311 = mkBits fieldPoly s14 :=
  times_exponents (u:=374918582043607) (v:=73) compose19 block20
lemma cut337 : (mkBits fieldPoly s1)^27369056489183311 ≠ 1 := by
  rw [compose21]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s15 : ℕ := 0x27ab7e12bc07d778
set_option maxRecDepth 32000 in
lemma block22 : (mkBits fieldPoly s13)^337 = mkBits fieldPoly s15 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=337)
    (start_pow fieldPoly s13) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose23 : (mkBits fieldPoly s1)^126347562148695559 = mkBits fieldPoly s15 :=
  times_exponents (u:=374918582043607) (v:=337) compose19 block22
lemma cut73 : (mkBits fieldPoly s1)^126347562148695559 ≠ 1 := by
  rw [compose23]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
set_option maxRecDepth 32000 in
lemma block24 : (mkBits fieldPoly s9)^7 = mkBits fieldPoly 1 :=
  append_bits (mu:=reciprocalPoly) (b:=63) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s9) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose25 : (mkBits fieldPoly s1)^9223372036854775807 = mkBits fieldPoly 1 :=
  times_exponents (u:=1317624576693539401) (v:=7) compose12 block24
lemma one0 : (mkBits fieldPoly s1)^9223372036854775807 = 1 := compose25.trans (mkBits_one _)
end Row6_1
open Row6_1 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_6_1 : 9223372036854775807 ∣ a 63 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 63 9223372036854775807 [7, 7, 73, 127, 337, 92737, 649657] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_73, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_92737, BartholdiPrimes.p_649657]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut73⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut127⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut337⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut92737⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut649657⟩

namespace Row6_2
abbrev fieldPoly : ℕ := 0x6db7b1aea29a859ab7a5d173f015cee7
abbrev reciprocalPoly : ℕ := 0x700126d920747c7be7ecc26f28baee99
abbrev s1 : ℕ := 0xcfc48d977be21dd0c160ff75d39adc8
abbrev s2 : ℕ := 0xcfc48d977be21dd0c160ff75d39adc9
set_option maxRecDepth 32000 in
lemma block0 : (mkBits fieldPoly s1)^1365 = mkBits fieldPoly s2 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=1365)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
lemma root0 : (mkBits fieldPoly s1)^1365 + mkBits fieldPoly s1 + 1 = 0 := by
  rw [block0]
  exact zero_from_xor (show s2 ^^^ s1 ^^^ 1 = 0 by decide)
abbrev s3 : ℕ := 0x3afcbf9d220b80538ec63ce073486a18
set_option maxRecDepth 32000 in
lemma block1 : (mkBits fieldPoly s1)^21 = mkBits fieldPoly s3 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=21)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma block2 : (mkBits fieldPoly s3)^1 = mkBits fieldPoly s3 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=1)
    (start_pow fieldPoly s3) (by decide) (by decide +kernel)
abbrev s4 : ℕ := 0x4a58edf9c95e2fcd5c659d614e5013f
set_option maxRecDepth 32000 in
lemma block3 : (mkBits fieldPoly s3)^1235532 = mkBits fieldPoly s4 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=1) (w:=20) (e:=186956)
    block2 (by decide) (by decide +kernel)
abbrev s5 : ℕ := 0x12600cdb3f4ab83276bd55bea6223769
set_option maxRecDepth 32000 in
lemma block4 : (mkBits fieldPoly s3)^1295549820198 = mkBits fieldPoly s5 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=1235532) (w:=20) (e:=617766)
    block3 (by decide) (by decide +kernel)
abbrev s6 : ℕ := 0x1912c80a55b7c12e5917319fe9bcbe6
set_option maxRecDepth 32000 in
lemma block5 : (mkBits fieldPoly s3)^1358482448264246931 = mkBits fieldPoly s6 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=1295549820198) (w:=20) (e:=308883)
    block4 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose6 : (mkBits fieldPoly s1)^28528131413549185551 = mkBits fieldPoly s6 :=
  times_exponents (u:=21) (v:=1358482448264246931) block1 block5
abbrev s7 : ℕ := 0xc8beeb7b59dbc65b7e9c3e76b3298c3
set_option maxRecDepth 32000 in
lemma block7 : (mkBits fieldPoly s6)^12 = mkBits fieldPoly s7 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=12)
    (start_pow fieldPoly s6) (by decide) (by decide +kernel)
abbrev s8 : ℕ := 0xa40a09f1b0a01741d638d169c3676a8
set_option maxRecDepth 32000 in
lemma block8 : (mkBits fieldPoly s6)^12882499 = mkBits fieldPoly s8 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=12) (w:=20) (e:=299587)
    block7 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose9 : (mkBits fieldPoly s1)^367513624406915969311571949 = mkBits fieldPoly s8 :=
  times_exponents (u:=28528131413549185551) (v:=12882499) compose6 block8
lemma cut77158673929 : (mkBits fieldPoly s1)^367513624406915969311571949 ≠ 1 := by
  rw [compose9]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s9 : ℕ := 0x1baa79ed46387bf9c9264e7defa04aca
set_option maxRecDepth 32000 in
lemma block10 : (mkBits fieldPoly s6)^73584 = mkBits fieldPoly s9 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=73584)
    (start_pow fieldPoly s6) (by decide) (by decide +kernel)
abbrev s10 : ℕ := 0xcebf919713511620bb0cf0894586e0d
set_option maxRecDepth 32000 in
lemma block11 : (mkBits fieldPoly s6)^77158673929 = mkBits fieldPoly s10 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=73584) (w:=20) (e:=257545)
    block10 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose12 : (mkBits fieldPoly s1)^2201192789541703460533127199879 = mkBits fieldPoly s10 :=
  times_exponents (u:=28528131413549185551) (v:=77158673929) compose6 block11
abbrev s11 : ℕ := 0x17c04f47c6ef4af17d222d4c7c880e3
set_option maxRecDepth 32000 in
lemma block13 : (mkBits fieldPoly s10)^5461 = mkBits fieldPoly s11 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=5461)
    (start_pow fieldPoly s10) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose14 : (mkBits fieldPoly s1)^12020713823687242597971407638539219 = mkBits fieldPoly s11 :=
  times_exponents (u:=2201192789541703460533127199879) (v:=5461) compose12 block13
abbrev s12 : ℕ := 0x1687d447c5213da696b39c23aff9922
set_option maxRecDepth 32000 in
lemma block15 : (mkBits fieldPoly s11)^7 = mkBits fieldPoly s12 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s11) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose16 : (mkBits fieldPoly s1)^84144996765810698185799853469774533 = mkBits fieldPoly s12 :=
  times_exponents (u:=12020713823687242597971407638539219) (v:=7) compose14 block15
lemma cut337 : (mkBits fieldPoly s1)^84144996765810698185799853469774533 ≠ 1 := by
  rw [compose16]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s13 : ℕ := 0x126d870133b3f27fcf319ffbc5d5fc
set_option maxRecDepth 32000 in
lemma block17 : (mkBits fieldPoly s11)^337 = mkBits fieldPoly s13 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=337)
    (start_pow fieldPoly s11) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose18 : (mkBits fieldPoly s1)^4050980558582600755516364374187716803 = mkBits fieldPoly s13 :=
  times_exponents (u:=12020713823687242597971407638539219) (v:=337) compose14 block17
lemma cut7 : (mkBits fieldPoly s1)^4050980558582600755516364374187716803 ≠ 1 := by
  rw [compose18]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s14 : ℕ := 0x1d410b30976c07ff6e22c498ac842a61
set_option maxRecDepth 32000 in
lemma block19 : (mkBits fieldPoly s10)^2359 = mkBits fieldPoly s14 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=2359)
    (start_pow fieldPoly s10) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose20 : (mkBits fieldPoly s1)^5192613790528878463397647064514561 = mkBits fieldPoly s14 :=
  times_exponents (u:=2201192789541703460533127199879) (v:=2359) compose12 block19
abbrev s15 : ℕ := 0x770777e642745f00893f12faf00636e
set_option maxRecDepth 32000 in
lemma block21 : (mkBits fieldPoly s14)^43 = mkBits fieldPoly s15 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=43)
    (start_pow fieldPoly s14) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose22 : (mkBits fieldPoly s1)^223282392992741773926098823774126123 = mkBits fieldPoly s15 :=
  times_exponents (u:=5192613790528878463397647064514561) (v:=43) compose20 block21
lemma cut127 : (mkBits fieldPoly s1)^223282392992741773926098823774126123 ≠ 1 := by
  rw [compose22]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s16 : ℕ := 0x1c3ee59b41ebbe613ad7c31549a2e24
set_option maxRecDepth 32000 in
lemma block23 : (mkBits fieldPoly s14)^127 = mkBits fieldPoly s16 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=127)
    (start_pow fieldPoly s14) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose24 : (mkBits fieldPoly s1)^659461951397167564851501177193349247 = mkBits fieldPoly s16 :=
  times_exponents (u:=5192613790528878463397647064514561) (v:=127) compose20 block23
lemma cut43 : (mkBits fieldPoly s1)^659461951397167564851501177193349247 ≠ 1 := by
  rw [compose24]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s17 : ℕ := 0x3e67b14106b4613fd9b717d17d83e15c
set_option maxRecDepth 32000 in
lemma block25 : (mkBits fieldPoly s3)^904034 = mkBits fieldPoly s17 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=904034)
    (start_pow fieldPoly s3) (by decide) (by decide +kernel)
abbrev s18 : ℕ := 0x19dbdda654b8532953b00c31032a60b1
set_option maxRecDepth 32000 in
lemma block26 : (mkBits fieldPoly s3)^947948970538 = mkBits fieldPoly s18 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=904034) (w:=20) (e:=614954)
    block25 (by decide) (by decide +kernel)
abbrev s19 : ℕ := 0x815d3261e1e4b00a237681ce5515366
set_option maxRecDepth 32000 in
lemma block27 : (mkBits fieldPoly s3)^993996539731668571 = mkBits fieldPoly s19 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=947948970538) (w:=20) (e:=814683)
    block26 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose28 : (mkBits fieldPoly s1)^20873927334365039991 = mkBits fieldPoly s19 :=
  times_exponents (u:=21) (v:=993996539731668571) block1 block27
abbrev s20 : ℕ := 0x26f1aa63734b97209ca78d448404a3a8
set_option maxRecDepth 32000 in
lemma block29 : (mkBits fieldPoly s19)^1437 = mkBits fieldPoly s20 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=1437)
    (start_pow fieldPoly s19) (by decide) (by decide +kernel)
abbrev s21 : ℕ := 0x12eceb864ff9c43ee09648c5d101aada
set_option maxRecDepth 32000 in
lemma block30 : (mkBits fieldPoly s19)^1507625409 = mkBits fieldPoly s21 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=1437) (w:=20) (e:=821697)
    block29 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose31 : (mkBits fieldPoly s1)^31470063234908373171732731319 = mkBits fieldPoly s21 :=
  times_exponents (u:=20873927334365039991) (v:=1507625409) compose28 block30
abbrev s22 : ℕ := 0x153e528b3f57f6a640d17653c126f3c6
set_option maxRecDepth 32000 in
lemma block32 : (mkBits fieldPoly s21)^1387 = mkBits fieldPoly s22 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=1387)
    (start_pow fieldPoly s21) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose33 : (mkBits fieldPoly s1)^43648977706817913589193298339453 = mkBits fieldPoly s22 :=
  times_exponents (u:=31470063234908373171732731319) (v:=1387) compose31 block32
lemma cut649657 : (mkBits fieldPoly s1)^43648977706817913589193298339453 ≠ 1 := by
  rw [compose33]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s23 : ℕ := 0x766977cbf4645f4684ed9def37a6389
set_option maxRecDepth 32000 in
lemma block34 : (mkBits fieldPoly s21)^649657 = mkBits fieldPoly s23 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=649657)
    (start_pow fieldPoly s21) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose35 : (mkBits fieldPoly s1)^20444746871000868989628371030507583 = mkBits fieldPoly s23 :=
  times_exponents (u:=31470063234908373171732731319) (v:=649657) compose31 block34
abbrev s24 : ℕ := 0x7812ad6c4491e87e1fb25624417614
set_option maxRecDepth 32000 in
lemma block36 : (mkBits fieldPoly s23)^19 = mkBits fieldPoly s24 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=19)
    (start_pow fieldPoly s23) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose37 : (mkBits fieldPoly s1)^388450190549016510802939049579644077 = mkBits fieldPoly s24 :=
  times_exponents (u:=20444746871000868989628371030507583) (v:=19) compose35 block36
lemma cut73 : (mkBits fieldPoly s1)^388450190549016510802939049579644077 ≠ 1 := by
  rw [compose37]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s25 : ℕ := 0x3f66acc9158b2d2b6d9a903b0085eb3f
set_option maxRecDepth 32000 in
lemma block38 : (mkBits fieldPoly s23)^73 = mkBits fieldPoly s25 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=73)
    (start_pow fieldPoly s23) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose39 : (mkBits fieldPoly s1)^1492466521583063436242871085227053559 = mkBits fieldPoly s25 :=
  times_exponents (u:=20444746871000868989628371030507583) (v:=73) compose35 block38
lemma cut19 : (mkBits fieldPoly s1)^1492466521583063436242871085227053559 ≠ 1 := by
  rw [compose39]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s26 : ℕ := 0x3452ce96fc4794115013bbe9005fcab1
set_option maxRecDepth 32000 in
lemma block40 : (mkBits fieldPoly s19)^859 = mkBits fieldPoly s26 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=859)
    (start_pow fieldPoly s19) (by decide) (by decide +kernel)
abbrev s27 : ℕ := 0x1d783783ea6ce5481f054954b0fd4bbb
set_option maxRecDepth 32000 in
lemma block41 : (mkBits fieldPoly s19)^901074259 = mkBits fieldPoly s27 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=859) (w:=20) (e:=347475)
    block40 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose42 : (mkBits fieldPoly s1)^18808958605232823645395691669 = mkBits fieldPoly s27 :=
  times_exponents (u:=20873927334365039991) (v:=901074259) compose28 block41
abbrev s28 : ℕ := 0x60c61ae75fe5a56182481e5a838f5ff
set_option maxRecDepth 32000 in
lemma block43 : (mkBits fieldPoly s27)^16257 = mkBits fieldPoly s28 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=16257)
    (start_pow fieldPoly s27) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose44 : (mkBits fieldPoly s1)^305777240045270014003197759462933 = mkBits fieldPoly s28 :=
  times_exponents (u:=18808958605232823645395691669) (v:=16257) compose42 block43
lemma cut92737 : (mkBits fieldPoly s1)^305777240045270014003197759462933 ≠ 1 := by
  rw [compose44]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s29 : ℕ := 0x130938917f34bf118ed87efdd191ceda
set_option maxRecDepth 32000 in
lemma block45 : (mkBits fieldPoly s27)^92737 = mkBits fieldPoly s29 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=92737)
    (start_pow fieldPoly s27) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose46 : (mkBits fieldPoly s1)^1744286394173476366403060258308053 = mkBits fieldPoly s29 :=
  times_exponents (u:=18808958605232823645395691669) (v:=92737) compose42 block45
abbrev s30 : ℕ := 0x1108ead475c0fb502fc7ede0b6377e45
set_option maxRecDepth 32000 in
lemma block47 : (mkBits fieldPoly s29)^3 = mkBits fieldPoly s30 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=3)
    (start_pow fieldPoly s29) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose48 : (mkBits fieldPoly s1)^5232859182520429099209180774924159 = mkBits fieldPoly s30 :=
  times_exponents (u:=1744286394173476366403060258308053) (v:=3) compose46 block47
lemma cut5419 : (mkBits fieldPoly s1)^5232859182520429099209180774924159 ≠ 1 := by
  rw [compose48]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s31 : ℕ := 0x1500410151046b7faaecdae9f2872a
set_option maxRecDepth 32000 in
lemma block49 : (mkBits fieldPoly s29)^5419 = mkBits fieldPoly s31 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=5419)
    (start_pow fieldPoly s29) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose50 : (mkBits fieldPoly s1)^9452287970026068429538183539771339207 = mkBits fieldPoly s31 :=
  times_exponents (u:=1744286394173476366403060258308053) (v:=5419) compose46 block49
lemma cut3 : (mkBits fieldPoly s1)^9452287970026068429538183539771339207 ≠ 1 := by
  rw [compose50]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
set_option maxRecDepth 32000 in
lemma block51 : (mkBits fieldPoly s31)^3 = mkBits fieldPoly 1 :=
  append_bits (mu:=reciprocalPoly) (b:=126) (prior:=0) (w:=20) (e:=3)
    (start_pow fieldPoly s31) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose52 : (mkBits fieldPoly s1)^28356863910078205288614550619314017621 = mkBits fieldPoly 1 :=
  times_exponents (u:=9452287970026068429538183539771339207) (v:=3) compose50 block51
lemma one0 : (mkBits fieldPoly s1)^28356863910078205288614550619314017621 = 1 := compose52.trans (mkBits_one _)
end Row6_2
open Row6_2 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_6_2 : 28356863910078205288614550619314017621 ∣ a 1365 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 1365 28356863910078205288614550619314017621 [3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_19, BartholdiPrimes.p_43, BartholdiPrimes.p_73, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_5419, BartholdiPrimes.p_92737, BartholdiPrimes.p_649657, BartholdiPrimes.p_77158673929]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut3⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut3⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut19⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut43⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut73⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut127⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut337⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut5419⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut92737⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut649657⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut77158673929⟩

namespace Row6_3
abbrev fieldPoly : ℕ := 0x20c2e8fb32c7c7cba64839bd242ce4e8a38e93a0ea1f636b
abbrev reciprocalPoly : ℕ := 0x20c067debdf817f642cd97eeacdb8ef4c129290aa777aa54
abbrev s1 : ℕ := 0x159686aea1c7167e4bd144c71887ec6a7028a105932bc747
abbrev s2 : ℕ := 0x159686aea1c7167e4bd144c71887ec6a7028a105932bc746
set_option maxRecDepth 32000 in
lemma block0 : (mkBits fieldPoly s1)^37449 = mkBits fieldPoly s2 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=37449)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
lemma root0 : (mkBits fieldPoly s1)^37449 + mkBits fieldPoly s1 + 1 = 0 := by
  rw [block0]
  exact zero_from_xor (show s2 ^^^ s1 ^^^ 1 = 0 by decide)
set_option maxRecDepth 32000 in
lemma block1 : (mkBits fieldPoly s1)^1 = mkBits fieldPoly s1 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=1)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
abbrev s3 : ℕ := 0x16795c2ea8d638b103e4a28cd8f2afb5ae59a9ea028477ef
set_option maxRecDepth 32000 in
lemma block2 : (mkBits fieldPoly s1)^6117 = mkBits fieldPoly s3 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=6117)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
abbrev s4 : ℕ := 0x66831d8229b92094bc37273de841b1a35a7e88096f20114
set_option maxRecDepth 32000 in
lemma block3 : (mkBits fieldPoly s1)^6414822052 = mkBits fieldPoly s4 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=6117) (w:=20) (e:=682660)
    block2 (by decide) (by decide +kernel)
abbrev s5 : ℕ := 0x1623a922dfef0797a6ab12143962c326e9046d27eee3d9ec
set_option maxRecDepth 32000 in
lemma block4 : (mkBits fieldPoly s1)^6726428448449393 = mkBits fieldPoly s5 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=6414822052) (w:=20) (e:=451441)
    block3 (by decide) (by decide +kernel)
abbrev s6 : ℕ := 0x70b874e8a47d7285e3fcd0c57b27635eb58202a9c3bd230
set_option maxRecDepth 32000 in
lemma block5 : (mkBits fieldPoly s1)^7053171436761271470794 = mkBits fieldPoly s6 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=6726428448449393) (w:=20) (e:=756426)
    block4 (by decide) (by decide +kernel)
abbrev s7 : ℕ := 0x81b1ffb74e6b9a3200e4cdf77cbeceb713bf3feb25f17f6
set_option maxRecDepth 32000 in
lemma block6 : (mkBits fieldPoly s1)^7395786292473386993759480263 = mkBits fieldPoly s7 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=7053171436761271470794) (w:=20) (e:=190919)
    block5 (by decide) (by decide +kernel)
abbrev s8 : ℕ := 0x3838d4447b9ec42b62487f4771ec4a2fff37c8640a26412
set_option maxRecDepth 32000 in
lemma block7 : (mkBits fieldPoly s7)^73 = mkBits fieldPoly s8 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=73)
    (start_pow fieldPoly s7) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose8 : (mkBits fieldPoly s1)^539892399350557250544442059199 = mkBits fieldPoly s8 :=
  times_exponents (u:=7395786292473386993759480263) (v:=73) block6 block7
lemma cut207617485544258392970753527 : (mkBits fieldPoly s1)^539892399350557250544442059199 ≠ 1 := by
  rw [compose8]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s9 : ℕ := 0xb15c6627593d640a5ca396de955c473327eed15e6da830e
set_option maxRecDepth 32000 in
lemma block9 : (mkBits fieldPoly s7)^171 = mkBits fieldPoly s9 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=171)
    (start_pow fieldPoly s7) (by decide) (by decide +kernel)
abbrev s10 : ℕ := 0xe2655b4eb4b8523d1e6dfa164127e72f68647aeb3375b67
set_option maxRecDepth 32000 in
lemma block10 : (mkBits fieldPoly s7)^180079463 = mkBits fieldPoly s10 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=171) (w:=20) (e:=772967)
    block9 (by decide) (by decide +kernel)
abbrev s11 : ℕ := 0xd3199f02a4f1bb718177b94c77e9d0d8e1f75b648eb7f97
set_option maxRecDepth 32000 in
lemma block11 : (mkBits fieldPoly s7)^188827003097920 = mkBits fieldPoly s11 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=180079463) (w:=20) (e:=103232)
    block10 (by decide) (by decide +kernel)
abbrev s12 : ℕ := 0x1efc43204291bb6ea8219b7ce140bf6ffeb0024478bfa34e
set_option maxRecDepth 32000 in
lemma block12 : (mkBits fieldPoly s7)^197999463600405114145 = mkBits fieldPoly s12 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=188827003097920) (w:=20) (e:=552225)
    block11 (by decide) (by decide +kernel)
abbrev s13 : ℕ := 0xded30e024c559036ba87fe7583d9b9ffcdf832812e40a0d
set_option maxRecDepth 32000 in
lemma block13 : (mkBits fieldPoly s7)^207617485544258392970753527 = mkBits fieldPoly s13 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=197999463600405114145) (w:=20) (e:=1046007)
    block12 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose14 : (mkBits fieldPoly s1)^1535494553666017799372746923485241295524059550994137601 = mkBits fieldPoly s13 :=
  times_exponents (u:=7395786292473386993759480263) (v:=207617485544258392970753527) block6 block13
lemma cut73 : (mkBits fieldPoly s1)^1535494553666017799372746923485241295524059550994137601 ≠ 1 := by
  rw [compose14]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s14 : ℕ := 0xb0bb0a5142e513b8917a69bfc799a3b429847a66a88101d
set_option maxRecDepth 32000 in
lemma block15 : (mkBits fieldPoly s1)^12536 = mkBits fieldPoly s14 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=12536)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
abbrev s15 : ℕ := 0x13e5963ee1805358060566d76440ba50d2a3ee91a62e1671
set_option maxRecDepth 32000 in
lemma block16 : (mkBits fieldPoly s1)^13145800806 = mkBits fieldPoly s15 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=12536) (w:=20) (e:=852070)
    block15 (by decide) (by decide +kernel)
abbrev s16 : ℕ := 0x1294c75128d56982f05dae11f67d1a0b978d5e7b1b8489cd
set_option maxRecDepth 32000 in
lemma block17 : (mkBits fieldPoly s1)^13784371226148198 = mkBits fieldPoly s16 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=13145800806) (w:=20) (e:=195942)
    block16 (by decide) (by decide +kernel)
abbrev s17 : ℕ := 0xfe558540fb8cf0efc71bf919b2d58466b970ff53ebe751a
set_option maxRecDepth 32000 in
lemma block18 : (mkBits fieldPoly s1)^14453960842829573332657 = mkBits fieldPoly s17 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=13784371226148198) (w:=20) (e:=466609)
    block17 (by decide) (by decide +kernel)
abbrev s18 : ℕ := 0x17beab3c5293c7cf6b44fddea689f023d5b39d6aa00a14c1
set_option maxRecDepth 32000 in
lemma block19 : (mkBits fieldPoly s1)^15156076444730862686865007471 = mkBits fieldPoly s18 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=14453960842829573332657) (w:=20) (e:=861039)
    block18 (by decide) (by decide +kernel)
abbrev s19 : ℕ := 0x4eb091684416a348ea95aa8252b0c84c001110f47f6c79e
set_option maxRecDepth 32000 in
lemma block20 : (mkBits fieldPoly s18)^137 = mkBits fieldPoly s19 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=137)
    (start_pow fieldPoly s18) (by decide) (by decide +kernel)
abbrev s20 : ℕ := 0x129c79cf2dcb02a30d9866d3dacc5bfc01bfb78c9528e642
set_option maxRecDepth 32000 in
lemma block21 : (mkBits fieldPoly s18)^144668823 = mkBits fieldPoly s20 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=137) (w:=20) (e:=1013911)
    block20 (by decide) (by decide +kernel)
abbrev s21 : ℕ := 0x170375786d8b704c6cecbbc99094bd72aabf2f8d1c5c31e6
set_option maxRecDepth 32000 in
lemma block22 : (mkBits fieldPoly s18)^151696256238961 = mkBits fieldPoly s21 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=144668823) (w:=20) (e:=492913)
    block21 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose23 : (mkBits fieldPoly s1)^2299120055937173980556853689278677626277631 = mkBits fieldPoly s21 :=
  times_exponents (u:=15156076444730862686865007471) (v:=151696256238961) block19 block22
abbrev s22 : ℕ := 0x11f6dd53e223374da7cbbd4b34f3fa77d58a1e6b846a0a7e
set_option maxRecDepth 32000 in
lemma block24 : (mkBits fieldPoly s21)^29 = mkBits fieldPoly s22 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=29)
    (start_pow fieldPoly s21) (by decide) (by decide +kernel)
abbrev s23 : ℕ := 0x1b5de54d8805e1eb029d59ad847bd245d3728ee83d0c86f2
set_option maxRecDepth 32000 in
lemma block25 : (mkBits fieldPoly s21)^31252369 = mkBits fieldPoly s23 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=29) (w:=20) (e:=843665)
    block24 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose26 : (mkBits fieldPoly s1)^71852948363449202057561616976348577008472620457839 = mkBits fieldPoly s23 :=
  times_exponents (u:=2299120055937173980556853689278677626277631) (v:=31252369) compose23 block25
lemma cut1560007 : (mkBits fieldPoly s1)^71852948363449202057561616976348577008472620457839 ≠ 1 := by
  rw [compose26]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
set_option maxRecDepth 32000 in
lemma block27 : (mkBits fieldPoly s21)^1 = mkBits fieldPoly s21 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=1)
    (start_pow fieldPoly s21) (by decide) (by decide +kernel)
abbrev s24 : ℕ := 0x1997fa0b315523ecad51878f2ec775b277201e1d9852a35d
set_option maxRecDepth 32000 in
lemma block28 : (mkBits fieldPoly s21)^1560007 = mkBits fieldPoly s24 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=1) (w:=20) (e:=511431)
    block27 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose29 : (mkBits fieldPoly s1)^3586643381102382969886555653250562047736488303417 = mkBits fieldPoly s24 :=
  times_exponents (u:=2299120055937173980556853689278677626277631) (v:=1560007) compose23 block28
abbrev s25 : ℕ := 0x119f5485ea048a31f181f1a7cadf66f339837fe8c33fb88a
set_option maxRecDepth 32000 in
lemma block30 : (mkBits fieldPoly s24)^337 = mkBits fieldPoly s25 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=337)
    (start_pow fieldPoly s24) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose31 : (mkBits fieldPoly s1)^1208698819431503060851769255145439410087196558251529 = mkBits fieldPoly s25 :=
  times_exponents (u:=3586643381102382969886555653250562047736488303417) (v:=337) compose29 block30
lemma cut92737 : (mkBits fieldPoly s1)^1208698819431503060851769255145439410087196558251529 ≠ 1 := by
  rw [compose31]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s26 : ℕ := 0x15a99635d408ad24d7228bb236b0a990a58c41374af8706d
set_option maxRecDepth 32000 in
lemma block32 : (mkBits fieldPoly s24)^92737 = mkBits fieldPoly s26 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=92737)
    (start_pow fieldPoly s24) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose33 : (mkBits fieldPoly s1)^332614547233291689478369511615497372620938715793982329 = mkBits fieldPoly s26 :=
  times_exponents (u:=3586643381102382969886555653250562047736488303417) (v:=92737) compose29 block32
lemma cut337 : (mkBits fieldPoly s1)^332614547233291689478369511615497372620938715793982329 ≠ 1 := by
  rw [compose33]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s27 : ℕ := 0x9fec20e3b5ccc591e3b1fd17f8e00c3505d6cbe313f088a
set_option maxRecDepth 32000 in
lemma block34 : (mkBits fieldPoly s18)^44 = mkBits fieldPoly s27 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=44)
    (start_pow fieldPoly s18) (by decide) (by decide +kernel)
abbrev s28 : ℕ := 0x25ac7c164e2beb815b827036520e0b57dc0241f7002111c
set_option maxRecDepth 32000 in
lemma block35 : (mkBits fieldPoly s18)^46495355 = mkBits fieldPoly s28 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=44) (w:=20) (e:=358011)
    block34 (by decide) (by decide +kernel)
abbrev s29 : ℕ := 0xefea428ddccc3a3b57eda02d8b6c8ad564282db1ae25b71
set_option maxRecDepth 32000 in
lemma block36 : (mkBits fieldPoly s18)^48753914406583 = mkBits fieldPoly s29 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=46495355) (w:=20) (e:=1042103)
    block35 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose37 : (mkBits fieldPoly s1)^738918053726037261709233847664126826581593 = mkBits fieldPoly s29 :=
  times_exponents (u:=15156076444730862686865007471) (v:=48753914406583) block19 block36
abbrev s30 : ℕ := 0x232a95b62f2c11c6051689df188aed1d23e6868183faea6
set_option maxRecDepth 32000 in
lemma block38 : (mkBits fieldPoly s29)^31 = mkBits fieldPoly s30 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=31)
    (start_pow fieldPoly s29) (by decide) (by decide +kernel)
abbrev s31 : ℕ := 0x560d96235e52724fe1ab83e2911c9a0dc0d4e9853e23179
set_option maxRecDepth 32000 in
lemma block39 : (mkBits fieldPoly s29)^33357439 = mkBits fieldPoly s31 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=31) (w:=20) (e:=851583)
    block38 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose40 : (mkBits fieldPoly s1)^24648413903165010669192803810191403105959067020327 = mkBits fieldPoly s31 :=
  times_exponents (u:=738918053726037261709233847664126826581593) (v:=33357439) compose37 block39
abbrev s32 : ℕ := 0x1cb809c9ec1fa2a3e211dbac76368e5250f7d6c42151db7f
set_option maxRecDepth 32000 in
lemma block41 : (mkBits fieldPoly s31)^7 = mkBits fieldPoly s32 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s31) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose42 : (mkBits fieldPoly s1)^172538897322155074684349626671339821741713469142289 = mkBits fieldPoly s32 :=
  times_exponents (u:=24648413903165010669192803810191403105959067020327) (v:=7) compose40 block41
lemma cut649657 : (mkBits fieldPoly s1)^172538897322155074684349626671339821741713469142289 ≠ 1 := by
  rw [compose42]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s33 : ℕ := 0x10beebbf727649ebc30e1869f2844f4455023c419a02b5f5
set_option maxRecDepth 32000 in
lemma block43 : (mkBits fieldPoly s31)^649657 = mkBits fieldPoly s33 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=649657)
    (start_pow fieldPoly s31) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose44 : (mkBits fieldPoly s1)^16013014631088471336315789344917516367608049603224577839 = mkBits fieldPoly s33 :=
  times_exponents (u:=24648413903165010669192803810191403105959067020327) (v:=649657) compose40 block43
lemma cut7 : (mkBits fieldPoly s1)^16013014631088471336315789344917516367608049603224577839 ≠ 1 := by
  rw [compose44]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s34 : ℕ := 0xb6b70ad744360ab5c3c528339103519ce684ff04e51410c
set_option maxRecDepth 32000 in
lemma block45 : (mkBits fieldPoly s29)^4 = mkBits fieldPoly s34 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=4)
    (start_pow fieldPoly s29) (by decide) (by decide +kernel)
abbrev s35 : ℕ := 0x1bd33f140faf71c1a4167910e5da9ba81e1c1e1c99fd9ab0
set_option maxRecDepth 32000 in
lemma block46 : (mkBits fieldPoly s29)^4547599 = mkBits fieldPoly s35 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=4) (w:=20) (e:=353295)
    block45 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose47 : (mkBits fieldPoly s1)^3360303002206473325311650136403535492435625745207 = mkBits fieldPoly s35 :=
  times_exponents (u:=738918053726037261709233847664126826581593) (v:=4547599) compose37 block46
abbrev s36 : ℕ := 0x1c36c895dc281d8a8c4ff22632c5c6fc5344ed6929be5d03
set_option maxRecDepth 32000 in
lemma block48 : (mkBits fieldPoly s35)^127 = mkBits fieldPoly s36 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=127)
    (start_pow fieldPoly s35) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose49 : (mkBits fieldPoly s1)^426758481280222112314579567323249007539324469641289 = mkBits fieldPoly s36 :=
  times_exponents (u:=3360303002206473325311650136403535492435625745207) (v:=127) compose47 block48
lemma cut262657 : (mkBits fieldPoly s1)^426758481280222112314579567323249007539324469641289 ≠ 1 := by
  rw [compose49]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s37 : ℕ := 0x101caec57813dec82087fe206a707d2036aacfcdf7f52b20
set_option maxRecDepth 32000 in
lemma block50 : (mkBits fieldPoly s35)^262657 = mkBits fieldPoly s37 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=262657)
    (start_pow fieldPoly s35) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose51 : (mkBits fieldPoly s1)^882607105650545664206382089877343421836664151358834999 = mkBits fieldPoly s37 :=
  times_exponents (u:=3360303002206473325311650136403535492435625745207) (v:=262657) compose47 block50
lemma cut127 : (mkBits fieldPoly s1)^882607105650545664206382089877343421836664151358834999 ≠ 1 := by
  rw [compose51]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
set_option maxRecDepth 32000 in
lemma block52 : (mkBits fieldPoly s33)^7 = mkBits fieldPoly 1 :=
  append_bits (mu:=reciprocalPoly) (b:=189) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s33) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose53 : (mkBits fieldPoly s1)^112091102417619299354210525414422614573256347222572044873 = mkBits fieldPoly 1 :=
  times_exponents (u:=16013014631088471336315789344917516367608049603224577839) (v:=7) compose44 block52
lemma one0 : (mkBits fieldPoly s1)^112091102417619299354210525414422614573256347222572044873 = 1 := compose53.trans (mkBits_one _)
end Row6_3
open Row6_3 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_6_3 : 112091102417619299354210525414422614573256347222572044873 ∣ a 37449 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 37449 112091102417619299354210525414422614573256347222572044873 [7, 73, 127, 337, 92737, 262657, 649657, 1560007, 207617485544258392970753527] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_73, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_92737, BartholdiPrimes.p_262657, BartholdiPrimes.p_649657, BartholdiPrimes.p_1560007, BartholdiPrimes.p_207617485544258392970753527]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut73⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut127⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut337⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut92737⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut262657⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut649657⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut1560007⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut207617485544258392970753527⟩

namespace Row6_4
abbrev fieldPoly : ℕ := 0x135e35f05e35e31326af6bd5ae7df01c4c7dc7906e8be99998b68ff7944e08d9
abbrev reciprocalPoly : ℕ := 0x130013127c13017c35002737a4344e918a005e49d54d49e01200b9cc83c1ee19
abbrev s1 : ℕ := 0x3f345077a5b89f70fa65ae5c4e35e00d7e4c17f6394a91b0ab60c1f6cefd07c
set_option maxRecDepth 32000 in
lemma block0 : (mkBits fieldPoly s1)^1 = mkBits fieldPoly s1 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=1)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
abbrev s2 : ℕ := 0x3f345077a5b89f70fa65ae5c4e35e00d7e4c17f6394a91b0ab60c1f6cefd07d
set_option maxRecDepth 32000 in
lemma block1 : (mkBits fieldPoly s1)^1118481 = mkBits fieldPoly s2 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1) (w:=20) (e:=69905)
    block0 (by decide) (by decide +kernel)
lemma root0 : (mkBits fieldPoly s1)^1118481 + mkBits fieldPoly s1 + 1 = 0 := by
  rw [block1]
  exact zero_from_xor (show s2 ^^^ s1 ^^^ 1 = 0 by decide)
abbrev s3 : ℕ := 0x3ae962ee766fc50ec6c578bec7b3719ea4d59da59bb325e4838e047fd32c77
set_option maxRecDepth 32000 in
lemma block2 : (mkBits fieldPoly s1)^1827 = mkBits fieldPoly s3 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=1827)
    (start_pow fieldPoly s1) (by decide) (by decide +kernel)
abbrev s4 : ℕ := 0x90c4daaf2dc1fb26127f307a35995e7db45500a02a4f12ac113fc171695bb88
set_option maxRecDepth 32000 in
lemma block3 : (mkBits fieldPoly s3)^947677 = mkBits fieldPoly s4 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=947677)
    (start_pow fieldPoly s3) (by decide) (by decide +kernel)
abbrev s5 : ℕ := 0xd77028dda47e1f912b588f4bc907dd3ad66b2496d3d371c7172a80a25e5d0fc
set_option maxRecDepth 32000 in
lemma block4 : (mkBits fieldPoly s3)^993712024751 = mkBits fieldPoly s5 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=947677) (w:=20) (e:=666799)
    block3 (by decide) (by decide +kernel)
abbrev s6 : ℕ := 0xbdeb948a85439fffd71f69595dab45d494c6086a442557e615d3ef259e2528
set_option maxRecDepth 32000 in
lemma block5 : (mkBits fieldPoly s3)^1041982580065994554 = mkBits fieldPoly s6 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=993712024751) (w:=20) (e:=689978)
    block4 (by decide) (by decide +kernel)
abbrev s7 : ℕ := 0x411f69343568951403ce092818e77f42aa5a9f84d4fbe5d4baf26147caa464c
set_option maxRecDepth 32000 in
lemma block6 : (mkBits fieldPoly s3)^1092597925875280306435383 = mkBits fieldPoly s7 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1041982580065994554) (w:=20) (e:=980279)
    block5 (by decide) (by decide +kernel)
abbrev s8 : ℕ := 0xda321ce2ff5fcb78d8c9c371165294da3cc168831d8da8d9e33f75249d0446e
set_option maxRecDepth 32000 in
lemma block7 : (mkBits fieldPoly s3)^1145671962722597922600788821933 = mkBits fieldPoly s8 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1092597925875280306435383) (w:=20) (e:=657325)
    block6 (by decide) (by decide +kernel)
abbrev s9 : ℕ := 0xe57408c312f069e8e5dbb5557a74425847f6a9f1e40ef8a0cbfb752e9a745d9
set_option maxRecDepth 32000 in
lemma block8 : (mkBits fieldPoly s3)^1201324123983810839289044739747562801 = mkBits fieldPoly s9 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1145671962722597922600788821933) (w:=20) (e:=345393)
    block7 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose9 : (mkBits fieldPoly s1)^2194819174518422403381084739518797237427 = mkBits fieldPoly s9 :=
  times_exponents (u:=1827) (v:=1201324123983810839289044739747562801) block2 block8
abbrev s10 : ℕ := 0xa1c20a34d94a78e6613100012128e1b4dcba509a860a0c729104fd088804212
set_option maxRecDepth 32000 in
lemma block10 : (mkBits fieldPoly s9)^281788 = mkBits fieldPoly s10 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=281788)
    (start_pow fieldPoly s9) (by decide) (by decide +kernel)
abbrev s11 : ℕ := 0xdde42be1904f649fade69ee904a1f990881b53406304b34b04df19d0949b323
set_option maxRecDepth 32000 in
lemma block11 : (mkBits fieldPoly s9)^295476274782 = mkBits fieldPoly s11 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=281788) (w:=20) (e:=140894)
    block10 (by decide) (by decide +kernel)
abbrev s12 : ℕ := 0xe39fe3108e2a89a621e4f2559136166287c6c2eeccb19a3efc2c861cc01ecf2
set_option maxRecDepth 32000 in
lemma block12 : (mkBits fieldPoly s9)^309829330305880879 = mkBits fieldPoly s12 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=295476274782) (w:=20) (e:=70447)
    block11 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose13 : (mkBits fieldPoly s1)^680019354983549104244300665957832242575354069916942458333 = mkBits fieldPoly s12 :=
  times_exponents (u:=2194819174518422403381084739518797237427) (v:=309829330305880879) compose9 block12
abbrev s13 : ℕ := 0xa179cee2fbe4eb32e1733c94cf55dabfbb4dd7e49ed2fe3a242da26a75e7e17
set_option maxRecDepth 32000 in
lemma block14 : (mkBits fieldPoly s12)^5 = mkBits fieldPoly s13 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=5)
    (start_pow fieldPoly s12) (by decide) (by decide +kernel)
abbrev s14 : ℕ := 0x89c8ca66e473bc497e83a52ee17f9f42ad426692bf0b0310704d6a947e85f8c
set_option maxRecDepth 32000 in
lemma block15 : (mkBits fieldPoly s12)^5974649 = mkBits fieldPoly s14 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=5) (w:=20) (e:=731769)
    block14 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose16 : (mkBits fieldPoly s1)^4062876959233106672124106729564296450270596618475190341736800117 = mkBits fieldPoly s14 :=
  times_exponents (u:=680019354983549104244300665957832242575354069916942458333) (v:=5974649) compose13 block15
lemma cut118750098349 : (mkBits fieldPoly s1)^4062876959233106672124106729564296450270596618475190341736800117 ≠ 1 := by
  rw [compose16]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s15 : ℕ := 0xe2a5d2dff852763b9664d30a36782efbf6411c87cdb1b8e300d881a8513d769
set_option maxRecDepth 32000 in
lemma block17 : (mkBits fieldPoly s12)^113248 = mkBits fieldPoly s15 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=113248)
    (start_pow fieldPoly s12) (by decide) (by decide +kernel)
abbrev s16 : ℕ := 0xa0e47aedcc7f1363d8e34523708b6788e8ea2b8ffe32b273ec83d4732c57ee5
set_option maxRecDepth 32000 in
lemma block18 : (mkBits fieldPoly s12)^118750098349 = mkBits fieldPoly s16 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=113248) (w:=20) (e:=963501)
    block17 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose19 : (mkBits fieldPoly s1)^80752365283519999406081557405218775092666520846134339188417584592217 = mkBits fieldPoly s16 :=
  times_exponents (u:=680019354983549104244300665957832242575354069916942458333) (v:=118750098349) compose13 block18
abbrev s17 : ℕ := 0xe2b28fb532b389429f0cdc89c75c2eeadecf016b1e27a240097fb1c9f18c829
set_option maxRecDepth 32000 in
lemma block20 : (mkBits fieldPoly s16)^4181 = mkBits fieldPoly s17 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=4181)
    (start_pow fieldPoly s16) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose21 : (mkBits fieldPoly s1)^337625639250397117516826991511219698662438723657687672146773921180059277 = mkBits fieldPoly s17 :=
  times_exponents (u:=80752365283519999406081557405218775092666520846134339188417584592217) (v:=4181) compose19 block20
lemma cut1429 : (mkBits fieldPoly s1)^337625639250397117516826991511219698662438723657687672146773921180059277 ≠ 1 := by
  rw [compose21]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s18 : ℕ := 0x472473dd0f63d0faf9e07d1ad94d1fccdd683485e7b572ae20e6b398c46c104
set_option maxRecDepth 32000 in
lemma block22 : (mkBits fieldPoly s16)^1429 = mkBits fieldPoly s18 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=1429)
    (start_pow fieldPoly s16) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose23 : (mkBits fieldPoly s1)^115395129990150079151290545532057629607420458289125970700248728382278093 = mkBits fieldPoly s18 :=
  times_exponents (u:=80752365283519999406081557405218775092666520846134339188417584592217) (v:=1429) compose19 block22
abbrev s19 : ℕ := 0x3df396e2a1866a81ff511ec1522c5734d0c78de6783cbd100dab7e449e85c98
set_option maxRecDepth 32000 in
lemma block24 : (mkBits fieldPoly s18)^37 = mkBits fieldPoly s19 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=37)
    (start_pow fieldPoly s18) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose25 : (mkBits fieldPoly s1)^4269619809635552928597750184686132295474556956697660915909202950144289441 = mkBits fieldPoly s19 :=
  times_exponents (u:=115395129990150079151290545532057629607420458289125970700248728382278093) (v:=37) compose23 block24
lemma cut113 : (mkBits fieldPoly s1)^4269619809635552928597750184686132295474556956697660915909202950144289441 ≠ 1 := by
  rw [compose25]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s20 : ℕ := 0x5b95f1e248be13228a434ae8ed084481382f6c457cdcaca26472090d67a466c
set_option maxRecDepth 32000 in
lemma block26 : (mkBits fieldPoly s18)^113 = mkBits fieldPoly s20 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=113)
    (start_pow fieldPoly s18) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose27 : (mkBits fieldPoly s1)^13039649688886958944095831645122512145638511786671234689128106307197424509 = mkBits fieldPoly s20 :=
  times_exponents (u:=115395129990150079151290545532057629607420458289125970700248728382278093) (v:=113) compose23 block26
lemma cut37 : (mkBits fieldPoly s1)^13039649688886958944095831645122512145638511786671234689128106307197424509 ≠ 1 := by
  rw [compose27]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s21 : ℕ := 0xd5909fcac7472bd63da2f6486a304e5c33a9a2b07796bf5e4474239018f53b6
set_option maxRecDepth 32000 in
lemma block28 : (mkBits fieldPoly s9)^645277 = mkBits fieldPoly s21 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=645277)
    (start_pow fieldPoly s9) (by decide) (by decide +kernel)
abbrev s22 : ℕ := 0x49399253e6fee59a0ba24682304999f571574caaa67c129395d490f7a9ae9bf
set_option maxRecDepth 32000 in
lemma block29 : (mkBits fieldPoly s9)^676622539854 = mkBits fieldPoly s22 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=645277) (w:=20) (e:=564302)
    block28 (by decide) (by decide +kernel)
abbrev s23 : ℕ := 0x2497e3e4a6f0b5319e2d6047b0c9076af05157e031abdaa8cad2b25e6a436cb
set_option maxRecDepth 32000 in
lemma block30 : (mkBits fieldPoly s9)^709490156350754501 = mkBits fieldPoly s23 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=676622539854) (w:=20) (e:=806597)
    block29 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose31 : (mkBits fieldPoly s1)^1557202599290709440192181904695563907563081973745885908927 = mkBits fieldPoly s23 :=
  times_exponents (u:=2194819174518422403381084739518797237427) (v:=709490156350754501) compose9 block30
abbrev s24 : ℕ := 0x48d65099842267b5761bc16c82b260c7e216c395aecc60c39b2c38ab72a0b5
set_option maxRecDepth 32000 in
lemma block32 : (mkBits fieldPoly s23)^479 = mkBits fieldPoly s24 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=479)
    (start_pow fieldPoly s23) (by decide) (by decide +kernel)
abbrev s25 : ℕ := 0x97ac1a3d7f6a4791bb4a37828b01a35ce51d5f6613c6b40e044498cc7a93a2a
set_option maxRecDepth 32000 in
lemma block33 : (mkBits fieldPoly s23)^502541803 = mkBits fieldPoly s25 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=479) (w:=20) (e:=273899)
    block32 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose34 : (mkBits fieldPoly s1)^782559401883839643223299760889682852208476551323056168504468375381 = mkBits fieldPoly s25 :=
  times_exponents (u:=1557202599290709440192181904695563907563081973745885908927) (v:=502541803) compose31 block33
abbrev s26 : ℕ := 0x13127c005e48c3127d121449d14b22015a4bdc167e1e5c4add5c581e1230e0
set_option maxRecDepth 32000 in
lemma block35 : (mkBits fieldPoly s25)^949 = mkBits fieldPoly s26 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=949)
    (start_pow fieldPoly s25) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose36 : (mkBits fieldPoly s1)^742648872387763821418911473084309026745844247205580303910740488236569 = mkBits fieldPoly s26 :=
  times_exponents (u:=782559401883839643223299760889682852208476551323056168504468375381) (v:=949) compose34 block35
lemma cut649657 : (mkBits fieldPoly s1)^742648872387763821418911473084309026745844247205580303910740488236569 ≠ 1 := by
  rw [compose36]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s27 : ℕ := 0x230325015b63a290d253176ceba523afb8691e273702c7d4e5143b3bc5886bc
set_option maxRecDepth 32000 in
lemma block37 : (mkBits fieldPoly s25)^649657 = mkBits fieldPoly s27 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=649657)
    (start_pow fieldPoly s25) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose38 : (mkBits fieldPoly s1)^508395193349649611097519252760308692717202250902882701262107411344894317 = mkBits fieldPoly s27 :=
  times_exponents (u:=782559401883839643223299760889682852208476551323056168504468375381) (v:=649657) compose34 block37
abbrev s28 : ℕ := 0x1171170044f57bd022f31bd099ff35b044e56a81070105b0898e02424e44279
set_option maxRecDepth 32000 in
lemma block39 : (mkBits fieldPoly s27)^13 = mkBits fieldPoly s28 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=13)
    (start_pow fieldPoly s27) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose40 : (mkBits fieldPoly s1)^6609137513545444944267750285884013005323629261737475116407396347483626121 = mkBits fieldPoly s28 :=
  times_exponents (u:=508395193349649611097519252760308692717202250902882701262107411344894317) (v:=13) compose38 block39
lemma cut73 : (mkBits fieldPoly s1)^6609137513545444944267750285884013005323629261737475116407396347483626121 ≠ 1 := by
  rw [compose40]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s29 : ℕ := 0x25c3d6d16085fd977148214e3756e0b9c83a64e746e987a1e384e1fec8e00ea
set_option maxRecDepth 32000 in
lemma block41 : (mkBits fieldPoly s27)^73 = mkBits fieldPoly s29 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=73)
    (start_pow fieldPoly s27) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose42 : (mkBits fieldPoly s1)^37112849114524421610118905451502534568355764315910437192133841028177285141 = mkBits fieldPoly s29 :=
  times_exponents (u:=508395193349649611097519252760308692717202250902882701262107411344894317) (v:=73) compose38 block41
lemma cut13 : (mkBits fieldPoly s1)^37112849114524421610118905451502534568355764315910437192133841028177285141 ≠ 1 := by
  rw [compose42]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s30 : ℕ := 0x86614534bb22e3a34d590c86d75d64d55e7ffab10f70612f5fab907678a3a0f
set_option maxRecDepth 32000 in
lemma block43 : (mkBits fieldPoly s23)^587 = mkBits fieldPoly s30 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=587)
    (start_pow fieldPoly s23) (by decide) (by decide +kernel)
abbrev s31 : ℕ := 0x17a6e3e684c081d11d284a79a0b07b57d184e144594f568a5f6def5f9586058
set_option maxRecDepth 32000 in
lemma block44 : (mkBits fieldPoly s23)^616524493 = mkBits fieldPoly s31 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=587) (w:=20) (e:=1010381)
    block43 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose45 : (mkBits fieldPoly s1)^960053543025986797224798771356206857459427979381121620837062849011 = mkBits fieldPoly s31 :=
  times_exponents (u:=1557202599290709440192181904695563907563081973745885908927) (v:=616524493) compose31 block44
abbrev s32 : ℕ := 0x10010125e24f40106117721bb0f9e001700675a6bb4f716766007fab5c0cf
set_option maxRecDepth 32000 in
lemma block46 : (mkBits fieldPoly s31)^5419 = mkBits fieldPoly s32 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=5419)
    (start_pow fieldPoly s31) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose47 : (mkBits fieldPoly s1)^5202530149657822454161184541979284960572640220266298063316043578790609 = mkBits fieldPoly s32 :=
  times_exponents (u:=960053543025986797224798771356206857459427979381121620837062849011) (v:=5419) compose45 block46
lemma cut92737 : (mkBits fieldPoly s1)^5202530149657822454161184541979284960572640220266298063316043578790609 ≠ 1 := by
  rw [compose47]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s33 : ℕ := 0x60c67da61c401330d62cb32abbccbd5195889fe83c9249b312d7590be90d39b
set_option maxRecDepth 32000 in
lemma block48 : (mkBits fieldPoly s31)^92737 = mkBits fieldPoly s33 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=92737)
    (start_pow fieldPoly s31) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose49 : (mkBits fieldPoly s1)^89032485419600937614236163659260555340214972523867075751566697428733107 = mkBits fieldPoly s33 :=
  times_exponents (u:=960053543025986797224798771356206857459427979381121620837062849011) (v:=92737) compose45 block48
lemma cut5419 : (mkBits fieldPoly s1)^89032485419600937614236163659260555340214972523867075751566697428733107 ≠ 1 := by
  rw [compose49]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s34 : ℕ := 0xe1ff1ea26fec84c9155cd4654139ed28130192196fba0c54af9dd1e854a5b07
set_option maxRecDepth 32000 in
lemma block50 : (mkBits fieldPoly s3)^173408 = mkBits fieldPoly s34 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=173408)
    (start_pow fieldPoly s3) (by decide) (by decide +kernel)
abbrev s35 : ℕ := 0x8465659245d1d72552b5e07cb932dcb3ac17559c252b186d47666615f5dca13
set_option maxRecDepth 32000 in
lemma block51 : (mkBits fieldPoly s3)^181831553627 = mkBits fieldPoly s35 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=173408) (w:=20) (e:=86619)
    block50 (by decide) (by decide +kernel)
abbrev s36 : ℕ := 0x2b003a3b4e5df89e6c90eede5c6ef35371a11252fe95a44ffe9642f47a425db
set_option maxRecDepth 32000 in
lemma block52 : (mkBits fieldPoly s3)^190664203176372525 = mkBits fieldPoly s36 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=181831553627) (w:=20) (e:=387373)
    block51 (by decide) (by decide +kernel)
abbrev s37 : ℕ := 0xc8469e732e22bbbae97c9f177b2e4fdaa27c6bc3e254d1480f5c3eed8f73b49
set_option maxRecDepth 32000 in
lemma block53 : (mkBits fieldPoly s3)^199925907509867997492374 = mkBits fieldPoly s37 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=190664203176372525) (w:=20) (e:=717974)
    block52 (by decide) (by decide +kernel)
abbrev s38 : ℕ := 0x4192cf691944f96c7dfeb006e6d3657e40895a83d80ff2f6c9ef5cb07377f7c
set_option maxRecDepth 32000 in
lemma block54 : (mkBits fieldPoly s3)^209637508393067345338564442710 = mkBits fieldPoly s38 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=199925907509867997492374) (w:=20) (e:=883286)
    block53 (by decide) (by decide +kernel)
abbrev s39 : ℕ := 0xb14aa22d494caa03c181973c1c02e747bf77361dc2ca7dc7404e3cef1056e42
set_option maxRecDepth 32000 in
lemma block55 : (mkBits fieldPoly s3)^219820860000768984705730549079086379 = mkBits fieldPoly s39 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=209637508393067345338564442710) (w:=20) (e:=5419)
    block54 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose56 : (mkBits fieldPoly s1)^401612711221404935057369713167490814433 = mkBits fieldPoly s39 :=
  times_exponents (u:=1827) (v:=219820860000768984705730549079086379) block2 block55
set_option maxRecDepth 32000 in
lemma block57 : (mkBits fieldPoly s39)^1 = mkBits fieldPoly s39 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=1)
    (start_pow fieldPoly s39) (by decide) (by decide +kernel)
abbrev s40 : ℕ := 0x7517d5b05e0d97615ca3cebe2634c31d4d6c70ea9fd217f5684727041911b79
set_option maxRecDepth 32000 in
lemma block58 : (mkBits fieldPoly s39)^1099196 = mkBits fieldPoly s40 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1) (w:=20) (e:=50620)
    block57 (by decide) (by decide +kernel)
abbrev s41 : ℕ := 0xfcacd949b3764910eaa7fa55dab69b36ae0acb5772532b6a65f3d3f957b0bab
set_option maxRecDepth 32000 in
lemma block59 : (mkBits fieldPoly s39)^1152591499998 = mkBits fieldPoly s41 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1099196) (w:=20) (e:=955102)
    block58 (by decide) (by decide +kernel)
abbrev s42 : ℕ := 0x6b128b7e38cdf5784dc06272b9d71d07a05579e7b7510bff0a77b2aeec83ad
set_option maxRecDepth 32000 in
lemma block60 : (mkBits fieldPoly s39)^1208579784702380131 = mkBits fieldPoly s42 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1152591499998) (w:=20) (e:=477283)
    block59 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose61 : (mkBits fieldPoly s1)^485381004061704741307125483837749835979433845654747230723 = mkBits fieldPoly s42 :=
  times_exponents (u:=401612711221404935057369713167490814433) (v:=1208579784702380131) compose56 block60
abbrev s43 : ℕ := 0x16f6f166f02685a17f29ea7f54a53f17d3534d620ba786bc572afe050caa2be
set_option maxRecDepth 32000 in
lemma block62 : (mkBits fieldPoly s42)^12 = mkBits fieldPoly s43 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=12)
    (start_pow fieldPoly s42) (by decide) (by decide +kernel)
abbrev s44 : ℕ := 0x666725c188fd907199edd3a1ddaa1681998dc4b0897f1ea677d4edea035e21f
set_option maxRecDepth 32000 in
lemma block63 : (mkBits fieldPoly s42)^12882499 = mkBits fieldPoly s44 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=12) (w:=20) (e:=299587)
    block62 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose64 : (mkBits fieldPoly s1)^6252920299443907268184302738414328424255220537213435545041816777 = mkBits fieldPoly s44 :=
  times_exponents (u:=485381004061704741307125483837749835979433845654747230723) (v:=12882499) compose61 block63
lemma cut77158673929 : (mkBits fieldPoly s1)^6252920299443907268184302738414328424255220537213435545041816777 ≠ 1 := by
  rw [compose64]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s45 : ℕ := 0x1278c6126dd3797fb17629cfd986f71474ca6066bc6e0fc2e9c93e48b4b2b5
set_option maxRecDepth 32000 in
lemma block65 : (mkBits fieldPoly s42)^73584 = mkBits fieldPoly s45 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=73584)
    (start_pow fieldPoly s42) (by decide) (by decide +kernel)
abbrev s46 : ℕ := 0x61f0b24187b2aec0a320f7a43029e1060f3b03991f0fd38ca8f374ab415232a
set_option maxRecDepth 32000 in
lemma block66 : (mkBits fieldPoly s42)^77158673929 = mkBits fieldPoly s46 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=73584) (w:=20) (e:=257545)
    block65 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose67 : (mkBits fieldPoly s1)^37451354623727700730389792451723299135410368446901155086271687920667 = mkBits fieldPoly s46 :=
  times_exponents (u:=485381004061704741307125483837749835979433845654747230723) (v:=77158673929) compose61 block66
abbrev s47 : ℕ := 0x134c01175d5601042482062ca1be01174e0901047ab2073a853f1611dc28
set_option maxRecDepth 32000 in
lemma block68 : (mkBits fieldPoly s46)^5461 = mkBits fieldPoly s47 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=5461)
    (start_pow fieldPoly s46) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose69 : (mkBits fieldPoly s1)^204521847600176973688658656578860936578476022088527207926129687734762487 = mkBits fieldPoly s47 :=
  times_exponents (u:=37451354623727700730389792451723299135410368446901155086271687920667) (v:=5461) compose67 block68
abbrev s48 : ℕ := 0x116107717077539033b22d22a40f0fc045952815d1d88c60df8bc92bc04199c
set_option maxRecDepth 32000 in
lemma block70 : (mkBits fieldPoly s47)^7 = mkBits fieldPoly s48 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s47) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose71 : (mkBits fieldPoly s1)^1431652933201238815820610596052026556049332154619690455482907814143337409 = mkBits fieldPoly s48 :=
  times_exponents (u:=204521847600176973688658656578860936578476022088527207926129687734762487) (v:=7) compose69 block70
lemma cut337 : (mkBits fieldPoly s1)^1431652933201238815820610596052026556049332154619690455482907814143337409 ≠ 1 := by
  rw [compose71]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s49 : ℕ := 0x1170000055900131040130165900013047a1313210b122264ca31585f7d
set_option maxRecDepth 32000 in
lemma block72 : (mkBits fieldPoly s47)^337 = mkBits fieldPoly s49 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=337)
    (start_pow fieldPoly s47) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose73 : (mkBits fieldPoly s1)^68923862641259640133077967267076135626946419443833669071105704766614958119 = mkBits fieldPoly s49 :=
  times_exponents (u:=204521847600176973688658656578860936578476022088527207926129687734762487) (v:=337) compose69 block72
lemma cut7 : (mkBits fieldPoly s1)^68923862641259640133077967267076135626946419443833669071105704766614958119 ≠ 1 := by
  rw [compose73]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s50 : ℕ := 0x169108902d559ed05a23ab31878c9547c45a5c89346141c9aa6b617ba25d830
set_option maxRecDepth 32000 in
lemma block74 : (mkBits fieldPoly s46)^2359 = mkBits fieldPoly s50 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=2359)
    (start_pow fieldPoly s46) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose75 : (mkBits fieldPoly s1)^88347745557373646022989520393615262660433059166239824848514911804853453 = mkBits fieldPoly s50 :=
  times_exponents (u:=37451354623727700730389792451723299135410368446901155086271687920667) (v:=2359) compose67 block74
abbrev s51 : ℕ := 0x105114705105458031d21b61c2780f4164f73e35c3b89a628d0ea07e031b6ee
set_option maxRecDepth 32000 in
lemma block76 : (mkBits fieldPoly s50)^43 = mkBits fieldPoly s51 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=43)
    (start_pow fieldPoly s50) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose77 : (mkBits fieldPoly s1)^3798953058967066778988549376925456294398621544148312468486141207608698479 = mkBits fieldPoly s51 :=
  times_exponents (u:=88347745557373646022989520393615262660433059166239824848514911804853453) (v:=43) compose75 block76
lemma cut127 : (mkBits fieldPoly s1)^3798953058967066778988549376925456294398621544148312468486141207608698479 ≠ 1 := by
  rw [compose77]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s52 : ℕ := 0x77670681db3bff00fee9a5c381fe3ae1db5aad063507a5f46e84b9e2d052cee
set_option maxRecDepth 32000 in
lemma block78 : (mkBits fieldPoly s50)^127 = mkBits fieldPoly s52 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=127)
    (start_pow fieldPoly s50) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose79 : (mkBits fieldPoly s1)^11220163685786453044919669089989138357874998514112457755761393799216388531 = mkBits fieldPoly s52 :=
  times_exponents (u:=88347745557373646022989520393615262660433059166239824848514911804853453) (v:=127) compose75 block78
lemma cut43 : (mkBits fieldPoly s1)^11220163685786453044919669089989138357874998514112457755761393799216388531 ≠ 1 := by
  rw [compose79]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s53 : ℕ := 0xe3e8df3cc09684193ca474acae62630ed47b6e896214157316c13ce7cd058b4
set_option maxRecDepth 32000 in
lemma block80 : (mkBits fieldPoly s39)^904034 = mkBits fieldPoly s53 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=904034)
    (start_pow fieldPoly s39) (by decide) (by decide +kernel)
abbrev s54 : ℕ := 0xf46d491ffa8a34d66853e4b739102a8bbf1443d6ce5760814b0522fd053a37c
set_option maxRecDepth 32000 in
lemma block81 : (mkBits fieldPoly s39)^947948970538 = mkBits fieldPoly s54 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=904034) (w:=20) (e:=614954)
    block80 (by decide) (by decide +kernel)
abbrev s55 : ℕ := 0x3807d21fcbc6183c9ea2a9a020fbc8b3070ae8a8aea9f204a929be137d15364
set_option maxRecDepth 32000 in
lemma block82 : (mkBits fieldPoly s39)^993996539731668571 = mkBits fieldPoly s55 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=947948970538) (w:=20) (e:=814683)
    block81 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose83 : (mkBits fieldPoly s1)^399201645266330366679346274777682097912631135238819285243 = mkBits fieldPoly s55 :=
  times_exponents (u:=401612711221404935057369713167490814433) (v:=993996539731668571) compose56 block82
abbrev s56 : ℕ := 0x19ed504a461c81a978a897dbdd2932bceb3d3248139fa231a94a85c9539e3ad
set_option maxRecDepth 32000 in
lemma block84 : (mkBits fieldPoly s55)^28 = mkBits fieldPoly s56 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=28)
    (start_pow fieldPoly s55) (by decide) (by decide +kernel)
abbrev s57 : ℕ := 0xe44662e798a8cb66100ad1898f9c4cc3351eaa6cd1b41543f3d78b930074a91
set_option maxRecDepth 32000 in
lemma block85 : (mkBits fieldPoly s55)^29923879 = mkBits fieldPoly s57 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=28) (w:=20) (e:=563751)
    block84 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose86 : (mkBits fieldPoly s1)^11945661729550592666538389725548110998403726662519064394478017597 = mkBits fieldPoly s57 :=
  times_exponents (u:=399201645266330366679346274777682097912631135238819285243) (v:=29923879) compose83 block85
lemma cut40388473189 : (mkBits fieldPoly s1)^11945661729550592666538389725548110998403726662519064394478017597 ≠ 1 := by
  rw [compose86]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s58 : ℕ := 0x86d015de90d115d338f7e40113d5d0353fe4339a2befb9a6a39a1f09719c6e
set_option maxRecDepth 32000 in
lemma block87 : (mkBits fieldPoly s55)^38517 = mkBits fieldPoly s58 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=38517)
    (start_pow fieldPoly s55) (by decide) (by decide +kernel)
abbrev s59 : ℕ := 0xc5948537e7bc9adcd13c46bfa2e67a51f6ed4b37337ae5e2706b1cc94b61973
set_option maxRecDepth 32000 in
lemma block88 : (mkBits fieldPoly s55)^40388473189 = mkBits fieldPoly s59 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=38517) (w:=20) (e:=471397)
    block87 (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose89 : (mkBits fieldPoly s1)^16123144946843872779045315978905440347109575470039685814053048849927 = mkBits fieldPoly s59 :=
  times_exponents (u:=399201645266330366679346274777682097912631135238819285243) (v:=40388473189) compose83 block88
abbrev s60 : ℕ := 0xe2ad88b713120f3652ec9d24805283e6b3194712c5b643bb35b157877437b24
set_option maxRecDepth 32000 in
lemma block90 : (mkBits fieldPoly s59)^2071 = mkBits fieldPoly s60 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=2071)
    (start_pow fieldPoly s59) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose91 : (mkBits fieldPoly s1)^33391033184913660525402849392313166958863930798452189320903864168198817 = mkBits fieldPoly s60 :=
  times_exponents (u:=16123144946843872779045315978905440347109575470039685814053048849927) (v:=2071) compose89 block90
lemma cut14449 : (mkBits fieldPoly s1)^33391033184913660525402849392313166958863930798452189320903864168198817 ≠ 1 := by
  rw [compose91]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s61 : ℕ := 0x23420de255070c3225d9686f79d7ea8ae3f56306adca211586ce2d40dc31a7b
set_option maxRecDepth 32000 in
lemma block92 : (mkBits fieldPoly s59)^14449 = mkBits fieldPoly s61 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=14449)
    (start_pow fieldPoly s59) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose93 : (mkBits fieldPoly s1)^232963321336947117784425770579204707575386255966603420327252502832595223 = mkBits fieldPoly s61 :=
  times_exponents (u:=16123144946843872779045315978905440347109575470039685814053048849927) (v:=14449) compose89 block92
abbrev s62 : ℕ := 0xf6ddde707319a49525e392ff4b8ad4ca502ad0267021e3e61a95c2c377f14bb
set_option maxRecDepth 32000 in
lemma block94 : (mkBits fieldPoly s61)^19 = mkBits fieldPoly s62 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=19)
    (start_pow fieldPoly s61) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose95 : (mkBits fieldPoly s1)^4426303105401995237904089641004889443932338863365464986217797553819309237 = mkBits fieldPoly s62 :=
  times_exponents (u:=232963321336947117784425770579204707575386255966603420327252502832595223) (v:=19) compose93 block94
lemma cut109 : (mkBits fieldPoly s1)^4426303105401995237904089641004889443932338863365464986217797553819309237 ≠ 1 := by
  rw [compose95]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s63 : ℕ := 0x1400561407442a0720713c5ff9f40978d9f15bccb82ac09577b9f6dbaa5426
set_option maxRecDepth 32000 in
lemma block96 : (mkBits fieldPoly s61)^109 = mkBits fieldPoly s63 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=109)
    (start_pow fieldPoly s61) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose97 : (mkBits fieldPoly s1)^25393002025727235838502408993133313125717101900359772815670522808752879307 = mkBits fieldPoly s63 :=
  times_exponents (u:=232963321336947117784425770579204707575386255966603420327252502832595223) (v:=109) compose93 block96
lemma cut19 : (mkBits fieldPoly s1)^25393002025727235838502408993133313125717101900359772815670522808752879307 ≠ 1 := by
  rw [compose97]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
set_option maxRecDepth 32000 in
lemma block98 : (mkBits fieldPoly s49)^7 = mkBits fieldPoly 1 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=7)
    (start_pow fieldPoly s49) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose99 : (mkBits fieldPoly s1)^482467038488817480931545770869532949388624936106835683497739933366304706833 = mkBits fieldPoly 1 :=
  times_exponents (u:=68923862641259640133077967267076135626946419443833669071105704766614958119) (v:=7) compose73 block98
lemma one0 : (mkBits fieldPoly s1)^482467038488817480931545770869532949388624936106835683497739933366304706833 = 1 := compose99.trans (mkBits_one _)
abbrev s64 : ℕ := 0x70eb47c5aa5b193f9d1f6dff4cd9d0ec52060e549c750b5122024d08c3165ec
set_option maxRecDepth 32000 in
lemma block100 : (mkBits fieldPoly s64)^1 = mkBits fieldPoly s64 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=1)
    (start_pow fieldPoly s64) (by decide) (by decide +kernel)
abbrev s65 : ℕ := 0x70eb47c5aa5b193f9d1f6dff4cd9d0ec52060e549c750b5122024d08c3165ed
set_option maxRecDepth 32000 in
lemma block101 : (mkBits fieldPoly s64)^1118481 = mkBits fieldPoly s65 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=1) (w:=20) (e:=69905)
    block100 (by decide) (by decide +kernel)
lemma root1 : (mkBits fieldPoly s64)^1118481 + mkBits fieldPoly s64 + 1 = 0 := by
  rw [block101]
  exact zero_from_xor (show s65 ^^^ s64 ^^^ 1 = 0 by decide)
abbrev s66 : ℕ := 0x6123c0581218664287a23106b8603cb0d94133cd79ed49512272909efec9e9e
set_option maxRecDepth 32000 in
lemma block102 : (mkBits fieldPoly s64)^3 = mkBits fieldPoly s66 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=3)
    (start_pow fieldPoly s64) (by decide) (by decide +kernel)
abbrev s67 : ℕ := 0x9b357a8bb4f01a135ea4bf5bc4b2c57e19ba2e92ddcb9f80eb7809ee1c9cdf3
set_option maxRecDepth 32000 in
lemma block103 : (mkBits fieldPoly s64)^3291162 = mkBits fieldPoly s67 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=3) (w:=20) (e:=145434)
    block102 (by decide) (by decide +kernel)
abbrev s68 : ℕ := 0x6d8f83491a6a1bd774c0a357c913d4c96bdf8227f574994b93162799d22feed
set_option maxRecDepth 32000 in
lemma block104 : (mkBits fieldPoly s64)^3451034197218 = mkBits fieldPoly s68 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=3291162) (w:=20) (e:=711906)
    block103 (by decide) (by decide +kernel)
abbrev s69 : ℕ := 0x228c460bd01a3434fb2eb19a973e17dc6772a3dfd4d016d406afad701e9db7d
set_option maxRecDepth 32000 in
lemma block105 : (mkBits fieldPoly s64)^3618671634382869895 = mkBits fieldPoly s69 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=3451034197218) (w:=20) (e:=808327)
    block104 (by decide) (by decide +kernel)
abbrev s70 : ℕ := 0x6bdebe0a9c15fc07273021bdd13135e0325052b853c692b1e20827d62ded39
set_option maxRecDepth 32000 in
lemma block106 : (mkBits fieldPoly s64)^3794452227694652183598848 = mkBits fieldPoly s70 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=3618671634382869895) (w:=20) (e:=579328)
    block105 (by decide) (by decide +kernel)
abbrev s71 : ℕ := 0x682436dffb31b458db055f4095c0446fa646ff0929347a66997af3afb387e37
set_option maxRecDepth 32000 in
lemma block107 : (mkBits fieldPoly s64)^3978771539107147608069345846145 = mkBits fieldPoly s71 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=3794452227694652183598848) (w:=20) (e:=205697)
    block106 (by decide) (by decide +kernel)
abbrev s72 : ℕ := 0x769a4ecb78eb82bf35a9553fad3c8f9014486950176553c08a8db2dffcc4f52
set_option maxRecDepth 32000 in
lemma block108 : (mkBits fieldPoly s64)^4172044345390816410278922389968039374 = mkBits fieldPoly s72 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=3978771539107147608069345846145) (w:=20) (e:=699854)
    block107 (by decide) (by decide +kernel)
abbrev s73 : ℕ := 0x972088a37d1209d34fb4cacd2b76d81f6440116e50a8ab1f9dd71a80fe939ae
set_option maxRecDepth 32000 in
lemma block109 : (mkBits fieldPoly s64)^4374705571512520708224631323983126854813016 = mkBits fieldPoly s73 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=4172044345390816410278922389968039374) (w:=20) (e:=181592)
    block108 (by decide) (by decide +kernel)
abbrev s74 : ℕ := 0xc5c9483439228111a30a10ab3738be5423c0c52d34dd3612348ef1d8b290d62
set_option maxRecDepth 32000 in
lemma block110 : (mkBits fieldPoly s64)^4587211269354312914147351015176931224912413560176 = mkBits fieldPoly s74 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=4374705571512520708224631323983126854813016) (w:=20) (e:=494960)
    block109 (by decide) (by decide +kernel)
abbrev s75 : ℕ := 0x3c4bc48feacc76121763744f9d5fb46d6df52160b0197ef440ca2167ded61d6
set_option maxRecDepth 32000 in
lemma block111 : (mkBits fieldPoly s64)^4810039643974468018264972738090165836093758961275122232 = mkBits fieldPoly s75 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=4587211269354312914147351015176931224912413560176) (w:=20) (e:=12856)
    block110 (by decide) (by decide +kernel)
abbrev s76 : ℕ := 0x3adfca76cc93578eaad5775a26550a9f0d9472ee3dfc58e3d673cb2892df7ba
set_option maxRecDepth 32000 in
lemma block112 : (mkBits fieldPoly s64)^5043692129720171776720212053815633731747849396578022569650908 = mkBits fieldPoly s76 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=4810039643974468018264972738090165836093758961275122232) (w:=20) (e:=109276)
    block111 (by decide) (by decide +kernel)
abbrev s77 : ℕ := 0x65c32603215cea5b7beeb699e6ff8676a4220c197be14d3a1bb0164455d2943
set_option maxRecDepth 32000 in
lemma block113 : (mkBits fieldPoly s64)^5288694518613458840946173074541781955901232928866196593994271435861 = mkBits fieldPoly s77 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=5043692129720171776720212053815633731747849396578022569650908) (w:=20) (e:=928853)
    block112 (by decide) (by decide +kernel)
abbrev s78 : ℕ := 0x3f73c1c177891e03aac811affe3e16ccfd0898bca48a3537565f941f6d427c6
set_option maxRecDepth 32000 in
lemma block114 : (mkBits fieldPoly s64)^5545598143549626217603974377810723556191091219618800959744137165129939159 = mkBits fieldPoly s78 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=5288694518613458840946173074541781955901232928866196593994271435861) (w:=20) (e:=555223)
    block113 (by decide) (by decide +kernel)
abbrev s79 : ℕ := 0x1dd1de26612ef194b8ae6bdb636ffbf88d8180951ec7ace8d7054aa14c4968d
set_option maxRecDepth 32000 in
lemma block115 : (mkBits fieldPoly s78)^3 = mkBits fieldPoly s79 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=3)
    (start_pow fieldPoly s78) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose116 : (mkBits fieldPoly s64)^16636794430648878652811923133432170668573273658856402879232411495389817477 = mkBits fieldPoly s79 :=
  times_exponents (u:=5545598143549626217603974377810723556191091219618800959744137165129939159) (v:=3) block114 block115
lemma cut29 : (mkBits fieldPoly s64)^16636794430648878652811923133432170668573273658856402879232411495389817477 ≠ 1 := by
  rw [compose116]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
abbrev s80 : ℕ := 0x10115010014150002032e114d19ec125f33bc5f25ab7425a96154e56bbd85
set_option maxRecDepth 32000 in
lemma block117 : (mkBits fieldPoly s78)^29 = mkBits fieldPoly s80 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=29)
    (start_pow fieldPoly s78) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose118 : (mkBits fieldPoly s64)^160822346162939160310515256956510983129541645368945227832579977788768235611 = mkBits fieldPoly s80 :=
  times_exponents (u:=5545598143549626217603974377810723556191091219618800959744137165129939159) (v:=29) block114 block117
lemma cut3 : (mkBits fieldPoly s64)^160822346162939160310515256956510983129541645368945227832579977788768235611 ≠ 1 := by
  rw [compose118]
  exact mkBits_ne_one (by decide) (by decide) (by decide)
set_option maxRecDepth 32000 in
lemma block119 : (mkBits fieldPoly s80)^3 = mkBits fieldPoly 1 :=
  append_bits (mu:=reciprocalPoly) (b:=252) (prior:=0) (w:=20) (e:=3)
    (start_pow fieldPoly s80) (by decide) (by decide +kernel)
set_option maxRecDepth 32000 in
lemma compose120 : (mkBits fieldPoly s64)^482467038488817480931545770869532949388624936106835683497739933366304706833 = mkBits fieldPoly 1 :=
  times_exponents (u:=160822346162939160310515256956510983129541645368945227832579977788768235611) (v:=3) compose118 block119
lemma one1 : (mkBits fieldPoly s64)^482467038488817480931545770869532949388624936106835683497739933366304706833 = 1 := compose120.trans (mkBits_one _)
end Row6_4
open Row6_4 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_6_4 : 482467038488817480931545770869532949388624936106835683497739933366304706833 ∣ a 1118481 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 1118481 482467038488817480931545770869532949388624936106835683497739933366304706833 [3, 3, 7, 7, 13, 19, 29, 37, 43, 73, 109, 113, 127, 337, 1429, 5419, 14449, 92737, 649657, 40388473189, 77158673929, 118750098349] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_13, BartholdiPrimes.p_19, BartholdiPrimes.p_29, BartholdiPrimes.p_37, BartholdiPrimes.p_43, BartholdiPrimes.p_73, BartholdiPrimes.p_109, BartholdiPrimes.p_113, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_1429, BartholdiPrimes.p_5419, BartholdiPrimes.p_14449, BartholdiPrimes.p_92737, BartholdiPrimes.p_649657, BartholdiPrimes.p_40388473189, BartholdiPrimes.p_77158673929, BartholdiPrimes.p_118750098349]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mkBits fieldPoly s64, root1, one1, cut3⟩
  · exact ⟨mkBits fieldPoly s64, root1, one1, cut3⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut7⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut13⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut19⟩
  · exact ⟨mkBits fieldPoly s64, root1, one1, cut29⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut37⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut43⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut73⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut109⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut113⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut127⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut337⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut1429⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut5419⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut14449⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut92737⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut649657⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut40388473189⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut77158673929⟩
  · exact ⟨mkBits fieldPoly s1, root0, one0, cut118750098349⟩

end BartholdiCertificate

open BartholdiCertificate OMA.S_oeis_a046932

theorem OMA.solution : OMA.R_oeis_a046932_R1_H2_R2.H4 := by
  intro m hm hq
  rw [short_6] at ⊢
  interval_cases m
  · exact row_6_1
  · exact row_6_2
  · exact row_6_3
  · exact row_6_4
