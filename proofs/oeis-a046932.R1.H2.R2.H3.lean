import OMAReductions.R_oeis_a046932_R1_H2_R2
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib

/-!
# Certified small-field cases of the generalized Bartholdi trinomial period

Credit: @vovakirdan.
For each index k from two through five, this file covers all positive m
with 2^m at most the square of a(k)-1. Short periods are 3, 7, 15, and 21.
For each of the 22 pairs, roots in explicit binary polynomial quotient rings
witness all prime powers of the predicted order. The largest input polynomial
has degree 4311810305. No array of that length is needed.
-/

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

lemma bounded_product {a b : ℕ} (ha : a.log2<1024) (hb : b.log2<1024) (i : ℕ) :
    ((digitPoly 2 a * digitPoly 2 b).coeff i) < 65536 := by
  by_cases hi : i ≤ 2046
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

lemma packed_product {a b : ℕ} (ha : a.log2<1024) (hb : b.log2<1024) :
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
  if a.log2 < 1024 ∧ b.log2 < 1024 then unpack (pack a * pack b) else mulMod 0 a b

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

def stripe : ℕ := (65536^2048-1)/65535

lemma mask_div (k : ℕ) : (65536^k-1)/65535 = pack (2^k-1) := by
  have hh := mask_geom k
  omega

lemma stripe_packed : stripe = pack (2^2048-1) := mask_div 2048

lemma strip_mask {c : ℕ} (hc : c < 2^32768) :
    c &&& stripe = pack (unpack c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,stripe_packed,pack_bit,Nat.testBit_two_pow_sub_one,unpack_bit]
  by_cases hk : i%16=0
  · have he : 16*(i/16)=i := by omega
    by_cases h : i/16 < 2048
    · simp [hk,he,h]
    · have hbit := Nat.testBit_lt_two_pow
        (hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 32768 ≤ i)))
      simp [hk,he,h,hbit]
  · simp [hk]

def packedMul (a b : ℕ) : ℕ :=
  if a < 2^16384 ∧ b < 2^16384 then (a*b) &&& stripe
  else pack (mulMod 0 (unpack a) (unpack b))

lemma packedMul_pack (a b : ℕ) :
    packedMul (pack a) (pack b) = pack (rawMul a b) := by
  have small (z : ℕ) : z.log2<1024 ↔ z<2^1024 := by
    by_cases hz : z=0
    · simp [hz]
    · exact Nat.log2_lt hz
  have crit (z : ℕ) : pack z < 2^16384 ↔ z.log2<1024 :=
    ⟨fun h => (small z).2 (lt_pow_of_pack_lt (n:=1024) h),
      fun h => pack_lt_pow (n:=1024) ((small z).1 h)⟩
  unfold packedMul rawMul
  split
  · rename_i h
    rw [if_pos ⟨(crit a).1 h.1,(crit b).1 h.2⟩,strip_mask]
    calc
      pack a * pack b ≤ pack a * 2^16384 := Nat.mul_le_mul_left _ h.2.le
      _ < 2^16384 * 2^16384 := Nat.mul_lt_mul_of_pos_right h.1 (by positivity)
      _ = 2^32768 := by rw [←pow_add]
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

theorem p_61 : Nat.Prime 61 := by norm_num

theorem p_67 : Nat.Prime 67 := by norm_num

theorem p_71 : Nat.Prime 71 := by norm_num

theorem p_73 : Nat.Prime 73 := by norm_num

theorem p_113 : Nat.Prime 113 := by norm_num

theorem p_127 : Nat.Prime 127 := by norm_num

theorem p_139 : Nat.Prime 139 := by norm_num

theorem p_151 : Nat.Prime 151 := by norm_num

theorem p_157 : Nat.Prime 157 := by norm_num

theorem p_181 : Nat.Prime 181 := by norm_num

theorem p_191 : Nat.Prime 191 := by norm_num

theorem p_193 : Nat.Prime 193 := by norm_num

theorem p_241 : Nat.Prime 241 := by norm_num

theorem p_337 : Nat.Prime 337 := by norm_num

theorem p_439 : Nat.Prime 439 := by norm_num

theorem p_983 : Nat.Prime 983 := by norm_num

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

theorem p_3361 : Nat.Prime 3361 := by
  apply certify 3361 22 [2, 2, 2, 2, 2, 3, 5, 7]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7]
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

theorem p_17191 : Nat.Prime 17191 := by
  apply certify 17191 3 [2, 3, 3, 5, 191]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_191]
  · decide +kernel
  · decide +kernel

theorem p_29191 : Nat.Prime 29191 := by
  apply certify 29191 7 [2, 3, 5, 7, 139]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_139]
  · decide +kernel
  · decide +kernel

theorem p_70687 : Nat.Prime 70687 := by
  apply certify 70687 5 [2, 3, 3, 3, 7, 11, 17]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_11, p_17]
  · decide +kernel
  · decide +kernel

theorem p_92737 : Nat.Prime 92737 := by
  apply certify 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_23]
  · decide +kernel
  · decide +kernel

theorem p_106681 : Nat.Prime 106681 := by
  apply certify 106681 23 [2, 2, 2, 3, 5, 7, 127]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_127]
  · decide +kernel
  · decide +kernel

theorem p_122921 : Nat.Prime 122921 := by
  apply certify 122921 3 [2, 2, 2, 5, 7, 439]
  · decide +kernel
  · simp [p_2, p_5, p_7, p_439]
  · decide +kernel
  · decide +kernel

theorem p_152041 : Nat.Prime 152041 := by
  apply certify 152041 11 [2, 2, 2, 3, 5, 7, 181]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_181]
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

theorem p_790333 : Nat.Prime 790333 := by
  apply certify 790333 2 [2, 2, 3, 67, 983]
  · decide +kernel
  · simp [p_2, p_3, p_67, p_983]
  · decide +kernel
  · decide +kernel

theorem p_3393713 : Nat.Prime 3393713 := by
  apply certify 3393713 3 [2, 2, 2, 2, 7, 157, 193]
  · decide +kernel
  · simp [p_2, p_7, p_157, p_193]
  · decide +kernel
  · decide +kernel

theorem p_15790321 : Nat.Prime 15790321 := by
  apply certify 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_13, p_241]
  · decide +kernel
  · decide +kernel

theorem p_77158673929 : Nat.Prime 77158673929 := by
  apply certify 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_73, p_699053]
  · decide +kernel
  · decide +kernel

theorem p_88959882481 : Nat.Prime 88959882481 := by
  apply certify 88959882481 26 [2, 2, 2, 2, 3, 5, 7, 67, 790333]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_67, p_790333]
  · decide +kernel
  · decide +kernel

theorem p_4432676798593 : Nat.Prime 4432676798593 := by
  apply certify 4432676798593 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_43, p_337, p_5419]
  · decide +kernel
  · decide +kernel

theorem p_6417545220131 : Nat.Prime 6417545220131 := by
  apply certify 6417545220131 2 [2, 5, 11, 17191, 3393713]
  · decide +kernel
  · simp [p_2, p_5, p_11, p_17191, p_3393713]
  · decide +kernel
  · decide +kernel

theorem p_2741672362528725535068727 : Nat.Prime 2741672362528725535068727 := by
  apply certify 2741672362528725535068727 3 [2, 3, 7, 7, 61, 337, 70687, 6417545220131]
  · decide +kernel
  · simp [p_2, p_3, p_7, p_61, p_337, p_70687, p_6417545220131]
  · decide +kernel
  · decide +kernel

theorem p_31 : Nat.Prime 31 := by norm_num

theorem p_37 : Nat.Prime 37 := by norm_num

theorem p_41 : Nat.Prime 41 := by norm_num

theorem p_331 : Nat.Prime 331 := by norm_num

theorem p_601 : Nat.Prime 601 := by norm_num

theorem p_631 : Nat.Prime 631 := by norm_num

theorem p_1321 : Nat.Prime 1321 := by
  apply certify 1321 13 [2, 2, 2, 3, 5, 11]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_11]
  · decide +kernel
  · decide +kernel

theorem p_1801 : Nat.Prime 1801 := by
  apply certify 1801 11 [2, 2, 2, 3, 3, 5, 5]
  · decide +kernel
  · simp [p_2, p_3, p_5]
  · decide +kernel
  · decide +kernel

theorem p_23311 : Nat.Prime 23311 := by
  apply certify 23311 3 [2, 3, 3, 5, 7, 37]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_37]
  · decide +kernel
  · decide +kernel

theorem p_100801 : Nat.Prime 100801 := by
  apply certify 100801 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7]
  · decide +kernel
  · decide +kernel

theorem p_10567201 : Nat.Prime 10567201 := by
  apply certify 10567201 11 [2, 2, 2, 2, 2, 3, 5, 5, 7, 17, 37]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_17, p_37]
  · decide +kernel
  · decide +kernel

theorem p_18837001 : Nat.Prime 18837001 := by
  apply certify 18837001 19 [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]
  · decide +kernel
  · simp [p_2, p_3, p_5, p_7, p_13, p_23]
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

namespace BartholdiCertificate

open BartholdiBits BartholdiPacked Polynomial OMA.S_oeis_a046932
namespace short_lower_2Data
abbrev fieldPoly : ℕ := 0x7
abbrev reciprocalPoly : ℕ := 0x6
abbrev r0 : ℕ := 0x2
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 2 r0 2 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 2 r0 3 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 2 r0 1; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end short_lower_2Data

open short_lower_2Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma short_lower_2 : 3 ∣ a 2 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 2 3 [3] (by decide)
  · simp [BartholdiPrimes.p_3]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3

lemma short_2 : a 2 = 3 := by
  apply short_exact 2 3 (by decide)
  · refine ⟨X+1, ?_⟩
    have htwo : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
        (show (2 : ZMod 2) = 0 by decide)
    linear_combination -(X^2+X) * htwo
  · exact short_lower_2

namespace short_lower_3Data
abbrev fieldPoly : ℕ := 0xb
abbrev reciprocalPoly : ℕ := 0xb
abbrev r0 : ℕ := 0x2
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 3 r0 3 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 3 r0 7 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 3 r0 1; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end short_lower_3Data

open short_lower_3Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma short_lower_3 : 7 ∣ a 3 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 3 7 [7] (by decide)
  · simp [BartholdiPrimes.p_7]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7

lemma short_3 : a 3 = 7 := by
  apply short_exact 3 7 (by decide)
  · refine ⟨X^4+X^2+X+1, ?_⟩
    have htwo : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
        (show (2 : ZMod 2) = 0 by decide)
    linear_combination -(X^5+X^4+X^3+X^2+X) * htwo
  · exact short_lower_3

namespace short_lower_4Data
abbrev fieldPoly : ℕ := 0x13
abbrev reciprocalPoly : ℕ := 0x13
abbrev r0 : ℕ := 0x2
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 4 r0 4 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 4 r0 15 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 4 r0 5; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut5 : let v := power fieldPoly reciprocalPoly 4 r0 3; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end short_lower_4Data

open short_lower_4Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma short_lower_4 : 15 ∣ a 4 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 4 15 [3, 5] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_5]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut5

lemma short_4 : a 4 = 15 := by
  apply short_exact 4 15 (by decide)
  · refine ⟨X^11+X^8+X^7+X^5+X^3+X^2+X+1, ?_⟩
    have htwo : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
        (show (2 : ZMod 2) = 0 by decide)
    linear_combination -(X^12+X^11+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X) * htwo
  · exact short_lower_4

namespace short_lower_5Data
abbrev fieldPoly : ℕ := 0x23
abbrev reciprocalPoly : ℕ := 0x23
abbrev r0 : ℕ := 0x2
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 5 r0 5 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 5 r0 21 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 5 r0 7; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 5 r0 3; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end short_lower_5Data

open short_lower_5Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma short_lower_5 : 21 ∣ a 5 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 5 21 [3, 7] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7

lemma short_5 : a 5 = 21 := by
  apply short_exact 5 21 (by decide)
  · refine ⟨X^16+X^12+X^11+X^8+X^6+X^4+X^3+X^2+X+1, ?_⟩
    have htwo : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
        (show (2 : ZMod 2) = 0 by decide)
    linear_combination -(X^17+X^16+X^13+X^12+X^11+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X) * htwo
  · exact short_lower_5

namespace row_2_1Data
abbrev fieldPoly : ℕ := 0xd
abbrev reciprocalPoly : ℕ := 0xe
abbrev r0 : ℕ := 0x3
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 3 r0 3 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 3 r0 7 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 3 r0 1; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_2_1Data

open row_2_1Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_2_1 : 7 ∣ a 3 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 3 7 [7] (by decide)
  · simp [BartholdiPrimes.p_7]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7

namespace row_2_2Data
abbrev fieldPoly : ℕ := 0x6d
abbrev reciprocalPoly : ℕ := 0x70
abbrev r0 : ℕ := 0x17
abbrev r1 : ℕ := 0x6
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 6 r0 5 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 6 r0 21 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 6 r1 5 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 6 r1 21 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 6 r0 7; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 6 r1 3; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_2_2Data

open row_2_2Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_2_2 : 21 ∣ a 5 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 5 21 [3, 7] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7

namespace row_3_1Data
abbrev fieldPoly : ℕ := 0xbf
abbrev reciprocalPoly : ℕ := 0xb6
abbrev r0 : ℕ := 0x6c
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 7 r0 7 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 7 r0 127 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 7 r0 1; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_3_1Data

open row_3_1Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_3_1 : 127 ∣ a 7 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 7 127 [127] (by decide)
  · simp [BartholdiPrimes.p_127]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127

namespace row_3_2Data
abbrev fieldPoly : ℕ := 0x723b
abbrev reciprocalPoly : ℕ := 0x6f14
abbrev r0 : ℕ := 0x1f6e
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 14 r0 21 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 14 r0 5461 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut43 : let v := power fieldPoly reciprocalPoly 14 r0 127; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 14 r0 43; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_3_2Data

open row_3_2Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_3_2 : 5461 ∣ a 21 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 21 5461 [43, 127] (by decide)
  · simp [BartholdiPrimes.p_43, BartholdiPrimes.p_127]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut43
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127

namespace row_3_3Data
abbrev fieldPoly : ℕ := 0x2e4f5f
abbrev reciprocalPoly : ℕ := 0x2c129c
abbrev r0 : ℕ := 0x10fce8
abbrev r1 : ℕ := 0xf70cd
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 21 r0 73 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 21 r0 299593 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 21 r1 73 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 21 r1 299593 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 21 r0 42799; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 21 r1 2359; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 21 r1 889; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_3_3Data

open row_3_3Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_3_3 : 299593 ∣ a 73 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 73 299593 [7, 127, 337] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_127, BartholdiPrimes.p_337]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut337

namespace row_3_4Data
abbrev fieldPoly : ℕ := 0x1e95828f
abbrev reciprocalPoly : ℕ := 0x192e0bce
abbrev r0 : ℕ := 0x7bc20f0
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 28 r0 273 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 28 r0 17895697 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut29 : let v := power fieldPoly reciprocalPoly 28 r0 617093; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut43 : let v := power fieldPoly reciprocalPoly 28 r0 416179; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut113 : let v := power fieldPoly reciprocalPoly 28 r0 158369; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 28 r0 140911; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_3_4Data

open row_3_4Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_3_4 : 17895697 ∣ a 273 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 273 17895697 [29, 43, 113, 127] (by decide)
  · simp [BartholdiPrimes.p_29, BartholdiPrimes.p_43, BartholdiPrimes.p_113, BartholdiPrimes.p_127]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut29
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut43
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut113
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127

namespace row_3_5Data
abbrev fieldPoly : ℕ := 0xad4ac9f4f
abbrev reciprocalPoly : ℕ := 0xa7bdf3f11
abbrev r0 : ℕ := 0x2a4bea496
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 35 r0 1057 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 35 r0 1108378657 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut71 : let v := power fieldPoly reciprocalPoly 35 r0 15610967; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 35 r0 8727391; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut122921 : let v := power fieldPoly reciprocalPoly 35 r0 9017; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_3_5Data

open row_3_5Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_3_5 : 1108378657 ∣ a 1057 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 1057 1108378657 [71, 127, 122921] (by decide)
  · simp [BartholdiPrimes.p_71, BartholdiPrimes.p_127, BartholdiPrimes.p_122921]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut71
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut122921

namespace row_4_1Data
abbrev fieldPoly : ℕ := 0xe29b
abbrev reciprocalPoly : ℕ := 0xd956
abbrev r0 : ℕ := 0x1bce
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 15 r0 15 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 15 r0 32767 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 15 r0 4681; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut31 : let v := power fieldPoly reciprocalPoly 15 r0 1057; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 15 r0 217; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_1Data

open row_4_1Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_1 : 32767 ∣ a 15 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 15 32767 [7, 31, 151] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_31, BartholdiPrimes.p_151]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut31
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151

namespace row_4_2Data
abbrev fieldPoly : ℕ := 0x7cd07101
abbrev reciprocalPoly : ℕ := 0x63fd02ba
abbrev r0 : ℕ := 0x11bae682
abbrev r1 : ℕ := 0x363db239
abbrev r2 : ℕ := 0x20c789bd
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 30 r0 85 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 30 r0 357913941 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 30 r1 85 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 30 r1 357913941 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero2 : power fieldPoly reciprocalPoly 30 r2 85 ^^^ r2 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one2 : power fieldPoly reciprocalPoly 30 r2 357913941 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 30 r0 119304647; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 30 r1 51130563; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut11 : let v := power fieldPoly reciprocalPoly 30 r0 32537631; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut31 : let v := power fieldPoly reciprocalPoly 30 r0 11545611; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 30 r1 2370291; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut331 : let v := power fieldPoly reciprocalPoly 30 r2 1081311; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_2Data

open row_4_2Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_2 : 357913941 ∣ a 85 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 85 357913941 [3, 7, 11, 31, 151, 331] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_11, BartholdiPrimes.p_31, BartholdiPrimes.p_151, BartholdiPrimes.p_331]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut11
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut31
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r2, root_from_packed zero2, one_from_packed one2, ?_⟩
    exact ne_from_packed (by decide) cut331

namespace row_4_3Data
abbrev fieldPoly : ℕ := 0x3de184ca279f
abbrev reciprocalPoly : ℕ := 0x32a7e743a77b
abbrev r0 : ℕ := 0x354b4ead51b
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 45 r0 585 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 45 r0 5026338869833 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut31 : let v := power fieldPoly reciprocalPoly 45 r0 162139963543; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut73 : let v := power fieldPoly reciprocalPoly 45 r0 68853957121; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 45 r0 33287012383; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut631 : let v := power fieldPoly reciprocalPoly 45 r0 7965671743; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut23311 : let v := power fieldPoly reciprocalPoly 45 r0 215620903; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_3Data

open row_4_3Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_3 : 5026338869833 ∣ a 585 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 585 5026338869833 [31, 73, 151, 631, 23311] (by decide)
  · simp [BartholdiPrimes.p_31, BartholdiPrimes.p_73, BartholdiPrimes.p_151, BartholdiPrimes.p_631, BartholdiPrimes.p_23311]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut31
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut73
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut631
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut23311

namespace row_4_4Data
abbrev fieldPoly : ℕ := 0x13a6dade6c2b8521
abbrev reciprocalPoly : ℕ := 0x13fe6c1551791f1f
abbrev r0 : ℕ := 0x3eaa131cd8ae3f0
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 60 r0 4369 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 60 r0 76861433640456465 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 60 r0 25620477880152155; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut5 : let v := power fieldPoly reciprocalPoly 60 r0 15372286728091293; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 60 r0 10980204805779495; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut11 : let v := power fieldPoly reciprocalPoly 60 r0 6987403058223315; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut13 : let v := power fieldPoly reciprocalPoly 60 r0 5912417972342805; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut31 : let v := power fieldPoly reciprocalPoly 60 r0 2479401085176015; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut41 : let v := power fieldPoly reciprocalPoly 60 r0 1874669113181865; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut61 : let v := power fieldPoly reciprocalPoly 60 r0 1260023502302565; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 60 r0 509016116824215; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut331 : let v := power fieldPoly reciprocalPoly 60 r0 232209769306515; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut1321 : let v := power fieldPoly reciprocalPoly 60 r0 58184279818665; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_4Data

open row_4_4Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_4 : 76861433640456465 ∣ a 4369 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 4369 76861433640456465 [3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_5, BartholdiPrimes.p_7, BartholdiPrimes.p_11, BartholdiPrimes.p_13, BartholdiPrimes.p_31, BartholdiPrimes.p_41, BartholdiPrimes.p_61, BartholdiPrimes.p_151, BartholdiPrimes.p_331, BartholdiPrimes.p_1321]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut5
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut11
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut13
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut31
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut41
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut61
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut331
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut1321

namespace row_4_5Data
abbrev fieldPoly : ℕ := 0xc76a5e4974526441707
abbrev reciprocalPoly : ℕ := 0xf91fb155113d0f6b30f
abbrev r0 : ℕ := 0x3e6e797646e363fc0d1
abbrev r1 : ℕ := 0x75c419fcd35f7912a6d
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 75 r0 33825 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 75 r0 1218675221385714893857 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 75 r1 33825 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 75 r1 1218675221385714893857 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 75 r1 174096460197959270551; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 75 r0 8070696830368972807; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut601 : let v := power fieldPoly reciprocalPoly 75 r0 2027745792655099657; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut1801 : let v := power fieldPoly reciprocalPoly 75 r0 676665864178631257; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut100801 : let v := power fieldPoly reciprocalPoly 75 r0 12089912018588257; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut10567201 : let v := power fieldPoly reciprocalPoly 75 r0 115326208083457; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_5Data

open row_4_5Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_5 : 1218675221385714893857 ∣ a 33825 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 33825 1218675221385714893857 [7, 151, 601, 1801, 100801, 10567201] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_151, BartholdiPrimes.p_601, BartholdiPrimes.p_1801, BartholdiPrimes.p_100801, BartholdiPrimes.p_10567201]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut601
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut1801
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut100801
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut10567201

namespace row_4_6Data
abbrev fieldPoly : ℕ := 0x465e5a5948ec6da339ea789
abbrev reciprocalPoly : ℕ := 0x460992898676795180c7e5b
abbrev r0 : ℕ := 0x1956660512906d40a80753a
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 90 r0 266305 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 90 r0 19649841893418734522208321 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 90 r0 6549947297806244840736107; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut11 : let v := power fieldPoly reciprocalPoly 90 r0 1786349263038066774746211; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut19 : let v := power fieldPoly reciprocalPoly 90 r0 1034202204916775501168859; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut31 : let v := power fieldPoly reciprocalPoly 90 r0 633865867529636597490591; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut73 : let v := power fieldPoly reciprocalPoly 90 r0 269175916348201842769977; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 90 r0 130131403267673738557671; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut331 : let v := power fieldPoly reciprocalPoly 90 r0 59365081248999197952291; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut631 : let v := power fieldPoly reciprocalPoly 90 r0 31140795393690545993991; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut23311 : let v := power fieldPoly reciprocalPoly 90 r0 842942897920240852911; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut18837001 : let v := power fieldPoly reciprocalPoly 90 r0 1043151290028531321; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_6Data

open row_4_6Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_6 : 19649841893418734522208321 ∣ a 266305 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 266305 19649841893418734522208321 [3, 11, 19, 31, 73, 151, 331, 631, 23311, 18837001] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_11, BartholdiPrimes.p_19, BartholdiPrimes.p_31, BartholdiPrimes.p_73, BartholdiPrimes.p_151, BartholdiPrimes.p_331, BartholdiPrimes.p_631, BartholdiPrimes.p_23311, BartholdiPrimes.p_18837001]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut11
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut19
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut31
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut73
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut331
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut631
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut23311
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut18837001

namespace row_4_7Data
abbrev fieldPoly : ℕ := 0x250a1a6a5aefd5a4a45e6a0eb55
abbrev reciprocalPoly : ℕ := 0x259529fb0493c94b2be12dae5d3
abbrev r0 : ℕ := 0x1fdcaada0d9478782f79ffa0609
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 105 r0 2113665 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 105 r0 319408025254357014550350413953 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 105 r0 45629717893479573507192916279; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut31 : let v := power fieldPoly reciprocalPoly 105 r0 10303484685624419824204852063; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut71 : let v := power fieldPoly reciprocalPoly 105 r0 4498704581047281895075357943; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 105 r0 2115284935459317977154638503; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 105 r0 947798294523314583235461169; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut29191 : let v := power fieldPoly reciprocalPoly 105 r0 10942003537198349304592183; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut106681 : let v := power fieldPoly reciprocalPoly 105 r0 2994047911571479593839113; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut122921 : let v := power fieldPoly reciprocalPoly 105 r0 2598482157274648062986393; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut152041 : let v := power fieldPoly reciprocalPoly 105 r0 2100801923522977450492633; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_4_7Data

open row_4_7Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_4_7 : 319408025254357014550350413953 ∣ a 2113665 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 2113665 319408025254357014550350413953 [7, 7, 31, 71, 151, 337, 29191, 106681, 122921, 152041] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_31, BartholdiPrimes.p_71, BartholdiPrimes.p_151, BartholdiPrimes.p_337, BartholdiPrimes.p_29191, BartholdiPrimes.p_106681, BartholdiPrimes.p_122921, BartholdiPrimes.p_152041]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut31
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut71
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut29191
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut106681
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut122921
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut152041

namespace row_5_1Data
abbrev fieldPoly : ℕ := 0x2ed62d
abbrev reciprocalPoly : ℕ := 0x2c82fa
abbrev r0 : ℕ := 0x1e4c0c
abbrev r1 : ℕ := 0x15a976
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 21 r0 31 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 21 r0 2097151 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 21 r1 31 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 21 r1 2097151 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 21 r1 299593; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 21 r0 16513; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 21 r1 6223; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_1Data

open row_5_1Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_1 : 2097151 ∣ a 31 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 31 2097151 [7, 7, 127, 337] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_127, BartholdiPrimes.p_337]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut337

namespace row_5_2Data
abbrev fieldPoly : ℕ := 0x75278065f4f
abbrev reciprocalPoly : ℕ := 0x69bc6321503
abbrev r0 : ℕ := 0x31357eea91c
abbrev r1 : ℕ := 0x17e8ca4856c
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 42 r0 341 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 42 r0 1466015503701 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 42 r1 341 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 42 r1 1466015503701 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 42 r1 488671834567; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 42 r1 209430786243; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut43 : let v := power fieldPoly reciprocalPoly 42 r0 34093383807; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 42 r0 11543429163; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 42 r1 4350194373; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut5419 : let v := power fieldPoly reciprocalPoly 42 r1 270532479; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_2Data

open row_5_2Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_2 : 1466015503701 ∣ a 341 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 341 1466015503701 [3, 7, 7, 43, 127, 337, 5419] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_43, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_5419]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut43
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut5419

namespace row_5_3Data
abbrev fieldPoly : ℕ := 0xaf44e059db2b536f
abbrev reciprocalPoly : ℕ := 0xa5996f23fa0a84b1
abbrev r0 : ℕ := 0x432eafddf9a99b90
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 63 r0 4681 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 63 r0 1317624576693539401 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 63 r0 188232082384791343; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut73 : let v := power fieldPoly reciprocalPoly 63 r0 18049651735527937; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 63 r0 10374996666878263; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 63 r0 3909865212740473; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut92737 : let v := power fieldPoly reciprocalPoly 63 r0 14208186340873; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut649657 : let v := power fieldPoly reciprocalPoly 63 r0 2028184990993; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_3Data

open row_5_3Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_3 : 1317624576693539401 ∣ a 4681 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 4681 1317624576693539401 [7, 73, 127, 337, 92737, 649657] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_73, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_92737, BartholdiPrimes.p_649657]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut73
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut92737
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut649657

namespace row_5_4Data
abbrev fieldPoly : ℕ := 0x197c6a3fcc08cce75ab469
abbrev reciprocalPoly : ℕ := 0x1ed697ef0a4b5950d14345
abbrev r0 : ℕ := 0xe4829bfa47d03d256eec9
abbrev r1 : ℕ := 0x15a69a4378eefebdd4f5b
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 84 r0 69905 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 84 r0 1289520874255604453019921 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 84 r1 69905 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 84 r1 1289520874255604453019921 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 84 r0 429840291418534817673307; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 84 r1 184217267750800636145703; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut13 : let v := power fieldPoly reciprocalPoly 84 r0 99193913404277265616917; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut29 : let v := power fieldPoly reciprocalPoly 84 r0 44466237043296705276549; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut43 : let v := power fieldPoly reciprocalPoly 84 r0 29988857540828010535347; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut113 : let v := power fieldPoly reciprocalPoly 84 r0 11411689152704464186017; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 84 r0 10153707671303972071023; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 84 r0 3826471436960250602433; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut1429 : let v := power fieldPoly reciprocalPoly 84 r0 902393893810779883149; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut5419 : let v := power fieldPoly reciprocalPoly 84 r0 237962885081307335859; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut14449 : let v := power fieldPoly reciprocalPoly 84 r0 89246375130154644129; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_4Data

open row_5_4Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_4 : 1289520874255604453019921 ∣ a 69905 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 69905 1289520874255604453019921 [3, 7, 7, 13, 29, 43, 113, 127, 337, 1429, 5419, 14449] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_13, BartholdiPrimes.p_29, BartholdiPrimes.p_43, BartholdiPrimes.p_113, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_1429, BartholdiPrimes.p_5419, BartholdiPrimes.p_14449]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut13
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut29
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut43
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut113
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut1429
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut5419
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut14449

namespace row_5_5Data
abbrev fieldPoly : ℕ := 0x32317ef790f990c0bb30f03758f
abbrev reciprocalPoly : ℕ := 0x3d5ab85af214821bbedd85a6f47
abbrev r0 : ℕ := 0x1fb63578eb54f3072f877672b5c
abbrev r1 : ℕ := 0x17f562a0c70e38f824464db8c8a
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 105 r0 1082401 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 105 r0 1308542555074301317674016212001 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 105 r1 1082401 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 105 r1 1308542555074301317674016212001 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 105 r1 186934650724900188239145173143; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut71 : let v := power fieldPoly reciprocalPoly 105 r0 18430176832032412924986143831; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 105 r0 10303484685624419824204852063; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut151 : let v := power fieldPoly reciprocalPoly 105 r0 8665844735591399454794809351; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 105 r0 3882915593692288776480760273; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut29191 : let v := power fieldPoly reciprocalPoly 105 r0 44826917716909366505909911; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut106681 : let v := power fieldPoly reciprocalPoly 105 r0 12265938218373480916695721; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut122921 : let v := power fieldPoly reciprocalPoly 105 r0 10645394644318719483847481; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut152041 : let v := power fieldPoly reciprocalPoly 105 r0 8606511106045746329437561; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_5Data

open row_5_5Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_5 : 1308542555074301317674016212001 ∣ a 1082401 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 1082401 1308542555074301317674016212001 [7, 7, 71, 127, 151, 337, 29191, 106681, 122921, 152041] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_71, BartholdiPrimes.p_127, BartholdiPrimes.p_151, BartholdiPrimes.p_337, BartholdiPrimes.p_29191, BartholdiPrimes.p_106681, BartholdiPrimes.p_122921, BartholdiPrimes.p_152041]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut71
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut151
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut29191
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut106681
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut122921
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut152041

namespace row_5_6Data
abbrev fieldPoly : ℕ := 0x51f991dcea429afa7c50e38a43ea3213
abbrev reciprocalPoly : ℕ := 0x54b6a7939639fea0cf86cf81acd24bd8
abbrev r0 : ℕ := 0x10af07005ced95e1b55808020ad2ec15
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 126 r0 17043521 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 126 r0 1350326852860866918505454791395905601 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 126 r0 450108950953622306168484930465301867; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 126 r0 192903836122980988357922113056557943; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut19 : let v := power fieldPoly reciprocalPoly 126 r0 71069834361098258868708146915573979; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut43 : let v := power fieldPoly reciprocalPoly 126 r0 31402950066531788802452437009207107; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut73 : let v := power fieldPoly reciprocalPoly 126 r0 18497628121381738609663764265697337; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 126 r0 10632494904416274948861848751148863; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 126 r0 4006904607895747532657135879513073; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut5419 : let v := power fieldPoly reciprocalPoly 126 r0 249183770596210909486151465472579; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut92737 : let v := power fieldPoly reciprocalPoly 126 r0 14560820954536667333485607593473; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut649657 : let v := power fieldPoly reciprocalPoly 126 r0 2078522747943710170913966587593; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut77158673929 : let v := power fieldPoly reciprocalPoly 126 r0 17500648781281712824360569; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_6Data

open row_5_6Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_6 : 1350326852860866918505454791395905601 ∣ a 17043521 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 17043521 1350326852860866918505454791395905601 [3, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_19, BartholdiPrimes.p_43, BartholdiPrimes.p_73, BartholdiPrimes.p_127, BartholdiPrimes.p_337, BartholdiPrimes.p_5419, BartholdiPrimes.p_92737, BartholdiPrimes.p_649657, BartholdiPrimes.p_77158673929]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut19
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut43
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut73
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut5419
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut92737
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut649657
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut77158673929

namespace row_5_7Data
abbrev fieldPoly : ℕ := 0xb3b1ae576fc2d33f64cfdbb8dd64dfa9b5167
abbrev reciprocalPoly : ℕ := 0xbafc6e88958032d6340c4a3ce7b3031949b80
abbrev r0 : ℕ := 0x3b4c8558a9454aba2457d82e32bafcfce65e6
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 147 r0 270549121 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 147 r0 1404771351088543190017998001426668441321601 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 147 r0 200681621584077598573999714489524063045943; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 147 r0 4168460982458585133584563802453022081073; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut4432676798593 : let v := power fieldPoly reciprocalPoly 147 r0 316912650057057913324129222657; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut2741672362528725535068727 : let v := power fieldPoly reciprocalPoly 147 r0 512377543826163463; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_7Data

open row_5_7Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_7 : 1404771351088543190017998001426668441321601 ∣ a 270549121 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 270549121 1404771351088543190017998001426668441321601 [7, 7, 7, 337, 4432676798593, 2741672362528725535068727] (by decide)
  · simp [BartholdiPrimes.p_7, BartholdiPrimes.p_337, BartholdiPrimes.p_4432676798593, BartholdiPrimes.p_2741672362528725535068727]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut4432676798593
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut2741672362528725535068727

namespace row_5_8Data
abbrev fieldPoly : ℕ := 0x1665fbab9cf11ba1fae308f209deb52b829058834e5
abbrev reciprocalPoly : ℕ := 0x174d34b29052997f6ee6413c26df2bee6cf350bf870
abbrev r0 : ℕ := 0xd0bc79c1850235ba960a484029220870e2555a824f
abbrev r1 : ℕ := 0xe263eaea425c70a943bb81c4a2d954aa14104d4f7
set_option maxRecDepth 32000 in
lemma zero0 : power fieldPoly reciprocalPoly 168 r0 4311810305 ^^^ r0 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one0 : power fieldPoly reciprocalPoly 168 r0 1467233016300828027686836537942621384438896984321 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma zero1 : power fieldPoly reciprocalPoly 168 r1 4311810305 ^^^ r1 ^^^ 1 = 0 := by decide +kernel
set_option maxRecDepth 32000 in
lemma one1 : power fieldPoly reciprocalPoly 168 r1 1467233016300828027686836537942621384438896984321 = 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3 : let v := power fieldPoly reciprocalPoly 168 r1 489077672100276009228945512647540461479632328107; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut7 : let v := power fieldPoly reciprocalPoly 168 r0 209604716614404003955262362563231626348413854903; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut13 : let v := power fieldPoly reciprocalPoly 168 r0 112864078176986771360525887534047798802992075717; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut29 : let v := power fieldPoly reciprocalPoly 168 r0 50594241941407863023684018549745564980651620149; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut43 : let v := power fieldPoly reciprocalPoly 168 r0 34121698053507628550856663673084218242765046147; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut113 : let v := power fieldPoly reciprocalPoly 168 r0 12984362976113522368910057857899304287069884817; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut127 : let v := power fieldPoly reciprocalPoly 168 r0 11553015876384472658951468802697806176684228223; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut241 : let v := power fieldPoly reciprocalPoly 168 r0 6088103802078124596210939991463159271530692881; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut337 : let v := power fieldPoly reciprocalPoly 168 r0 4353807170032130645955004563627956630382483633; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut1429 : let v := power fieldPoly reciprocalPoly 168 r0 1026755084885114085155239004858377455870466749; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut3361 : let v := power fieldPoly reciprocalPoly 168 r0 436546568372754545577755589985903416970811361; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut5419 : let v := power fieldPoly reciprocalPoly 168 r0 270757153773911796952728646972249748004963459; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut14449 : let v := power fieldPoly reciprocalPoly 168 r0 101545644425277045310183164090429883344099729; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut15790321 : let v := power fieldPoly reciprocalPoly 168 r0 92919771314391140476931187019099952714001; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
set_option maxRecDepth 32000 in
lemma cut88959882481 : let v := power fieldPoly reciprocalPoly 168 r0 16493198679912811290023679521531194641; v < 2 ^ fieldPoly.log2 ∧ v ≠ 1 := by decide +kernel
end row_5_8Data

open row_5_8Data in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma row_5_8 : 1467233016300828027686836537942621384438896984321 ∣ a 4311810305 := by
  apply certify_order (K := AdjoinRoot (poly fieldPoly)) 4311810305 1467233016300828027686836537942621384438896984321 [3, 7, 7, 13, 29, 43, 113, 127, 241, 337, 1429, 3361, 5419, 14449, 15790321, 88959882481] (by decide)
  · simp [BartholdiPrimes.p_3, BartholdiPrimes.p_7, BartholdiPrimes.p_13, BartholdiPrimes.p_29, BartholdiPrimes.p_43, BartholdiPrimes.p_113, BartholdiPrimes.p_127, BartholdiPrimes.p_241, BartholdiPrimes.p_337, BartholdiPrimes.p_1429, BartholdiPrimes.p_3361, BartholdiPrimes.p_5419, BartholdiPrimes.p_14449, BartholdiPrimes.p_15790321, BartholdiPrimes.p_88959882481]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨mkBits fieldPoly r1, root_from_packed zero1, one_from_packed one1, ?_⟩
    exact ne_from_packed (by decide) cut3
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut7
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut13
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut29
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut43
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut113
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut127
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut241
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut337
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut1429
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut3361
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut5419
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut14449
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut15790321
  · refine ⟨mkBits fieldPoly r0, root_from_packed zero0, one_from_packed one0, ?_⟩
    exact ne_from_packed (by decide) cut88959882481

end BartholdiCertificate

open BartholdiCertificate OMA.S_oeis_a046932

theorem OMA.solution : OMA.R_oeis_a046932_R1_H2_R2.H3 := by
  intro k m hk hk' hm hq
  interval_cases k
  · rw [short_2] at hq ⊢
    have hb : m ≤ 2 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ m by omega)
      norm_num at hq hpow
      omega
    interval_cases m
    · exact row_2_1
    · exact row_2_2
  · rw [short_3] at hq ⊢
    have hb : m ≤ 5 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ m by omega)
      norm_num at hq hpow
      omega
    interval_cases m
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
  · rw [short_4] at hq ⊢
    have hb : m ≤ 7 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ m by omega)
      norm_num at hq hpow
      omega
    interval_cases m
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
  · rw [short_5] at hq ⊢
    have hb : m ≤ 8 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ m by omega)
      norm_num at hq hpow
      omega
    interval_cases m
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_5_8
