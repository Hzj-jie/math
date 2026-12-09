/-
Theorem: Fermat's Little Theorem (费马小定理)
For any prime `p` and integer `a`:
1. `a ^ p ≡ a [MOD p]` (for `a : ℕ`, proved by induction on `a`)
2. `a ^ p ≡ a [ZMOD p]` (for `a : ℤ`, reduced via `a₀ = (a % p).toNat`)
3. If `¬ p ∣ a`, then `a ^ (p - 1) ≡ 1 [MOD p]` (and the `ℤ` version when `¬ (p : ℤ) ∣ a`).

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Fermat's Little Theorem (费马小定理)

Self-contained inductive proof of Fermat's Little Theorem:
1. Divisibility of interior binomial coefficients `p ∣ p.choose k` (`1 ≤ k < p`) via the
   factorial identity `p.choose k * k! * (p - k)! = p!`.
2. `(a + 1) ^ p ≡ a ^ p + 1 [MOD p]` by expanding `(a + 1) ^ p` via `add_pow`.
3. `fermat_little_nat`: `a ^ p ≡ a [MOD p]` by induction on `a : ℕ`.
4. `fermat_little_int`: `a ^ p ≡ a [ZMOD p]` by reducing `a : ℤ` to `a₀ = (a % p).toNat`.
5. `fermat_little_coprime` & `fermat_little_coprime_int`: cancellation when `a` is coprime to `p`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

namespace FermatLittleTheorem

private lemma prime_dvd_choose {p k : ℕ} (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ p.choose k := by
  have hfac : p.choose k * k.factorial * (p - k).factorial = p.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk2.le
  have hp_dvd : p ∣ p.choose k * k.factorial * (p - k).factorial := by
    rw [hfac]
    exact (hp.dvd_factorial).mpr le_rfl
  rcases hp.dvd_mul.mp hp_dvd with h_left | h_right
  · rcases hp.dvd_mul.mp h_left with h_choose | h_k
    · exact h_choose
    · exact absurd ((hp.dvd_factorial).mp h_k) (by omega)
  · exact absurd ((hp.dvd_factorial).mp h_right) (by omega)

private lemma add_one_pow_prime_modEq {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    (a + 1) ^ p ≡ a ^ p + 1 [MOD p] := by
  let S : ℕ := ∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * p.choose (k + 1)
  have hexpand : (a + 1) ^ p = S + (a ^ p + 1) := by
    rw [add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
    rw [Finset.sum_range_succ, Nat.choose_self, mul_one]
    have hpeel : ∑ k ∈ Finset.range p, a ^ k * p.choose k = S + 1 := by
      calc
        ∑ k ∈ Finset.range p, a ^ k * p.choose k =
            ∑ k ∈ Finset.range (p - 1 + 1), a ^ k * p.choose k := by
          congr 1
          exact congrArg Finset.range (Nat.sub_add_cancel hp.one_le).symm
        _ = (∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * p.choose (k + 1)) +
              a ^ 0 * p.choose 0 := Finset.sum_range_succ' _ (p - 1)
        _ = S + 1 := by simp only [pow_zero, Nat.choose_zero_right, mul_one, S]
    rw [hpeel]
    ring
  have hS_dvd : p ∣ S := by
    apply Finset.dvd_sum
    intro k hk
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    exact dvd_mul_of_dvd_right (prime_dvd_choose hp (by omega) (by omega)) _
  have hS_mod : S ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hS_dvd
  rw [hexpand]
  simpa using hS_mod.add_right (a ^ p + 1)

end FermatLittleTheorem

/-- Fermat's Little Theorem for `ℕ`: `a ^ p ≡ a [MOD p]` for prime `p`. -/
public theorem fermat_little_nat (p a : ℕ) (hp : Nat.Prime p) :
    a ^ p ≡ a [MOD p] := by
  induction a with
  | zero =>
    rw [zero_pow hp.ne_zero]
  | succ a ih =>
    exact (FermatLittleTheorem.add_one_pow_prime_modEq hp a).trans (ih.add_right 1)

/-- Fermat's Little Theorem for `ℤ`: `a ^ p ≡ a [ZMOD p]` for prime `p`. -/
public theorem fermat_little_int (p : ℕ) (a : ℤ) (hp : Nat.Prime p) :
    a ^ p ≡ a [ZMOD p] := by
  let a₀ : ℕ := (a % (p : ℤ)).toNat
  have ha₀_nonneg : 0 ≤ a % (p : ℤ) :=
    Int.emod_nonneg a (Nat.cast_ne_zero.mpr hp.ne_zero)
  have ha₀_eq : (a₀ : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg ha₀_nonneg
  have hmod : (a₀ : ℤ) ≡ a [ZMOD p] := by
    rw [ha₀_eq]
    exact Int.mod_modEq a p
  have hnat : ((a₀ ^ p : ℕ) : ℤ) ≡ (a₀ : ℤ) [ZMOD p] :=
    Int.natCast_modEq_iff.mpr (fermat_little_nat p a₀ hp)
  calc
    a ^ p ≡ (a₀ : ℤ) ^ p [ZMOD p] := hmod.symm.pow p
    _ = ((a₀ ^ p : ℕ) : ℤ) := by push_cast; rfl
    _ ≡ (a₀ : ℤ) [ZMOD p] := hnat
    _ ≡ a [ZMOD p] := hmod

/-- Fermat's Little Theorem (coprime `ℕ` form): `a ^ (p - 1) ≡ 1 [MOD p]` when `¬ p ∣ a`. -/
public theorem fermat_little_coprime (p a : ℕ) (hp : Nat.Prime p) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  have hflt : a ^ p ≡ a [MOD p] := fermat_little_nat p a hp
  have hmul : a * a ^ (p - 1) ≡ a * 1 [MOD p] := by
    simpa [← pow_succ', Nat.sub_add_cancel hp.one_le, mul_one] using hflt
  exact hmul.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hndvd)

/-- Fermat's Little Theorem (coprime `ℤ` form): `a ^ (p - 1) ≡ 1 [ZMOD p]` when `¬ (p : ℤ) ∣ a`. -/
public theorem fermat_little_coprime_int (p : ℕ) (a : ℤ) (hp : Nat.Prime p)
    (hndvd : ¬ (p : ℤ) ∣ a) :
    a ^ (p - 1) ≡ 1 [ZMOD p] := by
  have hflt : a ^ p ≡ a [ZMOD p] := fermat_little_int p a hp
  have hmul : a * a ^ (p - 1) ≡ a * 1 [ZMOD p] := by
    simpa [← pow_succ', Nat.sub_add_cancel hp.one_le, mul_one] using hflt
  have hdvd : (p : ℤ) ∣ a * (1 - a ^ (p - 1)) := by
    have hdiff : (p : ℤ) ∣ a * 1 - a * a ^ (p - 1) := Int.modEq_iff_dvd.mp hmul
    simpa [mul_sub, mul_one] using hdiff
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with hp_a | hp_diff
  · exact absurd hp_a hndvd
  · exact Int.modEq_iff_dvd.mpr hp_diff
